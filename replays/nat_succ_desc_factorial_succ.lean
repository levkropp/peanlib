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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n9
+ 25 1
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
* 23 5
s 50
+ 51 3
s 23
* 53 33
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 40 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 49 68
imp 30 69
all 70
all 71
s 40
+ 73 3
v n7
+ 75 1
s 76
* 77 5
s 78
= 74 79
imp 80 9
all 81
imp 82 9
* 3 79
+ 84 40
= 13 85
imp 86 9
all 87
imp 88 9
imp 89 9
imp 83 90
imp 91 9
imp 92 9
imp 72 93
imp 94 9
imp 95 9
imp 22 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
v n6
+ 105 1
s 106
+ 107 3
v n5
+ 109 1
= 108 110
imp 111 9
all 112
imp 113 9
= 3 0
imp 114 115
+ 110 3
= 117 106
imp 118 9
all 119
imp 120 9
v n8
+ 122 1
+ 123 33
= 124 26
v n14
+ 126 1
= 24 127
imp 128 9
all 129
imp 130 9
imp 131 69
all 132
all 133
s 109
+ 135 3
v n12
+ 137 1
s 138
* 139 5
s 140
= 136 141
imp 142 9
all 143
imp 144 9
* 3 141
+ 146 109
= 13 147
imp 148 9
all 149
imp 150 9
imp 151 9
imp 145 152
imp 153 9
imp 154 9
imp 134 155
imp 156 9
imp 157 9
imp 22 158
imp 159 9
imp 160 9
all 161
imp 162 9
imp 163 9
all 164
imp 165 9
v n13
+ 167 1
= 24 168
imp 169 9
all 170
imp 171 9
imp 172 69
all 173
all 174
v n11
+ 176 1
s 177
* 178 5
s 179
= 74 180
imp 181 9
all 182
imp 183 9
* 3 180
+ 185 40
= 13 186
imp 187 9
all 188
imp 189 9
imp 190 9
imp 184 191
imp 192 9
imp 193 9
imp 175 194
imp 195 9
imp 196 9
imp 22 197
imp 198 9
imp 199 9
all 200
imp 201 9
imp 202 9
all 203
imp 204 9
= 24 122
imp 206 9
all 207
imp 208 9
imp 209 69
all 210
all 211
s 33
+ 213 3
s 105
* 215 5
s 216
= 214 217
imp 218 9
all 219
imp 220 9
* 3 217
+ 222 33
= 13 223
imp 224 9
all 225
imp 226 9
imp 227 9
imp 221 228
imp 229 9
imp 230 9
imp 212 231
imp 232 9
imp 233 9
imp 22 234
imp 235 9
imp 236 9
all 237
imp 238 9
imp 239 9
all 240
imp 241 9
* 5 3
* 243 40
= 244 13
imp 245 9
imp 242 246
imp 247 9
imp 248 9
imp 205 249
imp 250 9
imp 251 9
imp 166 252
imp 253 9
imp 254 9
imp 125 255
imp 256 9
imp 257 9
all 258
imp 259 9
imp 260 9
all 261
imp 262 9
imp 263 9
all 264
imp 265 9
imp 266 9
all 267
imp 268 9
imp 121 269
imp 270 9
imp 116 271
imp 272 9
= 33 243
imp 274 9
imp 273 275
imp 276 9
imp 277 9
imp 104 278
imp 279 9
imp 280 9
all 281
imp 282 9
imp 283 9
all 284
imp 285 9
= 24 25
imp 287 9
all 288
imp 289 9
imp 290 69
all 291
all 292
s 75
* 294 5
s 295
= 74 296
imp 297 9
all 298
imp 299 9
* 3 296
+ 301 40
= 13 302
imp 303 9
all 304
imp 305 9
imp 306 9
imp 300 307
imp 308 9
imp 309 9
imp 293 310
imp 311 9
imp 312 9
imp 22 313
imp 314 9
imp 315 9
all 316
imp 317 9
imp 318 9
all 319
imp 320 9
+ 215 3
= 322 109
imp 323 9
all 324
imp 325 9
imp 326 115
+ 109 3
= 328 105
imp 329 9
all 330
imp 331 9
+ 122 33
= 333 25
= 24 126
imp 335 9
all 336
imp 337 9
imp 338 69
all 339
all 340
s 137
* 342 5
s 343
= 136 344
imp 345 9
all 346
imp 347 9
* 3 344
+ 349 109
= 13 350
imp 351 9
all 352
imp 353 9
imp 354 9
imp 348 355
imp 356 9
imp 357 9
imp 341 358
imp 359 9
imp 360 9
imp 22 361
imp 362 9
imp 363 9
all 364
imp 365 9
imp 366 9
all 367
imp 368 9
= 24 167
imp 370 9
all 371
imp 372 9
imp 373 69
all 374
all 375
s 176
* 377 5
s 378
= 74 379
imp 380 9
all 381
imp 382 9
* 3 379
+ 384 40
= 13 385
imp 386 9
all 387
imp 388 9
imp 389 9
imp 383 390
imp 391 9
imp 392 9
imp 376 393
imp 394 9
imp 395 9
imp 22 396
imp 397 9
imp 398 9
all 399
imp 400 9
imp 401 9
all 402
imp 403 9
imp 404 249
imp 405 9
imp 406 9
imp 369 407
imp 408 9
imp 409 9
imp 334 410
imp 411 9
imp 412 9
all 413
imp 414 9
imp 415 9
all 416
imp 417 9
imp 418 9
all 419
imp 420 9
imp 421 9
all 422
imp 423 9
imp 332 424
imp 425 9
imp 327 426
imp 427 9
= 13 243
imp 429 9
imp 428 430
imp 431 9
imp 432 9
imp 321 433
imp 434 9
imp 435 9
all 436
imp 437 9
imp 438 9
all 439
imp 440 9
+ 33 1
* 442 3
= 5 443
imp 441 444
imp 286 445
all 446
all 447
all 448
all 449"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 0 0
imp 186 890
+ 127 112
= 892 435
v n10
= 169 894
imp 895 89
all 896
imp 897 89
imp 898 286
all 899
all 900
+ 634 1
s 761
* 903 5
s 904
= 902 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 435
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
imp 918 89
imp 901 919
imp 920 89
imp 921 89
imp 247 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
= 169 794
imp 931 89
all 932
imp 933 89
imp 934 286
all 935
all 936
s 590
* 938 5
s 939
= 633 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 127
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 937 954
imp 955 89
imp 956 89
imp 247 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 169 761
imp 966 89
all 967
imp 968 89
imp 969 286
all 970
all 971
* 844 5
s 973
= 736 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 112
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
imp 987 89
imp 972 988
imp 989 89
imp 990 89
imp 247 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
* 59 0
= 1000 17
imp 1001 89
imp 999 1002
imp 1003 89
imp 1004 89
imp 965 1005
imp 1006 89
imp 1007 89
imp 930 1008
imp 1009 89
imp 1010 89
imp 893 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 204 1025
imp 1026 89
imp 891 1027
imp 1028 89
imp 186 1029
all 1030
all 1031
+ 435 112
= 1033 583
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 286
all 1040
all 1041
s 794
* 1043 5
s 1044
= 902 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 435
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 247 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 633 905
imp 1071 89
all 1072
imp 1073 89
+ 910 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 901 1083
imp 1084 89
imp 1085 89
imp 247 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 938 1
= 1097 583
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 583 1
= 1104 590
imp 1105 89
all 1106
imp 1107 89
+ 794 112
= 1109 894
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 286
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 902 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 435
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1118 1136
imp 1137 89
imp 1138 89
imp 247 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
v n14
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 286
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 633 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 127
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 247 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 761
= 1185 17
imp 1186 89
imp 999 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1147 1193
imp 1194 89
imp 1195 89
imp 1110 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1108 1210
imp 1211 89
imp 1103 1212
imp 1213 89
imp 1096 1214
imp 999 1215
imp 1094 1216
imp 1070 1217
imp 1034 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 7 0
imp 1227 89
all 1228
imp 1229 89
= 51 0
imp 1230 1231
+ 0 112
= 1233 127
= 902 940
imp 1235 89
all 1236
imp 1237 89
+ 945 435
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 937 1247
imp 1248 89
imp 1249 89
imp 247 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 633 234
imp 1259 89
all 1260
imp 1261 89
+ 239 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 289 1271
imp 1272 89
imp 1273 89
imp 247 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
* 59 51
= 1283 17
imp 1284 89
imp 999 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1258 1291
imp 1292 89
imp 1293 89
imp 1234 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 97 1308
imp 1309 89
imp 1232 1310
imp 1311 89
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 736 234
imp 1318 89
all 1319
imp 1320 89
+ 239 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 289 1330
imp 1331 89
imp 1332 89
imp 247 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 736 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 247 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 590
imp 1369 89
all 1370
imp 1371 89
imp 1372 286
all 1373
all 1374
* 634 5
s 1376
= 736 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 247 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 633 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 247 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 999 1096
imp 1094 1443
imp 1070 1444
imp 1034 1445
imp 1214 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 369 17
= 1455 127
= 902 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 435
imp 1463 89
all 1464
imp 1465 89
+ 590 112
= 1467 761
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 286
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 902 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 435
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 247 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1156
imp 1504 89
all 1505
imp 1506 89
imp 1507 286
all 1508
all 1509
s 894
* 1511 5
s 1512
= 633 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 435
= 1539 17
imp 1540 89
imp 999 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 902 632
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 633 435
imp 1574 89
all 1575
imp 1576 89
+ 938 112
= 1578 761
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 286
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 633 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 247 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 999 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 634
+ 1643 1
= 1644 632
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 903
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 286
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 902 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 435
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 247 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 435 127
* 59 1686
= 1687 17
imp 1688 89
imp 999 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 638 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 843 315
all 1725
all 1726
= 736 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1094 1618
imp 1733 89
imp 1734 89
imp 1070 1735
imp 1736 89
imp 1737 89
imp 1034 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 446 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 633 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 583 112
= 1771 590
= 902 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 435
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 247 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 633 1045
imp 1797 89
all 1798
imp 1799 89
+ 1050 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1042 1809
imp 1810 89
imp 1811 89
imp 247 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1231
= 892 127
imp 965 1288
imp 1878 89
imp 1879 89
imp 1258 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 633 369
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 736 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 590
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 286
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 633 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 247 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 855 1
= 1973 369
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 736 632
imp 1979 89
all 1980
imp 1981 89
= 1912 938
= 902 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 435
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 247 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
imp 1101 191
imp 1184 1618
imp 2044 89
imp 2045 89
imp 1147 2046
imp 2047 89
imp 2048 89
imp 1110 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 1108 2063
imp 2064 89
imp 2043 2065
imp 2066 89
= 127 59
imp 2068 89
imp 2067 2069
imp 2070 89
imp 2071 89
imp 1094 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
= 633 974
imp 2081 89
all 2082
imp 2083 89
+ 979 127
= 17 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2084 2090
imp 2091 89
imp 2092 89
imp 972 2093
imp 2094 89
imp 2095 89
imp 247 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 1460 191
imp 1538 1618
imp 2106 89
imp 2107 89
imp 1503 2108
imp 2109 89
imp 2110 89
imp 1468 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 1466 2125
imp 2126 89
imp 2105 2127
imp 2128 89
= 17 59
imp 2129 2130
imp 2104 2131
imp 2080 2132
all 2133
all 2134
all 2135
all 2136
all 2137
imp 1977 191
imp 2007 1951
imp 2140 89
imp 2141 89
imp 1983 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 1982 2156
imp 2157 89
imp 2139 2158
imp 2159 89
* 369 5
* 1 168
= 2161 2162
imp 2160 2163
imp 1844 2164
all 2165
all 2166
all 2167
all 2168
+ 127 51
s 2170
+ 2171 1
+ 112 51
= 2172 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 191
+ 2173 1
= 2179 2170
imp 2180 89
all 2181
imp 2182 89
+ 583 51
+ 2184 112
+ 590 51
= 2185 2186
+ 1156 51
= 169 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 286
all 2193
all 2194
+ 894 51
s 2196
* 2197 5
s 2198
= 902 2199
imp 2200 89
all 2201
imp 2202 89
* 1 2199
+ 2204 435
= 17 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2203 2210
imp 2211 89
imp 2212 89
imp 2195 2213
imp 2214 89
imp 2215 89
imp 247 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
+ 1035 51
= 169 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 286
all 2230
all 2231
+ 794 51
s 2233
* 2234 5
s 2235
= 633 2236
imp 2237 89
all 2238
imp 2239 89
* 1 2236
+ 2241 127
= 17 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2240 2247
imp 2248 89
imp 2249 89
imp 2232 2250
imp 2251 89
imp 2252 89
imp 247 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 1618
imp 2262 89
imp 2263 89
imp 2224 2264
imp 2265 89
imp 2266 89
imp 2187 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2183 2281
imp 2282 89
imp 2178 2283
imp 2284 89
* 2173 5
+ 17 51
* 1 2287
= 2286 2288
imp 2285 2289
imp 1844 2290
all 2291
all 2292
all 2293
all 2294
imp 999 89
all 2296
hyp
spec 888 17 2298
* 2170 5
= 17 2300
+ 844 1
= 2302 435
imp 2303 89
all 2304
imp 2305 89
imp 2306 191
+ 435 1
= 2308 583
imp 2309 89
all 2310
imp 2311 89
+ 761 112
= 2313 794
= 902 1159
imp 2315 89
all 2316
imp 2317 89
+ 1164 435
= 17 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2318 2324
imp 2325 89
imp 2326 89
imp 1155 2327
imp 2328 89
imp 2329 89
imp 247 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
= 633 1478
imp 2339 89
all 2340
imp 2341 89
+ 1483 127
= 17 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2342 2348
imp 2349 89
imp 2350 89
imp 1475 2351
imp 2352 89
imp 2353 89
imp 247 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 1618
imp 2363 89
imp 2364 89
imp 2338 2365
imp 2366 89
imp 2367 89
imp 2314 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2312 2382
imp 2383 89
imp 2307 2384
imp 2385 89
imp 2386 89
all 2387
= 1097 17
imp 2389 89
all 2390
imp 2391 89
imp 2392 191
= 25 590
imp 2394 89
all 2395
imp 2396 89
= 1033 894
imp 1147 1735
imp 2399 89
imp 2400 89
imp 2398 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2397 2415
imp 2416 89
imp 2393 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
spec 2041 127 2298
spec 2422 112 2423
+ 435 51
* 2425 17
= 112 2426
s 2186
+ 2428 1
= 2429 2184
imp 2430 89
all 2431
imp 2432 89
imp 2433 191
+ 2184 1
= 2435 2186
imp 2436 89
all 2437
imp 2438 89
+ 2233 112
= 2440 2196
+ 1111 51
= 169 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 286
all 2447
all 2448
+ 1119 51
s 2450
* 2451 5
s 2452
= 902 2453
imp 2454 89
all 2455
imp 2456 89
* 1 2453
+ 2458 435
= 17 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2457 2464
imp 2465 89
imp 2466 89
imp 2449 2467
imp 2468 89
imp 2469 89
imp 247 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
+ 1148 51
= 169 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 286
all 2484
all 2485
s 2188
* 2487 5
s 2488
= 633 2489
imp 2490 89
all 2491
imp 2492 89
* 1 2489
+ 2494 127
= 17 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2493 2500
imp 2501 89
imp 2502 89
imp 2486 2503
imp 2504 89
imp 2505 89
imp 247 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 1618
imp 2515 89
imp 2516 89
imp 2478 2517
imp 2518 89
imp 2519 89
imp 2441 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2439 2534
imp 2535 89
imp 2434 2536
imp 2537 89
imp 2538 89
all 2539
+ 761 51
s 2541
+ 2542 1
= 2543 17
imp 2544 89
all 2545
imp 2546 89
imp 2547 191
= 25 2541
imp 2549 89
all 2550
imp 2551 89
= 1033 2225
v n16
+ 2554 51
= 169 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 286
all 2560
all 2561
s 2479
* 2563 5
s 2564
= 902 2565
imp 2566 89
all 2567
imp 2568 89
* 1 2565
+ 2570 435
= 17 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2569 2576
imp 2577 89
imp 2578 89
imp 2562 2579
imp 2580 89
imp 2581 89
imp 247 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 1735
imp 2591 89
imp 2592 89
imp 2553 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2552 2607
imp 2608 89
imp 2548 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
spec 2041 2425 2298
spec 2614 2170 2615
* 2184 112
= 127 2617
= 435 1
* 634 17
* 2620 1
* 844 112
* 2622 5
= 2623 1
* 1 634
* 17 2625
* 5 844
* 112 2627
= 2628 1
* 5 2184
* 17 2630
* 2186 127
= 1 2632
* 2186 1
* 17 2186
* 112 2635
= 2634 2636
= 1 127
imp 1101 1461
imp 1184 1544
imp 2640 89
imp 2641 89
imp 1147 2642
imp 2643 89
imp 2644 89
imp 1110 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 1108 2659
imp 2660 89
imp 2639 2661
imp 2662 89
+ 1043 1
= 2664 761
imp 2665 89
all 2666
imp 2667 89
imp 2668 191
+ 761 1
= 2670 794
imp 2671 89
all 2672
imp 2673 89
+ 1035 112
= 2675 1156
v n17
= 169 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 286
all 2682
all 2683
s 1111
* 2685 5
s 2686
= 902 2687
imp 2688 89
all 2689
imp 2690 89
* 1 2687
+ 2692 435
= 17 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
imp 2700 89
imp 2684 2701
imp 2702 89
imp 2703 89
imp 247 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
= 169 2554
imp 2713 89
all 2714
imp 2715 89
imp 2716 286
all 2717
all 2718
s 1148
* 2720 5
s 2721
= 633 2722
imp 2723 89
all 2724
imp 2725 89
* 1 2722
+ 2727 127
= 17 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2726 2733
imp 2734 89
imp 2735 89
imp 2719 2736
imp 2737 89
imp 2738 89
imp 247 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 1618
imp 2748 89
imp 2749 89
imp 2712 2750
imp 2751 89
imp 2752 89
imp 2676 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2674 2767
imp 2768 89
imp 2669 2769
imp 2770 89
= 435 59
imp 2772 89
imp 2771 2773
imp 2774 89
imp 2775 89
imp 1538 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
+ 1511 1
= 2785 794
imp 2786 89
all 2787
imp 2788 89
imp 2789 191
+ 794 1
= 2791 894
imp 2792 89
all 2793
imp 2794 89
+ 1156 112
= 2796 1119
v n18
= 169 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 286
all 2803
all 2804
s 2554
* 2806 5
s 2807
= 902 2808
imp 2809 89
all 2810
imp 2811 89
* 1 2808
+ 2813 435
= 17 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2812 2819
imp 2820 89
imp 2821 89
imp 2805 2822
imp 2823 89
imp 2824 89
imp 247 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
= 633 2687
imp 2834 89
all 2835
imp 2836 89
+ 2692 127
= 17 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2837 2843
imp 2844 89
imp 2845 89
imp 2684 2846
imp 2847 89
imp 2848 89
imp 247 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 1618
imp 2858 89
imp 2859 89
imp 2833 2860
imp 2861 89
imp 2862 89
imp 2797 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2795 2877
imp 2878 89
imp 2790 2879
imp 2880 89
= 583 59
imp 2882 89
imp 2881 2883
imp 2884 89
imp 2885 89
imp 2362 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
= 2302 1045
imp 2895 89
all 2896
imp 2897 89
+ 1050 583
= 17 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2898 2904
imp 2905 89
imp 2906 89
imp 1042 2907
imp 2908 89
imp 2909 89
imp 247 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
+ 903 1
= 2919 590
imp 2920 89
all 2921
imp 2922 89
imp 2923 191
+ 590 1
= 2925 761
imp 2926 89
all 2927
imp 2928 89
+ 894 112
= 2930 1035
= 902 2722
imp 2932 89
all 2933
imp 2934 89
+ 2727 435
= 17 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2935 2941
imp 2942 89
imp 2943 89
imp 2719 2944
imp 2945 89
imp 2946 89
imp 247 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
= 633 1122
imp 2956 89
all 2957
imp 2958 89
+ 1127 127
= 17 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2959 2965
imp 2966 89
imp 2967 89
imp 1118 2968
imp 2969 89
imp 2970 89
imp 247 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 1618
imp 2980 89
imp 2981 89
imp 2955 2982
imp 2983 89
imp 2984 89
imp 2931 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2929 2999
imp 3000 89
imp 2924 3001
imp 3002 89
= 127 324
imp 3003 3004
imp 2918 3005
imp 2894 3006
+ 1476 1
= 3008 894
imp 3009 89
all 3010
imp 3011 89
imp 3012 191
+ 894 1
= 3014 1035
imp 3015 89
all 3016
imp 3017 89
+ 1119 112
= 3019 1148
v n19
= 169 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 286
all 3026
all 3027
s 2677
* 3029 5
s 3030
= 902 3031
imp 3032 89
all 3033
imp 3034 89
* 1 3031
+ 3036 435
= 17 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3035 3042
imp 3043 89
imp 3044 89
imp 3028 3045
imp 3046 89
imp 3047 89
imp 247 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
= 633 2808
imp 3057 89
all 3058
imp 3059 89
+ 2813 127
= 17 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3060 3066
imp 3067 89
imp 3068 89
imp 2805 3069
imp 3070 89
imp 3071 89
imp 247 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 1618
imp 3081 89
imp 3082 89
imp 3056 3083
imp 3084 89
imp 3085 89
imp 3020 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3018 3100
imp 3101 89
imp 3013 3102
imp 3103 89
= 590 59
imp 3105 89
imp 3104 3106
imp 3107 89
imp 3108 89
imp 1184 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 2771 2772
imp 1538 3118
imp 3117 3119
all 3120
+ 1157 1
= 3122 1035
imp 3123 89
all 3124
imp 3125 89
imp 3126 191
+ 1035 1
= 3128 1156
imp 3129 89
all 3130
imp 3131 89
+ 1148 112
= 3133 1111
v n20
= 169 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 286
all 3140
all 3141
s 2798
* 3143 5
s 3144
= 902 3145
imp 3146 89
all 3147
imp 3148 89
* 1 3145
+ 3150 435
= 17 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3149 3156
imp 3157 89
imp 3158 89
imp 3142 3159
imp 3160 89
imp 3161 89
imp 247 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
= 633 3031
imp 3171 89
all 3172
imp 3173 89
+ 3036 127
= 17 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3174 3180
imp 3181 89
imp 3182 89
imp 3028 3183
imp 3184 89
imp 3185 89
imp 247 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 1618
imp 3195 89
imp 3196 89
imp 3170 3197
imp 3198 89
imp 3199 89
imp 3134 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3132 3214
imp 3215 89
imp 3127 3216
imp 3217 89
imp 3218 2069
imp 3219 89
imp 3220 89
imp 2979 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 2881 2130
imp 2362 3230
imp 3229 3231
all 3232
all 3233
+ 1120 1
= 3235 583
imp 3236 89
all 3237
imp 3238 89
imp 3239 191
= 1104 1119
imp 3241 89
all 3242
imp 3243 89
= 1109 2554
v n21
= 169 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 286
all 3251
all 3252
s 3021
* 3254 5
s 3255
= 902 3256
imp 3257 89
all 3258
imp 3259 89
* 1 3256
+ 3261 435
= 17 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3260 3267
imp 3268 89
imp 3269 89
imp 3253 3270
imp 3271 89
imp 3272 89
imp 247 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 2046
imp 3282 89
imp 3283 89
imp 3245 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3244 3298
imp 3299 89
imp 3240 3300
imp 3301 89
imp 3302 2069
imp 3303 89
imp 3304 89
imp 1094 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
= 3008 127
imp 3314 89
all 3315
imp 3316 89
imp 3317 191
= 128 1035
imp 3319 89
all 3320
imp 3321 89
= 1467 1148
imp 3056 2108
imp 3324 89
imp 3325 89
imp 3323 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3322 3340
imp 3341 89
imp 3318 3342
imp 3343 89
imp 3344 2130
imp 2104 3345
imp 3313 3346
all 3347
all 3348
all 3349
spec 2137 583 2298
spec 3350 435 3351
spec 3234 112 3352
spec 3121 17 3353
spec 3007 5 3354
mp 2784 3355 2298
mp 930 3356 2298
mp 2663 3357 2298
refl 112
law 3359
subst 2638 112 69 3358 3360
* 2186 419
= 3362 1
* 5 17
* 17 583
* 5 3365
+ 3364 3366
= 1 2636
= 2636 1
* 5 583
+ 5 3370
* 17 3371
* 17 590
+ 17 3373
* 112 3374
= 3375 1
* 17 3370
+ 69 3377
* 112 3373
+ 419 3379
= 3380 1
+ 3364 3377
* 17 112
+ 3383 3379
+ 3383 1
= 3384 3385
= 3379 1
* 3364 583
* 3383 1
* 17 324
= 3389 3390
* 148 1
* 112 59
= 3392 3393
all 3394
spec 86 5 2298
spec 3395 17 3396
spec 3391 583 3397
* 69 583
* 419 590
* 1 590
= 3400 3401
* 1 112
= 324 3403
spec 66 17 2298
spec 3404 5 3405
refl 3399
law 3407
subst 3402 69 3364 3406 3408
= 1 3400
* 419 1
* 112 70
= 3411 3412
* 127 5
* 3414 1
* 127 59
= 3415 3416
all 3417
spec 86 17 2298
spec 3418 5 3419
spec 3413 583 3420
subst 3410 3399 3377 3421 3408
subst 3387 3399 3388 3409 3422
subst 3387 3388 3366 3398 3423
refl 3382
law 3425
subst 3386 3377 3366 3424 3426
+ 1 3379
= 3380 3428
refl 3378
law 3430
subst 3429 69 3364 3406 3431
subst 3381 3382 3367 3427 3432
* 112 25
+ 419 324
= 3434 3435
* 127 8
* 127 1
+ 3414 3438
= 3437 3439
all 3440
spec 74 17 2298
spec 3441 5 3442
spec 3436 3370 3443
subst 3376 3378 3367 3433 3444
= 2636 324
= 2635 1
+ 51 583
* 5 3448
+ 51 590
* 17 3450
= 3451 1
* 5 51
+ 3453 3370
* 17 51
+ 3455 3373
+ 1 3373
= 3456 3457
spec 53 5 2298
refl 3454
law 3460
subst 3458 3453 5 3459 3461
* 17 302
+ 3455 70
= 3463 3464
* 112 8
+ 148 324
= 3466 3467
all 3468
spec 74 5 2298
spec 3469 51 3470
spec 3465 583 3471
subst 3452 3454 3371 3462 3472
= 2635 70
+ 1 590
= 2925 3475
spec 15 583 2298
spec 3476 51 3477
refl 2630
law 3479
subst 3474 2184 3448 3478 3480
subst 3447 3449 3371 3473 3481
refl 2631
law 3483
subst 3446 2630 3371 3482 3484
subst 3369 3372 3367 3445 3485
subst 3368 2631 3367 3486 3484
* 3448 3364
* 3450 3383
= 3489 1
* 51 3364
* 583 3364
+ 3491 3492
* 51 3383
* 590 3383
+ 3494 3495
= 3496 1
+ 3364 3492
+ 3383 3495
= 3499 3385
= 3495 1
* 583 17
* 5 3502
* 590 112
* 17 3504
= 3505 70
* 590 1
= 3507 3401
spec 66 583 2298
spec 3508 17 3509
refl 3503
law 3511
subst 3506 3502 3365 3510 3512
* 3370 17
* 3373 1
* 17 3507
= 3515 3516
spec 3395 583 3396
spec 3517 17 3518
* 583 5
* 3520 17
* 590 17
* 3522 112
= 3523 3403
spec 3508 5 3509
refl 3521
law 3526
subst 3524 3520 3370 3525 3527
= 1 3523
* 3522 1
* 590 70
= 3530 3531
* 761 5
* 3533 1
* 761 59
= 3534 3535
all 3536
spec 86 583 2298
spec 3537 5 3538
spec 3532 17 3539
subst 3529 3521 3492 3540 3527
subst 3501 3521 3514 3528 3541
subst 3501 3514 3503 3519 3542
subst 3501 3503 3366 3513 3543
refl 3498
law 3545
subst 3500 3492 3366 3544 3546
+ 1 3495
= 3496 3548
spec 56 3364 2298
refl 3493
law 3551
subst 3549 3491 3364 3550 3552
subst 3497 3498 3367 3547 3553
* 3450 1
+ 55 3507
= 3555 3556
+ 51 5
* 3558 1
+ 55 59
= 3559 3560
all 3561
spec 80 51 2298
spec 3562 583 3563
spec 3557 3364 3564
subst 3490 3493 3367 3554 3565
* 3448 69
* 3450 419
= 3568 3555
refl 3567
law 3570
subst 3569 69 3364 3406 3571
* 1 419
= 3362 3573
* 2184 69
refl 3575
law 3576
subst 3574 2184 3448 3478 3577
subst 3363 3567 3488 3572 3578
subst 3363 3488 3367 3566 3579
subst 3363 3367 2631 3487 3580
subst 2637 69 112 3361 3581
refl 2617
law 3583
subst 2633 2617 2631 3582 3584
= 2628 324
= 2627 1
* 1 2425
= 2630 1
* 2184 5
* 2186 17
= 3591 1
= 1 2635
subst 3593 2630 3371 3482 3480
* 3448 5
* 3450 17
= 3596 1
+ 233 3520
* 51 17
+ 3599 3522
= 3600 1
+ 5 3520
+ 17 3522
= 3603 25
refl 3602
law 3605
subst 3604 3520 3370 3525 3606
+ 1 3522
= 3600 3608
spec 56 5 2298
refl 3598
law 3611
subst 3609 233 5 3610 3612
subst 3601 3602 3371 3607 3613
spec 3557 5 3564
subst 3597 3598 3371 3614 3615
* 1 17
= 3591 3617
refl 3590
law 3619
subst 3618 2184 3448 3478 3620
subst 3592 3595 3371 3616 3621
subst 3592 3371 2630 3594 3622
= 1 3591
= 17 0
imp 2923 3625
* 59 583
= 3627 17
imp 3628 89
imp 999 3629
imp 3630 89
imp 3631 89
imp 2979 3632
imp 3633 89
imp 3634 89
imp 2955 3635
imp 3636 89
imp 3637 89
imp 2931 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 2929 3652
imp 3653 89
imp 3626 3654
imp 3655 89
= 2543 2186
imp 3657 89
all 3658
imp 3659 89
imp 3660 191
+ 2186 1
= 3662 2541
imp 3663 89
all 3664
imp 3665 89
+ 2196 112
= 3667 2225
= 633 2453
imp 3669 89
all 3670
imp 3671 89
+ 2458 127
= 17 3673
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3672 3678
imp 3679 89
imp 3680 89
imp 2449 3681
imp 3682 89
imp 3683 89
imp 247 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 1618
imp 3693 89
imp 3694 89
imp 2590 3695
imp 3696 89
imp 3697 89
imp 3668 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3666 3712
imp 3713 89
imp 3661 3714
imp 3715 89
* 1 2184
= 3591 3717
imp 3716 3718
imp 3656 3719
imp 2668 1461
imp 2747 1544
imp 3722 89
imp 3723 89
imp 2712 3724
imp 3725 89
imp 3726 89
imp 2676 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 2674 3741
imp 3742 89
imp 3721 3743
imp 3744 89
+ 2234 1
= 3746 2541
imp 3747 89
all 3748
imp 3749 89
imp 3750 191
+ 2541 1
= 3752 2233
imp 3753 89
all 3754
imp 3755 89
+ 2225 112
= 3757 2188
+ 2677 51
= 169 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 286
all 3764
all 3765
s 2442
* 3767 5
s 3768
= 902 3769
imp 3770 89
all 3771
imp 3772 89
* 1 3769
+ 3774 435
= 17 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3773 3780
imp 3781 89
imp 3782 89
imp 3766 3783
imp 3784 89
imp 3785 89
imp 247 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
= 633 2565
imp 3795 89
all 3796
imp 3797 89
+ 2570 127
= 17 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3798 3804
imp 3805 89
imp 3806 89
imp 2562 3807
imp 3808 89
imp 3809 89
imp 247 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 1618
imp 3819 89
imp 3820 89
imp 3794 3821
imp 3822 89
imp 3823 89
imp 3758 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3756 3838
imp 3839 89
imp 3751 3840
imp 3841 89
* 2541 5
* 1 2186
= 3843 3844
imp 3842 3845
imp 3745 3846
all 3847
= 2785 112
imp 3849 89
all 3850
imp 3851 89
imp 3852 1461
= 113 894
imp 3854 89
all 3855
imp 3856 89
= 1771 1119
imp 2833 1823
imp 3859 89
imp 3860 89
imp 3858 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3857 3875
imp 3876 89
imp 3853 3877
imp 3878 89
+ 2197 1
= 3880 2173
imp 3881 89
all 3882
imp 3883 89
imp 3884 191
= 2179 2196
imp 3886 89
all 3887
imp 3888 89
= 2185 2450
+ 2798 51
= 169 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 286
all 3896
all 3897
s 2555
* 3899 5
s 3900
= 902 3901
imp 3902 89
all 3903
imp 3904 89
* 1 3901
+ 3906 435
= 17 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3905 3912
imp 3913 89
imp 3914 89
imp 3898 3915
imp 3916 89
imp 3917 89
imp 247 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 2264
imp 3927 89
imp 3928 89
imp 3890 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3889 3943
imp 3944 89
imp 3885 3945
imp 3946 89
* 2233 5
= 3948 2288
imp 3947 3949
imp 3879 3950
all 3951
all 3952
spec 2294 583 2298
spec 3953 435 3954
spec 3848 5 3955
spec 3720 1 3956
mp 2663 3957 2298
mp 2538 3958 2298
subst 3624 3590 3588 3959 3620
subst 3589 3590 2630 3623 3960
* 1 435
+ 1 3962
= 1 2630
+ 51 435
* 1 3965
= 3449 1
+ 52 3962
+ 1 3370
= 3454 3969
spec 53 1 2298
refl 3968
law 3972
subst 3970 52 1 3971 3973
* 5 302
+ 3453 59
= 3975 3976
spec 74 1 2298
spec 73 51 3978
spec 3977 435 3979
subst 3967 3968 3963 3974 3980
= 2630 59
+ 1 583
= 1104 3983
spec 15 435 2298
spec 3984 51 3985
refl 3588
law 3987
subst 3982 2425 3965 3986 3988
subst 3589 3966 3963 3981 3989
subst 3964 3588 3963 3990 3988
= 2627 59
= 844 1
= 1 2184
= 2184 1
+ 435 0
s 3996
+ 583 0
s 3998
= 3999 193
add0 435
law 4001
refl 3997
law 4003
subst 4000 3996 435 4002 4004
addS 435 0
law 4006
subst 3995 3997 634 4005 4007
refl 2425
law 4009
subst 3994 2425 634 4008 4010
subst 3993 2425 3965 3986 4011
refl 2625
law 4013
subst 3992 634 3965 4012 4014
subst 3587 3966 3963 3981 4015
subst 3587 3963 3588 3991 4016
subst 3587 3588 2630 3961 4017
refl 2626
law 4019
subst 3586 2625 2630 4018 4020
subst 2629 2631 2617 3585 4021
* 17 435
* 1 4023
+ 3617 4024
= 1 2628
* 17 3963
* 112 3371
= 4028 1
* 17 3962
+ 70 4030
* 112 3370
+ 148 4032
= 4033 1
+ 3617 4030
* 5 112
+ 4036 4032
+ 4036 1
= 4037 4038
= 4032 1
* 3617 435
* 4036 1
* 5 324
= 4042 4043
spec 86 1 2298
spec 85 17 4045
spec 4044 435 4046
* 70 435
* 148 583
* 1 583
= 4049 4050
spec 3404 1 3405
refl 4048
law 4053
subst 4051 70 3617 4052 4054
= 1 4049
spec 3418 1 3419
spec 3394 435 4057
subst 4056 4048 4030 4058 4054
subst 4040 4048 4041 4055 4059
subst 4040 4041 4024 4047 4060
refl 4035
law 4062
subst 4039 4030 4024 4061 4063
+ 1 4032
= 4033 4065
refl 4031
law 4067
subst 4066 70 3617 4052 4068
subst 4034 4035 4025 4064 4069
spec 3441 1 3442
spec 3468 3962 4071
subst 4029 4031 4025 4070 4072
subst 3586 2625 3963 4016 4020
subst 2629 4027 4025 4073 4074
subst 4026 2626 4025 4075 4020
+ 17 4023
* 4077 1
* 112 583
+ 112 4079
* 4080 5
= 4081 1
* 4023 1
+ 70 4083
* 4079 5
+ 148 4085
= 4086 1
+ 3617 4083
+ 4036 4085
= 4089 4038
= 4085 1
* 435 1
* 17 4092
* 112 3520
= 4094 324
* 583 1
= 4096 4050
spec 66 435 2298
spec 4097 1 4098
refl 4093
law 4100
subst 4095 4092 3962 4099 4101
* 4079 1
* 112 4096
= 4103 4104
spec 3418 435 3419
spec 4105 1 4106
subst 4091 4093 4030 4102 4107
subst 4091 4030 4024 4061 4108
refl 4088
law 4110
subst 4090 4083 4024 4109 4111
+ 1 4085
= 4086 4113
refl 4084
law 4115
subst 4114 70 3617 4052 4116
subst 4087 4088 4025 4112 4117
* 4080 1
+ 324 4103
= 4119 4120
+ 127 5
* 4122 1
+ 3438 59
= 4123 4124
all 4125
spec 80 17 2298
spec 4126 4023 4127
spec 4121 1 4128
subst 4082 4084 4025 4118 4129
= 2623 64
= 2622 1
* 3965 17
* 3448 112
= 4134 1
* 435 17
+ 3599 4136
* 51 112
* 583 112
+ 4138 4139
= 4140 1
+ 17 4136
+ 112 4139
= 4143 113
spec 4097 17 4098
refl 4142
law 4146
subst 4144 4136 4023 4145 4147
+ 1 4139
= 4140 4149
spec 56 17 2298
refl 4137
law 4152
subst 4150 3599 17 4151 4153
subst 4141 4142 4077 4148 4154
* 3448 1
+ 55 4096
= 4156 4157
spec 3562 435 3563
spec 4158 17 4159
subst 4135 4137 4077 4155 4160
= 2622 3403
refl 2620
law 4163
subst 4162 634 3965 4012 4164
subst 4132 4133 4077 4161 4165
refl 2621
law 4167
subst 4131 2620 4077 4166 4168
subst 2624 4078 4025 4130 4169
subst 2624 4025 2626 4076 4170
subst 2624 2626 2617 4022 4171
= 169 2196
imp 4173 89
all 4174
imp 4175 89
imp 4176 286
all 4177
all 4178
* 903 435
s 4180
+ 4181 1
* 2542 5
s 4183
= 4182 4184
imp 4185 89
all 4186
imp 4187 89
* 1 4184
+ 4189 4180
= 17 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4188 4195
imp 4196 89
imp 4197 89
imp 4179 4198
imp 4199 89
imp 4200 89
imp 247 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
= 633 2199
imp 4210 89
all 4211
imp 4212 89
+ 2204 127
= 17 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4213 4219
imp 4220 89
imp 4221 89
imp 2195 4222
imp 4223 89
imp 4224 89
imp 247 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 3842 2883
imp 4234 89
imp 4235 89
imp 4233 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
= 169 2450
imp 4245 89
all 4246
imp 4247 89
imp 4248 286
all 4249
all 4250
s 2225
* 4252 5
s 4253
= 633 4254
imp 4255 89
all 4256
imp 4257 89
* 1 4254
+ 4259 127
= 17 4260
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 4258 4265
imp 4266 89
imp 4267 89
imp 4251 4268
imp 4269 89
imp 4270 89
imp 247 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
= 3880 2233
imp 4280 89
all 4281
imp 4282 89
imp 4283 191
+ 2233 1
= 4285 2196
imp 4286 89
all 4287
imp 4288 89
+ 2188 112
= 4290 2450
= 633 3769
imp 4292 89
all 4293
imp 4294 89
+ 3774 127
= 17 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 4295 4301
imp 4302 89
imp 4303 89
imp 3766 4304
imp 4305 89
imp 4306 89
imp 247 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 1618
imp 4316 89
imp 4317 89
imp 3926 4318
imp 4319 89
imp 4320 89
imp 4291 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4289 4335
imp 4336 89
imp 4284 4337
imp 4338 89
imp 4339 3106
imp 4340 89
imp 4341 89
imp 4279 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
* 1043 583
s 4351
+ 4352 1
= 4353 2236
imp 4354 89
all 4355
imp 4356 89
+ 2241 4351
= 17 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4357 4363
imp 4364 89
imp 4365 89
imp 2232 4366
imp 4367 89
imp 4368 89
imp 247 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
* 2622 1
= 435 4378
imp 3716 4379
imp 4377 4380
imp 4350 4381
+ 4252 1
= 4383 2196
imp 4384 89
all 4385
imp 4386 89
imp 4387 191
+ 2196 1
= 4389 2225
imp 4390 89
all 4391
imp 4392 89
+ 2450 112
= 4394 2479
+ 3021 51
= 169 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 286
all 4401
all 4402
s 3759
* 4404 5
s 4405
= 902 4406
imp 4407 89
all 4408
imp 4409 89
* 1 4406
+ 4411 435
= 17 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4410 4417
imp 4418 89
imp 4419 89
imp 4403 4420
imp 4421 89
imp 4422 89
imp 247 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
= 633 3901
imp 4432 89
all 4433
imp 4434 89
+ 3906 127
= 17 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4435 4441
imp 4442 89
imp 4443 89
imp 3898 4444
imp 4445 89
imp 4446 89
imp 247 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 1618
imp 4456 89
imp 4457 89
imp 4431 4458
imp 4459 89
imp 4460 89
imp 4395 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4393 4475
imp 4476 89
imp 4388 4477
imp 4478 89
= 761 59
imp 4480 89
imp 4479 4481
imp 4482 89
imp 4483 89
imp 2514 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 3842 2882
imp 4233 4493
imp 4492 4494
all 4495
+ 2487 1
= 4497 2225
imp 4498 89
all 4499
imp 4500 89
imp 4501 191
+ 2225 1
= 4503 2188
imp 4504 89
all 4505
imp 4506 89
+ 2479 112
= 4508 2442
+ 3135 51
= 169 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 286
all 4515
all 4516
s 3891
* 4518 5
s 4519
= 902 4520
imp 4521 89
all 4522
imp 4523 89
* 1 4520
+ 4525 435
= 17 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 4524 4531
imp 4532 89
imp 4533 89
imp 4517 4534
imp 4535 89
imp 4536 89
imp 247 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
= 633 4406
imp 4546 89
all 4547
imp 4548 89
+ 4411 127
= 17 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4549 4555
imp 4556 89
imp 4557 89
imp 4403 4558
imp 4559 89
imp 4560 89
imp 247 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 1618
imp 4570 89
imp 4571 89
imp 4545 4572
imp 4573 89
imp 4574 89
imp 4509 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4507 4589
imp 4590 89
imp 4502 4591
imp 4592 89
imp 4593 2069
imp 4594 89
imp 4595 89
imp 3692 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4339 2130
imp 4279 4605
imp 4604 4606
all 4607
all 4608
+ 2451 1
= 4610 583
imp 4611 89
all 4612
imp 4613 89
imp 4614 191
= 1104 2450
imp 4616 89
all 4617
imp 4618 89
= 1109 2555
+ 3246 51
= 169 4621
imp 4622 89
all 4623
imp 4624 89
imp 4625 286
all 4626
all 4627
s 4396
* 4629 5
s 4630
= 902 4631
imp 4632 89
all 4633
imp 4634 89
* 1 4631
+ 4636 435
= 17 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4635 4642
imp 4643 89
imp 4644 89
imp 4628 4645
imp 4646 89
imp 4647 89
imp 247 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 2046
imp 4657 89
imp 4658 89
imp 4620 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4619 4673
imp 4674 89
imp 4615 4675
imp 4676 89
imp 4677 2069
imp 4678 89
imp 4679 89
imp 1094 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
= 4383 127
imp 4689 89
all 4690
imp 4691 89
imp 4692 191
= 128 2225
imp 4694 89
all 4695
imp 4696 89
= 1467 2479
imp 4431 2108
imp 4699 89
imp 4700 89
imp 4698 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4697 4715
imp 4716 89
imp 4693 4717
imp 4718 89
imp 4719 2130
imp 2104 4720
imp 4688 4721
all 4722
all 4723
all 4724
spec 2137 2184 2298
spec 4725 2425 4726
spec 4609 127 4727
spec 4496 2620 4728
spec 4382 1 4729
mp 4244 4730 2298
imp 582 286
all 4732
all 4733
s 2161
= 4353 4735
imp 4736 89
all 4737
imp 4738 89
* 1 4735
+ 4740 4351
= 17 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
imp 4739 4746
imp 4747 89
imp 4748 89
imp 4734 4749
imp 4750 89
imp 4751 89
imp 247 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
subst 3994 2425 3965 3986 4010
subst 3993 3965 2425 4761 4012
= 736 1045
imp 4763 89
all 4764
imp 4765 89
+ 1050 112
= 17 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
imp 4774 89
imp 1042 4775
imp 4776 89
imp 4777 89
imp 247 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
* 1043 112
s 4787
+ 4788 1
= 4789 1923
imp 4790 89
all 4791
imp 4792 89
+ 1928 4787
= 17 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4793 4799
imp 4800 89
imp 4801 89
imp 1920 4802
imp 4803 89
imp 4804 89
imp 247 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4786 4813
spec 884 435 2298
spec 4814 17 4815
mp 930 4816 2298
subst 4760 634 2425 4762 4817
mp 4209 4731 4818
mp 2538 4819 2298
subst 2619 2621 2617 4172 4820
mp 2618 2298 4821
intro 4822
gen 4823
mp 2540 2616 4824
intro 4825
dne 4826
mp 2427 2298 4827
intro 4828
gen 4829
mp 2388 2424 4830
intro 4831
dne 4832
mp 2301 2298 4833
intro 4834
gen 4835
mp 2297 2299 4836
intro 4837
dne 4838
intro 4839
intro 4840
gen 4841
gen 4842
gen 4843
gen 4844
intro 4845
* 2170 17
= 4847 1
* 632 17
= 4849 1
* 5 369
= 4851 1
+ 1 3617
* 5 2173
= 1 4854
= 4854 1
+ 51 17
* 1 4857
+ 51 112
* 5 4859
= 4860 1
+ 52 3617
+ 3453 4036
+ 1 4036
= 4863 4864
refl 4862
law 4866
subst 4865 52 1 3971 4867
spec 3977 17 3979
subst 4861 4862 4853 4868 4869
= 4854 59
+ 1 112
= 113 4872
spec 15 17 2298
spec 4873 51 4874
refl 2288
law 4876
subst 4871 2287 4857 4875 4877
subst 4856 4858 4853 4870 4878
subst 4855 2288 4853 4879 4877
= 4851 59
= 369 1
= 1 2173
= 2173 1
+ 17 0
s 4885
+ 112 0
s 4887
= 4888 193
add0 17
law 4890
refl 4886
law 4892
subst 4889 4885 17 4891 4893
addS 17 0
law 4895
subst 4884 4886 168 4894 4896
refl 2287
law 4898
subst 4883 2287 168 4897 4899
subst 4882 2287 4857 4875 4900
refl 2162
law 4902
subst 4881 168 4857 4901 4903
subst 4852 4858 4853 4870 4904
subst 4852 4853 2288 4880 4905
imp 1460 3625
imp 1538 3632
imp 4908 89
imp 4909 89
imp 1503 4910
imp 4911 89
imp 4912 89
imp 1468 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 1466 4927
imp 4928 89
imp 4907 4929
imp 4930 89
imp 1648 191
imp 1685 1621
imp 4933 89
imp 4934 89
imp 1650 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 638 4949
imp 4950 89
imp 4932 4951
imp 4952 89
* 1 369
= 4849 4954
imp 4953 4955
imp 4931 4956
imp 2306 1461
imp 2362 1544
imp 4959 89
imp 4960 89
imp 2338 4961
imp 4962 89
imp 4963 89
imp 2314 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 2312 4978
imp 4979 89
imp 4958 4980
imp 4981 89
s 844
+ 4983 1
= 4984 634
imp 4985 89
all 4986
imp 4987 89
imp 4988 191
= 902 844
imp 4990 89
all 4991
imp 4992 89
+ 903 112
= 4994 1043
= 169 2720
imp 4996 89
all 4997
imp 4998 89
imp 4999 286
all 5000
all 5001
s 1157
* 5003 5
s 5004
= 902 5005
imp 5006 89
all 5007
imp 5008 89
* 1 5005
+ 5010 435
= 17 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5009 5016
imp 5017 89
imp 5018 89
imp 5002 5019
imp 5020 89
imp 5021 89
imp 247 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
= 633 1660
imp 5031 89
all 5032
imp 5033 89
+ 1665 127
= 17 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 5034 5040
imp 5041 89
imp 5042 89
imp 1657 5043
imp 5044 89
imp 5045 89
imp 247 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 1618
imp 5055 89
imp 5056 89
imp 5030 5057
imp 5058 89
imp 5059 89
imp 4995 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 4993 5074
imp 5075 89
imp 4989 5076
imp 5077 89
* 1 632
= 1376 5079
imp 5078 5080
imp 4982 5081
all 5082
= 1097 112
imp 5084 89
all 5085
imp 5086 89
imp 5087 1461
= 113 590
imp 5089 89
all 5090
imp 5091 89
= 1771 894
imp 1147 1823
imp 5094 89
imp 5095 89
imp 5093 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5092 5110
imp 5111 89
imp 5088 5112
imp 5113 89
s 938
+ 5115 1
= 5116 369
imp 5117 89
all 5118
imp 5119 89
imp 5120 191
= 736 938
imp 5122 89
all 5123
imp 5124 89
= 1912 1511
= 169 2685
imp 5127 89
all 5128
imp 5129 89
imp 5130 286
all 5131
all 5132
s 1120
* 5134 5
s 5135
= 902 5136
imp 5137 89
all 5138
imp 5139 89
* 1 5136
+ 5141 435
= 17 5142
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
imp 5140 5147
imp 5148 89
imp 5149 89
imp 5133 5150
imp 5151 89
imp 5152 89
imp 247 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 1951
imp 5162 89
imp 5163 89
imp 5126 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5125 5178
imp 5179 89
imp 5121 5180
imp 5181 89
= 973 2162
imp 5182 5183
imp 5114 5184
all 5185
all 5186
spec 2168 112 2298
spec 5187 17 5188
spec 5083 5 5189
spec 4957 1 5190
mp 1844 5191 2298
= 1644 5
imp 5193 89
all 5194
imp 5195 89
imp 5196 1461
= 8 634
imp 5198 89
all 5199
imp 5200 89
= 892 903
imp 965 1544
imp 5203 89
imp 5204 89
imp 1685 5205
imp 5206 89
imp 5207 89
imp 5202 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5201 5222
imp 5223 89
imp 5197 5224
imp 5225 89
= 1 369
refl 168
law 5228
subst 5227 168 4857 4901 5229
subst 4884 4857 168 5230 4875
= 7 2170
imp 5232 89
all 5233
imp 5234 89
imp 5235 1461
+ 2170 1
= 5237 5
imp 5238 89
all 5239
imp 5240 89
+ 2186 112
= 5242 127
imp 4233 1544
imp 5244 89
imp 5245 89
imp 1258 5246
imp 5247 89
imp 5248 89
imp 5243 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5241 5263
imp 5264 89
imp 5236 5265
imp 5266 89
= 2170 1
= 1 632
= 632 1
+ 1 127
= 128 5271
spec 15 112 2298
spec 5272 51 5273
= 1 2170
+ 127 0
s 5276
= 5277 193
add0 112
law 5279
refl 4888
law 5281
subst 5278 4887 112 5280 5282
addS 112 0
law 5284
subst 5268 4888 369 5283 5285
refl 2173
law 5287
subst 5275 2173 369 5286 5288
subst 5270 2173 4859 5274 5289
refl 369
law 5291
subst 5269 369 4859 5290 5292
subst 5268 4859 369 5293 5274
subst 5267 2173 369 5294 2298
subst 5226 2287 168 5231 5295
mp 2160 5192 5296
subst 4850 2162 2288 4906 5297
+ 5 4036
= 1 4849
* 4859 5
+ 51 127
* 5302 17
= 5303 1
+ 233 148
+ 3599 146
= 5306 1
+ 5 148
+ 17 146
= 5309 25
* 1 127
= 3438 5311
spec 66 112 2298
spec 5312 5 5313
refl 5308
law 5315
subst 5310 148 4036 5314 5316
+ 1 146
= 5306 5318
refl 5305
law 5320
subst 5319 233 5 3610 5321
subst 5307 5308 5299 5317 5322
* 5302 1
+ 55 3438
= 5324 5325
spec 3562 112 3563
spec 5326 5 5327
subst 5304 5305 5299 5323 5328
= 4849 3617
refl 2161
law 5331
subst 5330 369 4859 5290 5332
subst 4850 5301 5299 5329 5333
subst 5300 2161 5299 5334 5332
= 4847 3617
refl 2286
law 5337
subst 5336 2173 4859 5274 5338
subst 4848 5301 5299 5329 5339
subst 4848 5299 2161 5335 5340
subst 4848 2161 2288 5298 5341
intro 5342
intro 5343
gen 5344
gen 5345
gen 5346
gen 5347
mp 2295 4846 5348
intro 5349
imp 1765 89
= 902 5
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
= 8 435
imp 5357 89
all 5358
imp 5359 89
imp 5356 5360
spec 1316 112 2298
spec 5361 17 5362
mp 5351 5363 2298
= 4849 4851
= 736 905
imp 5366 89
all 5367
imp 5368 89
+ 910 112
= 17 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5369 5375
imp 5376 89
imp 5377 89
imp 901 5378
imp 5379 89
imp 5380 89
imp 247 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
spec 888 127 2298
* 634 112
* 17 632
= 5393 5394
* 844 127
* 112 634
= 5396 5397
* 938 435
* 127 844
= 5399 5400
= 69 193
imp 5402 89
all 5403
= 59 0
imp 5405 89
spec 198 59 2298
= 0 59
= 0 1
imp 5409 89
imp 315 5410
spec 189 0 2298
spec 5411 59 5412
= 302 148
imp 5414 89
all 5415
imp 5416 89
imp 315 5417
imp 564 5418
spec 322 5 2298
spec 5419 1 5420
= 736 1513
imp 5422 89
all 5423
imp 5424 89
+ 1518 112
= 17 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5425 5431
imp 5432 89
imp 5433 89
imp 1510 5434
imp 5435 89
imp 5436 89
imp 247 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 315
spec 1726 583 2298
spec 5446 5 5447
mp 1820 5448 2298
mp 311 5421 5449
= 736 940
imp 5451 89
all 5452
imp 5453 89
+ 945 112
= 17 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 5454 5460
imp 5461 89
imp 5462 89
imp 937 5463
imp 5464 89
imp 5465 89
imp 247 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5474 315
spec 1726 112 2298
spec 5475 1 5476
mp 999 5477 2298
mp 315 5450 5478
mp 319 5413 5479
= 1 69
refl 59
law 5482
subst 5481 59 0 2298 5483
mp 5408 5480 5484
intro 5485
mp 5406 5407 5486
* 903 583
* 435 938
= 5488 5489
* 5488 193
* 5489 193
= 5491 5492
* 1043 590
* 5494 193
* 583 903
* 5496 193
= 5495 5497
= 5494 5496
imp 5498 5499
* 1511 761
* 5501 193
= 5502 221
= 5501 5
imp 5503 5504
all 5505
spec 229 5488 2298
spec 5506 5489 5507
spec 5500 1 5508
* 5494 1
* 5496 1
= 5510 5511
* 5494 419
= 5513 1
* 903 3399
* 5489 69
* 1043 3400
= 5517 1
* 903 112
* 1043 127
= 5520 1
* 938 17
* 5522 5
* 5523 435
* 5519 17
* 5525 583
= 5526 1
* 5 4023
* 435 590
* 17 5529
* 5 5530
+ 5528 5531
* 5496 419
= 1 5533
= 5533 1
+ 435 5529
* 5536 3364
* 583 761
+ 583 5538
* 5539 3383
= 5540 1
* 435 3364
* 5529 3364
+ 5542 5543
* 583 3383
* 5538 3383
+ 5545 5546
= 5547 1
+ 5528 5543
* 17 4079
+ 5550 5546
+ 5550 1
= 5551 5552
= 5546 1
* 5 3373
* 435 5555
* 112 761
* 17 5557
* 583 5558
= 5559 1
* 435 3373
* 5 5561
* 583 5557
* 17 5563
= 5564 70
= 5563 1
* 4023 590
spec 4105 590 4106
* 4136 590
* 4139 761
* 1 761
= 5570 5571
refl 5569
law 5573
subst 5572 4136 4023 4145 5574
= 1 5570
* 4139 1
* 583 324
= 5577 5578
* 590 5
* 5580 1
* 590 59
= 5581 5582
all 5583
spec 86 435 2298
spec 5584 17 5585
spec 5579 590 5586
subst 5576 5569 5561 5587 5574
subst 5566 5569 5567 5575 5588
subst 5566 5567 5530 5568 5589
refl 5562
law 5591
subst 5565 5561 5530 5590 5592
* 5 435
* 5594 3373
* 3365 1
* 17 4096
= 5596 5597
spec 3395 435 3396
spec 5598 3373 5599
* 435 5
* 5601 3373
* 3502 5557
* 1 5557
= 5603 5604
spec 4097 5 4098
refl 5602
law 5607
subst 5605 5601 5594 5606 5608
= 1 5603
* 3502 1
* 583 70
= 5611 5612
spec 5584 5 5585
spec 5613 3373 5614
subst 5610 5602 5556 5615 5608
subst 5560 5602 5595 5609 5616
subst 5560 5595 5562 5600 5617
subst 5560 5562 5531 5593 5618
* 590 3364
* 435 5620
* 761 3383
* 583 5622
= 5623 4096
= 5622 1
* 5 3522
* 761 112
* 17 5627
= 5628 70
* 761 1
= 5630 5571
spec 66 590 2298
spec 5631 17 5632
refl 5626
law 5634
subst 5629 3522 3373 5633 5635
* 5 590
* 5637 17
* 17 761
* 5639 1
* 17 5630
= 5640 5641
spec 3395 590 3396
spec 5642 17 5643
* 5580 17
* 761 17
* 5646 112
= 5647 3403
spec 5631 5 5632
refl 5645
law 5650
subst 5648 5580 5637 5649 5651
= 1 5647
* 5646 1
* 761 70
= 5654 5655
* 794 5
* 5657 1
* 794 59
= 5658 5659
all 5660
spec 86 590 2298
spec 5661 5 5662
spec 5656 17 5663
subst 5653 5645 5620 5664 5651
subst 5625 5645 5638 5652 5665
subst 5625 5638 5626 5644 5666
subst 5625 5626 5555 5636 5667
refl 5621
law 5669
subst 5624 5620 5555 5668 5670
* 5538 1
* 583 5630
= 5672 5673
spec 5584 590 5585
spec 5674 3364 5675
subst 5554 5621 5556 5671 5676
subst 5554 5556 5531 5619 5677
refl 5549
law 5679
subst 5553 5543 5531 5678 5680
+ 1 5546
= 5547 5682
= 5545 1
* 5 4136
* 17 4139
= 5686 70
refl 5685
law 5688
subst 5687 4136 4023 4145 5689
* 5594 17
spec 5598 17 5599
* 5601 17
* 3502 112
= 5694 3403
refl 5693
law 5696
subst 5695 5601 5594 5606 5697
= 1 5694
spec 5613 17 5614
subst 5699 5693 5542 5700 5697
subst 5684 5693 5691 5698 5701
subst 5684 5691 5685 5692 5702
subst 5684 5685 5528 5690 5703
refl 5544
law 5705
subst 5683 5542 5528 5704 5706
subst 5548 5549 5532 5681 5707
* 5539 1
+ 4096 5672
= 5709 5710
+ 590 5
* 5712 1
+ 3507 59
= 5713 5714
all 5715
spec 80 435 2298
spec 5716 5529 5717
spec 5711 3364 5718
subst 5541 5544 5532 5708 5719
* 5536 69
* 5539 419
= 5722 5709
refl 5721
law 5724
subst 5723 69 3364 3406 5725
= 5533 3573
= 5496 1
* 435 3450
+ 51 761
* 583 5730
= 5731 1
* 435 51
+ 5733 5529
* 583 51
+ 5735 5538
+ 1 5538
= 5736 5737
spec 53 435 2298
refl 5734
law 5740
subst 5738 5733 435 5739 5741
* 583 302
+ 5735 4096
= 5743 5744
* 590 8
+ 5580 3507
= 5746 5747
all 5748
spec 74 435 2298
spec 5749 51 5750
spec 5745 590 5751
subst 5732 5734 5536 5742 5752
= 5496 4096
= 903 1
+ 1 761
= 2670 5756
spec 15 590 2298
spec 5757 51 5758
= 1 2541
= 2541 1
+ 590 0
s 5762
+ 761 0
s 5764
= 5765 193
add0 590
law 5767
refl 5763
law 5769
subst 5766 5762 590 5768 5770
addS 590 0
law 5772
subst 5761 5763 938 5771 5773
refl 2186
law 5775
subst 5760 2186 938 5774 5776
subst 5755 2186 3450 5759 5777
refl 5489
law 5779
subst 5754 938 3450 5778 5780
subst 5728 5729 5536 5753 5781
refl 5516
law 5783
subst 5727 5489 5536 5782 5784
subst 5535 5721 5537 5726 5785
subst 5535 5537 5532 5720 5786
subst 5534 5516 5532 5787 5784
+ 3364 5555
* 5789 435
+ 3383 5558
* 5791 583
= 5792 1
* 3364 435
* 5555 435
+ 5794 5795
* 3383 583
* 5558 583
+ 5797 5798
= 5799 1
+ 5528 5795
+ 5550 5798
= 5802 5552
= 5798 1
* 3373 435
* 5 5805
* 5557 583
* 17 5807
= 5808 70
= 5807 1
* 590 435
* 17 5811
* 761 583
* 112 5813
= 5814 324
spec 5631 435 5632
refl 5812
law 5817
subst 5815 5811 5529 5816 5818
* 5557 1
* 112 5630
= 5820 5821
spec 3418 590 3419
spec 5822 435 5823
subst 5810 5812 5530 5819 5824
refl 5806
law 5826
subst 5809 5805 5530 5825 5827
* 5558 1
* 17 5820
= 5829 5830
spec 3395 3373 3396
spec 5831 435 5832
subst 5804 5806 5531 5828 5833
refl 5801
law 5835
subst 5803 5795 5531 5834 5836
+ 1 5798
= 5799 5838
spec 3391 435 3397
refl 5796
law 5841
subst 5839 5794 5528 5840 5842
subst 5800 5801 5532 5837 5843
* 5791 1
+ 3389 5829
= 5845 5846
* 112 127
+ 5848 5
* 5849 1
* 5848 1
+ 5851 59
= 5850 5852
all 5853
spec 80 3364 2298
spec 5854 5555 5855
spec 5847 435 5856
subst 5793 5796 5532 5844 5857
= 5526 4050
= 5525 1
* 3374 5
+ 112 5557
* 5862 17
= 5863 1
* 3373 5
+ 69 5865
* 5557 17
+ 419 5867
= 5868 1
+ 3364 5865
+ 3383 5867
= 5871 3385
= 5867 1
* 17 5637
* 112 5639
= 5875 1
* 3364 590
spec 3391 590 3397
* 69 590
* 419 761
= 5880 5571
refl 5879
law 5882
subst 5881 69 3364 3406 5883
= 1 5880
spec 3413 590 3420
subst 5885 5879 5874 5886 5883
subst 5876 5879 5877 5884 5887
subst 5876 5877 5555 5878 5888
* 17 5580
* 112 5646
= 5891 324
refl 5890
law 5893
subst 5892 5580 5637 5649 5894
spec 5822 5 5823
subst 5873 5890 5874 5895 5896
subst 5873 5874 5555 5889 5897
refl 5870
law 5899
subst 5872 5865 5555 5898 5900
+ 1 5867
= 5868 5902
refl 5866
law 5904
subst 5903 69 3364 3406 5905
subst 5869 5870 5789 5901 5906
* 5862 1
+ 324 5820
= 5908 5909
spec 4126 3373 4127
spec 5910 5 5911
subst 5864 5866 5789 5907 5912
= 5525 3617
= 5519 1
* 5730 112
= 5916 1
+ 4138 5627
= 5918 1
+ 112 5627
= 5920 113
refl 3603
law 5922
subst 5921 3522 3373 5633 5923
+ 1 5627
= 5918 5925
refl 3600
law 5927
subst 5926 3599 17 4151 5928
subst 5919 3603 3374 5924 5929
* 5730 1
+ 55 5630
= 5931 5932
spec 3562 590 3563
spec 5933 17 5934
subst 5917 3600 3374 5930 5935
= 5519 3403
refl 5522
law 5938
subst 5937 938 3450 5778 5939
subst 5915 3596 3374 5936 5940
refl 5523
law 5942
subst 5914 5522 3374 5941 5943
subst 5860 5861 5789 5913 5944
refl 5524
law 5946
subst 5859 5523 5789 5945 5947
subst 5527 5790 5532 5858 5948
subst 5527 5532 5516 5788 5949
= 1 5526
* 1511 435
s 5952
+ 5953 1
= 5954 1589
imp 5955 89
all 5956
imp 5957 89
+ 1594 5952
= 17 5959
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 5958 5964
imp 5965 89
imp 5966 89
imp 1586 5967
imp 5968 89
imp 5969 89
imp 247 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
* 1476 583
s 5979
+ 5980 1
= 5981 1660
imp 5982 89
all 5983
imp 5984 89
+ 1665 5979
= 17 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5985 5991
imp 5992 89
imp 5993 89
imp 1657 5994
imp 5995 89
imp 5996 89
imp 247 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
+ 938 127
= 6006 903
+ 1921 1
= 6008 903
imp 6009 89
all 6010
imp 6011 89
= 435 0
imp 6012 6013
= 2919 1043
imp 6015 89
all 6016
imp 6017 89
+ 1476 112
= 6019 1157
= 169 3029
imp 6021 89
all 6022
imp 6023 89
imp 6024 286
all 6025
all 6026
s 2685
* 6028 5
s 6029
= 902 6030
imp 6031 89
all 6032
imp 6033 89
* 1 6030
+ 6035 435
= 17 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 6034 6041
imp 6042 89
imp 6043 89
imp 6027 6044
imp 6045 89
imp 6046 89
imp 247 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
= 169 2806
imp 6056 89
all 6057
imp 6058 89
imp 6059 286
all 6060
all 6061
s 2720
* 6063 5
s 6064
= 633 6065
imp 6066 89
all 6067
imp 6068 89
* 1 6065
+ 6070 127
= 17 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6069 6076
imp 6077 89
imp 6078 89
imp 6062 6079
imp 6080 89
imp 6081 89
imp 247 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
* 59 794
= 6091 17
imp 6092 89
imp 999 6093
imp 6094 89
imp 6095 89
imp 6090 6096
imp 6097 89
imp 6098 89
imp 6055 6099
imp 6100 89
imp 6101 89
imp 6020 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6018 6116
imp 6117 89
imp 6014 6118
imp 6119 89
+ 1587 1
= 6121 1043
imp 6122 89
all 6123
imp 6124 89
= 583 0
imp 6125 6126
= 2664 1511
imp 6128 89
all 6129
imp 6130 89
+ 1157 112
= 6132 1120
= 169 3143
imp 6134 89
all 6135
imp 6136 89
imp 6137 286
all 6138
all 6139
s 2806
* 6141 5
s 6142
= 902 6143
imp 6144 89
all 6145
imp 6146 89
* 1 6143
+ 6148 435
= 17 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6147 6154
imp 6155 89
imp 6156 89
imp 6140 6157
imp 6158 89
imp 6159 89
imp 247 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
= 633 6030
imp 6169 89
all 6170
imp 6171 89
+ 6035 127
= 17 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6172 6178
imp 6179 89
imp 6180 89
imp 6027 6181
imp 6182 89
imp 6183 89
imp 247 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
* 59 894
= 6193 17
imp 6194 89
imp 999 6195
imp 6196 89
imp 6197 89
imp 6192 6198
imp 6199 89
imp 6200 89
imp 6168 6201
imp 6202 89
imp 6203 89
imp 6133 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6131 6218
imp 6219 89
imp 6127 6220
imp 6221 89
+ 903 435
= 6223 1043
* 1157 590
s 6225
+ 6226 1
= 6227 5005
imp 6228 89
all 6229
imp 6230 89
+ 5010 6225
= 17 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6231 6237
imp 6238 89
imp 6239 89
imp 5002 6240
imp 6241 89
imp 6242 89
imp 247 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
* 5519 1
* 6252 583
= 6253 5520
imp 5389 6254
imp 6005 6255
imp 6251 6256
imp 6224 6257
imp 6222 6258
+ 1658 1
= 6260 1511
imp 6261 89
all 6262
imp 6263 89
= 590 0
imp 6264 6265
= 2785 1476
imp 6267 89
all 6268
imp 6269 89
+ 1120 112
= 6271 2720
= 169 3254
imp 6273 89
all 6274
imp 6275 89
imp 6276 286
all 6277
all 6278
s 3029
* 6280 5
s 6281
= 902 6282
imp 6283 89
all 6284
imp 6285 89
* 1 6282
+ 6287 435
= 17 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 6286 6293
imp 6294 89
imp 6295 89
imp 6279 6296
imp 6297 89
imp 6298 89
imp 247 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
= 633 6143
imp 6308 89
all 6309
imp 6310 89
+ 6148 127
= 17 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
imp 6311 6317
imp 6318 89
imp 6319 89
imp 6140 6320
imp 6321 89
imp 6322 89
imp 247 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
* 59 1035
= 6332 17
imp 6333 89
imp 999 6334
imp 6335 89
imp 6336 89
imp 6331 6337
imp 6338 89
imp 6339 89
imp 6307 6340
imp 6341 89
imp 6342 89
imp 6272 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6270 6357
imp 6358 89
imp 6266 6359
imp 6360 89
+ 1043 583
= 6362 1511
* 1120 761
s 6364
+ 6365 1
= 6366 5136
imp 6367 89
all 6368
imp 6369 89
+ 5141 6364
= 17 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6370 6376
imp 6377 89
imp 6378 89
imp 5133 6379
imp 6380 89
imp 6381 89
imp 247 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
= 633 5005
imp 6391 89
all 6392
imp 6393 89
+ 5010 127
= 17 6395
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 6394 6400
imp 6401 89
imp 6402 89
imp 5002 6403
imp 6404 89
imp 6405 89
imp 247 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
* 59 590
= 6415 5952
imp 4786 6416
imp 6414 6417
imp 6390 6418
imp 6363 6419
imp 6361 6420
all 6421
+ 5003 1
= 6423 1476
imp 6424 89
all 6425
imp 6426 89
= 761 0
imp 6427 6428
= 3008 1157
imp 6430 89
all 6431
imp 6432 89
+ 2720 112
= 6434 2685
s 3135
= 169 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 286
all 6441
all 6442
s 3143
* 6444 5
s 6445
= 902 6446
imp 6447 89
all 6448
imp 6449 89
* 1 6446
+ 6451 435
= 17 6452
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 6450 6457
imp 6458 89
imp 6459 89
imp 6443 6460
imp 6461 89
imp 6462 89
imp 247 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
= 633 6282
imp 6472 89
all 6473
imp 6474 89
+ 6287 127
= 17 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 6475 6481
imp 6482 89
imp 6483 89
imp 6279 6484
imp 6485 89
imp 6486 89
imp 247 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
* 59 1156
= 6496 17
imp 6497 89
imp 999 6498
imp 6499 89
imp 6500 89
imp 6495 6501
imp 6502 89
imp 6503 89
imp 6471 6504
imp 6505 89
imp 6506 89
imp 6435 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6433 6521
imp 6522 89
imp 6429 6523
imp 6524 89
+ 1511 590
= 6526 1476
= 902 6065
imp 6528 89
all 6529
imp 6530 89
+ 6070 435
= 17 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6531 6537
imp 6538 89
imp 6539 89
imp 6062 6540
imp 6541 89
imp 6542 89
imp 247 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
= 633 5136
imp 6552 89
all 6553
imp 6554 89
+ 5141 127
= 17 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 6555 6561
imp 6562 89
imp 6563 89
imp 5133 6564
imp 6565 89
imp 6566 89
imp 247 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 5445 1186
imp 6575 6576
imp 6551 6577
imp 6527 6578
imp 6525 6579
all 6580
all 6581
+ 5134 1
= 6583 1157
imp 6584 89
all 6585
imp 6586 89
= 794 0
imp 6587 6588
= 3122 1120
imp 6590 89
all 6591
imp 6592 89
+ 2685 112
= 6594 2806
s 3246
= 169 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 286
all 6601
all 6602
s 3254
* 6604 5
s 6605
= 902 6606
imp 6607 89
all 6608
imp 6609 89
* 1 6606
+ 6611 435
= 17 6612
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 6610 6617
imp 6618 89
imp 6619 89
imp 6603 6620
imp 6621 89
imp 6622 89
imp 247 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
= 633 6446
imp 6632 89
all 6633
imp 6634 89
+ 6451 127
= 17 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 6635 6641
imp 6642 89
imp 6643 89
imp 6443 6644
imp 6645 89
imp 6646 89
imp 247 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
* 59 1119
= 6656 17
imp 6657 89
imp 999 6658
imp 6659 89
imp 6660 89
imp 6655 6661
imp 6662 89
imp 6663 89
imp 6631 6664
imp 6665 89
imp 6666 89
imp 6595 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6593 6681
imp 6682 89
imp 6589 6683
imp 6684 89
imp 999 6092
imp 6090 6686
imp 6055 6687
imp 6020 6688
imp 6685 6689
all 6690
all 6691
all 6692
+ 6063 1
= 6694 1120
imp 6695 89
all 6696
imp 6697 89
imp 6698 1102
= 3235 2720
imp 6700 89
all 6701
imp 6702 89
+ 2806 112
= 6704 3029
v n22
s 6706
= 169 6707
imp 6708 89
all 6709
imp 6710 89
imp 6711 286
all 6712
all 6713
s 6436
* 6715 5
s 6716
= 902 6717
imp 6718 89
all 6719
imp 6720 89
* 1 6717
+ 6722 435
= 17 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
imp 6721 6728
imp 6729 89
imp 6730 89
imp 6714 6731
imp 6732 89
imp 6733 89
imp 247 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
= 633 6606
imp 6743 89
all 6744
imp 6745 89
+ 6611 127
= 17 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6746 6752
imp 6753 89
imp 6754 89
imp 6603 6755
imp 6756 89
imp 6757 89
imp 247 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 1190
imp 6767 89
imp 6768 89
imp 6742 6769
imp 6770 89
imp 6771 89
imp 6705 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6703 6786
imp 6787 89
imp 6699 6788
imp 6789 89
imp 6192 1443
imp 6168 6791
imp 6133 6792
imp 6790 6793
all 6794
all 6795
all 6796
all 6797
+ 6028 1
= 6799 583
imp 6800 89
all 6801
imp 6802 89
imp 6803 1102
= 1104 2685
imp 6805 89
all 6806
imp 6807 89
= 1109 3143
v n23
s 6810
= 169 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 286
all 6816
all 6817
s 6596
* 6819 5
s 6820
= 902 6821
imp 6822 89
all 6823
imp 6824 89
* 1 6821
+ 6826 435
= 17 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6825 6832
imp 6833 89
imp 6834 89
imp 6818 6835
imp 6836 89
imp 6837 89
imp 247 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 1193
imp 6847 89
imp 6848 89
imp 6809 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6808 6863
imp 6864 89
imp 6804 6865
imp 6866 89
= 1033 2720
imp 6307 1444
imp 6868 6869
imp 6867 6870
all 6871
all 6872
all 6873
all 6874
all 6875
spec 1453 903 2298
spec 6876 938 6877
spec 6798 435 6878
spec 6693 127 6879
spec 6582 5519 6880
spec 6422 5522 6881
spec 6259 5 6882
mp 6120 6883 2298
= 6223 1
+ 590 127
s 6886
+ 761 435
s 6888
= 6889 193
refl 6887
law 6891
subst 6890 6886 761 2298 6892
+ 127 590
+ 51 6894
= 1 6889
= 6889 1
+ 6894 51
+ 435 761
+ 6899 51
= 6900 1
+ 127 3450
+ 435 302
+ 51 2308
= 6903 6904
+ 583 8
+ 5 1104
= 6906 6907
all 6908
spec 34 127 2298
spec 6909 51 6910
spec 6905 590 6911
+ 127 2186
+ 435 2541
= 6914 2308
refl 6913
law 6916
subst 6915 2186 3450 5759 6917
+ 6899 1
+ 435 2670
= 6919 6920
+ 583 5
+ 6922 1
= 6923 6906
all 6924
spec 23 127 2298
spec 6925 590 6926
spec 6921 51 6927
subst 6901 6913 6902 6918 6928
subst 6901 6902 6895 6912 6929
s 6894
= 1 6900
+ 6894 0
s 6933
+ 6899 0
s 6935
= 6936 193
add0 6894
law 6938
refl 6934
law 6940
subst 6937 6933 6894 6939 6941
addS 6894 0
law 6943
subst 6901 6934 6931 6942 6944
refl 6898
law 6946
subst 6932 6898 6931 6945 6947
spec 5757 127 5758
subst 6890 6886 6894 6949 6892
subst 6897 6931 6898 6948 6950
subst 6897 6898 6895 6930 6951
subst 6896 6887 6895 6952 6892
+ 3450 127
+ 5730 435
= 6955 1
+ 51 6886
+ 51 6888
= 6958 302
refl 6957
law 6960
subst 6959 6886 6894 6949 6961
+ 5730 1
+ 51 2670
= 6963 6964
+ 3558 1
+ 51 8
= 6966 6967
all 6968
spec 23 51 2298
spec 6969 590 6970
spec 6965 127 6971
subst 6956 6957 6895 6962 6972
+ 1 435
= 6223 6974
refl 6006
law 6976
subst 6975 938 3450 5778 6977
subst 6885 6954 6895 6973 6978
subst 6885 6895 6887 6953 6979
subst 6885 6887 903 6893 6980
mp 6007 6884 6981
= 2302 1478
imp 6983 89
all 6984
imp 6985 89
+ 1483 583
= 17 6987
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 6986 6992
imp 6993 89
imp 6994 89
imp 1475 6995
imp 6996 89
imp 6997 89
imp 247 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
= 736 1159
imp 7007 89
all 7008
imp 7009 89
+ 1164 112
= 17 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7010 7016
imp 7017 89
imp 7018 89
imp 1155 7019
imp 7020 89
imp 7021 89
imp 247 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
* 1157 112
s 7031
+ 7032 1
= 7033 5005
imp 7034 89
all 7035
imp 7036 89
+ 5010 7031
= 17 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7037 7043
imp 7044 89
imp 7045 89
imp 5002 7046
imp 7047 89
imp 7048 89
imp 247 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7030 7057
spec 884 761 2298
spec 7058 112 7059
mp 7006 7060 2298
mp 6005 6982 7061
= 736 1478
imp 7063 89
all 7064
imp 7065 89
+ 1483 112
= 17 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 7066 7072
imp 7073 89
imp 7074 89
imp 1475 7075
imp 7076 89
imp 7077 89
imp 247 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
* 1476 112
s 7087
+ 7088 1
= 7089 1660
imp 7090 89
all 7091
imp 7092 89
+ 1665 7087
= 17 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7093 7099
imp 7100 89
imp 7101 89
imp 1657 7102
imp 7103 89
imp 7104 89
imp 247 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7086 7113
spec 884 590 2298
spec 7114 17 7115
mp 1796 7116 2298
mp 5978 7062 7117
mp 965 7118 2298
subst 5951 5524 5519 7119 5947
subst 5521 5524 5516 5950 7120
* 1043 1
= 5517 7122
= 6886 761
imp 2668 6126
imp 2747 6198
imp 7126 89
imp 7127 89
imp 2712 7128
imp 7129 89
imp 7130 89
imp 2676 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 2674 7145
imp 7146 89
imp 7125 7147
imp 7148 89
imp 2789 6265
imp 2857 6337
imp 7151 89
imp 7152 89
imp 2833 7153
imp 7154 89
imp 7155 89
imp 2797 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 2795 7170
imp 7171 89
imp 7150 7172
imp 7173 89
= 6888 794
= 1097 1159
imp 7176 89
all 7177
imp 7178 89
+ 1164 590
= 17 7180
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 7179 7185
imp 7186 89
imp 7187 89
imp 1155 7188
imp 7189 89
imp 7190 89
imp 247 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
* 324 590
= 7200 127
imp 5389 7201
imp 7006 7202
imp 7199 7203
imp 7175 7204
imp 7174 7205
imp 3012 6428
imp 3080 6501
imp 7208 89
imp 7209 89
imp 3056 7210
imp 7211 89
imp 7212 89
imp 3020 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 3018 7227
imp 7228 89
imp 7207 7229
imp 7230 89
+ 794 583
= 7232 894
= 2919 1122
imp 7234 89
all 7235
imp 7236 89
+ 1127 761
= 17 7238
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 7237 7243
imp 7244 89
imp 7245 89
imp 1118 7246
imp 7247 89
imp 7248 89
imp 247 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
= 1185 435
imp 4786 7258
imp 1184 7259
imp 7257 7260
imp 7233 7261
imp 7231 7262
all 7263
imp 3126 6588
imp 3194 6661
imp 7266 89
imp 7267 89
imp 3170 7268
imp 7269 89
imp 7270 89
imp 3134 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 3132 7285
imp 7286 89
imp 7265 7287
imp 7288 89
+ 894 590
= 7290 1035
imp 5445 6092
imp 2979 7292
imp 2955 7293
imp 7291 7294
imp 7289 7295
all 7296
all 7297
= 3235 1156
imp 7299 89
all 7300
imp 7301 89
= 894 0
imp 7302 7303
+ 1156 1
= 7305 1119
imp 7306 89
all 7307
imp 7308 89
+ 1111 112
= 7310 2554
= 633 3145
imp 7312 89
all 7313
imp 7314 89
+ 3150 127
= 17 7316
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 7315 7321
imp 7322 89
imp 7323 89
imp 3142 7324
imp 7325 89
imp 7326 89
imp 247 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
* 59 1148
= 7336 17
imp 7337 89
imp 999 7338
imp 7339 89
imp 7340 89
imp 7335 7341
imp 7342 89
imp 7343 89
imp 3281 7344
imp 7345 89
imp 7346 89
imp 7311 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7309 7361
imp 7362 89
imp 7304 7363
imp 7364 89
imp 999 6194
imp 2747 7366
imp 2712 7367
imp 2676 7368
imp 7365 7369
all 7370
all 7371
all 7372
+ 2720 1
= 7374 1119
imp 7375 89
all 7376
imp 7377 89
imp 7378 1102
+ 1119 1
= 7380 1148
imp 7381 89
all 7382
imp 7383 89
+ 2554 112
= 7385 2677
= 169 6706
imp 7387 89
all 7388
imp 7389 89
imp 7390 286
all 7391
all 7392
* 6436 5
s 7394
= 902 7395
imp 7396 89
all 7397
imp 7398 89
* 1 7395
+ 7400 435
= 17 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7399 7406
imp 7407 89
imp 7408 89
imp 7393 7409
imp 7410 89
imp 7411 89
imp 247 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
= 633 3256
imp 7421 89
all 7422
imp 7423 89
+ 3261 127
= 17 7425
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
imp 7424 7430
imp 7431 89
imp 7432 89
imp 3253 7433
imp 7434 89
imp 7435 89
imp 247 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
imp 7444 1190
imp 7445 89
imp 7446 89
imp 7420 7447
imp 7448 89
imp 7449 89
imp 7386 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7384 7464
imp 7465 89
imp 7379 7466
imp 7467 89
imp 2857 1443
imp 2833 7469
imp 2797 7470
imp 7468 7471
all 7472
all 7473
all 7474
all 7475
+ 2685 1
= 7477 583
imp 7478 89
all 7479
imp 7480 89
imp 7481 1102
= 1104 1111
imp 7483 89
all 7484
imp 7485 89
= 1109 2798
= 169 6810
imp 7488 89
all 7489
imp 7490 89
imp 7491 286
all 7492
all 7493
* 6596 5
s 7495
= 902 7496
imp 7497 89
all 7498
imp 7499 89
* 1 7496
+ 7501 435
= 17 7502
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
imp 7500 7507
imp 7508 89
imp 7509 89
imp 7494 7510
imp 7511 89
imp 7512 89
imp 247 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
imp 7521 1193
imp 7522 89
imp 7523 89
imp 7487 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7486 7538
imp 7539 89
imp 7482 7540
imp 7541 89
= 1033 1148
imp 3056 1444
imp 7543 7544
imp 7542 7545
all 7546
all 7547
all 7548
all 7549
all 7550
spec 1453 761 2298
spec 7551 590 7552
spec 7476 583 7553
spec 7373 127 7554
spec 7298 112 7555
spec 7264 17 7556
spec 7206 5 7557
mp 7149 7558 2298
mp 7124 7559 2298
mp 7006 7560 2298
mp 1796 7561 2298
mp 965 7562 2298
refl 5515
law 7564
subst 7123 3399 112 7563 7565
subst 5518 5519 5516 7121 7566
* 17 5538
* 5 7568
+ 3366 7569
= 1 5517
* 5730 3366
+ 51 794
* 112 590
* 17 7574
* 7573 7575
= 7576 1
* 51 3366
* 761 3366
+ 7578 7579
* 51 7575
* 794 7575
+ 7581 7582
= 7583 1
+ 3366 7579
+ 7575 7582
+ 7575 1
= 7586 7587
= 7582 1
* 761 3365
* 5 7590
* 794 7574
* 17 7592
= 7593 70
= 7592 1
* 17 5813
* 794 590
* 112 7597
= 7598 324
* 794 1
* 1 794
= 7600 7601
spec 66 761 2298
spec 7602 583 7603
refl 7596
law 7605
subst 7599 5813 5538 7604 7606
* 5639 583
* 112 794
* 7609 1
* 112 7600
= 7610 7611
spec 3418 761 3419
spec 7612 583 7613
* 5646 583
* 794 112
* 7616 590
= 7617 3401
spec 7602 17 7603
refl 7615
law 7620
subst 7618 5646 5639 7619 7621
= 1 7617
* 7616 1
* 794 324
= 7624 7625
* 894 5
* 7627 1
* 894 59
= 7628 7629
all 7630
spec 86 761 2298
spec 7631 17 7632
spec 7626 583 7633
subst 7623 7615 7590 7634 7621
subst 7595 7615 7608 7622 7635
subst 7595 7608 7596 7614 7636
subst 7595 7596 7568 7607 7637
refl 7591
law 7639
subst 7594 7590 7568 7638 7640
* 5 761
* 7642 3365
* 17 794
* 7644 1
* 17 7600
= 7645 7646
spec 3395 761 3396
spec 7647 3365 7648
* 3533 3365
* 794 17
* 7651 7574
* 1 7574
= 7652 7653
spec 7602 5 7603
refl 7650
law 7656
subst 7654 3533 7642 7655 7657
= 1 7652
* 7651 1
* 794 70
= 7660 7661
spec 7631 5 7632
spec 7662 3365 7663
subst 7659 7650 7579 7664 7657
subst 7589 7650 7643 7658 7665
subst 7589 7643 7591 7649 7666
subst 7589 7591 7569 7641 7667
refl 7585
law 7669
subst 7588 7579 7569 7668 7670
+ 1 7582
= 7583 7672
spec 56 3366 2298
refl 7580
law 7675
subst 7673 7578 3366 7674 7676
subst 7584 7585 7570 7671 7677
* 7573 1
+ 55 7600
= 7679 7680
spec 3562 761 3563
spec 7681 3366 7682
subst 7577 7580 7570 7678 7683
* 5730 3399
* 7573 3400
= 7686 7679
= 3400 1
subst 7688 3388 3366 3398 3409
refl 7685
law 7690
subst 7687 3399 3366 7689 7691
* 1 3400
= 5517 7693
= 1043 1
+ 1 794
= 2791 7696
spec 15 761 2298
spec 7697 51 7698
= 1 2233
= 2233 1
+ 794 0
s 7702
= 7703 193
add0 761
law 7705
refl 5765
law 7707
subst 7704 5764 761 7706 7708
addS 761 0
law 7710
subst 7701 5765 903 7709 7711
refl 2541
law 7713
subst 7700 2541 903 7712 7714
subst 7695 2541 5730 7699 7715
subst 7694 903 5730 7716 7565
subst 5518 7685 7572 7692 7717
subst 5518 7572 7570 7684 7718
subst 7571 5515 7570 7719 7565
* 5539 3364
* 590 794
+ 590 7722
* 7723 3383
= 7724 1
* 5538 3364
+ 3492 7726
* 7722 3383
+ 3495 7728
= 7729 1
+ 3366 7726
+ 7575 7728
= 7732 7587
= 7728 1
* 5 5639
* 583 7735
* 17 7609
* 590 7737
= 7738 1
* 583 5639
* 5 7740
* 590 7609
* 17 7742
= 7743 70
= 7742 1
* 3365 761
* 7574 1
* 112 3507
= 7747 7748
spec 3418 583 3419
spec 7749 761 7750
* 3502 761
* 3504 794
= 7753 7601
refl 7752
law 7755
subst 7754 3502 3365 3510 7756
= 1 7753
* 3504 1
* 590 324
= 7759 7760
spec 3537 17 3538
spec 7761 761 7762
subst 7758 7752 7740 7763 7756
subst 7745 7752 7746 7757 7764
subst 7745 7746 7568 7751 7765
refl 7741
law 7767
subst 7744 7740 7568 7766 7768
* 3370 5639
spec 3517 5639 3518
* 3520 5639
* 3522 7609
* 1 7609
= 7773 7774
refl 7772
law 7776
subst 7775 3520 3370 3525 7777
= 1 7773
spec 3532 5639 3539
subst 7779 7772 7736 7780 7777
subst 7739 7772 7770 7778 7781
subst 7739 7770 7741 7771 7782
subst 7739 7741 7569 7769 7783
* 761 3364
* 583 7785
* 794 3383
* 590 7787
= 7788 3507
= 7787 1
* 5 5646
* 17 7616
= 7792 70
refl 7791
law 7794
subst 7793 5646 5639 7619 7795
* 7642 17
spec 7647 17 7648
* 3533 17
* 7651 112
= 7800 3403
refl 7799
law 7802
subst 7801 3533 7642 7655 7803
= 1 7800
spec 7662 17 7663
subst 7805 7799 7785 7806 7803
subst 7790 7799 7797 7804 7807
subst 7790 7797 7791 7798 7808
subst 7790 7791 7735 7796 7809
refl 7786
law 7811
subst 7789 7785 7735 7810 7812
* 7722 1
* 590 7600
= 7814 7815
spec 3537 761 3538
spec 7816 3364 7817
subst 7734 7786 7736 7813 7818
subst 7734 7736 7569 7784 7819
refl 7731
law 7821
subst 7733 7726 7569 7820 7822
+ 1 7728
= 7729 7824
refl 7727
law 7826
subst 7825 3492 3366 3544 7827
subst 7730 7731 7570 7823 7828
* 7723 1
+ 3507 7814
= 7830 7831
+ 761 5
* 7833 1
+ 5630 59
= 7834 7835
all 7836
spec 80 583 2298
spec 7837 5538 7838
spec 7832 3364 7839
subst 7725 7727 7570 7829 7840
* 5539 69
* 7723 419
= 7843 7830
refl 7842
law 7845
subst 7844 69 3364 3406 7846
= 5513 3573
= 5494 1
* 5730 583
* 7573 590
= 7851 1
* 51 583
+ 7853 5813
* 51 590
+ 7855 7597
= 7856 1
+ 583 5813
+ 590 7597
= 7859 2925
refl 7858
law 7861
subst 7860 5813 5538 7604 7862
+ 1 7597
= 7856 7864
spec 56 583 2298
refl 7854
law 7867
subst 7865 7853 583 7866 7868
subst 7857 7858 5539 7863 7869
spec 7681 583 7682
subst 7852 7854 5539 7870 7871
= 5494 3401
refl 5488
law 7874
subst 7873 903 5730 7716 7875
subst 7849 7850 5539 7872 7876
* 5488 69
refl 7878
law 7879
subst 7848 5488 5539 7877 7880
subst 5514 7842 7721 7847 7881
subst 5514 7721 7570 7841 7882
subst 5514 7570 5515 7720 7883
subst 5514 5515 5516 7567 7884
subst 5512 69 193 2298 7885
mp 5493 5509 7886
mp 5490 2298 7887
intro 7888
gen 7889
mp 5404 5487 7890
intro 7891
dne 7892
mp 5401 2298 7893
intro 7894
gen 7895
mp 2297 2299 7896
intro 7897
dne 7898
mp 5398 2298 7899
intro 7900
gen 7901
mp 5391 5392 7902
intro 7903
dne 7904
mp 5395 2298 7905
intro 7906
gen 7907
mp 5391 5392 7908
intro 7909
dne 7910
mp 5365 2298 7911
intro 7912
gen 7913
mp 1769 5364 7914
intro 7915
dne 7916
mp 2163 2298 7917
intro 7918
= 642 4851
= 1 17
imp 2129 191
imp 1460 7922
= 2302 17
imp 7924 89
all 7925
imp 7926 89
imp 7927 191
= 25 583
imp 7929 89
all 7930
imp 7931 89
= 1033 794
imp 2338 1735
imp 7934 89
imp 7935 89
imp 7933 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7932 7950
imp 7951 89
imp 7928 7952
imp 7953 89
imp 7954 191
imp 7927 7955
all 7956
spec 1760 112 2298
spec 7957 17 7958
spec 7923 5 7959
mp 1765 7960 2298
mp 1844 7961 2298
refl 5
law 7963
subst 7921 5 0 7962 7964
* 632 0
= 7966 4954
= 1 5
imp 4953 191
imp 1648 7969
= 4984 17
imp 7971 89
all 7972
imp 7973 89
imp 7974 191
= 25 844
imp 7976 89
all 7977
imp 7978 89
= 1033 1043
imp 5030 1735
imp 7981 89
imp 7982 89
imp 7980 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7979 7997
imp 7998 89
imp 7975 7999
imp 8000 89
imp 8001 191
imp 7974 8002
all 8003
spec 1760 369 2298
spec 8004 168 8005
spec 7970 1 8006
= 1644 6
imp 8008 89
all 8009
imp 8010 89
imp 5355 8011
spec 175 369 2298
spec 8012 17 8013
mp 1765 8014 2298
mp 1977 8007 8015
mp 2160 8016 2298
refl 1
law 8018
subst 7968 1 0 8017 8019
= 7966 1
* 0 168
* 0 369
= 1 8023
= 8023 1
* 0 4857
spec 49 4857 2298
= 8023 48
refl 8022
law 8029
subst 8028 168 4857 4901 8030
subst 8025 8026 0 8027 8031
subst 8024 8022 0 8032 8030
* 4859 0
mul0 4859
law 8035
* 1 0
= 7966 8037
* 369 0
refl 8039
law 8040
subst 8038 369 4859 5290 8041
subst 8021 8034 0 8036 8042
subst 8021 0 8022 8033 8043
subst 7967 0 1 8020 8044
subst 7920 0 5 7965 8045
mp 2163 2298 8046
intro 8047
mp 5351 7919 8048
intro 8049
dne 8050
intro 8051
intro 8052
gen 8053
gen 8054
gen 8055
gen 8056
mp 2169 5350 8057
intro 8058
= 112 69
= 127 419
* 127 112
= 64 8062
= 2302 905
imp 8064 89
all 8065
imp 8066 89
+ 910 583
= 17 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8067 8073
imp 8074 89
imp 8075 89
imp 901 8076
imp 8077 89
imp 8078 89
imp 247 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
= 17 1
imp 4786 8088
imp 1070 8089
imp 5445 104
imp 1538 8091
all 8092
spec 1441 435 2298
spec 8093 5 8094
spec 8090 112 8095
mp 1094 8096 2298
mp 8087 8097 2298
subst 7921 5 112 8098 7964
= 3438 8062
imp 1101 3625
imp 1184 3632
imp 8102 89
imp 8103 89
imp 1147 8104
imp 8105 89
imp 8106 89
imp 1110 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 1108 8121
imp 8122 89
imp 8101 8123
imp 8124 89
imp 2923 1461
imp 2979 1544
imp 8127 89
imp 8128 89
imp 2955 8129
imp 8130 89
imp 8131 89
imp 2931 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 2929 8146
imp 8147 89
imp 8126 8148
imp 8149 89
imp 3003 104
imp 8150 8151
imp 2771 104
imp 3745 8153
all 8154
imp 3852 191
imp 2833 1848
imp 8157 89
imp 8158 89
imp 3858 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 3857 8173
imp 8174 89
imp 8156 8175
imp 8176 89
imp 8177 104
imp 3879 8178
all 8179
all 8180
spec 1874 583 2298
spec 8181 435 8182
spec 8155 1 8183
spec 8152 17 8184
mp 2067 8185 2298
mp 8125 8186 2298
subst 7968 1 17 8187 8019
refl 419
law 8189
subst 8100 17 1 8188 8190
subst 8063 112 5 8099 8191
subst 2619 59 419 8192 2298
intro 8193
mp 2068 2298 2298
intro 8195
intro 8196
mp 2070 2298 8197
intro 8198
dne 8199
mp 2068 8194 8200
intro 8201
mp 2067 2298 2298
intro 8203
intro 8204
mp 2070 2298 8205
intro 8206
dne 8207
mp 2067 8202 8208
intro 8209
mp 2071 2298 2298
intro 8211
intro 8212
mp 2073 2298 8213
intro 8214
dne 8215
mp 2071 8210 8216
intro 8217
mp 1094 2298 2298
intro 8219
intro 8220
mp 2073 2298 8221
intro 8222
dne 8223
mp 1094 8218 8224
intro 8225
mp 2074 8226 2298
mp 8061 2298 8227
intro 8228
gen 8229
mp 2076 2298 8230
intro 8231
dne 8232
mp 8060 2298 8233
intro 8234
gen 8235
mp 2079 2298 8236
intro 8237
dne 8238
intro 8239
intro 8240
intro 8241
gen 8242
gen 8243
gen 8244
gen 8245
gen 8246
mp 2138 8059 8247
intro 8248
s 369
+ 8250 1
= 8251 17
imp 8252 89
all 8253
imp 8254 89
imp 8255 191
= 25 369
imp 8257 89
all 8258
imp 8259 89
= 1033 844
= 902 1923
imp 8262 89
all 8263
imp 8264 89
+ 1928 435
= 17 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8265 8271
imp 8272 89
imp 8273 89
imp 1920 8274
imp 8275 89
imp 8276 89
imp 247 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8285 1735
imp 8286 89
imp 8287 89
imp 8261 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 8260 8302
imp 8303 89
imp 8256 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
all 8309
imp 2041 8310
all 8311
imp 311 191
= 25 0
imp 8314 89
all 8315
imp 8316 89
= 1033 0
= 902 234
imp 8319 89
all 8320
imp 8321 89
+ 239 435
= 17 8323
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
imp 8322 8328
imp 8329 89
imp 8330 89
imp 289 8331
imp 8332 89
imp 8333 89
imp 247 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 1735
imp 8343 89
imp 8344 89
imp 8318 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8317 8359
imp 8360 89
imp 8313 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
all 8366
ind 2041
imp 315 890
imp 216 89
all 8370
imp 8371 89
= 892 0
imp 8342 1008
imp 8374 89
imp 8375 89
imp 8373 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8372 8390
imp 8391 89
imp 8369 8392
imp 8393 89
spec 8364 0 2298
imp 315 8394
spec 1031 0 2298
spec 8396 1 8397
imp 5410 315
imp 97 8399
spec 210 0 2298
spec 8400 1 8401
spec 97 1 2298
mp 97 8402 8403
refl 0
law 8405
subst 191 0 1 2298 8406
mp 191 2298 8407
intro 8408
mp 5410 8404 8409
mp 315 8398 8410
mp 8394 8395 8411
intro 8412
mp 8366 2298 8413
intro 8414
imp 315 1231
imp 8342 1880
imp 8417 89
imp 8418 89
imp 8373 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8372 8433
imp 8434 89
imp 8416 8435
imp 8436 89
spec 8364 51 2298
subst 7968 1 0 2298 8019
spec 1312 0 2298
subst 8437 0 1 8439 8440
mp 8437 8438 8441
intro 8442
mp 8366 2298 8443
intro 8444
mp 192 8415 8445
intro 8446
dne 8447
gen 8448
mp 8367 8368 8449
spec 198 1 2298
mp 192 8451 2298
= 1973 112
imp 8453 89
all 8454
imp 8455 89
imp 8456 191
= 113 632
imp 8458 89
all 8459
imp 8460 89
= 1771 938
imp 2007 1848
imp 8463 89
imp 8464 89
imp 8462 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 8461 8479
imp 8480 89
imp 8457 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
= 633 17
imp 8487 89
all 8488
imp 8489 89
imp 8490 191
= 25 127
imp 8492 89
all 8493
imp 8494 89
= 1033 590
imp 1796 1735
imp 8497 89
imp 8498 89
imp 8496 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 8495 8513
imp 8514 89
imp 8491 8515
imp 8516 89
imp 8517 89
all 8518
= 902 17
imp 8520 89
all 8521
imp 8522 89
imp 8523 191
= 25 435
imp 8525 89
all 8526
imp 8527 89
= 1033 761
imp 1503 1735
imp 8530 89
imp 8531 89
imp 8529 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 8528 8546
imp 8547 89
imp 8524 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
spec 8553 1 2298
= 1644 127
imp 8555 89
all 8556
imp 8557 89
imp 8558 191
= 128 634
imp 8560 89
all 8561
imp 8562 89
= 1467 903
imp 1685 2108
imp 8565 89
imp 8566 89
imp 8564 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8563 8581
imp 8582 89
imp 8559 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
= 902 369
imp 8589 89
all 8590
imp 8591 89
imp 8592 191
= 736 435
imp 8594 89
all 8595
imp 8596 89
= 1912 761
imp 1503 1951
imp 8599 89
imp 8600 89
imp 8598 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
imp 8597 8615
imp 8616 89
imp 8593 8617
imp 8618 89
imp 8619 89
all 8620
imp 7954 89
all 8622
imp 8623 89
spec 8624 6 2298
= 4984 435
imp 8626 89
all 8627
imp 8628 89
imp 8629 191
= 2308 844
imp 8631 89
all 8632
imp 8633 89
= 2313 1043
imp 5030 2365
imp 8636 89
imp 8637 89
imp 8635 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8634 8652
imp 8653 89
imp 8630 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8558 216
imp 1538 1692
imp 8661 89
imp 8662 89
imp 1685 8663
imp 8664 89
imp 8665 89
imp 8564 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8563 8680
imp 8681 89
imp 8660 8682
imp 8683 89
spec 8657 8 2298
= 4984 5
imp 8686 89
all 8687
imp 8688 89
= 18 0
imp 8689 8690
= 8 844
imp 8692 89
all 8693
imp 8694 89
= 892 1043
+ 583 435
* 59 8697
= 8698 17
imp 8699 89
imp 999 8700
imp 8701 89
imp 8702 89
imp 965 8703
imp 8704 89
imp 8705 89
imp 5030 8706
imp 8707 89
imp 8708 89
imp 8696 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 8695 8723
imp 8724 89
imp 8691 8725
imp 8726 89
subst 2638 112 168 2298 3360
= 902 112
imp 8729 89
all 8730
imp 8731 89
imp 8732 1461
= 113 435
imp 8734 89
all 8735
imp 8736 89
= 1771 761
imp 1503 1823
imp 8739 89
imp 8740 89
imp 8738 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8737 8755
imp 8756 89
imp 8733 8757
imp 8758 89
= 2302 127
imp 8760 89
all 8761
imp 8762 89
imp 8763 3625
= 128 583
imp 8765 89
all 8766
imp 8767 89
= 1467 794
imp 2338 4910
imp 8770 89
imp 8771 89
imp 8769 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8768 8786
imp 8787 89
imp 8764 8788
imp 8789 89
= 2302 632
imp 8791 89
all 8792
imp 8793 89
imp 8794 191
= 633 583
imp 8796 89
all 8797
imp 8798 89
= 1578 794
imp 2338 1621
imp 8801 89
imp 8802 89
imp 8800 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8799 8817
imp 8818 89
imp 8795 8819
imp 8820 89
= 4984 632
imp 8822 89
all 8823
imp 8824 89
imp 8825 8314
= 633 844
imp 8827 89
all 8828
imp 8829 89
= 1578 1043
+ 583 127
* 59 8832
= 8833 17
imp 8834 89
imp 999 8835
imp 8836 89
imp 8837 89
imp 1614 8838
imp 8839 89
imp 8840 89
imp 5030 8841
imp 8842 89
imp 8843 89
imp 8831 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8830 8858
imp 8859 89
imp 8826 8860
imp 8861 89
imp 8821 8862
imp 8790 8863
= 1097 435
imp 8865 89
all 8866
imp 8867 89
imp 8868 1461
= 2308 590
imp 8870 89
all 8871
imp 8872 89
= 2313 894
imp 1147 4961
imp 8875 89
imp 8876 89
imp 8874 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8873 8891
imp 8892 89
imp 8869 8893
imp 8894 89
= 1097 634
imp 8896 89
all 8897
imp 8898 89
imp 8899 191
= 902 590
imp 8901 89
all 8902
imp 8903 89
= 4994 894
imp 1147 5057
imp 8906 89
imp 8907 89
imp 8905 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8904 8922
imp 8923 89
imp 8900 8924
imp 8925 89
= 5116 634
imp 8927 89
all 8928
imp 8929 89
imp 8930 216
= 902 938
imp 8932 89
all 8933
imp 8934 89
= 4994 1511
imp 5054 1692
imp 8937 89
imp 8938 89
imp 5161 8939
imp 8940 89
imp 8941 89
imp 8936 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8935 8956
imp 8957 89
imp 8931 8958
imp 8959 89
imp 8926 8960
imp 8895 8961
all 8962
= 2919 112
imp 8964 89
all 8965
imp 8966 89
imp 8967 1461
= 113 761
imp 8969 89
all 8970
imp 8971 89
= 1771 1035
imp 2955 1823
imp 8974 89
imp 8975 89
imp 8973 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8972 8990
imp 8991 89
imp 8968 8992
imp 8993 89
= 2919 369
imp 8995 89
all 8996
imp 8997 89
imp 8998 191
= 736 761
imp 9000 89
all 9001
imp 9002 89
= 1912 1035
imp 2955 1951
imp 9005 89
imp 9006 89
imp 9004 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 9003 9021
imp 9022 89
imp 8999 9023
imp 9024 89
s 903
+ 9026 1
= 9027 369
imp 9028 89
all 9029
imp 9030 89
imp 9031 216
= 736 903
imp 9033 89
all 9034
imp 9035 89
= 1912 1476
imp 6551 2010
imp 9038 89
imp 9039 89
imp 9037 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
imp 9036 9054
imp 9055 89
imp 9032 9056
imp 9057 89
imp 9025 9058
imp 8994 9059
all 9060
all 9061
spec 2036 127 2298
spec 9062 17 9063
spec 8963 5 9064
spec 8864 1 9065
mp 8759 9066 2298
mp 8619 9067 2298
subst 8727 168 112 8728 9068
mp 8684 8685 9069
intro 9070
mp 8659 2298 9071
intro 9072
gen 9073
mp 8621 8625 9074
intro 9075
dne 9076
mp 8588 2298 9077
intro 9078
gen 9079
mp 8519 8554 9080
intro 9081
dne 9082
mp 8486 2298 9083
intro 9084
gen 9085
mp 196 8452 9086
intro 9087
dne 9088
mp 8309 2298 9089
intro 9090
+ 270 1
= 9092 5
imp 9093 89
all 9094
imp 9095 89
imp 9096 1231
= 8 168
imp 9098 89
all 9099
imp 9100 89
= 892 634
= 169 1511
imp 9103 89
all 9104
imp 9105 89
imp 9106 286
all 9107
all 9108
* 9026 5
s 9110
= 902 9111
imp 9112 89
all 9113
imp 9114 89
* 1 9111
+ 9116 435
= 17 9117
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
imp 9115 9122
imp 9123 89
imp 9124 89
imp 9109 9125
imp 9126 89
imp 9127 89
imp 247 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9136 1880
imp 9137 89
imp 9138 89
imp 9102 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9101 9153
imp 9154 89
imp 9097 9155
imp 9156 89
spec 8307 51 2298
= 8251 5
imp 9159 89
all 9160
imp 9161 89
imp 9162 1231
= 8 369
imp 9164 89
all 9165
imp 9166 89
= 892 844
imp 8285 1880
imp 9169 89
imp 9170 89
imp 9168 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9167 9185
imp 9186 89
imp 9163 9187
imp 9188 89
spec 1312 6 2298
subst 9189 0 1 8439 9190
mp 9157 9158 9191
intro 9192
mp 8309 2298 9193
intro 9194
mp 192 9091 9195
intro 9196
dne 9197
gen 9198
intro 9199
gen 9200
mp 8312 8450 9201
mp 2042 8249 9202
intro 9203
= 112 17
imp 9205 89
= 17 112
imp 9207 89
= 112 1
imp 9209 89
= 633 5
imp 9211 89
all 9212
imp 9213 89
imp 9210 9214
imp 706 9215
spec 210 17 2298
spec 9216 112 9217
mp 1770 9218 5364
= 1 112
refl 17
law 9221
subst 9220 17 112 2298 9222
mp 9205 2298 9223
intro 9224
mp 9208 9219 9225
imp 1648 8690
imp 1614 8703
imp 9228 89
imp 9229 89
imp 1685 9230
imp 9231 89
imp 9232 89
imp 1650 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 638 9247
imp 9248 89
imp 9227 9249
imp 9250 89
imp 1572 1461
imp 1614 1544
imp 9253 89
imp 9254 89
imp 1503 9255
imp 9256 89
imp 9257 89
imp 1579 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 1577 9272
imp 9273 89
imp 9252 9274
imp 9275 89
+ 632 5
= 9277 435
= 112 0
imp 2306 9279
= 6415 17
imp 9281 89
imp 999 9282
imp 9283 89
imp 9284 89
imp 2362 9285
imp 9286 89
imp 9287 89
imp 2338 9288
imp 9289 89
imp 9290 89
imp 2314 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 2312 9305
imp 9306 89
imp 9280 9307
imp 9308 89
= 2302 634
imp 9310 89
all 9311
imp 9312 89
imp 9313 191
= 902 583
imp 9315 89
all 9316
imp 9317 89
= 4994 794
imp 2338 5057
imp 9320 89
imp 9321 89
imp 9319 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9318 9336
imp 9337 89
imp 9314 9338
imp 9339 89
= 113 0
imp 4988 9341
* 59 6886
= 9343 17
imp 9344 89
imp 999 9345
imp 9346 89
imp 9347 89
imp 5054 9348
imp 9349 89
imp 9350 89
imp 5030 9351
imp 9352 89
imp 9353 89
imp 4995 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 4993 9368
imp 9369 89
imp 9342 9370
imp 9371 89
imp 9340 9372
imp 9309 9373
imp 9278 9374
+ 634 17
= 9376 583
= 1097 844
imp 9378 89
all 9379
imp 9380 89
imp 9381 191
= 2302 590
imp 9383 89
all 9384
imp 9385 89
+ 1043 112
= 9387 894
imp 6414 1618
imp 9389 89
imp 9390 89
imp 1147 9391
imp 9392 89
imp 9393 89
imp 9388 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9386 9408
imp 9409 89
imp 9382 9410
imp 9411 89
= 5116 844
imp 9413 89
all 9414
imp 9415 89
imp 9416 216
= 2302 938
imp 9418 89
all 9419
imp 9420 89
= 9387 1511
imp 6414 1692
imp 9423 89
imp 9424 89
imp 5161 9425
imp 9426 89
imp 9427 89
imp 9422 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9421 9442
imp 9443 89
imp 9417 9444
imp 9445 89
imp 9412 9446
imp 2663 9447
imp 9377 9448
all 9449
+ 844 17
= 9451 590
= 2919 938
imp 9453 89
all 9454
imp 9455 89
imp 9456 191
= 1097 761
imp 9458 89
all 9459
imp 9460 89
+ 1511 112
= 9462 1035
imp 6575 1618
imp 9464 89
imp 9465 89
imp 2955 9466
imp 9467 89
imp 9468 89
imp 9463 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9461 9483
imp 9484 89
imp 9457 9485
imp 9486 89
= 9027 938
imp 9488 89
all 9489
imp 9490 89
imp 9491 216
= 1097 903
imp 9493 89
all 9494
imp 9495 89
= 9462 1476
imp 6575 1692
imp 9498 89
imp 9499 89
imp 6551 9500
imp 9501 89
imp 9502 89
imp 9497 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 9496 9517
imp 9518 89
imp 9492 9519
imp 9520 89
imp 9487 9521
imp 8150 9522
imp 9452 9523
all 9524
all 9525
= 1455 761
= 2664 127
imp 9528 89
all 9529
imp 9530 89
imp 9531 1461
= 128 794
imp 9533 89
all 9534
imp 9535 89
= 1467 1156
imp 2712 1547
imp 9538 89
imp 9539 89
imp 9537 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 9536 9554
imp 9555 89
imp 9532 9556
imp 9557 89
= 2664 632
imp 9559 89
all 9560
imp 9561 89
imp 9562 191
= 633 794
imp 9564 89
all 9565
imp 9566 89
= 1578 1156
imp 2712 1621
imp 9569 89
imp 9570 89
imp 9568 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
imp 9567 9585
imp 9586 89
imp 9563 9587
imp 9588 89
= 6008 632
imp 9590 89
all 9591
imp 9592 89
imp 9593 216
= 633 1043
imp 9595 89
all 9596
imp 9597 89
= 1578 1157
imp 6055 1695
imp 9600 89
imp 9601 89
imp 9599 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9598 9616
imp 9617 89
imp 9594 9618
imp 9619 89
imp 9589 9620
imp 9558 9621
imp 9527 9622
all 9623
all 9624
all 9625
spec 1723 127 2298
spec 9626 112 9627
spec 9526 1 9628
spec 9450 17 9629
spec 9375 5 9630
mp 1908 9631 2298
mp 4931 9632 2298
mp 9276 9633 2298
mp 9251 2298 9634
intro 9635
gen 9636
mp 1910 9226 9637
intro 9638
dne 9639
mp 2031 2298 9640
intro 9641
= 1 18
= 13 51
= 736 112
imp 9645 89
all 9646
imp 9647 89
imp 9648 1231
= 113 112
imp 9650 89
all 9651
imp 9652 89
= 1771 583
imp 1820 1288
imp 9655 89
imp 9656 89
imp 1070 9657
imp 9658 89
imp 9659 89
imp 9654 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9653 9674
imp 9675 89
imp 9649 9676
imp 9677 89
imp 9648 1461
imp 1070 1823
imp 9680 89
imp 9681 89
imp 9654 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9653 9696
imp 9697 89
imp 9679 9698
imp 9699 89
= 633 127
imp 9701 89
all 9702
imp 9703 89
imp 9704 3625
= 128 127
imp 9706 89
all 9707
imp 9708 89
= 1467 590
imp 1796 4910
imp 9711 89
imp 9712 89
imp 9710 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9709 9727
imp 9728 89
imp 9705 9729
imp 9730 89
imp 9704 191
imp 1796 2108
imp 9733 89
imp 9734 89
imp 9710 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 9709 9749
imp 9750 89
imp 9732 9751
imp 9752 89
imp 9753 8088
imp 9731 9754
= 902 435
imp 9756 89
all 9757
imp 9758 89
imp 9759 1461
= 2308 435
imp 9761 89
all 9762
imp 9763 89
= 2313 761
imp 1503 4961
imp 9766 89
imp 9767 89
imp 9765 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9764 9782
imp 9783 89
imp 9760 9784
imp 9785 89
imp 9759 191
imp 1503 2365
imp 9788 89
imp 9789 89
imp 9765 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 9764 9804
imp 9805 89
imp 9787 9806
imp 9807 89
imp 9808 104
imp 9786 9809
all 9810
= 2302 112
imp 9812 89
all 9813
imp 9814 89
imp 9815 1461
= 113 583
imp 9817 89
all 9818
imp 9819 89
= 1771 794
imp 2338 1823
imp 9822 89
imp 9823 89
imp 9821 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9820 9838
imp 9839 89
imp 9816 9840
imp 9841 89
imp 9815 191
imp 2338 1848
imp 9844 89
imp 9845 89
imp 9821 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9820 9860
imp 9861 89
imp 9843 9862
imp 9863 89
imp 9864 104
imp 9842 9865
all 9866
all 9867
spec 1874 17 2298
spec 9868 17 9869
spec 9811 5 9870
spec 9755 51 9871
= 7 127
imp 9873 89
all 9874
imp 9875 89
imp 9876 3625
= 1467 127
imp 1258 4910
imp 9879 89
imp 9880 89
imp 9878 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 706 9895
imp 9896 89
imp 9877 9897
imp 9898 89
subst 9899 112 17 2298 2298
mp 9700 9872 9900
spec 1901 17 2298
mp 9678 9901 9902
subst 7921 5 51 9903 7964
= 302 51
imp 1642 191
imp 1572 9906
spec 7957 168 7958
spec 9907 1 9908
= 7 632
imp 9910 89
all 9911
imp 9912 89
subst 2638 112 17 2298 3360
spec 92 168 2298
subst 9913 17 112 9914 9915
mp 1906 9909 9916
mp 1972 9917 2298
subst 7968 1 0 9918 8019
add0 51
law 9920
subst 9905 0 1 9919 9921
subst 9644 51 5 9904 9922
refl 8
law 9924
subst 9643 8 51 9923 9925
imp 9913 1231
= 1578 127
imp 1614 1288
imp 9929 89
imp 9930 89
imp 1258 9931
imp 9932 89
imp 9933 89
imp 9928 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9214 9948
imp 9949 89
imp 9927 9950
imp 9951 89
= 369 193
subst 9953 17 112 9914 5229
spec 1901 168 2298
subst 9952 168 369 9954 9955
subst 4953 51 8 9926 9956
mp 2031 2298 9957
intro 9958
mp 9206 9642 9959
intro 9960
dne 9961
mp 2031 2298 9962
intro 9963
= 13 0
= 2 0
= 113 369
imp 9967 89
all 9968
imp 9969 89
imp 706 5355
imp 1460 9971
= 2302 5
imp 9973 89
all 9974
imp 9975 89
imp 108 9976
imp 7927 9977
all 9978
spec 125 369 2298
spec 9979 17 9980
spec 9972 168 9981
mp 1765 9982 2298
spec 102 17 2298
mp 9970 9983 9984
mp 1906 9909 9985
mp 1972 9986 2298
subst 7968 1 0 9987 8019
add0 0
law 9989
subst 9966 0 1 9988 9990
subst 9965 0 5 7965 9991
subst 9643 8 0 9992 9925
imp 5196 890
imp 1685 1008
imp 9995 89
imp 9996 89
imp 5202 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
imp 5201 10011
imp 10012 89
imp 9994 10013
imp 10014 89
imp 5196 10015
spec 1031 369 2298
spec 10016 168 10017
mp 1977 10018 8015
subst 4953 0 8 9993 10019
mp 2031 2298 10020
intro 10021
mp 5351 9964 10022
intro 10023
dne 10024
intro 10025
intro 10026
gen 10027
gen 10028
gen 10029
gen 10030
mp 2037 9204 10031
intro 10032
spec 888 1 2298
= 169 17
imp 10035 89
all 10036
imp 10037 89
imp 10038 1231
= 25 17
imp 10040 89
all 10041
imp 10042 89
= 1033 435
imp 1094 1288
imp 10045 89
imp 10046 89
imp 930 10047
imp 10048 89
imp 10049 89
imp 10044 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10043 10064
imp 10065 89
imp 10039 10066
imp 10067 89
* 52 51
= 10069 1
+ 5 0
= 10071 5
= 4885 17
= 1283 5
imp 10074 9678
imp 1341 10075
imp 1437 10076
imp 1437 10077
imp 10073 10078
= 4887 112
= 902 974
imp 10081 89
all 10082
imp 10083 89
+ 979 435
= 17 10085
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
imp 10084 10090
imp 10091 89
imp 10092 89
imp 972 10093
imp 10094 89
imp 10095 89
imp 247 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 9704 1231
imp 1538 1288
imp 10106 89
imp 10107 89
imp 1796 10108
imp 10109 89
imp 10110 89
imp 9710 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 9709 10125
imp 10126 89
imp 10105 10127
imp 10128 89
imp 1284 10129
imp 1341 10130
imp 2104 10131
imp 10104 10132
imp 10080 10133
all 10134
= 5276 127
imp 9759 1231
imp 2362 1288
imp 10138 89
imp 10139 89
imp 1503 10140
imp 10141 89
imp 10142 89
imp 9765 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
imp 9764 10157
imp 10158 89
imp 10137 10159
imp 10160 89
imp 1284 10161
imp 1341 10162
imp 965 10163
imp 1258 10164
imp 10136 10165
all 10166
all 10167
= 2302 583
imp 10169 89
all 10170
imp 10171 89
imp 10172 1231
= 1104 583
imp 10174 89
all 10175
imp 10176 89
= 1109 794
imp 1184 1288
imp 10179 89
imp 10180 89
imp 2338 10181
imp 10182 89
imp 10183 89
imp 10178 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10177 10198
imp 10199 89
imp 10173 10200
imp 10201 89
imp 1284 10202
imp 999 10203
imp 1094 10204
imp 930 10205
imp 10044 10206
all 10207
all 10208
all 10209
= 1097 590
imp 10211 89
all 10212
imp 10213 89
imp 10214 1102
= 2925 590
imp 10216 89
all 10217
imp 10218 89
= 2930 894
imp 2979 1190
imp 10221 89
imp 10222 89
imp 1147 10223
imp 10224 89
imp 10225 89
imp 10220 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10219 10240
imp 10241 89
imp 10215 10242
imp 10243 89
imp 1096 10244
imp 999 10245
imp 1820 10246
imp 1070 10247
imp 9654 10248
all 10249
all 10250
all 10251
all 10252
= 2919 583
imp 10254 89
all 10255
imp 10256 89
imp 10257 1102
= 1104 761
imp 10259 89
all 10260
imp 10261 89
= 1109 1035
imp 2955 1193
imp 10264 89
imp 10265 89
imp 10263 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10262 10280
imp 10281 89
imp 10258 10282
imp 10283 89
imp 1096 10284
imp 999 10285
imp 1094 10286
imp 1796 10287
imp 8496 10288
all 10289
all 10290
all 10291
all 10292
all 10293
spec 1225 5 2298
spec 10294 5 10295
spec 10253 51 10296
spec 10210 0 10297
spec 10168 1 10298
spec 10135 1 10299
spec 10079 51 10300
add0 5
law 10302
mp 10072 10301 10303
mp 843 10304 2298
mp 843 10305 2298
mp 301 10306 2298
* 3453 51
= 10308 1
= 10308 52
refl 10069
law 10311
subst 10310 52 1 3971 10312
subst 10309 52 1 3971 10313
mp 10070 10307 10314
mp 10068 2298 10315
intro 10316
gen 10317
mp 887 10034 10318
intro 10319
dne 10320
gen 10321
mp 1902 10033 10322
intro 10323
= 127 112
= 435 127
= 583 435
* 583 193
* 435 193
= 10328 10329
* 590 193
= 10331 10328
= 590 583
imp 10332 10333
* 761 193
= 10335 221
= 761 5
imp 10336 10337
all 10338
spec 229 583 2298
spec 10339 435 10340
spec 10334 1 10341
= 3507 4096
* 590 419
= 10344 1
* 435 69
= 127 1
* 69 435
* 419 583
= 10349 1
* 583 419
= 1 10351
= 10351 1
= 10351 4096
refl 10346
law 10355
subst 10354 69 3364 3406 10356
subst 10353 5542 5528 5704 10357
subst 10352 10346 5528 10358 10356
= 10349 4050
refl 10348
law 10361
subst 10360 69 3364 3406 10362
subst 10350 5794 5528 5840 10363
subst 10350 5528 10346 10359 10364
= 1 10349
imp 2668 6013
imp 2747 6096
imp 10368 89
imp 10369 89
imp 2712 10370
imp 10371 89
imp 10372 89
imp 2676 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 2674 10387
imp 10388 89
imp 10367 10389
imp 10390 89
imp 2789 6126
imp 2857 6198
imp 10393 89
imp 10394 89
imp 2833 10395
imp 10396 89
imp 10397 89
imp 2797 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
imp 2795 10412
imp 10413 89
imp 10392 10414
imp 10415 89
* 324 583
= 10417 127
imp 5389 10418
imp 7006 10419
imp 7199 10420
imp 7175 10421
imp 10416 10422
imp 3012 6265
imp 3080 6337
imp 10425 89
imp 10426 89
imp 3056 10427
imp 10428 89
imp 10429 89
imp 3020 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 3018 10444
imp 10445 89
imp 10424 10446
imp 10447 89
= 6415 435
imp 4786 10449
imp 1184 10450
imp 7257 10451
imp 7233 10452
imp 10448 10453
all 10454
imp 3126 6428
imp 3194 6501
imp 10457 89
imp 10458 89
imp 3170 10459
imp 10460 89
imp 10461 89
imp 3134 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 3132 10476
imp 10477 89
imp 10456 10478
imp 10479 89
imp 2979 6576
imp 2955 10481
imp 7291 10482
imp 10480 10483
all 10484
all 10485
imp 7302 6588
imp 7335 6661
imp 10488 89
imp 10489 89
imp 3281 10490
imp 10491 89
imp 10492 89
imp 7311 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 7309 10507
imp 10508 89
imp 10487 10509
imp 10510 89
imp 2747 6686
imp 2712 10512
imp 2676 10513
imp 10511 10514
all 10515
all 10516
all 10517
spec 7476 435 7553
spec 10518 127 10519
spec 10486 112 10520
spec 10455 17 10521
spec 10423 5 10522
mp 10391 10523 2298
mp 7124 10524 2298
mp 7006 10525 2298
mp 1796 10526 2298
mp 965 10527 2298
subst 10366 10348 112 10528 10362
subst 10347 10348 10346 10365 10529
subst 7688 112 10346 10530 7563
subst 3410 3399 3366 7689 3408
= 10344 3507
* 583 69
refl 10534
law 10535
subst 10533 69 3364 3406 10536
subst 10345 3492 3366 3544 10537
subst 10345 3366 3399 10532 10538
subst 10345 3399 10346 10531 10539
subst 10343 69 193 2298 10540
mp 10330 10342 10541
mp 10327 2298 10542
intro 10543
gen 10544
mp 5404 5487 10545
intro 10546
dne 10547
mp 10326 2298 10548
intro 10549
gen 10550
mp 2297 2299 10551
intro 10552
dne 10553
mp 10325 2298 10554
intro 10555
gen 10556
mp 5391 5392 10557
intro 10558
dne 10559
mp 9205 2298 10560
intro 10561
gen 10562
mp 5391 5392 10563
intro 10564
dne 10565
mp 37 2298 10566
intro 10567
gen 10568
mp 1769 5364 10569
intro 10570
dne 10571
mp 104 2298 10572
intro 10573
spec 7923 1 7959
mp 1765 10575 2298
mp 1869 10576 2298
subst 7968 1 0 10577 8019
subst 8088 0 1 10578 7962
mp 104 2298 10579
intro 10580
mp 5351 10574 10581
intro 10582
dne 10583
intro 10584
intro 10585
gen 10586
gen 10587
gen 10588
gen 10589
mp 1875 10324 10590
intro 10591
mp 1732 2298 2298
intro 10593
intro 10594
mp 1755 2298 10595
intro 10596
dne 10597
mp 1731 10598 2298
intro 10599
intro 10600
gen 10601
gen 10602
gen 10603
mp 1761 10592 10604
intro 10605
imp 1368 315
all 10607
imp 1726 10608
all 10609
imp 1341 315
all 10611
ind 1726
spec 1343 1 2298
mp 1341 10614 2298
subst 7968 1 51 10615 8019
spec 306 0 2298
subst 315 51 1 10616 10617
intro 10618
gen 10619
mp 10612 10613 10620
= 169 938
imp 10622 89
all 10623
imp 10624 89
imp 10625 286
all 10626
all 10627
* 1643 5
s 10629
= 736 10630
imp 10631 89
all 10632
imp 10633 89
* 1 10630
+ 10635 112
= 17 10636
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 10634 10641
imp 10642 89
imp 10643 89
imp 10628 10644
imp 10645 89
imp 10646 89
imp 247 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
= 5 374
imp 10656 89
imp 999 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
imp 10655 10662
spec 1412 5 2298
spec 10663 1 10664
mp 1368 10665 2298
subst 7921 5 1403 2298 7964
= 302 369
imp 10668 89
all 10669
imp 10670 89
= 302 632
imp 10672 89
all 10673
imp 10674 89
= 302 639
imp 10676 89
all 10677
imp 10678 89
imp 315 10679
imp 10675 10680
spec 322 168 2298
spec 10681 1 10682
spec 306 17 2298
mp 10671 10683 10684
imp 999 315
spec 10686 1 2298
mp 1402 10687 2298
mp 315 10685 10688
subst 315 1403 5 10667 10689
intro 10690
mp 1404 2298 2298
intro 10692
intro 10693
mp 1406 2298 10694
intro 10695
dne 10696
mp 1404 10691 10697
intro 10698
mp 1402 2298 2298
intro 10700
intro 10701
mp 1406 2298 10702
intro 10703
dne 10704
mp 1402 10699 10705
intro 10706
mp 1407 10707 2298
mp 311 2298 10708
intro 10709
gen 10710
mp 1409 10666 10711
intro 10712
dne 10713
intro 10714
gen 10715
intro 10716
gen 10717
mp 10610 10621 10718
mp 1727 10606 10719
intro 10720
imp 4988 8690
imp 5054 8703
imp 10723 89
imp 10724 89
imp 5030 10725
imp 10726 89
imp 10727 89
imp 4995 10728
imp 10729 89
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 4993 10742
imp 10743 89
imp 10722 10744
imp 10745 89
+ 112 17
= 10747 0
imp 9416 10748
+ 590 583
* 59 10750
= 10751 17
imp 10752 89
imp 999 10753
imp 10754 89
imp 10755 89
imp 6414 10756
imp 10757 89
imp 10758 89
imp 5161 10759
imp 10760 89
imp 10761 89
imp 9422 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
imp 9421 10776
imp 10777 89
imp 10749 10778
imp 10779 89
imp 9491 8373
+ 761 590
* 59 10782
= 10783 17
imp 10784 89
imp 999 10785
imp 10786 89
imp 10787 89
imp 6575 10788
imp 10789 89
imp 10790 89
imp 6551 10791
imp 10792 89
imp 10793 89
imp 9497 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
imp 9496 10808
imp 10809 89
imp 10781 10810
imp 10811 89
* 634 1
* 973 10813
* 10814 892
= 10815 5522
s 5519
+ 10817 1
= 10818 9111
imp 10819 89
all 10820
imp 10821 89
+ 9116 5519
= 17 10823
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
imp 10822 10828
imp 10829 89
imp 10830 89
imp 9109 10831
imp 10832 89
imp 10833 89
imp 247 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
s 5520
+ 10843 1
= 10844 1923
imp 10845 89
all 10846
imp 10847 89
+ 1928 5520
= 17 10849
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
imp 10848 10854
imp 10855 89
imp 10856 89
imp 1920 10857
imp 10858 89
imp 10859 89
imp 247 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
+ 844 634
= 10869 938
+ 938 844
= 10871 903
= 736 1923
imp 10873 89
all 10874
imp 10875 89
+ 1928 112
= 17 10877
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
imp 10876 10882
imp 10883 89
imp 10884 89
imp 1920 10885
imp 10886 89
imp 10887 89
imp 247 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
* 5522 1
* 10897 1686
= 10898 5519
= 1686 0
imp 6012 10900
+ 794 761
* 59 10902
= 10903 17
imp 10904 89
imp 999 10905
imp 10906 89
imp 10907 89
imp 6090 10908
imp 10909 89
imp 10910 89
imp 6055 10911
imp 10912 89
imp 10913 89
imp 6020 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
all 10920
imp 10921 89
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 6018 10928
imp 10929 89
imp 10901 10930
imp 10931 89
imp 10899 10932
imp 10896 10933
imp 5978 10934
imp 6005 10935
imp 10872 10936
+ 903 938
= 10938 1043
= 736 1589
imp 10940 89
all 10941
imp 10942 89
+ 1594 112
= 17 10944
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
imp 10943 10949
imp 10950 89
imp 10951 89
imp 1586 10952
imp 10953 89
imp 10954 89
imp 247 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
= 8698 5520
= 8697 0
imp 6125 10965
+ 894 794
* 59 10967
= 10968 17
imp 10969 89
imp 999 10970
imp 10971 89
imp 10972 89
imp 6192 10973
imp 10974 89
imp 10975 89
imp 6168 10976
imp 10977 89
imp 10978 89
imp 6133 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 6131 10993
imp 10994 89
imp 10966 10995
imp 10996 89
imp 10964 10997
imp 10963 10998
imp 5054 10999
imp 6251 11000
imp 10939 11001
all 11002
+ 1043 903
= 11004 1511
= 736 1660
imp 11006 89
all 11007
imp 11008 89
+ 1665 112
= 17 11010
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
imp 11009 11015
imp 11016 89
imp 11017 89
imp 1657 11018
imp 11019 89
imp 11020 89
imp 247 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
= 10750 0
imp 6264 11030
+ 1035 894
* 59 11032
= 11033 17
imp 11034 89
imp 999 11035
imp 11036 89
imp 11037 89
imp 6331 11038
imp 11039 89
imp 11040 89
imp 6307 11041
imp 11042 89
imp 11043 89
imp 6272 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 6270 11058
imp 11059 89
imp 11031 11060
imp 11061 89
imp 10752 11062
imp 11029 11063
imp 6414 11064
imp 5161 11065
imp 11005 11066
all 11067
all 11068
= 10782 0
imp 6427 11070
+ 1156 1035
* 59 11072
= 11073 17
imp 11074 89
imp 999 11075
imp 11076 89
imp 11077 89
imp 6495 11078
imp 11079 89
imp 11080 89
imp 6471 11081
imp 11082 89
imp 11083 89
imp 6435 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
imp 6433 11098
imp 11099 89
imp 11071 11100
imp 11101 89
imp 10784 11102
imp 999 11103
imp 6575 11104
imp 6551 11105
imp 9497 11106
all 11107
all 11108
all 11109
imp 6587 1102
imp 6655 1190
imp 11112 89
imp 11113 89
imp 6631 11114
imp 11115 89
imp 11116 89
imp 6595 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 6593 11131
imp 11132 89
imp 11111 11133
imp 11134 89
imp 1096 11135
imp 999 11136
imp 6090 11137
imp 6055 11138
imp 6020 11139
all 11140
all 11141
all 11142
all 11143
= 1033 1120
= 6694 583
imp 11146 89
all 11147
imp 11148 89
imp 11149 1102
= 1104 2720
imp 11151 89
all 11152
imp 11153 89
= 1109 3029
imp 6742 1193
imp 11156 89
imp 11157 89
imp 11155 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
imp 11154 11172
imp 11173 89
imp 11150 11174
imp 11175 89
imp 1096 11176
imp 999 11177
imp 1094 11178
imp 6168 11179
imp 11145 11180
all 11181
all 11182
all 11183
all 11184
all 11185
spec 1225 938 2298
spec 11186 844 11187
spec 11144 892 11188
spec 11110 634 11189
spec 11069 5522 11190
spec 11003 973 11191
spec 10937 10813 11192
= 10871 1
+ 844 435
s 11195
+ 938 583
s 11197
= 11198 193
refl 11196
law 11200
subst 11199 11195 590 2298 11201
+ 435 583
+ 51 11203
+ 51 11204
= 1 11198
= 11198 1
+ 11204 51
+ 583 590
+ 51 11209
+ 11210 51
= 11211 1
+ 11203 51
+ 51 11213
+ 11209 51
+ 51 11215
= 11216 302
= 11215 1
+ 435 3448
+ 583 302
+ 51 1104
= 11220 11221
+ 590 8
+ 5 2925
= 11223 11224
all 11225
spec 34 435 2298
spec 11226 51 11227
spec 11222 583 11228
+ 435 2184
+ 583 2186
= 11231 1104
refl 11230
law 11233
subst 11232 2184 3448 3478 11234
+ 11209 1
+ 583 2925
= 11236 11237
+ 5712 1
= 11239 11223
all 11240
spec 23 435 2298
spec 11241 583 11242
spec 11238 51 11243
subst 11218 11230 11219 11235 11244
subst 11218 11219 11204 11229 11245
refl 11214
law 11247
subst 11217 11213 11204 11246 11248
+ 11210 1
+ 51 11236
= 11250 11251
spec 6969 11203 6970
spec 11252 51 11253
subst 11212 11214 11205 11249 11254
s 11204
= 1 11211
+ 11204 0
s 11258
+ 11210 0
s 11260
= 11261 193
add0 11204
law 11263
refl 11259
law 11265
subst 11262 11258 11204 11264 11266
addS 11204 0
law 11268
subst 11212 11259 11256 11267 11269
refl 11208
law 11271
subst 11257 11208 11256 11270 11272
= 11197 1
+ 3448 435
+ 3450 583
= 11276 1
+ 51 8697
+ 51 10750
= 11279 302
spec 3476 435 3477
refl 11278
law 11282
subst 11280 8697 11203 11281 11283
+ 3450 1
+ 51 2925
= 11285 11286
spec 6969 583 6970
spec 11287 435 11288
subst 11277 11278 11204 11284 11289
= 11197 3983
= 938 1
= 1 2186
= 2186 1
= 5763 193
add0 583
law 11296
refl 3999
law 11298
subst 11295 3998 583 11297 11299
addS 583 0
law 11301
subst 11294 3999 844 11300 11302
refl 2184
law 11304
subst 11293 2184 844 11303 11305
subst 11292 2184 3448 3478 11306
refl 11195
law 11308
subst 11291 844 3448 11307 11309
subst 11274 11275 11204 11290 11310
subst 11199 11195 11204 11311 11201
subst 11207 11256 11208 11273 11312
subst 11207 11208 11205 11255 11313
subst 11206 11196 11205 11314 11201
+ 3448 3965
+ 3450 3448
= 11317 1
+ 583 3965
+ 51 11319
+ 590 3448
+ 51 11321
= 11322 302
= 11321 1
+ 590 302
= 11325 11286
+ 761 8
+ 5 2670
= 11327 11328
all 11329
spec 34 583 2298
spec 11330 51 11331
spec 11326 435 11332
subst 11324 11278 11204 11284 11333
refl 11320
law 11335
subst 11323 11319 11204 11334 11336
spec 11287 3965 11288
subst 11318 11320 11205 11337 11338
+ 3448 634
+ 3450 844
= 11341 11285
refl 11340
law 11343
subst 11342 634 3965 4012 11344
+ 1 844
= 10871 11346
refl 10869
law 11348
subst 11347 844 3448 11307 11349
subst 11194 11340 11316 11345 11350
subst 11194 11316 11205 11339 11351
subst 11194 11205 11196 11315 11352
subst 11194 11196 938 11202 11353
mp 10870 11193 11354
mp 5978 11355 7117
* 1511 112
s 11357
+ 11358 1
= 11359 1589
imp 11360 89
all 11361
imp 11362 89
+ 1594 11357
= 17 11364
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
imp 11363 11369
imp 11370 89
imp 11371 89
imp 1586 11372
imp 11373 89
imp 11374 89
imp 247 11375
imp 11376 89
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 5445 11383
spec 884 583 2298
spec 11384 5 11385
mp 1820 11386 2298
mp 10868 11356 11387
spec 4814 1 4815
mp 5389 11389 2298
mp 10842 11388 11390
* 5522 973
* 11392 1686
= 11393 1
* 5 10813
* 11395 127
* 844 11396
* 973 1
* 11398 112
* 634 11399
+ 11397 11400
* 17 973
* 11402 435
* 938 11403
* 5523 127
* 844 11405
+ 11404 11406
= 11407 1
* 844 17
+ 11409 2620
* 938 112
+ 11411 2622
* 193 112
= 11412 11413
= 1 761
= 1 11197
subst 11416 11195 590 2298 11309
refl 590
law 11418
subst 11415 590 11195 11417 11419
= 11412 1
+ 4023 3365
+ 17 11422
+ 17 11423
* 11196 17
* 11198 112
= 1 11426
= 11426 1
* 11205 17
+ 51 11210
* 11430 112
= 11431 1
* 11204 17
+ 3599 11433
* 11210 112
+ 4138 11435
= 11436 1
+ 17 11433
+ 112 11435
= 11439 113
= 11435 1
* 11203 17
+ 3599 11442
* 11209 112
+ 4138 11444
= 11445 1
+ 17 11442
+ 112 11444
= 11448 113
= 11444 1
+ 4136 3502
+ 4139 3504
= 11452 1
+ 4023 3502
+ 4079 3504
+ 4079 1
= 11455 11456
refl 11454
law 11458
subst 11457 3502 3365 3510 11459
+ 1 3504
= 11452 11461
refl 11451
law 11463
subst 11462 4136 4023 4145 11464
subst 11453 11454 11422 11460 11465
* 11209 1
+ 4096 3507
= 11467 11468
spec 5716 583 5717
spec 11469 17 11470
subst 11450 11451 11422 11466 11471
refl 11447
law 11473
subst 11449 11442 11422 11472 11474
+ 1 11444
= 11445 11476
refl 11443
law 11478
subst 11477 3599 17 4151 11479
subst 11446 11447 11423 11475 11480
* 11210 1
+ 55 11467
= 11482 11483
spec 3562 11203 3563
spec 11484 17 11485
subst 11441 11443 11423 11481 11486
refl 11438
law 11488
subst 11440 11433 11423 11487 11489
+ 1 11435
= 11436 11491
refl 11434
law 11493
subst 11492 3599 17 4151 11494
subst 11437 11438 11424 11490 11495
* 11430 1
+ 55 11482
= 11497 11498
spec 3562 11204 3563
spec 11499 17 11500
subst 11432 11434 11424 11496 11501
= 11426 3403
refl 11425
law 11504
subst 11503 11196 11205 11314 11505
subst 11428 11429 11424 11502 11506
subst 11427 11425 11424 11507 11505
+ 17 3365
+ 11509 4077
+ 112 7574
+ 11511 4080
= 11512 1
+ 3365 4077
+ 17 11514
+ 7574 4080
+ 112 11516
= 11517 113
= 11516 1
+ 3365 4023
+ 17 11520
+ 7574 4079
+ 112 11522
= 11523 113
+ 7574 1
+ 1 7574
= 11525 11526
spec 15 3365 2298
spec 11527 4023 11528
refl 11521
law 11530
subst 11524 11520 11422 11529 11531
+ 7574 113
+ 112 11525
= 11533 11534
* 127 761
+ 11536 8
+ 11536 1
+ 5 11538
= 11537 11539
all 11540
spec 34 3365 2298
spec 11541 17 11542
spec 11535 4023 11543
subst 11519 11521 11423 11532 11544
refl 11515
law 11546
subst 11518 11514 11423 11545 11547
+ 11511 1
= 11549 11534
+ 4122 1
+ 127 8
= 11551 11552
all 11553
spec 23 17 2298
spec 11554 3365 11555
spec 11550 4077 11556
subst 11513 11515 11424 11548 11557
+ 11509 2620
+ 11511 2622
= 11560 11549
refl 11559
law 11562
subst 11561 2620 4077 4166 11563
+ 1 2622
= 11412 11565
= 11411 1
* 3448 17
* 3450 112
= 11569 1
+ 3599 3502
+ 4138 3504
= 11572 1
+ 17 3502
+ 112 3504
= 11575 113
refl 11574
law 11577
subst 11576 3502 3365 3510 11578
= 11572 11461
refl 11571
law 11581
subst 11580 3599 17 4151 11582
subst 11573 11574 11509 11579 11583
spec 3557 17 3564
subst 11570 11571 11509 11584 11585
= 11411 3403
refl 11409
law 11588
subst 11587 844 3448 11307 11589
subst 11567 11568 11509 11586 11590
refl 11410
law 11592
subst 11566 11409 11509 11591 11593
subst 11421 11559 11510 11564 11594
subst 11421 11510 11424 11558 11595
subst 11421 11424 11425 11508 11596
subst 11414 11195 590 11420 11597
* 938 1
+ 11599 11406
= 11600 11412
= 1 11403
+ 583 634
= 11603 590
imp 2923 1102
imp 2955 10223
imp 11606 89
imp 11607 89
imp 2931 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 2929 11622
imp 11623 89
imp 11605 11624
imp 11625 89
+ 590 844
= 11627 761
= 4048 112
imp 10896 11629
imp 1796 11630
imp 7006 11631
imp 11628 11632
imp 10391 11633
+ 761 938
= 11635 794
= 3627 127
imp 10963 11637
imp 2362 11638
imp 7199 11639
imp 11636 11640
imp 10416 11641
all 11642
+ 794 903
= 11644 894
imp 11029 9281
imp 1184 11646
imp 1147 11647
imp 11645 11648
imp 10448 11649
all 11650
all 11651
imp 999 1186
imp 2979 11653
imp 2955 11654
imp 2931 11655
imp 10480 11656
all 11657
all 11658
all 11659
imp 7302 1102
imp 7335 1190
imp 11662 89
imp 11663 89
imp 3281 11664
imp 11665 89
imp 11666 89
imp 7311 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
imp 11678 89
all 11679
imp 11680 89
imp 7309 11681
imp 11682 89
imp 11661 11683
imp 11684 89
imp 2747 1443
imp 2712 11686
imp 2676 11687
imp 11685 11688
all 11689
all 11690
all 11691
all 11692
= 7374 583
imp 11694 89
all 11695
imp 11696 89
imp 11697 1102
= 1104 1148
imp 11699 89
all 11700
imp 11701 89
= 1109 2677
imp 7420 1193
imp 11704 89
imp 11705 89
imp 11703 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11702 11720
imp 11721 89
imp 11698 11722
imp 11723 89
= 1033 1119
imp 2833 1444
imp 11725 11726
imp 11724 11727
all 11728
all 11729
all 11730
all 11731
all 11732
spec 1453 590 2298
spec 11733 583 11734
spec 11693 127 11735
spec 11660 634 11736
spec 11652 17 11737
spec 11643 5 11738
spec 11634 10813 11739
mp 11626 11740 2298
= 11627 1
subst 11416 11195 11204 11311 11309
= 11627 2925
refl 11603
law 11745
subst 11744 634 3965 4012 11746
subst 11742 11319 11204 11334 11747
subst 11742 11204 11195 11743 11748
subst 11742 11195 590 2298 11749
mp 11604 11741 11750
mp 1796 11751 2298
mp 1820 11752 2298
mp 10842 11753 11390
refl 11396
law 11755
subst 11602 11396 17 11754 11756
* 844 1
+ 11411 11758
= 11759 11412
= 1 11405
= 11195 590
imp 9456 9279
imp 6575 9285
imp 11764 89
imp 11765 89
imp 2955 11766
imp 11767 89
imp 11768 89
imp 9463 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
imp 9461 11783
imp 11784 89
imp 11763 11785
imp 11786 89
= 2664 903
imp 11788 89
all 11789
imp 11790 89
imp 11791 1102
= 2919 794
imp 11793 89
all 11794
imp 11795 89
= 6019 1156
imp 6090 1190
imp 11798 89
imp 11799 89
imp 2712 11800
imp 11801 89
imp 11802 89
imp 11797 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 11796 11817
imp 11818 89
imp 11792 11819
imp 11820 89
= 11197 761
* 10897 127
= 11823 112
imp 4786 11824
imp 5978 11825
imp 7006 11826
imp 11822 11827
imp 11821 11828
= 2785 1043
imp 11830 89
all 11831
imp 11832 89
imp 11833 6013
= 2664 894
imp 11835 89
all 11836
imp 11837 89
= 6132 1119
imp 6192 6096
imp 11840 89
imp 11841 89
imp 2833 11842
imp 11843 89
imp 11844 89
imp 11839 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 11838 11859
imp 11860 89
imp 11834 11861
imp 11862 89
+ 903 590
= 11864 794
= 1539 127
imp 5445 11866
imp 5054 11867
imp 7199 11868
imp 11865 11869
imp 11863 11870
all 11871
= 3008 1511
imp 11873 89
all 11874
imp 11875 89
imp 11876 6126
= 2785 1035
imp 11878 89
all 11879
imp 11880 89
= 6271 1148
imp 6331 6198
imp 11883 89
imp 11884 89
imp 3056 11885
imp 11886 89
imp 11887 89
imp 11882 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11881 11902
imp 11903 89
imp 11877 11904
imp 11905 89
+ 1043 761
= 11907 894
imp 7086 3628
imp 6414 11909
imp 1147 11910
imp 11908 11911
imp 11906 11912
all 11913
all 11914
= 3122 1476
imp 11916 89
all 11917
imp 11918 89
imp 11919 6265
= 3008 1156
imp 11921 89
all 11922
imp 11923 89
= 6434 1111
imp 6495 6337
imp 11926 89
imp 11927 89
imp 3170 11928
imp 11929 89
imp 11930 89
imp 11925 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
imp 11924 11945
imp 11946 89
imp 11920 11947
imp 11948 89
imp 999 9281
imp 6575 11950
imp 2955 11951
imp 9463 11952
imp 11949 11953
all 11954
all 11955
all 11956
= 3235 1157
imp 11958 89
all 11959
imp 11960 89
imp 11961 1102
= 3122 1119
imp 11963 89
all 11964
imp 11965 89
= 6594 2554
imp 3281 11114
imp 11968 89
imp 11969 89
imp 11967 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 11966 11984
imp 11985 89
imp 11962 11986
imp 11987 89
imp 6090 1443
imp 2712 11989
imp 11797 11990
imp 11988 11991
all 11992
all 11993
all 11994
all 11995
spec 11733 844 11734
spec 11996 112 11997
spec 11957 435 11998
spec 11915 17 11999
spec 11872 973 12000
spec 11829 1 12001
mp 11787 12002 2298
mp 11762 12003 2298
mp 1796 12004 2298
mp 10868 12005 11387
mp 5389 12006 2298
refl 11399
law 12008
subst 11761 11399 17 12007 12009
subst 11760 17 11399 12010 11593
subst 11601 17 11396 11757 12011
subst 11408 11410 5522 11598 12012
* 1 4036
* 112 435
* 5 12015
* 1 12016
* 435 583
* 112 12018
* 5 12019
* 1 12020
* 5 4079
* 1 12022
* 5 127
* 1 12024
* 127 435
* 5 12026
* 1 12027
* 127 12018
* 5 12029
* 1 12030
* 127 583
* 5 12032
* 1 12033
+ 12031 12034
+ 12028 12035
+ 12025 12036
+ 12023 12037
+ 12021 12038
+ 12017 12039
+ 12014 12040
= 1 11407
+ 12021 12023
+ 12017 12043
+ 12014 12044
+ 12037 12045
* 17 12018
* 5 12047
* 583 590
* 435 12049
* 17 12050
* 5 12051
+ 12052 5531
+ 12048 12053
+ 5528 12054
* 17 127
* 5 12056
* 17 12032
* 5 12058
* 127 12049
* 17 12060
* 5 12061
* 127 590
* 17 12063
* 5 12064
+ 12062 12065
+ 12059 12066
+ 12057 12067
+ 12055 12068
= 12069 1
+ 12023 12036
+ 12021 12071
+ 12017 12072
+ 12014 12073
+ 12025 12074
+ 12065 12054
+ 12062 12076
+ 12059 12077
+ 12057 12078
+ 5528 12079
= 12080 1
+ 12025 12073
+ 12014 12082
+ 5528 12078
+ 12057 12084
+ 12057 1
= 12085 12086
= 12084 1
+ 12025 12072
+ 12017 12089
+ 5528 12077
+ 12059 12091
+ 12059 1
= 12092 12093
= 12091 1
+ 12025 12071
+ 12021 12096
+ 5528 12076
+ 12062 12098
+ 12062 1
= 12099 12100
+ 12065 1
+ 5528 12102
+ 5528 1
+ 12065 12104
= 12103 12105
+ 5550 8
+ 5 5552
= 12107 12108
all 12109
spec 34 12025 2298
spec 12110 12023 12111
spec 12106 12036 12112
refl 12097
law 12114
subst 12101 12096 12038 12113 12115
+ 5528 12100
+ 12062 12104
= 12117 12118
spec 12110 12021 12111
spec 12119 12071 12120
subst 12095 12097 12039 12116 12121
refl 12090
law 12123
subst 12094 12089 12039 12122 12124
+ 5528 12093
+ 12059 12104
= 12126 12127
spec 12110 12017 12111
spec 12128 12072 12129
subst 12088 12090 12040 12125 12130
refl 12083
law 12132
subst 12087 12082 12040 12131 12133
+ 5528 12086
+ 12057 12104
= 12135 12136
spec 12110 12014 12111
spec 12137 12073 12138
subst 12081 12083 12041 12134 12139
+ 12036 12045
+ 12025 12141
+ 12054 12068
+ 5528 12143
= 12144 12104
= 12143 1
+ 12023 12035
+ 12021 12147
+ 12017 12148
+ 12014 12149
+ 12028 12150
+ 12065 12053
+ 12062 12152
+ 12059 12153
+ 12057 12154
+ 12048 12155
= 12156 1
+ 12028 12149
+ 12014 12158
+ 12048 12154
+ 12057 12160
= 12161 12086
= 12160 1
+ 12028 12148
+ 12017 12164
+ 12048 12153
+ 12059 12166
= 12167 12093
= 12166 1
+ 12028 12147
+ 12021 12170
+ 12048 12152
+ 12062 12172
= 12173 12100
+ 12048 12102
+ 12048 1
+ 12065 12176
= 12175 12177
* 112 12049
* 17 12179
+ 12180 8
+ 12180 1
+ 5 12182
= 12181 12183
all 12184
spec 34 12028 2298
spec 12185 12023 12186
spec 12178 12035 12187
refl 12171
law 12189
subst 12174 12170 12071 12188 12190
+ 12048 12100
+ 12062 12176
= 12192 12193
spec 12185 12021 12186
spec 12194 12147 12195
subst 12169 12171 12072 12191 12196
refl 12165
law 12198
subst 12168 12164 12072 12197 12199
+ 12048 12093
+ 12059 12176
= 12201 12202
spec 12185 12017 12186
spec 12203 12148 12204
subst 12163 12165 12073 12200 12205
refl 12159
law 12207
subst 12162 12158 12073 12206 12208
+ 12048 12086
+ 12057 12176
= 12210 12211
spec 12185 12014 12186
spec 12212 12149 12213
subst 12157 12159 12074 12209 12214
+ 12035 12045
+ 12028 12216
+ 12053 12068
+ 12048 12218
= 12219 12176
= 12218 1
+ 12023 12034
+ 12021 12222
+ 12017 12223
+ 12014 12224
+ 12031 12225
+ 12065 5531
+ 12062 12227
+ 12059 12228
+ 12057 12229
+ 12052 12230
= 12231 1
+ 12031 12224
+ 12014 12233
+ 12052 12229
+ 12057 12235
= 12236 12086
= 12235 1
+ 12031 12223
+ 12017 12239
+ 12052 12228
+ 12059 12241
= 12242 12093
= 12241 1
+ 12031 12222
+ 12021 12245
+ 12052 12227
+ 12062 12247
= 12248 12100
+ 12052 12102
+ 12052 1
+ 12065 12251
= 12250 12252
* 590 761
* 583 12254
* 112 12255
* 17 12256
+ 12257 8
+ 12257 1
+ 5 12259
= 12258 12260
all 12261
spec 34 12031 2298
spec 12262 12023 12263
spec 12253 12034 12264
refl 12246
law 12266
subst 12249 12245 12147 12265 12267
+ 12052 12100
+ 12062 12251
= 12269 12270
spec 12262 12021 12263
spec 12271 12222 12272
subst 12244 12246 12148 12268 12273
refl 12240
law 12275
subst 12243 12239 12148 12274 12276
+ 12052 12093
+ 12059 12251
= 12278 12279
spec 12262 12017 12263
spec 12280 12223 12281
subst 12238 12240 12149 12277 12282
refl 12234
law 12284
subst 12237 12233 12149 12283 12285
+ 12052 12086
+ 12057 12251
= 12287 12288
spec 12262 12014 12263
spec 12289 12224 12290
subst 12232 12234 12150 12286 12291
+ 12034 12045
+ 12031 12293
+ 5531 12068
+ 12052 12295
= 12296 12251
= 12295 1
+ 12034 12044
+ 12014 12299
+ 5531 12067
+ 12057 12301
= 12302 12086
= 12301 1
+ 12034 12043
+ 12017 12305
+ 5531 12066
+ 12059 12307
= 12308 12093
= 12307 1
+ 12034 12023
+ 12021 12311
+ 5531 12065
+ 12062 12313
= 12314 12100
+ 5531 1
+ 1 5531
= 12316 12317
spec 15 12034 2298
spec 12318 12023 12319
refl 12312
law 12321
subst 12315 12311 12222 12320 12322
+ 5531 12100
+ 12062 12316
= 12324 12325
* 112 5538
* 17 12327
+ 12328 8
+ 12328 1
+ 5 12330
= 12329 12331
all 12332
spec 34 12034 2298
spec 12333 12021 12334
spec 12326 12023 12335
subst 12310 12312 12223 12323 12336
refl 12306
law 12338
subst 12309 12305 12223 12337 12339
+ 5531 12093
+ 12059 12316
= 12341 12342
spec 12333 12017 12334
spec 12343 12043 12344
subst 12304 12306 12224 12340 12345
refl 12300
law 12347
subst 12303 12299 12224 12346 12348
+ 5531 12086
+ 12057 12316
= 12350 12351
spec 12333 12014 12334
spec 12352 12044 12353
subst 12298 12300 12225 12349 12354
refl 12294
law 12356
subst 12297 12293 12225 12355 12357
+ 12053 1
+ 12052 12316
= 12359 12360
+ 12257 5
+ 12362 1
= 12363 12258
all 12364
spec 23 12031 2298
spec 12365 12034 12366
spec 12361 12045 12367
subst 12221 12294 12226 12358 12368
subst 12221 12226 12150 12292 12369
refl 12217
law 12371
subst 12220 12216 12150 12370 12372
+ 12054 1
+ 12048 12359
= 12374 12375
+ 12180 5
+ 12377 1
= 12378 12181
all 12379
spec 23 12028 2298
spec 12380 12035 12381
spec 12376 12045 12382
subst 12146 12217 12151 12373 12383
subst 12146 12151 12074 12215 12384
refl 12142
law 12386
subst 12145 12141 12074 12385 12387
+ 12055 1
+ 5528 12374
= 12389 12390
+ 5550 5
+ 12392 1
= 12393 12107
all 12394
spec 23 12025 2298
spec 12395 12036 12396
spec 12391 12045 12397
subst 12070 12142 12075 12388 12398
subst 12070 12075 12041 12140 12399
+ 12037 11400
+ 12055 11406
= 12402 12389
= 11406 1
+ 12014 12023
* 3965 12405
+ 12057 12065
* 3448 12407
= 12408 1
+ 12017 12021
+ 12405 12410
+ 12059 12062
+ 12407 12412
= 12413 1
+ 12023 12410
+ 12014 12415
+ 12065 12412
+ 12057 12417
= 12418 12086
= 12417 1
+ 12023 12021
+ 12017 12421
+ 12065 12062
+ 12059 12423
= 12424 12093
+ 1 12065
= 12102 12426
spec 15 12023 2298
spec 12427 12021 12428
refl 12422
law 12430
subst 12425 12421 12043 12429 12431
+ 12065 12093
+ 12059 12102
= 12433 12434
* 435 761
* 112 12436
* 17 12437
+ 12438 8
+ 12438 1
+ 5 12440
= 12439 12441
all 12442
spec 34 12023 2298
spec 12443 12017 12444
spec 12435 12021 12445
subst 12420 12422 12044 12432 12446
refl 12416
law 12448
subst 12419 12415 12044 12447 12449
+ 12407 1
+ 12057 12102
= 12451 12452
* 17 12015
+ 12454 5
+ 12455 1
+ 12454 8
= 12456 12457
all 12458
spec 23 12014 2298
spec 12459 12023 12460
spec 12453 12410 12461
subst 12414 12416 12045 12450 12462
* 51 12405
* 435 12405
+ 12464 12465
* 51 12407
* 583 12407
+ 12467 12468
= 12469 1
+ 12405 12465
+ 12407 12468
= 12472 12451
= 12468 1
* 435 12014
* 435 12023
+ 12475 12476
* 583 12057
* 583 12065
+ 12478 12479
= 12480 1
+ 12017 12476
+ 12059 12479
= 12483 12093
= 12479 1
* 435 12022
* 1 12486
* 583 12064
* 5 12488
= 12489 59
= 12488 1
* 435 4079
* 5 12492
* 583 12063
* 17 12494
= 12495 70
= 12494 1
* 12015 583
* 12032 1
* 127 4096
= 12499 12500
* 5601 1
* 435 59
= 12502 12503
all 12504
spec 86 112 2298
spec 12505 435 12506
spec 12501 583 12507
* 435 112
* 12509 583
* 583 127
* 12511 590
= 12512 3401
spec 4097 112 4098
refl 12510
law 12515
subst 12513 12509 12015 12514 12516
= 1 12512
* 12511 1
* 583 3438
= 12519 12520
spec 5584 112 5585
spec 12521 583 12522
subst 12518 12510 12492 12523 12516
subst 12497 12510 12498 12517 12524
subst 12497 12498 12019 12508 12525
refl 12493
law 12527
subst 12496 12492 12019 12526 12528
* 5594 4079
spec 5598 4079 5599
* 5601 4079
* 3502 12063
* 1 12063
= 12533 12534
refl 12532
law 12536
subst 12535 5601 5594 5606 12537
= 1 12533
spec 5613 4079 5614
subst 12539 12532 12486 12540 12537
subst 12491 12532 12530 12538 12541
subst 12491 12530 12493 12531 12542
subst 12491 12493 12020 12529 12543
refl 12487
law 12545
subst 12490 12486 12020 12544 12546
* 3962 12022
* 3370 1
* 5 4096
= 12549 12550
spec 85 435 4045
spec 12551 12022 12552
* 4092 12022
* 3520 12064
* 1 12064
= 12555 12556
refl 12554
law 12558
subst 12557 4092 3962 4099 12559
= 1 12555
* 3520 1
* 583 59
= 12562 12563
spec 5584 1 5585
spec 12564 12022 12565
subst 12561 12554 12476 12566 12559
subst 12485 12554 12548 12560 12567
subst 12485 12548 12487 12553 12568
subst 12485 12487 12021 12547 12569
refl 12482
law 12571
subst 12484 12476 12021 12570 12572
+ 1 12479
= 12480 12574
= 12478 1
* 435 4036
* 1 12577
* 583 12056
* 5 12579
= 12580 59
= 12579 1
* 5 12509
* 17 12511
= 12584 70
refl 12583
law 12586
subst 12585 12509 12015 12514 12587
* 5594 112
spec 5598 112 5599
* 5601 112
* 3502 127
= 12592 5311
refl 12591
law 12594
subst 12593 5601 5594 5606 12595
= 1 12592
spec 5613 112 5614
subst 12597 12591 12577 12598 12595
subst 12582 12591 12589 12596 12599
subst 12582 12589 12583 12590 12600
subst 12582 12583 12016 12588 12601
refl 12578
law 12603
subst 12581 12577 12016 12602 12604
* 3962 4036
spec 12551 4036 12552
* 4092 4036
* 3520 12056
* 1 12056
= 12609 12610
refl 12608
law 12612
subst 12611 4092 3962 4099 12613
= 1 12609
spec 12564 4036 12565
subst 12615 12608 12475 12616 12613
subst 12576 12608 12606 12614 12617
subst 12576 12606 12578 12607 12618
subst 12576 12578 12017 12605 12619
refl 12477
law 12621
subst 12575 12475 12017 12620 12622
subst 12481 12482 12410 12573 12623
* 583 12086
+ 12478 4096
= 12625 12626
spec 5749 12014 5750
spec 12627 12023 12628
subst 12474 12477 12410 12624 12629
refl 12471
law 12631
subst 12473 12465 12410 12630 12632
+ 1 12468
= 12469 12634
= 12467 1
* 51 12014
* 51 12023
+ 12637 12638
* 51 12057
* 51 12065
+ 12640 12641
= 12642 1
+ 12014 12638
+ 12057 12641
= 12645 12086
spec 56 12023 2298
refl 12644
law 12648
subst 12646 12638 12023 12647 12649
+ 1 12641
= 12642 12651
spec 56 12014 2298
refl 12639
law 12654
subst 12652 12637 12014 12653 12655
subst 12643 12644 12405 12650 12656
* 51 12086
+ 12640 55
= 12658 12659
* 51 8
+ 233 55
= 12661 12662
all 12663
spec 74 51 2298
spec 12664 12014 12665
spec 12660 12023 12666
subst 12636 12639 12405 12657 12667
refl 12466
law 12669
subst 12635 12464 12405 12668 12670
subst 12470 12471 12411 12633 12671
spec 4158 12405 4159
subst 12409 12466 12411 12672 12673
subst 12409 12411 12045 12463 12674
* 3965 11399
* 3448 11405
= 12677 4156
= 11405 1
* 1 3370
+ 64 12680
* 12681 112
* 5789 127
= 12683 1
* 64 112
* 12680 112
+ 12685 12686
* 3364 127
* 5555 127
+ 12688 12689
= 12690 1
+ 12014 12686
+ 12057 12689
= 12693 12086
= 12689 1
* 3370 112
* 1 12696
* 3373 127
* 5 12698
= 12699 59
= 12698 1
* 5 4139
* 590 127
* 17 12703
= 12704 70
spec 3508 112 3509
refl 12702
law 12707
subst 12705 4139 4079 12706 12708
spec 3517 112 3518
subst 12701 12702 12022 12709 12710
refl 12697
law 12712
subst 12700 12696 12022 12711 12713
* 5555 1
* 5 3515
= 12715 12716
spec 85 3370 4045
spec 12717 112 12718
subst 12695 12697 12023 12714 12719
refl 12692
law 12721
subst 12694 12686 12023 12720 12722
+ 1 12689
= 12690 12724
* 3364 1
* 5 70
= 12726 12727
spec 85 5 4045
spec 12728 112 12729
refl 12687
law 12731
subst 12725 12685 12014 12730 12732
subst 12691 12692 12405 12723 12733
* 5789 1
+ 12726 12715
= 12735 12736
+ 3383 5
* 12738 1
+ 3389 59
= 12739 12740
all 12741
spec 80 64 2298
spec 12742 12680 12743
spec 12737 112 12744
subst 12684 12687 12405 12734 12745
= 11405 5311
= 5523 1
* 3371 1
= 5861 1
+ 59 12549
= 5866 1
+ 64 12549
+ 3364 1
= 5870 12754
= 5865 1
* 5 4050
= 5874 1
* 64 583
spec 12728 583 12729
= 5879 3401
= 70 3617
spec 66 5 2298
spec 12762 1 12763
refl 3627
law 12765
subst 12761 59 64 12764 12766
= 1 5879
spec 3395 1 3396
spec 84 583 12769
subst 12768 3627 12757 12770 12766
subst 12758 3627 12759 12767 12771
subst 12758 12759 12680 12760 12772
= 5890 70
spec 3508 1 3509
refl 12550
law 12776
subst 12774 4096 4050 12775 12777
spec 3517 1 3518
subst 12756 12550 12757 12778 12779
subst 12756 12757 12680 12773 12780
refl 12753
law 12782
subst 12755 12549 12680 12781 12783
+ 1 5865
= 5866 12785
refl 12751
law 12787
subst 12786 59 64 12764 12788
subst 12752 12753 12681 12784 12789
* 3374 1
+ 70 3515
= 12791 12792
* 135 1
+ 324 59
= 12794 12795
all 12796
spec 80 5 2298
spec 12797 3370 12798
spec 12793 1 12799
subst 12750 12751 12681 12790 12800
= 5523 64
= 5522 1
= 5522 3617
refl 973
law 12805
subst 12804 844 3448 11307 12806
subst 12803 3595 3371 3616 12807
refl 11398
law 12809
subst 12802 973 3371 12808 12810
subst 12748 12749 12681 12801 12811
subst 12747 11398 12681 12812 12009
subst 12679 12682 12405 12746 12813
refl 12676
law 12815
subst 12678 11399 12405 12814 12816
* 1 11405
= 11406 12818
refl 11400
law 12820
subst 12819 634 3965 4012 12821
subst 12404 12676 12406 12817 12822
subst 12404 12406 12045 12675 12823
refl 12401
law 12825
subst 12403 11400 12045 12824 12826
+ 1 11406
= 11407 12828
= 11404 1
+ 12025 12028
* 3448 12831
+ 5528 12048
* 3450 12833
= 12834 1
+ 12831 12035
+ 12833 1
+ 5528 12176
= 12837 12838
spec 12395 12028 12396
spec 12839 12035 12840
* 51 12831
* 583 12831
+ 12842 12843
* 51 12833
* 590 12833
+ 12845 12846
= 12847 1
+ 12831 12843
+ 12833 12846
= 12850 12837
= 12846 1
+ 12034 12031
spec 12318 12031 12319
* 583 12025
* 583 12028
+ 12855 12856
* 590 5528
* 590 12048
+ 12858 12859
= 12860 1
+ 12034 12856
+ 5531 12859
= 12863 12316
= 12859 1
* 583 12027
* 1 12866
* 590 12047
* 5 12868
= 12869 59
= 12868 1
* 583 12026
* 5 12872
* 590 12018
* 17 12874
= 12875 70
= 12874 1
* 583 435
* 127 12878
* 590 583
* 435 12880
= 12881 4092
spec 3508 435 3509
refl 12879
law 12884
subst 12882 12878 12018 12883 12885
* 12032 435
* 5529 1
* 435 3507
= 12888 12889
all 12564
spec 86 127 2298
spec 12891 583 12892
spec 12890 435 12893
* 12511 435
* 5811 583
= 12896 4050
spec 3508 127 3509
refl 12895
law 12899
subst 12897 12511 12032 12898 12900
= 1 12896
* 5811 1
* 590 4092
= 12903 12904
spec 3537 127 3538
spec 12905 435 12906
subst 12902 12895 12872 12907 12900
subst 12877 12895 12887 12901 12908
subst 12877 12887 12879 12894 12909
subst 12877 12879 12029 12886 12910
refl 12873
law 12912
subst 12876 12872 12029 12911 12913
* 3370 12026
spec 3517 12026 3518
* 3520 12026
* 3522 12018
* 1 12018
= 12918 12919
refl 12917
law 12921
subst 12920 3520 3370 3525 12922
= 1 12918
spec 3532 12026 3539
subst 12924 12917 12866 12925 12922
subst 12871 12917 12915 12923 12926
subst 12871 12915 12873 12916 12927
subst 12871 12873 12030 12914 12928
refl 12867
law 12930
subst 12870 12866 12030 12929 12931
* 4050 12027
* 5637 1
* 5 3507
= 12934 12935
spec 85 583 4045
spec 12936 12027 12937
* 4096 12027
* 5580 12047
* 1 12047
= 12940 12941
refl 12939
law 12943
subst 12942 4096 4050 12775 12944
= 1 12940
spec 3537 1 3538
spec 5583 12027 12947
subst 12946 12939 12856 12948 12944
subst 12865 12939 12933 12945 12949
subst 12865 12933 12867 12938 12950
subst 12865 12867 12031 12932 12951
refl 12862
law 12953
subst 12864 12856 12031 12952 12954
+ 1 12859
= 12860 12956
= 12858 1
* 583 12024
* 1 12959
* 590 4023
* 5 12961
= 12962 59
= 12961 1
* 5 12511
= 5812 70
refl 12965
law 12967
subst 12966 12511 12032 12898 12968
* 3370 127
spec 3517 127 3518
* 3520 127
* 3522 435
= 12973 3962
refl 12972
law 12975
subst 12974 3520 3370 3525 12976
= 1 12973
spec 3532 127 3539
subst 12978 12972 12959 12979 12976
subst 12964 12972 12970 12977 12980
subst 12964 12970 12965 12971 12981
subst 12964 12965 12033 12969 12982
refl 12960
law 12984
subst 12963 12959 12033 12983 12985
* 4050 12024
spec 12936 12024 12937
* 4096 12024
* 5580 4023
= 12990 4024
refl 12989
law 12992
subst 12991 4096 4050 12775 12993
= 1 12990
spec 5583 12024 12947
subst 12995 12989 12855 12996 12993
subst 12958 12989 12987 12994 12997
subst 12958 12987 12960 12988 12998
subst 12958 12960 12034 12986 12999
refl 12857
law 13001
subst 12957 12855 12034 13000 13002
subst 12861 12862 12853 12955 13003
* 590 12104
+ 12858 3507
= 13005 13006
* 761 8
+ 3533 5630
= 13008 13009
all 13010
spec 74 583 2298
spec 13011 12025 13012
spec 13007 12028 13013
subst 12852 12857 12853 13004 13014
subst 12852 12853 12035 12854 13015
refl 12849
law 13017
subst 12851 12843 12035 13016 13018
+ 1 12846
= 12847 13020
= 12845 1
* 51 12025
* 51 12028
+ 13023 13024
* 51 5528
* 51 12048
+ 13026 13027
= 13028 1
+ 12025 13024
+ 5528 13027
= 13031 12104
spec 56 12028 2298
refl 13030
law 13034
subst 13032 13024 12028 13033 13035
+ 1 13027
= 13028 13037
spec 56 12025 2298
refl 13025
law 13040
subst 13038 13023 12025 13039 13041
subst 13029 13030 12831 13036 13042
* 51 12104
+ 13026 55
= 13044 13045
spec 12664 12025 12665
spec 13046 12028 13047
subst 13022 13025 12831 13043 13048
refl 12844
law 13050
subst 13021 12842 12831 13049 13051
subst 12848 12849 12836 13019 13052
spec 3557 12831 3564
subst 12835 12844 12836 13053 13054
subst 12835 12836 12037 12841 13055
* 3448 11396
* 3450 11403
= 13058 3555
= 11403 1
* 1 5594
+ 64 13061
* 13062 127
* 3367 435
= 13064 1
* 64 127
* 13061 127
+ 13066 13067
* 3366 435
+ 5794 13069
= 13070 1
+ 12025 13067
+ 5528 13069
= 13073 12104
= 13069 1
* 5594 127
* 1 13076
* 3365 435
* 5 13078
= 13079 59
= 13078 1
* 435 127
* 5 13082
* 17 12878
= 13084 70
spec 4097 127 4098
refl 13083
law 13087
subst 13085 13082 12026 13086 13088
spec 5598 127 5599
subst 13081 13083 12027 13089 13090
refl 13077
law 13092
subst 13080 13076 12027 13091 13093
* 3366 1
* 5 5596
= 13095 13096
spec 85 5594 4045
spec 13097 127 13098
subst 13075 13077 12028 13094 13099
refl 13072
law 13101
subst 13074 13067 12028 13100 13102
+ 1 13069
= 13070 13104
spec 12728 127 12729
refl 13068
law 13107
subst 13105 13066 12025 13106 13108
subst 13071 13072 12831 13103 13109
* 3367 1
+ 12726 13095
= 13111 13112
spec 12742 13061 12743
spec 13113 127 13114
subst 13065 13068 12831 13110 13115
= 11403 3962
= 11402 1
* 5 3963
= 3372 1
* 5 3962
+ 59 13121
= 3378 1
+ 64 13121
= 3382 12754
= 3377 1
* 64 435
spec 12728 435 12729
= 3399 4050
refl 1539
law 13130
subst 13129 59 64 12764 13131
= 1 3399
spec 84 435 12769
subst 13133 1539 13121 13134 13131
subst 13126 1539 13127 13132 13135
subst 13126 13127 13061 13128 13136
refl 13124
law 13138
subst 13125 13121 13061 13137 13139
+ 1 3377
= 3378 13141
refl 13122
law 13143
subst 13142 59 64 12764 13144
subst 13123 13124 13062 13140 13145
spec 3469 1 3470
spec 72 3962 13147
subst 13120 13122 13062 13146 13148
= 11402 70
= 973 1
* 3965 1
= 3595 1
+ 55 4092
= 3598 1
+ 1 4092
= 3602 8
refl 13156
law 13158
subst 13157 4092 3962 4099 13159
+ 1 3520
= 3598 13161
spec 56 1 2298
refl 13154
law 13164
subst 13162 55 1 13163 13165
subst 13155 13156 3963 13160 13166
spec 4158 1 4159
subst 13153 13154 3963 13167 13168
= 973 64
refl 10813
law 13171
subst 13170 634 3965 4012 13172
subst 13151 13152 3963 13169 13173
refl 11395
law 13175
subst 13150 10813 3963 13174 13176
subst 13118 13119 13062 13149 13177
subst 13117 11395 13062 13178 11756
subst 13060 13063 12831 13116 13179
refl 13057
law 13181
subst 13059 11396 12831 13180 13182
* 1 11403
= 11404 13184
refl 11397
law 13186
subst 13185 844 3448 11307 13187
subst 12830 13057 12832 13183 13188
subst 12830 12832 12037 13056 13189
refl 11401
law 13191
subst 12829 11397 12037 13190 13192
subst 11408 12401 12046 12827 13193
subst 11408 12046 12041 12400 13194
subst 12042 11401 12041 13195 13192
* 5 12018
* 1 13197
+ 13198 12680
+ 13061 13199
+ 64 13200
+ 112 127
* 13201 13202
* 17 12049
* 5 13204
+ 13205 5555
+ 3366 13206
+ 3364 13207
+ 127 435
* 13208 13209
= 13210 1
+ 12014 12025
+ 13212 12073
+ 12057 5528
+ 13214 12078
= 13215 1
+ 13214 1
= 13217 12136
spec 12459 12025 12460
spec 13218 12073 13219
subst 13216 12083 12041 12134 13220
* 64 13202
* 13200 13202
+ 13222 13223
* 3364 13209
* 13207 13209
+ 13225 13226
= 13227 1
+ 13212 13223
+ 13214 13226
= 13230 13217
= 13226 1
+ 12017 12028
+ 13233 12148
+ 12059 12048
+ 13235 12153
= 13236 1
+ 13235 1
= 13238 12202
* 112 5529
* 17 13240
+ 13241 5
+ 13242 1
+ 13241 8
= 13243 13244
all 13245
spec 23 12017 2298
spec 13246 12028 13247
spec 13239 12148 13248
subst 13237 12165 12073 12200 13249
* 13061 13202
* 13199 13202
+ 13251 13252
* 3366 13209
* 13206 13209
+ 13254 13255
= 13256 1
+ 13233 13252
+ 13235 13255
= 13259 13238
= 13255 1
+ 12021 12031
+ 13262 12222
+ 12062 12052
+ 13264 12227
= 13265 1
+ 13264 1
= 13267 12270
* 435 12254
* 112 13269
* 17 13270
+ 13271 5
+ 13272 1
+ 13271 8
= 13273 13274
all 13275
spec 23 12021 2298
spec 13276 12031 13277
spec 13268 12222 13278
subst 13266 12246 12148 12268 13279
* 13198 13202
* 12680 13202
+ 13281 13282
* 13205 13209
* 5555 13209
+ 13284 13285
= 13286 1
+ 13262 13282
+ 13264 13285
= 13289 13267
= 13285 1
* 12680 127
+ 12686 13292
+ 12689 5795
= 13294 1
+ 12023 13292
+ 12065 5795
= 13297 12102
= 5795 1
* 1 12970
= 5806 59
= 5805 1
subst 13302 12965 12033 12969 12971
refl 13300
law 13304
subst 13301 12970 12033 13303 13305
spec 12717 127 12718
subst 13299 13300 12034 13306 13307
refl 13296
law 13309
subst 13298 13292 12034 13308 13310
+ 1 5795
= 13294 13312
refl 13293
law 13314
subst 13313 12686 12023 12720 13315
subst 13295 13296 12222 13311 13316
* 5555 128
+ 12689 12715
= 13318 13319
* 5558 8
* 5558 5
+ 13322 5829
= 13321 13323
all 13324
spec 74 12680 2298
spec 13325 112 13326
spec 13320 127 13327
subst 13291 13293 12222 13317 13328
refl 13288
law 13330
subst 13290 13282 12222 13329 13331
+ 1 13285
= 13286 13333
= 13284 1
* 13198 112
* 13198 127
+ 13336 13337
* 13205 127
* 13205 435
+ 13339 13340
= 13341 1
+ 12021 13337
+ 12062 13340
= 13344 12100
= 13340 1
* 13197 127
* 1 13347
* 13204 435
* 5 13349
= 13350 59
= 13349 1
* 12018 127
* 5 13353
* 12049 435
* 17 13355
= 13356 70
= 13355 1
* 435 12032
* 583 5529
= 13360 1
* 12026 583
* 12018 1
* 435 4096
= 13363 13364
spec 12891 435 12892
spec 13365 583 13366
* 13082 583
* 12878 590
= 13369 3401
refl 13368
law 13371
subst 13370 13082 12026 13086 13372
= 1 13369
* 12878 1
* 583 4092
= 13375 13376
spec 5584 127 5585
spec 13377 583 13378
subst 13374 13368 13359 13379 13372
subst 13361 13368 13362 13373 13380
subst 13361 13362 12029 13367 13381
* 435 12511
* 583 5811
= 13384 4096
refl 13383
law 13386
subst 13385 12511 12032 12898 13387
* 12049 1
* 583 3507
= 13389 13390
spec 5584 583 5585
spec 13391 127 13392
subst 13358 13383 13359 13388 13393
subst 13358 13359 12029 13382 13394
refl 13354
law 13396
subst 13357 13353 12029 13395 13397
* 13204 1
* 17 13389
= 13399 13400
spec 3395 12018 3396
spec 13401 127 13402
subst 13352 13354 12030 13398 13403
refl 13348
law 13405
subst 13351 13347 12030 13404 13406
* 13205 1
* 5 13399
= 13408 13409
spec 85 13197 4045
spec 13410 127 13411
subst 13346 13348 12031 13407 13412
refl 13343
law 13414
subst 13345 13337 12031 13413 13415
+ 1 13340
= 13341 13417
= 13339 1
* 13197 112
* 1 13420
* 13204 127
* 5 13422
= 13423 59
= 13422 1
* 12018 112
* 5 13426
* 12049 127
* 17 13428
= 13429 70
= 13428 1
* 435 4139
* 583 12703
= 13433 4096
refl 13432
law 13435
subst 13434 4139 4079 12706 13436
spec 13391 112 13392
subst 13431 13432 12492 13437 13438
subst 13431 12492 12019 12526 13439
refl 13427
law 13441
subst 13430 13426 12019 13440 13442
spec 13401 112 13402
subst 13425 13427 12020 13443 13444
refl 13421
law 13446
subst 13424 13420 12020 13445 13447
spec 13410 112 13411
subst 13419 13421 12021 13448 13449
refl 13338
law 13451
subst 13418 13336 12021 13450 13452
subst 13342 13343 13262 13416 13453
* 13205 128
+ 13339 13408
= 13455 13456
* 112 12254
* 17 13458
* 13459 8
* 13459 5
* 13459 1
+ 13461 13462
= 13460 13463
all 13464
spec 74 13198 2298
spec 13465 112 13466
spec 13457 127 13467
subst 13335 13338 13262 13454 13468
refl 13283
law 13470
subst 13334 13281 13262 13469 13471
subst 13287 13288 13263 13332 13472
* 13206 1
+ 13408 12715
= 13474 13475
+ 13459 5
* 13477 1
+ 13462 59
= 13478 13479
all 13480
spec 80 13198 2298
spec 13481 12680 13482
spec 13476 13202 13483
subst 13261 13283 13263 13473 13484
subst 13261 13263 12148 13280 13485
refl 13258
law 13487
subst 13260 13252 12148 13486 13488
+ 1 13255
= 13256 13490
= 13254 1
* 13061 112
+ 13493 13067
* 3366 127
+ 13495 13069
= 13496 1
+ 12017 13067
+ 12059 13069
= 13499 12093
refl 13498
law 13501
subst 13500 13067 12028 13100 13502
= 13496 13104
= 13495 1
* 1 12589
* 3365 127
* 5 13507
= 13508 59
= 13507 1
subst 13510 12583 12016 12588 12590
refl 13506
law 13512
subst 13509 12589 12016 13511 13513
spec 13097 112 13098
subst 13505 13506 12017 13514 13515
refl 13494
law 13517
subst 13504 13493 12017 13516 13518
subst 13497 13498 13233 13503 13519
* 3366 128
+ 13495 13095
= 13521 13522
* 7575 8
* 7575 5
* 7575 1
+ 13525 13526
= 13524 13527
all 13528
spec 74 13061 2298
spec 13529 112 13530
spec 13523 127 13531
subst 13492 13494 13233 13520 13532
refl 13253
law 13534
subst 13491 13251 13233 13533 13535
subst 13257 13258 13234 13489 13536
* 13207 1
+ 13095 13474
= 13538 13539
+ 7575 5
* 13541 1
+ 13526 59
= 13542 13543
all 13544
spec 80 13061 2298
spec 13545 13199 13546
spec 13540 13202 13547
subst 13232 13253 13234 13537 13548
subst 13232 13234 12073 13250 13549
refl 13229
law 13551
subst 13231 13223 12073 13550 13552
+ 1 13226
= 13227 13554
= 13225 1
+ 12685 13066
+ 12688 5794
= 13558 1
+ 12014 13066
+ 12057 5794
= 13561 12086
refl 13560
law 13563
subst 13562 13066 12025 13106 13564
+ 1 5794
= 13558 13566
refl 13557
law 13568
subst 13567 12685 12014 12730 13569
subst 13559 13560 13212 13565 13570
* 3364 128
+ 12688 12726
= 13572 13573
* 3383 8
* 3383 5
+ 13576 3389
= 13575 13577
all 13578
spec 74 64 2298
spec 13579 112 13580
spec 13574 127 13581
subst 13556 13557 13212 13571 13582
refl 13224
law 13584
subst 13555 13222 13212 13583 13585
subst 13228 13229 13213 13553 13586
* 13208 1
+ 12726 13538
= 13588 13589
spec 12742 13200 12743
spec 13590 13202 13591
subst 13211 13224 13213 13587 13592
subst 13211 13213 12041 13221 13593
* 13201 892
* 13208 1686
= 13596 13588
= 2308 6974
spec 15 127 2298
spec 13598 112 13599
refl 13595
law 13601
subst 13597 892 13202 13600 13602
* 1 1686
= 11393 13604
= 11392 1
* 3371 3963
* 3374 3371
= 13608 1
+ 13062 13199
+ 3367 1
+ 3366 1
+ 3364 13612
= 13611 13613
+ 12738 1
+ 3383 8
= 13615 13616
all 13617
spec 23 64 2298
spec 13618 13061 13619
spec 13614 13199 13620
* 3370 3963
+ 13119 13622
* 3373 3371
+ 3372 13624
= 13625 1
+ 13062 13622
+ 3367 13624
= 13628 13611
= 13624 1
+ 12680 13198
+ 5555 1
+ 1 5555
= 13632 13633
spec 15 12680 2298
spec 13634 13198 13635
* 3370 3962
+ 12549 13637
* 3373 3370
+ 5865 13639
= 13640 1
+ 12680 13637
+ 5555 13639
= 13643 13632
= 13639 1
* 5 12919
* 5 12049
* 17 13647
= 13648 1
* 64 12018
spec 12728 12018 12729
* 59 12018
* 69 12049
* 1 12049
= 13653 13654
refl 13652
law 13656
subst 13655 59 64 12764 13657
= 1 13653
spec 84 12018 12769
subst 13659 13652 13646 13660 13657
subst 13649 13652 13650 13658 13661
subst 13649 13650 13198 13651 13662
* 583 3962
* 5 13664
* 590 3370
* 17 13666
= 13667 70
= 13666 1
* 1 12878
* 5 12880
= 13671 59
refl 13670
law 13673
subst 13672 12878 12018 12883 13674
* 4050 435
spec 12936 435 12937
* 4096 435
* 5580 583
= 13679 4050
refl 13678
law 13681
subst 13680 4096 4050 12775 13682
= 1 13679
spec 5583 435 12947
subst 13684 13678 13664 13685 13682
subst 13669 13678 13676 13683 13686
subst 13669 13676 13670 13677 13687
subst 13669 13670 12919 13675 13688
refl 13665
law 13690
subst 13668 13664 12919 13689 13691
spec 3517 3962 3518
subst 13645 13665 13646 13692 13693
subst 13645 13646 13198 13663 13694
refl 13642
law 13696
subst 13644 13637 13198 13695 13697
+ 1 13639
= 13640 13699
refl 13638
law 13701
subst 13700 12549 12680 12781 13702
subst 13641 13642 13631 13698 13703
* 3373 8
+ 5865 3515
= 13705 13706
* 5557 8
* 5557 5
+ 13709 5820
= 13708 13710
all 13711
spec 74 3370 2298
spec 13712 1 13713
spec 13707 3962 13714
subst 13630 13638 13631 13704 13715
subst 13630 13631 13199 13636 13716
refl 13627
law 13718
subst 13629 13622 13199 13717 13719
+ 1 13624
= 13625 13721
refl 13623
law 13723
subst 13722 13119 13062 13149 13724
subst 13626 13627 13610 13720 13725
spec 12793 3963 12799
subst 13609 13623 13610 13726 13727
subst 13609 13610 13201 13621 13728
* 3371 10813
* 3374 973
= 13731 12791
refl 13730
law 13733
subst 13732 10813 3963 13174 13734
* 1 973
= 11392 13736
refl 10814
law 13738
subst 13737 973 3371 12808 13739
subst 13606 13730 13607 13735 13740
subst 13606 13607 13201 13729 13741
refl 10815
law 13743
subst 13605 10814 13201 13742 13744
subst 11394 13595 13203 13603 13745
subst 11394 13203 12041 13594 13746
subst 11394 12041 11401 13196 13747
subst 11394 11401 5522 12013 13748
mp 10816 11391 13749
mp 10812 2298 13750
intro 13751
gen 13752
mp 5391 5392 13753
intro 13754
dne 13755
mp 10780 2298 13756
intro 13757
gen 13758
mp 5391 5392 13759
intro 13760
dne 13761
mp 10746 2298 13762
intro 13763
gen 13764
mp 5391 5392 13765
intro 13766
dne 13767
intro 13768
intro 13769
intro 13770
gen 13771
gen 13772
gen 13773
gen 13774
gen 13775
mp 1724 10721 13776
intro 13777
mp 1211 2298 2298
intro 13779
intro 13780
mp 1213 2298 13781
intro 13782
dne 13783
spec 1106 112 2298
mp 1034 13785 2298
intro 13786
mp 1108 13784 13787
= 10348 112
= 10349 127
* 8062 590
= 13791 435
* 13082 761
= 13793 583
* 12878 794
= 13795 1
= 1 590
= 2664 1122
imp 13798 89
all 13799
imp 13800 89
+ 1127 794
= 17 13802
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
imp 13801 13807
imp 13808 89
imp 13809 89
imp 1118 13810
imp 13811 89
imp 13812 89
imp 247 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
= 2785 2722
imp 13822 89
all 13823
imp 13824 89
+ 2727 894
= 17 13826
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
imp 13825 13831
imp 13832 89
imp 13833 89
imp 2719 13834
imp 13835 89
imp 13836 89
imp 247 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
= 736 2722
imp 13846 89
all 13847
imp 13848 89
+ 2727 112
= 17 13850
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
imp 13849 13855
imp 13856 89
imp 13857 89
imp 2719 13858
imp 13859 89
imp 13860 89
imp 247 13861
imp 13862 89
imp 13863 89
all 13864
imp 13865 89
imp 13866 89
all 13867
imp 13868 89
= 590 1
imp 13869 13870
imp 13845 13871
= 736 2687
imp 13873 89
all 13874
imp 13875 89
+ 2692 112
= 17 13877
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
imp 13876 13882
imp 13883 89
imp 13884 89
imp 2684 13885
imp 13886 89
imp 13887 89
imp 247 13888
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
imp 13896 104
imp 2857 13897
all 13898
spec 1441 894 2298
spec 13899 583 13900
spec 13872 17 13901
mp 13821 13902 2298
mp 1147 13903 2298
refl 583
law 13905
subst 13797 583 17 13904 13906
* 3962 794
= 13908 112
= 1 583
= 2919 1159
imp 13911 89
all 13912
imp 13913 89
+ 1164 761
= 17 13915
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
imp 13914 13920
imp 13921 89
imp 13922 89
imp 1155 13923
imp 13924 89
imp 13925 89
imp 247 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
= 736 1122
imp 13935 89
all 13936
imp 13937 89
+ 1127 112
= 17 13939
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
imp 13938 13944
imp 13945 89
imp 13946 89
imp 1118 13947
imp 13948 89
imp 13949 89
imp 247 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
= 583 1
imp 13958 13959
imp 13821 13960
imp 13869 104
imp 2747 13962
all 13963
spec 1441 794 2298
spec 13964 435 13965
spec 13961 5 13966
mp 13934 13967 2298
mp 1184 13968 2298
refl 435
law 13970
subst 13910 435 5 13969 13971
* 70 794
= 13973 112
= 1 435
= 1097 1513
imp 13976 89
all 13977
imp 13978 89
+ 1518 590
= 17 13980
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
imp 13979 13985
imp 13986 89
imp 13987 89
imp 1510 13988
imp 13989 89
imp 13990 89
imp 247 13991
imp 13992 89
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
= 2919 1478
imp 14000 89
all 14001
imp 14002 89
+ 1483 761
= 17 14004
imp 14005 89
all 14006
imp 14007 89
imp 14008 89
imp 14003 14009
imp 14010 89
imp 14011 89
imp 1475 14012
imp 14013 89
imp 14014 89
imp 247 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 7086 2619
imp 14023 14024
imp 7030 104
imp 1184 14026
all 14027
spec 1441 590 2298
spec 14028 127 14029
spec 14025 1 14030
mp 13999 14031 2298
= 633 4735
imp 14033 89
all 14034
imp 14035 89
+ 4740 127
= 17 14037
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
imp 14036 14042
imp 14043 89
imp 14044 89
imp 4734 14045
imp 14046 89
imp 14047 89
imp 247 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
+ 794 590
= 1109 14057
= 5271 5756
= 127 761
imp 14059 14060
= 6974 13
= 435 5
imp 14062 14063
all 14064
spec 46 112 2298
spec 14065 590 14066
spec 14061 794 14067
+ 894 127
= 14069 1
+ 894 761
= 1 14071
refl 14057
law 14073
subst 14072 14057 894 2298 14074
subst 14070 894 14057 14075 2298
mp 14058 14068 14076
subst 14056 112 590 14077 2298
mp 5445 14032 14078
refl 127
law 14080
subst 13975 127 1 14079 14081
subst 13974 1 127 14082 2298
subst 13909 5 435 13972 14083
subst 13796 17 583 13907 14084
intro 14085
mp 1186 2298 2298
intro 14087
intro 14088
mp 1188 2298 14089
intro 14090
dne 14091
mp 1186 14086 14092
intro 14093
mp 999 2298 2298
intro 14095
intro 14096
mp 1188 2298 14097
intro 14098
dne 14099
mp 999 14094 14100
intro 14101
mp 1189 2298 2298
intro 14103
intro 14104
mp 1191 2298 14105
intro 14106
dne 14107
mp 1189 14102 14108
intro 14109
mp 1184 2298 2298
intro 14111
intro 14112
mp 1191 2298 14113
intro 14114
dne 14115
mp 1184 14110 14116
intro 14117
mp 1192 2298 2298
intro 14119
intro 14120
mp 1194 2298 14121
intro 14122
dne 14123
mp 1192 14118 14124
intro 14125
mp 1147 2298 2298
intro 14127
intro 14128
mp 1194 2298 14129
intro 14130
dne 14131
mp 1147 14126 14132
intro 14133
mp 1195 2298 2298
intro 14135
intro 14136
mp 1197 2298 14137
intro 14138
dne 14139
mp 1195 14134 14140
intro 14141
mp 1110 2298 2298
intro 14143
intro 14144
mp 1197 2298 14145
intro 14146
dne 14147
mp 1110 14142 14148
intro 14149
mp 1198 14150 2298
mp 13794 2298 14151
intro 14152
gen 14153
mp 1200 2298 14154
intro 14155
dne 14156
mp 13792 2298 14157
intro 14158
gen 14159
mp 1203 2298 14160
intro 14161
dne 14162
mp 13790 2298 14163
intro 14164
gen 14165
mp 1206 2298 14166
intro 14167
dne 14168
mp 13789 2298 14169
intro 14170
gen 14171
mp 1209 13788 14172
intro 14173
dne 14174
intro 14175
intro 14176
intro 14177
intro 14178
intro 14179
gen 14180
gen 14181
gen 14182
gen 14183
gen 14184
gen 14185
gen 14186
mp 1454 13778 14187
intro 14188
= 633 10630
imp 14190 89
all 14191
imp 14192 89
+ 10635 127
= 17 14194
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
imp 14193 14199
imp 14200 89
imp 14201 89
imp 10628 14202
imp 14203 89
imp 14204 89
imp 247 14205
imp 14206 89
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
imp 10655 104
imp 14213 14214
all 14215
all 14216
imp 1441 14217
all 14218
imp 1341 104
imp 1282 14220
all 14221
all 14222
ind 1441
spec 1343 5 2298
mp 1282 14225 2298
subst 8088 51 1 10616 14226
intro 14227
intro 14228
gen 14229
gen 14230
mp 14223 14224 14231
= 17 374
imp 14233 89
imp 999 14234
imp 14235 89
imp 14236 89
all 14237
= 169 903
imp 14239 89
all 14240
imp 14241 89
imp 14242 286
all 14243
all 14244
* 4983 5
s 14246
= 736 14247
imp 14248 89
all 14249
imp 14250 89
* 1 14247
+ 14252 112
= 17 14253
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
imp 14251 14258
imp 14259 89
imp 14260 89
imp 14245 14261
imp 14262 89
imp 14263 89
imp 247 14264
imp 14265 89
imp 14266 89
all 14267
imp 14268 89
imp 14269 89
all 14270
imp 14271 89
= 5 642
imp 14273 89
imp 5474 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
imp 14272 14279
spec 1412 17 2298
spec 14280 5 14281
mp 14213 14282 2298
= 17 642
imp 14284 89
imp 5474 14285
imp 14286 89
imp 14287 89
all 14288
= 633 14247
imp 14290 89
all 14291
imp 14292 89
+ 14252 127
= 17 14294
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
imp 14293 14299
imp 14300 89
imp 14301 89
imp 14245 14302
imp 14303 89
imp 14304 89
imp 247 14305
imp 14306 89
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
= 169 1043
imp 14314 89
all 14315
imp 14316 89
imp 14317 286
all 14318
all 14319
* 5115 5
s 14321
= 736 14322
imp 14323 89
all 14324
imp 14325 89
* 1 14322
+ 14327 112
= 17 14328
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
imp 14326 14333
imp 14334 89
imp 14335 89
imp 14320 14336
imp 14337 89
imp 14338 89
imp 247 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
= 5 10813
imp 14348 89
imp 5389 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 14347 14354
spec 1412 112 2298
spec 14355 5 14356
mp 14313 14357 2298
= 2620 1
mp 14284 2298 2298
intro 14360
intro 14361
mp 14286 2298 14362
intro 14363
dne 14364
subst 9220 17 642 14365 9222
= 2620 10813
imp 5389 8088
imp 930 14368
imp 4786 104
imp 1820 14370
all 14371
spec 14372 5 2298
spec 14369 1 14373
= 112 639
imp 14375 89
imp 965 14376
mp 965 2298 2298
intro 14378
intro 14379
mp 14377 2298 14380
intro 14381
dne 14382
mp 965 14374 14383
mp 5474 2298 2298
intro 14385
intro 14386
mp 14286 2298 14387
intro 14388
dne 14389
mp 5474 14384 14390
refl 639
law 14392
subst 14367 5 1 14391 14393
subst 14359 642 17 14366 14394
mp 14375 2298 2298
intro 14396
intro 14397
mp 14377 2298 14398
intro 14399
dne 14400
subst 10347 639 17 14395 14401
mp 9205 2298 14402
intro 14403
gen 14404
mp 14289 14358 14405
intro 14406
dne 14407
mp 37 2298 14408
intro 14409
gen 14410
mp 14238 14283 14411
intro 14412
dne 14413
intro 14414
intro 14415
gen 14416
gen 14417
intro 14418
gen 14419
mp 14219 14232 14420
mp 1442 14189 14421
intro 14422
imp 14238 89
= 112 642
imp 14425 89
imp 5474 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
s 2620
= 7 14432
imp 14433 89
all 14434
imp 14435 89
* 1 14432
+ 14437 5
= 112 14438
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
imp 14436 14443
imp 14444 89
imp 14445 89
all 14446
= 435 259
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
imp 257 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
all 14457
spec 406 5 2298
spec 14458 1 14459
spec 404 112 14460
= 127 10813
imp 14462 89
imp 5389 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
spec 14466 1 2298
= 127 240
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
imp 238 14474
imp 14475 89
= 583 259
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 257 14481
imp 14482 89
= 583 278
imp 14484 89
all 14485
imp 14486 89
imp 14487 89
imp 276 14488
imp 14489 89
imp 14483 14490
imp 969 14491
all 14492
all 14493
= 169 974
imp 14495 89
all 14496
imp 14497 89
+ 979 17
= 127 14499
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
imp 14498 14504
imp 14505 89
imp 14506 89
imp 14494 14507
imp 14508 89
imp 14509 89
imp 14476 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
spec 5472 17 2298
s 3599
= 232 14517
imp 14518 89
all 14519
imp 14520 89
* 1 14517
+ 14522 51
= 112 14523
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
imp 14521 14528
imp 14529 89
* 270 127
s 14531
= 269 14532
imp 14533 89
all 14534
imp 14535 89
* 1 14532
+ 14537 267
= 435 14538
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
imp 14536 14543
imp 14544 89
imp 818 14545
imp 1372 14546
all 14547
all 14548
imp 14549 14446
imp 14550 89
imp 14551 89
imp 14530 14552
imp 14553 89
spec 14513 5 2298
mp 14530 2298 2298
= 7 455
imp 14557 89
all 14558
imp 14559 89
* 1 455
+ 14561 5
= 583 14562
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
imp 14560 14567
imp 14568 89
+ 4735 1
* 8250 435
s 14571
= 14570 14572
imp 14573 89
all 14574
imp 14575 89
* 1 14572
+ 14577 2161
= 583 14578
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
imp 14576 14583
imp 14584 89
imp 14569 14585
imp 9036 14586
* 270 583
s 14588
= 269 14589
imp 14590 89
all 14591
imp 14592 89
* 1 14589
+ 14594 267
= 590 14595
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
imp 14593 14600
imp 14601 89
imp 599 14602
imp 14317 14603
all 14604
spec 14605 5 2298
spec 14587 1 14606
= 2925 938
imp 14608 89
all 14609
imp 14610 89
= 2670 5
imp 14612 89
all 14613
imp 14614 89
= 736 5
imp 14616 89
all 14617
imp 14618 89
imp 14615 14619
imp 9003 14620
imp 108 9214
imp 8490 14622
all 14623
spec 125 6 2298
spec 14624 583 14625
spec 14621 844 14626
mp 1372 14627 2298
spec 102 583 2298
mp 14611 14628 14629
mp 10625 14607 14630
mp 818 14631 2298
intro 14632
intro 14633
gen 14634
gen 14635
mp 14549 2298 14636
mp 14445 14637 2298
intro 14638
mp 14551 14556 14639
intro 14640
mp 14554 14555 14641
intro 14642
mp 14515 14516 14643
intro 14644
mp 5474 2298 14645
+ 1377 1
* 1643 17
s 14648
= 14647 14649
imp 14650 89
all 14651
imp 14652 89
* 1 14649
+ 14654 1376
= 112 14655
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
imp 14653 14660
imp 14661 89
= 633 14649
imp 14663 89
all 14664
imp 14665 89
+ 14654 127
= 112 14667
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
imp 14666 14672
imp 14673 89
* 4983 112
s 14675
= 902 14676
imp 14677 89
all 14678
imp 14679 89
* 1 14676
+ 14681 435
= 127 14682
imp 14683 89
all 14684
imp 14685 89
imp 14686 89
imp 14680 14687
imp 14688 89
= 7 14676
imp 14690 89
all 14691
imp 14692 89
+ 14681 5
= 127 14694
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
imp 14693 14699
imp 14700 89
imp 14701 10347
imp 14689 14702
* 5115 127
s 14704
= 169 14705
imp 14706 89
all 14707
imp 14708 89
* 1 14705
+ 14710 17
= 435 14711
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
imp 14709 14716
imp 14717 89
= 7 14705
imp 14719 89
all 14720
imp 14721 89
+ 14710 5
= 435 14723
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
imp 14722 14728
imp 14729 89
imp 14730 104
imp 14718 14731
all 14732
= 169 455
imp 14734 89
all 14735
imp 14736 89
+ 14561 17
= 583 14738
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
imp 14737 14743
imp 14744 89
imp 14569 104
imp 14745 14746
all 14747
all 14748
= 590 533
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
imp 531 14754
imp 14755 89
= 590 688
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 687 14761
imp 14762 89
imp 14763 104
imp 14756 14764
all 14765
all 14766
all 14767
spec 701 17 2298
spec 14768 5 14769
spec 14749 632 14770
spec 14733 112 14771
spec 14703 642 14772
mp 14674 14773 2298
= 902 634
imp 14775 89
all 14776
imp 14777 89
= 2302 844
imp 14779 89
all 14780
imp 14781 89
s 2622
= 7 14783
imp 14784 89
all 14785
imp 14786 89
* 1 14783
+ 14788 5
= 127 14789
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
imp 14787 14794
imp 14795 89
+ 974 1
= 14797 14676
imp 14798 89
all 14799
imp 14800 89
+ 14681 973
= 127 14802
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 14801 14807
imp 14808 89
imp 14796 14809
imp 14782 14810
imp 10625 14546
all 14812
spec 14813 127 2298
spec 14811 1 14814
spec 92 632 2298
mp 14778 14815 14816
mp 14445 14817 2298
mp 14662 14774 14818
mp 14425 14646 14819
intro 14820
mp 14428 14469 14821
intro 14822
mp 14468 2298 14823
intro 14824
gen 14825
mp 14447 14461 14826
intro 14827
dne 14828
intro 14829
mp 1356 2298 2298
intro 14831
intro 14832
mp 1358 2298 14833
intro 14834
dne 14835
mp 1356 14830 14836
intro 14837
mp 851 2298 2298
intro 14839
intro 14840
mp 1358 2298 14841
intro 14842
dne 14843
mp 851 14838 14844
intro 14845
mp 1359 2298 2298
intro 14847
intro 14848
mp 1361 2298 14849
intro 14850
dne 14851
mp 1359 14846 14852
intro 14853
mp 247 2298 2298
intro 14855
intro 14856
mp 1361 2298 14857
intro 14858
dne 14859
mp 247 14854 14860
intro 14861
mp 1362 14862 2298
mp 14431 2298 14863
intro 14864
gen 14865
mp 1364 2298 14866
intro 14867
dne 14868
mp 14424 2298 14869
intro 14870
gen 14871
mp 1367 2298 14872
intro 14873
dne 14874
intro 14875
gen 14876
gen 14877
mp 1413 14423 14878
intro 14879
= 5 51
= 17 51
= 633 14517
imp 14883 89
all 14884
imp 14885 89
+ 14522 127
= 112 14887
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
imp 14886 14892
imp 14893 89
= 7 14517
imp 14895 89
all 14896
imp 14897 89
+ 14522 5
= 112 14899
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 14898 14904
imp 14905 89
imp 14906 9209
imp 14894 14907
s 4138
= 169 14909
imp 14910 89
all 14911
imp 14912 89
* 1 14909
+ 14914 17
= 127 14915
imp 14916 89
all 14917
imp 14918 89
imp 14919 89
imp 14913 14920
imp 14921 89
= 7 14909
imp 14923 89
all 14924
imp 14925 89
+ 14914 5
= 127 14927
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
imp 14926 14932
imp 14933 89
imp 14934 104
imp 14922 14935
all 14936
= 583 533
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
imp 531 14942
imp 14943 89
= 583 688
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
imp 687 14949
imp 14950 89
imp 14951 104
imp 14944 14952
all 14953
all 14954
all 14955
spec 701 5 2298
spec 14956 1 14957
spec 699 0 14958
spec 14937 17 14959
spec 14908 51 14960
mp 1329 14961 2298
mp 247 14962 2298
intro 14963
mp 1329 2298 2298
intro 14965
intro 14966
mp 1331 2298 14967
intro 14968
dne 14969
mp 1329 14964 14970
intro 14971
mp 289 2298 2298
intro 14973
intro 14974
mp 1331 2298 14975
intro 14976
dne 14977
mp 289 14972 14978
intro 14979
mp 1332 2298 2298
intro 14981
intro 14982
mp 1334 2298 14983
intro 14984
dne 14985
mp 1332 14980 14986
intro 14987
mp 1334 2298 14857
intro 14989
dne 14990
mp 247 14988 14991
intro 14992
mp 1335 14993 2298
mp 14882 2298 14994
intro 14995
gen 14996
mp 1337 2298 14997
intro 14998
dne 14999
mp 14881 2298 15000
intro 15001
gen 15002
mp 1340 2298 15003
intro 15004
dne 15005
intro 15006
gen 15007
mp 1344 14880 15008
intro 15009
imp 204 89
spec 630 1 2298
spec 629 5 15012
mp 15011 15013 2298
mp 186 2298 15014
intro 15015
dne 15016
intro 15017
gen 15018
gen 15019
mp 1317 15010 15020
intro 15021
imp 251 1231
= 2 17
imp 15024 89
all 15025
imp 15026 89
= 1233 435
imp 930 1291
imp 15029 89
imp 15030 89
imp 15028 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
imp 15027 15045
imp 15046 89
imp 15023 15047
imp 15048 89
* 55 51
= 15050 1
+ 0 5
= 15052 5
+ 0 17
= 15054 17
= 15050 5
= 736 0
imp 15057 89
all 15058
imp 15059 89
imp 15060 1231
= 2 112
imp 15062 89
all 15063
imp 15064 89
= 1233 583
imp 1070 1291
imp 15067 89
imp 15068 89
imp 15066 15069
imp 15070 89
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
imp 15065 15083
imp 15084 89
imp 15061 15085
imp 15086 89
imp 15056 15087
imp 1402 15088
imp 301 15089
imp 1437 15090
imp 15055 15091
= 1233 112
= 633 0
imp 15094 89
all 15095
imp 15096 89
imp 15097 1231
= 2 127
imp 15099 89
all 15100
imp 15101 89
= 1233 590
imp 1796 1291
imp 15104 89
imp 15105 89
imp 15103 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
imp 15117 89
all 15118
imp 15119 89
imp 15102 15120
imp 15121 89
imp 15098 15122
imp 15123 89
imp 1284 15124
imp 999 15125
imp 1282 15126
imp 10104 15127
imp 15093 15128
all 15129
+ 0 127
= 15131 127
= 902 0
imp 15133 89
all 15134
imp 15135 89
imp 15136 1231
= 2 435
imp 15138 89
all 15139
imp 15140 89
= 1233 761
imp 1503 1291
imp 15143 89
imp 15144 89
imp 15142 15145
imp 15146 89
imp 15147 89
all 15148
imp 15149 89
imp 15150 89
all 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
all 15157
imp 15158 89
imp 15141 15159
imp 15160 89
imp 15137 15161
imp 15162 89
imp 1284 15163
imp 5474 15164
imp 1282 15165
imp 1258 15166
imp 15132 15167
all 15168
all 15169
= 2302 0
imp 15171 89
all 15172
imp 15173 89
imp 15174 1231
= 2 583
imp 15176 89
all 15177
imp 15178 89
= 1233 794
imp 2338 1291
imp 15181 89
imp 15182 89
imp 15180 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
imp 15194 89
all 15195
imp 15196 89
imp 15179 15197
imp 15198 89
imp 15175 15199
imp 15200 89
imp 1284 15201
imp 999 15202
imp 1282 15203
imp 930 15204
imp 15028 15205
all 15206
all 15207
all 15208
= 1097 0
imp 15210 89
all 15211
imp 15212 89
imp 15213 1102
= 2 590
imp 15215 89
all 15216
imp 15217 89
= 1233 894
imp 1282 1190
imp 15220 89
imp 15221 89
imp 1147 15222
imp 15223 89
imp 15224 89
imp 15219 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
all 15231
imp 15232 89
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 15218 15239
imp 15240 89
imp 15214 15241
imp 15242 89
imp 1096 15243
imp 999 15244
imp 1282 15245
imp 1070 15246
imp 15066 15247
all 15248
all 15249
all 15250
all 15251
spec 10294 0 10295
spec 15252 51 15253
spec 15209 5 15254
spec 15170 1 15255
spec 15130 51 15256
spec 15092 1 15257
spec 3 5 2298
mp 15053 15258 15259
mp 843 15260 2298
mp 301 15261 2298
mp 843 15262 2298
* 233 51
= 15264 1
= 15264 52
refl 15050
law 15267
subst 15266 55 1 13163 15268
subst 15265 52 1 3971 15269
mp 15051 15263 15270
mp 15049 2298 15271
intro 15272
gen 15273
mp 887 10034 15274
intro 15275
dne 15276
gen 15277
mp 1313 15022 15278
intro 15279
spec 181 583 2298
= 2925 5
imp 15282 89
all 15283
imp 15284 89
= 2919 5
imp 15286 89
all 15287
imp 15288 89
imp 15285 15289
imp 2923 15290
= 2664 17
imp 15292 89
all 15293
imp 15294 89
= 2664 5
imp 15296 89
all 15297
imp 15298 89
imp 108 15299
imp 15295 15300
all 15301
spec 125 844 2298
spec 15302 435 15303
spec 15291 583 15304
mp 1101 15305 2298
mp 1108 15306 13787
mp 10214 15281 15307
intro 15308
dne 15309
intro 15310
mp 1103 2298 15311
+ 761 583
= 15313 794
imp 4786 9282
imp 15315 89
imp 15316 89
imp 2362 15317
imp 15318 89
imp 15319 89
imp 2338 15320
imp 15321 89
imp 15322 89
imp 15314 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
spec 1208 112 2298
+ 590 435
= 15336 761
= 1097 1478
imp 15338 89
all 15339
imp 15340 89
+ 1483 590
= 17 15342
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
imp 15341 15347
imp 15348 89
imp 15349 89
imp 1475 15350
imp 15351 89
imp 15352 89
imp 247 15353
imp 15354 89
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 11637 89
imp 5389 15362
imp 15363 89
imp 15364 89
imp 1538 15365
imp 15366 89
imp 15367 89
imp 15361 15368
imp 15369 89
imp 15370 89
imp 15337 15371
imp 15372 89
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
spec 15332 17 2298
= 8832 590
= 2302 1513
imp 15382 89
all 15383
imp 15384 89
+ 1518 583
= 17 15386
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
imp 15385 15391
imp 15392 89
imp 15393 89
imp 1510 15394
imp 15395 89
imp 15396 89
imp 247 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
imp 11629 89
imp 5474 15406
imp 15407 89
imp 15408 89
imp 1070 15409
imp 15410 89
imp 15411 89
imp 15405 15412
imp 15413 89
imp 15414 89
imp 15381 15415
imp 15416 89
imp 15417 89
all 15418
imp 15419 89
spec 15377 5 2298
spec 15418 1 2298
mp 1034 2298 2298
mp 1070 2298 2298
mp 1096 14095 2298
intro 15425
mp 1617 8219 15426
intro 15427
mp 1734 15424 15428
intro 15429
mp 1737 15423 15430
intro 15431
mp 1740 15422 15432
intro 15433
mp 15420 15421 15434
intro 15435
mp 15379 15380 15436
intro 15437
mp 15334 15335 15438
intro 15439
intro 15440
mp 1211 15312 15441
intro 15442
intro 15443
intro 15444
intro 15445
intro 15446
intro 15447
gen 15448
gen 15449
gen 15450
gen 15451
gen 15452
gen 15453
gen 15454
mp 1226 15280 15455
intro 15456
intro 8406
mp 891 2298 15458
spec 181 5 2298
imp 108 14619
imp 1731 15461
spec 14624 1 14625
spec 15462 5 15463
mp 186 15464 2298
mp 204 15465 2298
mp 10038 15460 15466
intro 15467
dne 15468
intro 15469
mp 1026 15459 15470
intro 15471
intro 15472
gen 15473
gen 15474
mp 1032 15457 15475
intro 15476
imp 1368 89
all 15478
imp 15479 89
imp 888 15480
all 15481
imp 1341 89
all 15483
imp 15484 89
ind 888
spec 15483 51 2298
mp 301 15487 2298
intro 15488
mp 15485 15486 15489
imp 10655 89
all 15491
imp 15492 89
spec 15491 58 2298
s 5393
+ 15495 1
= 15496 10630
imp 15497 89
all 15498
imp 15499 89
+ 10635 5393
= 17 15501
imp 15502 89
all 15503
imp 15504 89
imp 15505 89
imp 15500 15506
imp 15507 89
imp 15508 89
imp 10628 15509
imp 15510 89
imp 15511 89
imp 247 15512
imp 15513 89
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
all 15518
imp 15519 89
imp 1402 15520
spec 884 5 2298
spec 15521 1 15522
mp 843 15523 2298
mp 882 15494 15524
intro 15525
mp 15493 2298 15526
intro 15527
gen 15528
mp 887 2298 15529
intro 15530
dne 15531
intro 15532
gen 15533
mp 15482 15490 15534
mp 889 15477 15535
intro 15536
* 634 127
s 15538
+ 15539 1
= 15540 10630
imp 15541 89
all 15542
imp 15543 89
+ 10635 15538
= 17 15545
imp 15546 89
all 15547
imp 15548 89
imp 15549 89
imp 15544 15550
imp 15551 89
imp 15552 89
imp 10628 15553
imp 15554 89
imp 15555 89
imp 247 15556
imp 15557 89
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
all 15562
imp 15563 89
* 844 435
s 15565
+ 15566 1
= 15567 14247
imp 15568 89
all 15569
imp 15570 89
+ 14252 15565
= 17 15572
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
imp 15571 15577
imp 15578 89
imp 15579 89
imp 14245 15580
imp 15581 89
imp 15582 89
imp 247 15583
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
all 15589
imp 15590 89
= 7 452
imp 15592 89
all 15593
imp 15594 89
* 1 452
+ 15596 5
= 583 15597
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
imp 15595 15602
imp 15603 89
imp 15604 266
imp 14242 15605
all 15606
all 15607
imp 15608 89
imp 15579 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
all 15615
imp 599 266
imp 14317 15617
all 15618
all 15619
imp 15620 89
imp 14335 15621
imp 15622 89
imp 15623 89
all 15624
imp 15625 89
imp 15626 89
all 15627
imp 15628 89
* 369 17
= 794 763
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 760 15635
imp 15636 89
imp 15637 266
imp 754 15638
all 15639
all 15640
imp 15641 89
imp 750 15642
imp 15643 89
imp 15644 89
all 15645
imp 15646 89
imp 15647 89
all 15648
imp 15649 89
all 15650
all 15651
spec 786 5 2298
spec 15652 1 15653
spec 784 369 15654
spec 15629 15630 15655
* 938 583
s 15657
+ 15658 1
= 15659 14322
imp 15660 89
all 15661
imp 15662 89
+ 14327 15657
= 17 15664
imp 15665 89
all 15666
imp 15667 89
imp 15668 89
imp 15663 15669
imp 15670 89
imp 15671 89
imp 14320 15672
imp 15673 89
imp 15674 89
imp 247 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
* 903 590
s 15684
+ 15685 1
= 15686 9111
imp 15687 89
all 15688
imp 15689 89
+ 9116 15684
= 17 15691
imp 15692 89
all 15693
imp 15694 89
imp 15695 89
imp 15690 15696
imp 15697 89
imp 15698 89
imp 9109 15699
imp 15700 89
imp 15701 89
imp 247 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
= 112 240
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
imp 238 15715
imp 15716 89
= 435 278
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
imp 276 15722
imp 15723 89
imp 14454 15724
imp 14317 15725
all 15726
all 15727
= 112 15664
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
imp 15663 15733
imp 15734 89
imp 15735 89
imp 15728 15736
imp 15737 89
imp 15738 89
imp 15717 15739
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
spec 15708 5 2298
spec 15742 1 2298
= 232 14909
imp 15747 89
all 15748
imp 15749 89
+ 14914 51
= 127 15751
imp 15752 89
all 15753
imp 15754 89
imp 15755 89
imp 15750 15756
imp 15757 89
= 302 844
imp 15759 89
all 15760
imp 15761 89
= 302 938
imp 15763 89
all 15764
imp 15765 89
* 51 127
s 15767
= 7 15768
imp 15769 89
all 15770
imp 15771 89
* 1 15768
+ 15773 5
= 435 15774
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 15772 15779
imp 15780 89
imp 15781 14906
imp 15766 15782
spec 15607 0 2298
spec 15783 51 15784
spec 306 435 2298
mp 15762 15785 15786
mp 15758 15787 2298
mp 247 2298 15788
= 5 590
imp 15790 89
* 270 435
s 15792
= 269 15793
imp 15794 89
all 15795
imp 15796 89
* 1 15793
+ 15798 267
= 583 15799
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
imp 15797 15804
imp 15805 89
= 9092 903
imp 15807 89
all 15808
imp 15809 89
= 8251 1043
imp 15811 89
all 15812
imp 15813 89
* 8250 583
s 15815
= 7 15816
imp 15817 89
all 15818
imp 15819 89
* 1 15816
+ 15821 5
= 590 15822
imp 15823 89
all 15824
imp 15825 89
imp 15826 89
imp 15820 15827
imp 15828 89
* 8250 127
s 15830
= 7 15831
imp 15832 89
all 15833
imp 15834 89
* 1 15831
+ 15836 5
= 435 15837
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
imp 15835 15842
imp 15843 89
imp 15829 15844
imp 15814 15845
imp 770 15604
imp 9106 15847
all 15848
spec 15849 6 2298
spec 15846 58 15850
= 8251 6
imp 15852 89
all 15853
imp 15854 89
imp 14619 15855
spec 175 6 2298
spec 15856 590 15857
mp 969 15858 2298
mp 15810 15851 15859
= 736 794
imp 15861 89
all 15862
imp 15863 89
* 369 583
s 15865
= 7 15866
imp 15867 89
all 15868
imp 15869 89
* 1 15866
+ 15871 5
= 590 15872
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 15870 15877
imp 15878 89
= 14570 15816
imp 15880 89
all 15881
imp 15882 89
+ 15821 2161
= 590 15884
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
imp 15883 15889
imp 15890 89
imp 15879 15891
imp 15864 15892
* 270 590
s 15894
= 269 15895
imp 15896 89
all 15897
imp 15898 89
* 1 15895
+ 15900 267
= 761 15901
imp 15902 89
all 15903
imp 15904 89
imp 15905 89
imp 15899 15906
imp 15907 89
imp 770 15908
imp 898 15909
all 15910
spec 15911 5 2298
spec 15893 1 15912
mp 969 15913 2298
all 15849
imp 1917 804
all 15916
all 15917
= 736 1043
imp 15919 89
all 15920
imp 15921 89
imp 695 15879
imp 15922 15923
imp 15918 15924
* 168 794
s 15926
= 7 15927
imp 15928 89
all 15929
imp 15930 89
* 1 15927
+ 15932 5
= 894 15933
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
imp 15931 15938
imp 15939 89
imp 15940 770
imp 1583 15941
all 15942
all 15943
imp 15604 770
imp 9106 15945
imp 15944 15946
all 15947
* 168 894
s 15949
= 7 15950
imp 15951 89
all 15952
imp 15953 89
* 1 15950
+ 15955 5
= 1035 15956
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
imp 15954 15961
imp 15962 89
imp 15963 803
imp 582 15964
all 15965
all 15966
imp 599 803
imp 811 15968
imp 15967 15969
all 15970
all 15971
* 168 1035
s 15973
= 7 15974
imp 15975 89
all 15976
imp 15977 89
* 1 15974
+ 15979 5
= 1156 15980
imp 15981 89
all 15982
imp 15983 89
imp 15984 89
imp 15978 15985
imp 15986 89
= 894 592
imp 15988 89
all 15989
imp 15990 89
imp 15991 89
imp 589 15992
imp 15993 89
imp 15987 15994
imp 582 15995
all 15996
all 15997
= 761 714
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
imp 712 16003
imp 16004 89
imp 16005 15940
imp 811 16006
imp 15998 16007
all 16008
all 16009
all 16010
* 168 1156
s 16012
= 7 16013
imp 16014 89
all 16015
imp 16016 89
* 1 16013
+ 16018 5
= 1119 16019
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
imp 16017 16024
imp 16025 89
imp 16026 599
imp 582 16027
all 16028
all 16029
imp 818 15963
imp 811 16031
imp 16030 16032
all 16033
all 16034
all 16035
all 16036
= 1148 796
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
imp 793 16042
imp 16043 89
imp 16044 599
imp 582 16045
all 16046
all 16047
= 1156 592
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
imp 589 16053
imp 16054 89
imp 818 16055
imp 811 16056
imp 16048 16057
all 16058
all 16059
all 16060
all 16061
all 16062
spec 827 435 2298
spec 16063 127 16064
spec 16037 112 16065
spec 16011 17 16066
spec 15972 938 16067
spec 15948 5 16068
spec 15925 1 16069
mp 15915 16070 2298
mp 14242 16071 2298
mp 266 16072 2298
mp 15604 15914 16073
mp 15806 15860 16074
intro 16075
= 25 761
imp 16077 89
all 16078
imp 16079 89
imp 8088 89
imp 16081 14619
imp 121 16082
spec 210 5 2298
spec 16083 590 16084
= 736 6
imp 16086 89
all 16087
imp 16088 89
imp 16089 121
spec 338 5 2298
spec 16090 590 16091
mp 14242 16092 2298
mp 16080 16085 16093
mp 15791 16094 2298
mp 969 16076 16095
mp 285 2298 16096
intro 16097
* 6 17
s 16099
+ 16100 1
s 6
* 16102 127
s 16103
= 16101 16104
imp 16105 89
all 16106
imp 16107 89
* 1 16104
+ 16109 16099
= 435 16110
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
imp 16108 16115
imp 16116 89
subst 7921 5 590 2298 7964
+ 1045 1
* 1921 127
s 16120
= 16119 16121
imp 16122 89
all 16123
imp 16124 89
* 1 16121
+ 16126 1044
= 435 16127
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
imp 16125 16132
imp 16133 89
= 7 10817
imp 16135 89
all 16136
imp 16137 89
* 1 10817
+ 16139 5
= 127 16140
imp 16141 89
all 16142
imp 16143 89
imp 16144 89
imp 16138 16145
imp 16146 89
= 1097 10817
imp 16148 89
all 16149
imp 16150 89
+ 16139 590
= 127 16152
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
imp 16151 16157
imp 16158 89
= 2919 10843
imp 16160 89
all 16161
imp 16162 89
* 1 10843
+ 16164 761
= 435 16165
imp 16166 89
all 16167
imp 16168 89
imp 16169 89
imp 16163 16170
imp 16171 89
= 7 10843
imp 16173 89
all 16174
imp 16175 89
+ 16164 5
= 435 16177
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
imp 16176 16182
imp 16183 89
imp 16184 13870
imp 16172 16185
= 169 5953
imp 16187 89
all 16188
imp 16189 89
* 1 5953
+ 16191 17
= 583 16192
imp 16193 89
all 16194
imp 16195 89
imp 16196 89
imp 16190 16197
imp 16198 89
= 7 5953
imp 16200 89
all 16201
imp 16202 89
+ 16191 5
= 583 16204
imp 16205 89
all 16206
imp 16207 89
imp 16208 89
imp 16203 16209
imp 16210 89
imp 16211 104
imp 16199 16212
all 16213
= 169 15866
imp 16215 89
all 16216
imp 16217 89
+ 15871 17
= 590 16219
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
imp 16218 16224
imp 16225 89
imp 15879 104
imp 16226 16227
all 16228
all 16229
= 761 533
imp 16231 89
all 16232
imp 16233 89
imp 16234 89
imp 531 16235
imp 16236 89
= 761 688
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
imp 687 16242
imp 16243 89
imp 16244 104
imp 16237 16245
all 16246
all 16247
all 16248
spec 701 112 2298
spec 16249 17 16250
spec 16230 590 16251
spec 16214 583 16252
spec 16186 1 16253
= 1097 4181
imp 16255 89
all 16256
imp 16257 89
* 1 4181
+ 16259 590
= 583 16260
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
imp 16258 16265
imp 16266 89
= 2919 903
imp 16268 89
all 16269
imp 16270 89
= 2664 1043
imp 16272 89
all 16273
imp 16274 89
= 7 4352
imp 16276 89
all 16277
imp 16278 89
* 1 4352
+ 16280 5
= 590 16281
imp 16282 89
all 16283
imp 16284 89
imp 16285 89
imp 16279 16286
imp 16287 89
imp 16288 16184
imp 16275 16289
spec 15849 590 2298
spec 16290 583 16291
spec 92 938 2298
mp 16271 16292 16293
mp 16267 16294 2298
mp 16159 16254 16295
= 169 496
imp 16297 89
all 16298
imp 16299 89
* 1 496
+ 16301 17
= 435 16302
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
imp 16300 16307
imp 16308 89
subst 16309 5 590 2298 2298
mp 16147 16296 16310
subst 16134 583 1 16311 2298
subst 16117 590 5 16118 16312
mp 285 2298 16313
intro 16314
mp 15791 16098 16315
intro 16316
dne 16317
intro 16318
intro 16319
gen 16320
gen 16321
mp 14245 2298 16322
mp 15579 16323 2298
intro 16324
mp 15582 15789 16325
intro 16326
mp 15585 15746 16327
intro 16328
mp 15744 15745 16329
intro 16330
intro 16331
mp 15608 2298 2298
intro 16333
intro 16334
mp 15610 2298 16335
intro 16336
dne 16337
mp 15608 16332 16338
intro 16339
mp 15579 2298 2298
intro 16341
intro 16342
mp 15610 2298 16343
intro 16344
dne 16345
mp 15579 16340 16346
intro 16347
mp 15611 16348 2298
mp 15710 2298 16349
intro 16350
gen 16351
mp 15613 2298 16352
intro 16353
dne 16354
mp 15683 2298 16355
intro 16356
gen 16357
mp 15616 15656 16358
intro 16359
dne 16360
intro 16361
mp 750 2298 2298
intro 16363
intro 16364
mp 833 2298 16365
intro 16366
dne 16367
mp 750 16362 16368
intro 16369
mp 831 2298 2298
intro 16371
intro 16372
mp 833 2298 16373
intro 16374
dne 16375
mp 831 16370 16376
intro 16377
mp 834 2298 2298
intro 16379
intro 16380
mp 836 2298 16381
intro 16382
dne 16383
mp 834 16378 16384
intro 16385
mp 836 2298 14857
intro 16387
dne 16388
mp 247 16386 16389
intro 16390
mp 837 16391 2298
mp 15591 2298 16392
intro 16393
gen 16394
mp 839 2298 16395
intro 16396
dne 16397
mp 15564 2298 16398
intro 16399
gen 16400
mp 842 2298 16401
intro 16402
dne 16403
intro 16404
gen 16405
gen 16406
mp 885 15537 16407
intro 16408
* 369 590
s 16410
= 7 16411
imp 16412 89
all 16413
imp 16414 89
* 1 16411
+ 16416 5
= 761 16417
imp 16418 89
all 16419
imp 16420 89
imp 16421 89
imp 16415 16422
imp 16423 89
imp 16424 89
all 16425
imp 803 89
all 16427
imp 16428 89
= 894 259
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
imp 257 16434
imp 16435 89
imp 16436 89
all 16437
imp 16438 89
all 16439
spec 406 583 2298
spec 16440 435 16441
spec 16429 5 16442
= 169 16411
imp 16444 89
all 16445
imp 16446 89
+ 16416 17
= 761 16448
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
imp 16447 16453
imp 16454 89
* 632 761
s 16456
= 7 16457
imp 16458 89
all 16459
imp 16460 89
* 1 16457
+ 16462 5
= 794 16463
imp 16464 89
all 16465
imp 16466 89
imp 16467 89
imp 16461 16468
imp 16469 89
* 632 583
s 16471
= 169 16472
imp 16473 89
all 16474
imp 16475 89
* 1 16472
+ 16477 17
= 590 16478
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
imp 16476 16483
imp 16484 89
= 7 16472
imp 16486 89
all 16487
imp 16488 89
+ 16477 5
= 590 16490
imp 16491 89
all 16492
imp 16493 89
imp 16494 89
imp 16489 16495
imp 16496 89
imp 16497 104
imp 16485 16498
* 634 590
s 16500
= 169 16501
imp 16502 89
all 16503
imp 16504 89
* 1 16501
+ 16506 17
= 761 16507
imp 16508 89
all 16509
imp 16510 89
imp 16511 89
imp 16505 16512
imp 16513 89
= 7 16501
imp 16515 89
all 16516
imp 16517 89
+ 16506 5
= 761 16519
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
imp 16518 16524
imp 16525 89
imp 16526 104
imp 16514 16527
all 16528
* 369 761
s 16530
= 169 16531
imp 16532 89
all 16533
imp 16534 89
* 1 16531
+ 16536 17
= 794 16537
imp 16538 89
all 16539
imp 16540 89
imp 16541 89
imp 16535 16542
imp 16543 89
= 7 16531
imp 16545 89
all 16546
imp 16547 89
+ 16536 5
= 794 16549
imp 16550 89
all 16551
imp 16552 89
imp 16553 89
imp 16548 16554
imp 16555 89
imp 16556 104
imp 16544 16557
all 16558
all 16559
= 894 533
imp 16561 89
all 16562
imp 16563 89
imp 16564 89
imp 531 16565
imp 16566 89
= 894 688
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 687 16572
imp 16573 89
imp 16574 104
imp 16567 16575
all 16576
all 16577
all 16578
spec 701 435 2298
spec 16579 127 16580
spec 16560 17 16581
spec 16529 1 16582
spec 16499 5 16583
imp 16470 16497
imp 1577 16585
imp 754 15941
all 16587
spec 16588 17 2298
spec 16586 1 16589
mp 1911 16590 2298
mp 16424 16591 2298
mp 14569 16584 16592
mp 14745 16593 2298
subst 16470 1 5 16594 2298
mp 16455 2298 16595
intro 16596
gen 16597
mp 16426 16443 16598
intro 16599
dne 16600
intro 16601
intro 16602
intro 16603
gen 16604
gen 16605
gen 16606
gen 16607
gen 16608
gen 16609
gen 16610
mp 828 16409 16611
intro 16612
imp 434 354
imp 315 16614
all 16615
+ 435 17
+ 16617 1
= 16618 5
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
imp 16616 16623
imp 16624 89
imp 16625 89
imp 315 16626
imp 16627 89
imp 16628 89
all 16629
+ 1771 1
= 16631 5
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
imp 357 16636
imp 16637 89
imp 16638 89
imp 315 16639
imp 16640 89
imp 16641 89
all 16642
imp 16643 89
spec 367 113 2298
spec 16644 5 16645
imp 803 266
imp 1372 16647
all 16648
all 16649
imp 16650 89
imp 1425 16651
imp 16652 89
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
all 16657
imp 16658 89
imp 770 721
imp 754 16660
all 16661
all 16662
imp 16663 89
all 16664
= 2308 5
imp 16666 89
all 16667
imp 16668 89
imp 5360 354
imp 315 16670
all 16671
= 1104 5
imp 16673 89
all 16674
imp 16675 89
imp 803 721
imp 1372 16677
all 16678
all 16679
imp 16680 89
all 16681
imp 16682 89
imp 16676 16683
imp 16672 16684
imp 315 16685
imp 15940 721
imp 582 16687
all 16688
all 16689
imp 16690 89
all 16691
imp 16692 89
imp 15285 16693
imp 357 16694
imp 315 16695
all 16696
= 1035 592
imp 16698 89
all 16699
imp 16700 89
imp 16701 89
imp 589 16702
imp 16703 89
imp 16704 721
imp 582 16705
all 16706
all 16707
imp 16708 89
all 16709
imp 16710 89
imp 14615 16711
imp 357 16712
imp 315 16713
all 16714
all 16715
spec 734 127 2298
spec 16716 112 16717
spec 16697 17 16718
spec 16686 1 16719
mp 315 16720 2298
mp 16616 16721 2298
= 2308 16617
imp 16723 89
all 16724
imp 16725 89
= 1104 1771
imp 16727 89
all 16728
imp 16729 89
imp 16635 16676
imp 16730 16731
= 2925 17
imp 16733 89
all 16734
imp 16735 89
imp 108 15285
imp 16736 16737
all 16738
spec 125 127 2298
spec 16739 4122 16740
spec 16732 1 16741
= 4122 4122
spec 16724 5 2298
refl 4122
law 16745
mp 16743 16744 16746
intro 16747
mp 16726 16742 16748
mp 16622 16749 2298
mp 16669 16722 16750
imp 15940 266
imp 969 16752
all 16753
all 16754
imp 16755 89
imp 10092 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
= 633 15495
imp 16765 89
all 16766
imp 16767 89
* 1 15495
+ 16769 127
= 5 16770
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
imp 16768 16775
imp 16776 89
= 127 15597
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
imp 15595 16782
imp 16783 89
= 112 15597
imp 16785 89
all 16786
imp 16787 89
imp 16788 89
imp 15595 16789
imp 16790 89
imp 16784 16791
imp 1372 16792
all 16793
all 16794
imp 16795 89
imp 16777 16796
imp 16797 89
imp 16798 89
all 16799
imp 5360 487
imp 315 16801
all 16802
= 8 583
imp 16804 89
all 16805
imp 16806 89
imp 16807 568
imp 315 16808
all 16809
s 5396
= 169 16811
imp 16812 89
all 16813
imp 16814 89
* 1 16811
+ 16816 17
= 5 16817
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
imp 16815 16822
imp 16823 89
= 435 592
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
imp 589 16829
imp 16830 89
imp 16831 606
imp 969 16832
all 16833
all 16834
imp 16835 89
imp 16824 16836
imp 16837 89
imp 16838 89
all 16839
imp 16840 89
imp 350 16841
imp 16810 16842
imp 564 16843
imp 350 439
imp 315 16845
all 16846
= 5 14738
imp 16848 89
all 16849
imp 16850 89
imp 16851 89
imp 14737 16852
imp 16853 89
= 583 763
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
imp 760 16859
imp 16860 89
= 112 763
imp 16862 89
all 16863
imp 16864 89
imp 16865 89
imp 760 16866
imp 16867 89
imp 16861 16868
imp 582 16869
all 16870
all 16871
imp 16872 89
imp 16854 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
imp 434 16878
imp 16847 16879
imp 430 16880
all 16881
spec 622 1 2298
spec 621 5 16883
spec 16882 112 16884
spec 16844 17 16885
mp 311 16886 2298
mp 16803 16887 2298
= 16631 17
imp 16889 89
all 16890
imp 16891 89
= 113 1771
imp 16893 89
all 16894
imp 16895 89
= 128 6886
imp 16897 89
all 16898
imp 16899 89
+ 6886 1
= 16901 5
imp 16902 89
all 16903
imp 16904 89
imp 16905 706
imp 16900 16906
= 2308 17
imp 16908 89
all 16909
imp 16910 89
imp 108 16669
imp 16911 16912
all 16913
spec 125 17 2298
spec 16914 16617 16915
spec 16907 5 16916
+ 17 435
= 16918 16617
spec 16894 435 2298
spec 4873 435 4874
mp 16919 16920 16921
intro 16922
mp 16896 16917 16923
mp 16892 16924 2298
mp 117 16888 16925
= 2302 940
imp 16927 89
all 16928
imp 16929 89
+ 945 583
= 17 16931
imp 16932 89
all 16933
imp 16934 89
imp 16935 89
imp 16930 16936
imp 16937 89
imp 15963 266
imp 934 16939
all 16940
all 16941
imp 16942 89
imp 16938 16943
imp 16944 89
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
all 16949
imp 16950 89
spec 16949 1 2298
imp 803 16791
imp 1372 16953
all 16954
all 16955
imp 16956 89
imp 16777 16957
imp 16958 89
spec 16759 17 2298
mp 16777 2298 2298
= 435 15872
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
imp 15870 16966
imp 16967 89
= 127 15872
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 15870 16973
imp 16974 89
imp 16968 16975
imp 9003 16976
= 435 763
imp 16978 89
all 16979
imp 16980 89
imp 16981 89
imp 760 16982
imp 16983 89
imp 16861 16984
imp 934 16985
all 16986
spec 16987 5 2298
spec 16977 1 16988
mp 1372 16989 2298
* 369 794
s 16991
= 7 16992
imp 16993 89
all 16994
imp 16995 89
* 1 16992
+ 16997 5
= 894 16998
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
imp 16996 17003
imp 17004 89
imp 17005 16968
imp 9003 17006
imp 15963 16861
imp 934 17008
all 17009
spec 17010 5 2298
spec 17007 1 17011
mp 1372 17012 2298
mp 803 17013 2298
mp 16784 16990 17014
intro 17015
intro 17016
gen 17017
gen 17018
mp 16956 16961 17019
intro 17020
mp 16959 16960 17021
intro 17022
mp 16761 16952 17023
intro 17024
intro 17025
mp 16795 2298 2298
intro 17027
intro 17028
mp 16797 2298 17029
intro 17030
dne 17031
mp 16795 17026 17032
intro 17033
intro 16961
intro 17035
mp 16797 2298 17036
intro 17037
dne 17038
mp 16777 17034 17039
intro 17040
mp 16798 17041 2298
mp 16951 2298 17042
intro 17043
gen 17044
mp 16800 16926 17045
intro 17046
dne 17047
mp 16764 2298 17048
intro 17049
gen 17050
mp 16665 16751 17051
intro 17052
dne 17053
intro 17054
mp 16622 2298 2298
intro 17056
intro 17057
mp 16624 2298 17058
intro 17059
dne 17060
mp 16622 17055 17061
intro 17062
mp 16616 2298 2298
intro 17064
intro 17065
mp 16624 2298 17066
intro 17067
dne 17068
mp 16616 17063 17069
intro 17070
mp 16625 2298 2298
intro 17072
intro 17073
mp 16627 2298 17074
intro 17075
dne 17076
mp 16625 17071 17077
intro 17078
mp 315 2298 2298
intro 17080
intro 17081
mp 16627 2298 17082
intro 17083
dne 17084
mp 315 17079 17085
intro 17086
mp 16628 17087 2298
mp 16659 2298 17088
intro 17089
gen 17090
mp 16630 16646 17091
intro 17092
dne 17093
gen 17094
gen 17095
gen 17096
gen 17097
mp 787 16613 17098
intro 17099
= 169 127
imp 17101 89
all 17102
imp 17103 89
imp 770 16791
imp 17104 17105
all 17106
all 17107
imp 17108 89
all 17109
imp 17110 89
imp 350 17111
all 17112
spec 17112 5 2298
spec 92 5 2298
mp 10043 17114 17115
intro 17116
= 169 632
imp 17118 89
all 17119
imp 17120 89
imp 17121 17105
all 17122
all 17123
imp 17124 89
all 17125
imp 17126 89
imp 494 17127
imp 17112 17128
all 17129
imp 251 722
all 17131
all 17132
imp 17133 89
all 17134
imp 17135 89
imp 15027 17136
ind 17112
= 0 259
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
imp 257 17143
imp 17144 89
imp 15604 17145
imp 251 17146
all 17147
all 17148
spec 17134 0 2298
imp 97 14619
imp 15060 17151
spec 14624 0 14625
spec 17152 5 17153
mp 251 17154 2298
spec 97 5 2298
mp 15027 17155 17156
mp 10038 15460 17157
intro 17158
dne 17159
intro 17160
intro 17161
gen 17162
gen 17163
mp 17149 17150 17164
intro 17165
intro 17166
mp 17137 17138 17167
mp 350 2298 2298
= 169 634
imp 17170 89
all 17171
imp 17172 89
imp 803 606
imp 17173 17174
all 17175
all 17176
imp 17177 89
all 17178
imp 17179 89
imp 15879 89
all 17181
imp 770 89
all 17183
imp 17184 89
= 794 259
imp 17186 89
all 17187
imp 17188 89
imp 17189 89
imp 257 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
all 17195
spec 406 435 2298
spec 17196 127 17197
spec 17185 5 17198
imp 15940 16868
imp 848 17200
all 17201
all 17202
imp 17203 89
all 17204
imp 17205 89
* 632 435
s 17207
= 169 17208
imp 17209 89
all 17210
imp 17211 89
* 1 17208
+ 17213 17
= 5 17214
imp 17215 89
all 17216
imp 17217 89
imp 17218 89
imp 17212 17219
imp 17220 89
imp 16984 16868
imp 754 17222
all 17223
all 17224
imp 17225 89
imp 17221 17226
imp 17227 89
imp 17228 89
all 17229
= 302 435
imp 17231 89
all 17232
imp 17233 89
= 59 583
imp 17235 89
all 17236
imp 17237 89
imp 5360 17238
imp 315 17239
all 17240
* 634 583
s 17242
= 169 17243
imp 17244 89
all 17245
imp 17246 89
* 1 17243
+ 17248 17
= 5 17249
imp 17250 89
all 17251
imp 17252 89
imp 17253 89
imp 17247 17254
imp 17255 89
= 583 796
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
imp 793 17261
imp 17262 89
= 112 796
imp 17264 89
all 17265
imp 17266 89
imp 17267 89
imp 793 17268
imp 17269 89
imp 17263 17270
imp 1372 17271
all 17272
all 17273
imp 17274 89
imp 17256 17275
imp 17276 89
imp 17277 89
all 17278
imp 17279 89
imp 5360 17280
imp 17241 17281
imp 17234 17282
= 302 583
imp 17284 89
all 17285
imp 17286 89
= 59 590
imp 17288 89
all 17289
imp 17290 89
imp 350 17291
imp 315 17292
all 17293
= 5 16448
imp 17295 89
all 17296
imp 17297 89
imp 17298 89
imp 16447 17299
imp 17300 89
= 590 15933
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
imp 15931 17306
imp 17307 89
= 112 15933
imp 17309 89
all 17310
imp 17311 89
imp 17312 89
imp 15931 17313
imp 17314 89
imp 17308 17315
imp 582 17316
all 17317
all 17318
imp 17319 89
imp 17301 17320
imp 17321 89
imp 17322 89
all 17323
imp 17324 89
imp 16807 17325
imp 17294 17326
imp 17287 17327
all 17328
= 761 592
imp 17330 89
all 17331
imp 17332 89
imp 17333 89
imp 589 17334
imp 17335 89
imp 17336 606
imp 582 17337
all 17338
all 17339
imp 17340 89
imp 578 17341
imp 17342 89
imp 17343 89
all 17344
imp 17345 89
imp 350 17346
imp 571 17347
imp 564 17348
all 17349
all 17350
spec 622 5 2298
spec 17351 112 17352
spec 17329 17 17353
spec 17283 1 17354
mp 430 17355 2298
= 8 590
imp 17357 89
all 17358
imp 17359 89
imp 17360 17238
imp 315 17361
spec 17362 1 2298
mp 315 17363 2298
imp 16669 108
imp 8528 17365
spec 125 1 2298
spec 124 112 17367
spec 17366 435 17368
mp 434 17369 2298
mp 8768 17370 2298
mp 16807 17364 17371
intro 17372
intro 17373
gen 17374
mp 442 17356 17375
= 2925 127
imp 17377 89
all 17378
imp 17379 89
imp 14615 108
imp 16080 17381
spec 124 583 17367
spec 17382 112 17383
* 632 590
s 17385
= 7 17386
imp 17387 89
all 17388
imp 17389 89
* 1 17386
+ 17391 5
= 761 17392
imp 17393 89
all 17394
imp 17395 89
imp 17396 89
imp 17390 17397
imp 17398 89
= 8 761
imp 17400 89
all 17401
imp 17402 89
imp 17399 17403
= 8 794
imp 17405 89
all 17406
imp 17407 89
imp 803 17408
all 17409
= 8 894
imp 17411 89
all 17412
imp 17413 89
imp 16436 17414
all 17415
all 17416
spec 627 583 2298
spec 17417 435 17418
spec 17410 17 17419
spec 17404 1 17420
mp 15879 17421 2298
mp 17360 17384 17422
mp 17380 17423 2298
mp 434 17376 17424
imp 15963 17270
imp 10625 17426
all 17427
all 17428
imp 17429 89
all 17430
imp 17431 89
spec 17430 1 2298
= 5 435
imp 17434 89
= 736 590
imp 17436 89
all 17437
imp 17438 89
= 583 16549
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
imp 16548 17444
imp 17445 89
= 127 16549
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
imp 16548 17451
imp 17452 89
imp 17446 17453
imp 17439 17454
= 435 15933
imp 17456 89
all 17457
imp 17458 89
imp 17459 89
imp 15931 17460
imp 17461 89
imp 17308 17462
imp 969 17463
all 17464
spec 17465 5 2298
spec 17455 1 17466
mp 754 17467 2298
* 369 894
s 17469
= 7 17470
imp 17471 89
all 17472
imp 17473 89
* 1 17470
+ 17475 5
= 1035 17476
imp 17477 89
all 17478
imp 17479 89
imp 17480 89
imp 17474 17481
imp 17482 89
imp 17483 17446
imp 17439 17484
imp 15987 17308
imp 969 17486
all 17487
spec 17488 5 2298
spec 17485 1 17489
mp 754 17490 2298
mp 15940 17491 2298
mp 16984 17468 17492
intro 17493
spec 16083 435 16084
spec 16090 435 16091
mp 848 17496 2298
mp 7932 17495 17497
mp 17435 17498 2298
mp 754 17494 17499
mp 16868 2298 17500
intro 17501
* 6 761
s 17503
= 169 17504
imp 17505 89
all 17506
imp 17507 89
* 1 17504
+ 17509 17
= 127 17510
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
imp 17508 17515
imp 17516 89
subst 7921 5 435 2298 7964
* 844 794
s 17519
= 7 17520
imp 17521 89
all 17522
imp 17523 89
* 1 17520
+ 17525 5
= 894 17526
imp 17527 89
all 17528
imp 17529 89
imp 17530 89
imp 17524 17531
imp 17532 89
* 938 761
s 17534
= 7 17535
imp 17536 89
all 17537
imp 17538 89
* 1 17535
+ 17540 5
= 127 17541
imp 17542 89
all 17543
imp 17544 89
imp 17545 89
imp 17539 17546
imp 17547 89
= 633 17520
imp 17549 89
all 17550
imp 17551 89
+ 17525 127
= 894 17553
imp 17554 89
all 17555
imp 17556 89
imp 17557 89
imp 17552 17558
imp 17559 89
* 938 894
s 17561
= 902 17562
imp 17563 89
all 17564
imp 17565 89
* 1 17562
+ 17567 435
= 1035 17568
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
imp 17566 17573
imp 17574 89
= 7 17562
imp 17576 89
all 17577
imp 17578 89
+ 17567 5
= 1035 17580
imp 17581 89
all 17582
imp 17583 89
imp 17584 89
imp 17579 17585
imp 17586 89
imp 17587 10347
imp 17575 17588
* 903 1035
s 17590
= 169 17591
imp 17592 89
all 17593
imp 17594 89
* 1 17591
+ 17596 17
= 1156 17597
imp 17598 89
all 17599
imp 17600 89
imp 17601 89
imp 17595 17602
imp 17603 89
= 7 17591
imp 17605 89
all 17606
imp 17607 89
+ 17596 5
= 1156 17609
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
imp 17608 17614
imp 17615 89
imp 17616 104
imp 17604 17617
all 17618
* 369 1156
s 17620
= 169 17621
imp 17622 89
all 17623
imp 17624 89
* 1 17621
+ 17626 17
= 1119 17627
imp 17628 89
all 17629
imp 17630 89
imp 17631 89
imp 17625 17632
imp 17633 89
= 7 17621
imp 17635 89
all 17636
imp 17637 89
+ 17626 5
= 1119 17639
imp 17640 89
all 17641
imp 17642 89
imp 17643 89
imp 17638 17644
imp 17645 89
imp 17646 104
imp 17634 17647
all 17648
all 17649
= 1148 533
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
imp 531 17655
imp 17656 89
= 1148 688
imp 17658 89
all 17659
imp 17660 89
imp 17661 89
imp 687 17662
imp 17663 89
imp 17664 104
imp 17657 17665
all 17666
all 17667
all 17668
spec 701 794 2298
spec 17669 761 17670
spec 17650 435 17671
spec 17619 112 17672
spec 17589 1 17673
mp 17560 17674 2298
mp 17533 17675 2298
subst 17548 112 1 17676 2298
intro 17677
* 6 894
s 17679
= 169 17680
imp 17681 89
all 17682
imp 17683 89
* 1 17680
+ 17685 17
= 1035 17686
imp 17687 89
all 17688
imp 17689 89
imp 17690 89
imp 17684 17691
imp 17692 89
subst 13910 435 5 17518 13971
subst 17693 5 435 17694 2298
mp 17533 17678 17695
subst 17517 435 5 17518 17696
mp 16868 2298 17697
intro 17698
mp 17435 17502 17699
intro 17700
dne 17701
intro 17702
intro 17703
gen 17704
gen 17705
mp 17203 17433 17706
intro 17707
intro 17708
mp 17225 2298 2298
intro 17710
intro 17711
mp 17227 2298 17712
intro 17713
dne 17714
mp 17225 17709 17715
intro 17716
mp 17221 2298 2298
intro 17718
intro 17719
mp 17227 2298 17720
intro 17721
dne 17722
mp 17221 17717 17723
intro 17724
mp 17228 17725 2298
mp 17432 2298 17726
intro 17727
gen 17728
mp 17230 17425 17729
intro 17730
dne 17731
mp 17206 2298 17732
intro 17733
gen 17734
mp 17182 17199 17735
intro 17736
dne 17737
mp 17180 2298 17738
intro 17739
gen 17740
mp 17110 17169 17741
intro 17742
dne 17743
intro 17744
= 25 168
imp 17746 89
all 17747
imp 17748 89
imp 186 108
imp 17749 17750
spec 124 193 17367
spec 17751 17 17752
spec 102 1 2298
mp 102 17753 17754
mp 494 17755 2298
mp 350 17745 17756
intro 17757
intro 17758
gen 17759
mp 17130 17168 17760
mp 17113 17117 17761
intro 17762
intro 17763
intro 17764
gen 17765
gen 17766
gen 17767
gen 17768
mp 735 17100 17769
intro 17770
+ 541 5
= 17772 435
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
imp 687 17777
imp 17778 89
+ 541 17
= 17780 435
imp 17781 89
all 17782
imp 17783 89
imp 17784 89
imp 531 17785
imp 17786 89
= 736 17208
imp 17788 89
all 17789
imp 17790 89
* 17208 1
+ 17792 112
= 17793 583
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
imp 17791 17798
imp 17799 89
= 7 17208
imp 17801 89
all 17802
imp 17803 89
+ 17792 5
= 17805 583
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
imp 17804 17810
imp 17811 89
imp 17812 8088
imp 17800 17813
* 17243 1
+ 17815 17
= 17816 590
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
imp 17247 17821
imp 17822 89
= 7 17243
imp 17824 89
all 17825
imp 17826 89
+ 17815 5
= 17828 590
imp 17829 89
all 17830
imp 17831 89
imp 17832 89
imp 17827 17833
imp 17834 89
imp 17835 104
imp 17823 17836
all 17837
= 658 761
imp 17839 89
all 17840
imp 17841 89
imp 17842 89
imp 657 17843
imp 17844 89
= 375 761
imp 17846 89
all 17847
imp 17848 89
imp 17849 89
imp 373 17850
imp 17851 89
imp 17852 104
imp 17845 17853
all 17854
all 17855
spec 677 127 2298
spec 17856 252 17857
spec 17838 5 17858
spec 17814 1 17859
+ 17213 5
= 583 17861
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
imp 17804 17866
imp 17867 89
imp 17868 17812
* 585 1
+ 17870 5
= 17871 590
imp 17872 89
all 17873
imp 17874 89
imp 17875 89
imp 589 17876
imp 17877 89
imp 599 17878
all 17879
= 761 259
imp 17881 89
all 17882
imp 17883 89
imp 17884 89
imp 257 17885
imp 17886 89
= 389 761
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
imp 257 17892
imp 17893 89
imp 17887 17894
all 17895
all 17896
spec 682 127 2298
spec 17897 112 17898
spec 17880 17 17899
spec 17869 5 17900
mp 540 17901 2298
mp 17787 17860 17902
spec 17869 1 17900
mp 695 17904 2298
mp 17779 17903 17905
intro 17906
intro 17907
gen 17908
gen 17909
gen 17910
gen 17911
gen 17912
mp 702 17771 17913
intro 17914
mp 257 2298 2298
intro 17916
intro 17917
mp 265 2298 17918
intro 17919
dne 17920
mp 257 2298 17921
mp 263 2298 2298
intro 17923
intro 17924
mp 265 2298 17925
intro 17926
dne 17927
spec 17782 1 2298
* 499 5
+ 17930 17
= 17931 1
subst 13975 127 259 2298 14081
= 17931 42
= 541 532
spec 66 253 2298
spec 17935 1 17936
refl 389
law 17938
subst 17934 388 258 17937 17939
subst 17932 259 127 17933 17940
mp 390 17929 17941
intro 17942
mp 17784 2298 17943
intro 17944
gen 17945
mp 262 17928 17946
intro 17947
dne 17948
mp 393 17922 17949
intro 17950
intro 17951
gen 17952
gen 17953
gen 17954
gen 17955
mp 683 17915 17956
intro 17957
imp 644 89
all 17959
+ 639 17
= 640 17961
= 5271 4872
imp 17963 10325
spec 14065 17 14066
spec 17964 639 17965
+ 2620 127
= 17967 1
+ 10813 112
+ 2620 112
= 17969 17970
imp 350 8088
imp 121 17972
spec 214 5 2298
spec 17973 1 17974
= 736 634
imp 17976 89
all 17977
imp 17978 89
+ 1376 112
= 17980 583
+ 10813 127
= 17982 583
imp 17983 204
imp 17981 17984
imp 8830 17985
+ 973 127
= 17987 590
+ 11758 435
= 17989 590
imp 17990 204
imp 17988 17991
imp 8935 17992
all 17993
= 2302 903
imp 17995 89
all 17996
imp 17997 89
+ 939 435
= 17999 761
+ 11599 17
= 18001 761
imp 18002 204
imp 18000 18003
imp 17998 18004
all 18005
all 18006
+ 904 112
= 18008 794
* 903 1
+ 18010 17
= 18011 794
imp 18012 204
imp 18009 18013
imp 9598 18014
all 18015
all 18016
all 18017
= 640 894
= 643 894
imp 18020 204
imp 18019 18021
imp 638 18022
all 18023
all 18024
all 18025
all 18026
spec 652 435 2298
spec 18027 127 18028
spec 18018 17 18029
spec 18007 112 18030
spec 17994 1 18031
spec 17986 5 18032
mp 17979 18033 2298
mp 644 18034 2298
mp 641 18035 2298
mp 108 17975 18036
= 17967 583
= 17969 583
imp 18039 350
imp 18038 18040
imp 4993 18041
+ 973 435
= 18043 590
+ 11758 127
= 18045 590
imp 18046 204
imp 18044 18047
imp 9421 18048
all 18049
+ 939 583
= 18051 761
imp 18052 18003
imp 9496 18053
all 18054
all 18055
spec 18018 112 18029
spec 18056 17 18057
spec 18050 5 18058
spec 18042 1 18059
mp 638 18060 2298
mp 641 18061 2298
mp 644 18062 2298
mp 204 18037 18063
subst 7921 5 1 18064 7964
subst 7968 1 5 18065 8019
refl 17961
law 18067
subst 17971 5 1 18066 18068
= 1 17980
refl 643
law 18071
subst 18070 643 435 2298 18072
subst 13959 643 17961 18069 18073
subst 17968 435 17961 18074 2298
mp 17962 17966 18075
mp 9205 2298 18076
intro 18077
gen 18078
mp 17960 2298 18079
intro 18080
dne 18081
mp 37 2298 18082
intro 18083
gen 18084
mp 661 2298 18085
intro 18086
dne 18087
intro 18088
mp 669 2298 2298
intro 18090
intro 18091
mp 671 2298 18092
intro 18093
dne 18094
mp 669 18089 18095
intro 18096
mp 373 2298 2298
intro 18098
intro 18099
mp 671 2298 18100
intro 18101
dne 18102
mp 373 18097 18103
intro 18104
mp 672 18105 2298
intro 18106
mp 662 2298 2298
intro 18108
intro 18109
mp 664 2298 18110
intro 18111
dne 18112
mp 662 18107 18113
intro 18114
mp 657 2298 2298
intro 18116
intro 18117
mp 664 2298 18118
intro 18119
dne 18120
mp 657 18115 18121
intro 18122
mp 665 18123 2298
intro 18124
intro 18125
gen 18126
gen 18127
gen 18128
gen 18129
mp 678 17958 18130
intro 18131
s 17967
+ 18133 1
= 18134 17967
imp 18135 89
all 18136
imp 18137 89
spec 181 640 2298
+ 17980 1
= 18140 17967
imp 18141 89
all 18142
imp 18143 89
= 18134 17980
imp 18145 89
all 18146
imp 18147 89
+ 2622 435
s 18149
+ 18150 1
+ 11409 127
= 18151 18152
imp 18153 89
all 18154
imp 18155 89
+ 18152 1
= 18157 5
imp 18158 89
all 18159
imp 18160 89
= 18151 5
imp 18162 89
all 18163
imp 18164 89
imp 18161 18165
imp 18156 18166
* 938 127
+ 18168 583
s 18169
+ 18170 1
= 18171 17
imp 18172 89
all 18173
imp 18174 89
= 18171 5
imp 18176 89
all 18177
imp 18178 89
imp 108 18179
imp 18175 18180
all 18181
s 640
spec 125 18183 2298
spec 18182 643 18184
spec 18167 640 18185
+ 2620 634
+ 18187 1
= 18188 17980
imp 18189 89
all 18190
imp 18191 89
= 18134 18187
imp 18193 89
all 18194
imp 18195 89
+ 2622 844
= 18151 18197
imp 18198 89
all 18199
imp 18200 89
+ 18197 1
= 18202 5
imp 18203 89
all 18204
imp 18205 89
imp 18206 18165
imp 18201 18207
+ 639 632
spec 18182 18209 18184
spec 18208 643 18210
+ 2620 632
+ 18212 1
= 18213 18187
imp 18214 89
all 18215
imp 18216 89
= 18134 18212
imp 18218 89
all 18219
imp 18220 89
+ 2622 634
= 18151 18222
imp 18223 89
all 18224
imp 18225 89
+ 18222 1
= 18227 5
imp 18228 89
all 18229
imp 18230 89
imp 18231 18165
imp 18226 18232
+ 639 369
spec 18182 18234 18184
spec 18233 18209 18235
= 18183 18234
= 18133 1
imp 18238 18165
spec 110 18183 2298
spec 18239 18234 18240
= 1 18212
addS 639 112
law 18243
refl 18234
law 18245
subst 18242 18234 18183 18244 18246
mp 18237 18241 18247
mp 18221 18236 18248
+ 2620 1
= 18250 2620
imp 18251 89
all 18252
imp 18253 89
+ 2622 1
= 18255 2622
imp 18256 89
all 18257
imp 18258 89
+ 2622 5
= 18227 18260
imp 18261 89
all 18262
imp 18263 89
imp 5355 18264
imp 18259 18265
+ 18168 1
= 18267 18168
imp 18268 89
all 18269
imp 18270 89
+ 18168 17
+ 18272 1
+ 18168 5
= 18273 18274
imp 18275 89
all 18276
imp 18277 89
imp 108 18278
imp 18271 18279
all 18280
+ 4180 1
= 18282 112
imp 18283 89
all 18284
imp 18285 89
+ 4180 17
+ 18287 1
= 18288 135
imp 18289 89
all 18290
imp 18291 89
imp 108 18292
imp 18286 18293
all 18294
all 18295
spec 144 639 2298
spec 18296 639 18297
spec 18281 369 18298
spec 18266 632 18299
spec 92 639 2298
mp 18254 18300 18301
mp 638 18302 2298
mp 18217 18249 18303
mp 18196 18211 18304
+ 1376 1
= 18306 17980
imp 18307 89
all 18308
imp 18309 89
= 18188 1376
imp 18311 89
all 18312
imp 18313 89
= 18202 11409
imp 18315 89
all 18316
imp 18317 89
+ 11409 1
= 18319 5
imp 18320 89
all 18321
imp 18322 89
imp 18323 18206
imp 18318 18324
+ 18168 938
+ 18326 1
= 18327 17
imp 18328 89
all 18329
imp 18330 89
= 18327 5
imp 18332 89
all 18333
imp 18334 89
imp 108 18335
imp 18331 18336
all 18337
spec 125 18209 2298
spec 18338 642 18339
spec 18325 643 18340
* 634 168
+ 18342 1
= 18343 1376
imp 18344 89
all 18345
imp 18346 89
= 18188 18342
imp 18348 89
all 18349
imp 18350 89
* 844 369
= 18202 18352
imp 18353 89
all 18354
imp 18355 89
+ 18352 1
= 18357 5
imp 18358 89
all 18359
imp 18360 89
imp 18361 18206
imp 18356 18362
* 632 6
spec 18338 18364 18339
spec 18363 642 18365
= 18209 18364
= 18187 1
imp 18368 18206
spec 110 18209 2298
spec 18369 18364 18370
= 1 18342
mulS 632 5
law 18373
refl 18364
law 18375
subst 18372 18364 18209 18374 18376
mp 18367 18371 18377
mp 18351 18366 18378
= 18357 973
imp 18380 89
all 18381
imp 18382 89
imp 14619 18383
imp 14782 18384
= 1097 938
imp 18386 89
all 18387
imp 18388 89
+ 5522 1
= 18390 939
imp 18391 89
all 18392
imp 18393 89
imp 108 18394
imp 18389 18395
all 18396
* 903 17
+ 18398 1
= 18399 148
imp 18400 89
all 18401
imp 18402 89
imp 108 18403
imp 8967 18404
all 18405
all 18406
spec 157 632 2298
spec 18407 632 18408
spec 18397 6 18409
spec 18385 1 18410
mp 14778 18411 14816
mp 186 18412 2298
mp 18347 18379 18413
mp 18314 18341 18414
= 643 643
spec 18308 17 2298
mp 18416 18417 18072
intro 18418
mp 18310 18415 18419
mp 18192 18305 18420
mp 18148 18186 18421
= 643 640
= 17980 1
imp 18424 18161
spec 110 643 2298
spec 18425 640 18426
= 1 17967
refl 640
law 18429
subst 18428 640 435 2298 18430
subst 18424 435 640 18431 2298
mp 18423 18427 18432
mp 18144 18422 18433
mp 18138 18139 18434
intro 18435
mp 186 18436 15014
intro 18437
dne 18438
intro 18439
intro 18440
intro 18441
gen 18442
gen 18443
gen 18444
gen 18445
gen 18446
gen 18447
mp 653 18132 18448
intro 18449
imp 7968 89
spec 210 1 2298
spec 209 5 18452
imp 358 350
spec 206 5 2298
spec 18454 1 18455
mp 200 18456 2298
mp 204 18453 18457
imp 8088 121
spec 110 5 2298
spec 18459 1 18460
subst 7968 1 5 2298 8019
mp 104 18461 18462
mp 108 2298 18463
intro 18464
mp 18451 18458 18465
intro 18466
gen 18467
gen 18468
mp 631 18450 18469
intro 18470
+ 5 258
= 18472 127
spec 8526 258 2298
* 5 499
+ 17 18475
= 18476 1
= 25 42
spec 15 5 2298
spec 18478 258 18479
subst 18477 259 127 17933 18480
mp 18473 18474 18481
intro 18482
mp 8528 2298 18483
intro 18484
gen 18485
mp 262 17928 18486
intro 18487
dne 18488
intro 18489
gen 18490
gen 18491
gen 18492
gen 18493
mp 628 18471 18494
intro 18495
* 6 435
s 18497
* 18498 1
* 17208 17
s 18500
= 18499 18501
imp 18502 89
all 18503
imp 18504 89
imp 9876 18505
all 18506
imp 18507 89
all 18508
imp 204 439
imp 315 18510
all 18511
* 6 583
s 18513
* 18514 1
* 15866 17
s 18516
= 18515 18517
imp 18518 89
all 18519
imp 18520 89
imp 494 18521
all 18522
imp 18523 89
all 18524
imp 18525 89
imp 18512 18526
imp 430 18527
spec 513 17 2298
spec 18528 5 18529
mp 564 18530 2298
mp 571 18531 2298
+ 17213 112
= 5 18533
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
imp 17791 18538
imp 18539 89
imp 770 16868
imp 754 18541
all 18542
all 18543
imp 18544 89
imp 18540 18545
imp 18546 89
imp 18547 89
all 18548
imp 18549 89
s 17930
* 498 435
+ 18552 17
* 18551 18553
+ 435 18554
= 18555 533
imp 18556 89
all 18557
imp 18558 89
imp 18559 89
imp 531 18560
imp 18561 89
* 17243 112
s 18563
* 17242 590
+ 18565 127
* 18564 18566
+ 590 18567
= 18568 592
imp 18569 89
all 18570
imp 18571 89
imp 18572 89
imp 589 18573
imp 18574 89
imp 599 18575
imp 582 18576
all 18577
all 18578
imp 18579 89
imp 18562 18580
imp 18581 89
s 388
* 252 127
+ 18584 5
* 18583 18585
+ 127 18586
spec 18548 18587 2298
= 25 498
imp 18589 89
all 18590
imp 18591 89
imp 121 16089
spec 175 5 2298
spec 18593 252 18594
= 128 498
imp 18596 89
all 18597
imp 18598 89
imp 16669 121
imp 8737 18600
= 128 17
imp 18602 89
all 18603
imp 18604 89
imp 108 706
imp 18605 18606
all 18607
spec 125 5 2298
spec 18608 112 18609
spec 18601 252 18610
mp 8495 18611 2298
+ 15767 1
= 18613 498
imp 18614 89
all 18615
imp 18616 89
= 128 15767
imp 18618 89
all 18619
imp 18620 89
* 51 435
= 2308 18622
imp 18623 89
all 18624
imp 18625 89
+ 18622 1
= 18627 5
imp 18628 89
all 18629
imp 18630 89
imp 18631 16669
imp 18626 18632
= 1104 17
imp 18634 89
all 18635
imp 18636 89
imp 108 16676
imp 18637 18638
all 18639
spec 125 112 2298
spec 18640 4138 18641
spec 18633 252 18642
= 112 4138
imp 10347 16669
spec 110 112 2298
spec 18645 4138 18646
= 1 15767
spec 56 112 2298
refl 4138
law 18650
subst 18648 4138 112 18649 18651
mp 18644 18647 18652
mp 18621 18643 18653
= 18627 639
imp 18655 89
all 18656
imp 18657 89
imp 16669 18658
imp 10675 18659
= 302 634
imp 18661 89
all 18662
imp 18663 89
+ 3599 1
= 18665 1376
imp 18666 89
all 18667
imp 18668 89
imp 108 18669
imp 18664 18670
all 18671
= 18665 148
imp 18673 89
all 18674
imp 18675 89
imp 108 18676
imp 564 18677
all 18678
all 18679
spec 157 51 2298
spec 18680 168 18681
spec 18672 112 18682
spec 18660 112 18683
mp 10671 18684 10684
spec 92 112 2298
mp 9709 18685 18686
mp 18617 18654 18687
mp 18599 18612 18688
mp 18592 18595 18689
mp 531 2298 18690
* 1 18585
+ 18692 127
* 18693 253
+ 18694 5
= 18587 18695
spec 18557 18693 2298
s 541
* 18698 18553
+ 435 18699
* 1 18553
+ 18701 435
* 18702 499
+ 18703 17
= 18700 18704
s 17792
* 17207 583
+ 18707 5
* 18706 18708
+ 583 18709
* 1 18708
+ 18711 583
* 18712 17208
+ 18713 5
= 18710 18714
all 18715
s 17815
* 17242 17
+ 18718 5
* 18717 18719
+ 17 18720
* 1 18719
+ 18722 17
* 18723 17243
+ 18724 5
= 18721 18725
all 18726
all 18727
spec 526 252 2298
spec 18728 127 18729
spec 18716 5 18730
spec 18705 1 18731
mp 18696 18697 18732
intro 18733
mp 18559 18691 18734
intro 18735
mp 18562 2298 18736
= 17870 18567
imp 18738 89
all 18739
imp 18740 89
* 16411 1
= 18742 5
imp 18743 89
all 18744
imp 18745 89
= 7833 16448
imp 18747 89
all 18748
imp 18749 89
imp 18750 89
imp 16447 18751
imp 18752 89
imp 18746 18753
imp 16455 18754
+ 18707 112
* 18501 18756
= 169 16457
imp 18758 89
all 18759
imp 18760 89
+ 16462 17
= 794 18762
imp 18763 89
all 18764
imp 18765 89
imp 18766 89
imp 18761 18767
imp 18768 89
* 16457 1
= 18770 5
imp 18771 89
all 18772
imp 18773 89
+ 794 5
= 18775 18762
imp 18776 89
all 18777
imp 18778 89
imp 18779 89
imp 18761 18780
imp 18781 89
imp 18774 18782
imp 18769 18783
all 18784
= 169 16992
imp 18786 89
all 18787
imp 18788 89
+ 16997 17
= 894 18790
imp 18791 89
all 18792
imp 18793 89
imp 18794 89
imp 18789 18795
imp 18796 89
* 16992 1
= 18798 5
imp 18799 89
all 18800
imp 18801 89
+ 894 5
= 18803 18790
imp 18804 89
all 18805
imp 18806 89
imp 18807 89
imp 18789 18808
imp 18809 89
imp 18802 18810
imp 18797 18811
all 18812
all 18813
= 1035 533
imp 18815 89
all 18816
imp 18817 89
imp 18818 89
imp 531 18819
imp 18820 89
+ 1035 5
= 18822 533
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
imp 531 18827
imp 18828 89
imp 545 18829
imp 18821 18830
all 18831
all 18832
all 18833
spec 559 583 2298
spec 18834 435 18835
spec 18814 5 18836
spec 18785 1 18837
spec 18755 18757 18838
mp 599 18839 2298
= 17870 18564
imp 18841 89
all 18842
imp 18843 89
* 844 590
s 18845
* 18846 127
s 18847
= 18742 18848
imp 18849 89
all 18850
imp 18851 89
* 18848 5
= 18742 18853
imp 18854 89
all 18855
imp 18856 89
imp 18852 18857
= 18770 17
imp 18859 89
all 18860
imp 18861 89
= 18770 69
imp 18863 89
all 18864
imp 18865 89
imp 18862 18866
all 18867
spec 335 18498 2298
spec 18868 18501 18869
spec 18858 18756 18870
= 7 583
imp 18872 89
all 18873
imp 18874 89
* 6 590
s 18876
* 18877 1
= 18878 18848
imp 18879 89
all 18880
imp 18881 89
imp 18875 18882
spec 18883 5 2298
mp 582 18884 2298
mp 18844 18871 18885
mp 18741 18840 18886
intro 18887
intro 18888
gen 18889
gen 18890
mp 18579 18737 18891
intro 18892
mp 18582 18588 18893
intro 18894
mp 18550 2298 18895
intro 18896
gen 18897
mp 18509 18532 18898
intro 18899
dne 18900
intro 18901
intro 18902
intro 18903
gen 18904
gen 18905
gen 18906
gen 18907
mp 623 18496 18908
intro 18909
mp 531 2298 2298
intro 18911
intro 18912
mp 539 2298 18913
intro 18914
dne 18915
mp 531 2298 18916
mp 537 2298 2298
intro 18918
intro 18919
mp 539 2298 18920
intro 18921
dne 18922
+ 583 17
= 18924 18533
imp 18925 89
all 18926
imp 18927 89
= 17792 17
imp 18929 89
all 18930
+ 17248 127
= 1467 18932
imp 18933 89
all 18934
imp 18935 89
* 8 17208
+ 18937 112
= 18924 18938
spec 18934 8 2298
* 18 17243
+ 18941 127
= 4872 18942
* 5 17208
+ 18944 112
subst 13797 583 18945 2298 13906
* 17 17243
+ 18947 127
+ 18948 1
= 18949 18942
* 17243 5
= 1 18951
refl 17792
law 18953
subst 18952 17792 17 2298 18954
subst 9220 17 17792 18955 9222
+ 18948 18951
= 18957 1
* 1 12026
+ 5594 112
+ 12027 18960
+ 5 18961
+ 3962 18962
+ 18959 18963
+ 1 18964
= 1 18942
= 18942 1
+ 12027 5594
+ 5 18968
+ 3962 18969
+ 18959 18970
+ 1 18971
+ 18972 112
+ 12047 3365
+ 17 18974
+ 3370 18975
+ 13197 18976
+ 5 18977
+ 18978 127
= 18979 1
+ 18971 112
+ 1 18981
+ 18977 127
+ 5 18983
= 18984 8
= 18983 1
+ 18970 112
+ 18959 18987
+ 18976 127
+ 13197 18989
+ 13197 1
= 18990 18991
= 18989 1
+ 18969 112
+ 3962 18994
+ 18975 127
+ 3370 18996
+ 3370 1
= 18997 18998
= 18996 1
+ 18968 112
+ 5 19001
+ 18974 127
+ 17 19003
= 19004 25
+ 18974 1
+ 3365 1
+ 12047 19007
= 19006 19008
+ 12179 5
+ 19010 1
+ 12179 8
= 19011 19012
all 19013
spec 23 12027 2298
spec 19014 5594 19015
spec 19009 112 19016
refl 19002
law 19018
subst 19005 19001 18961 19017 19019
+ 18975 1
+ 17 19006
= 19021 19022
+ 112 8
= 159 19024
all 19025
spec 23 5 2298
spec 19026 18968 19027
spec 19023 112 19028
subst 19000 19002 18962 19020 19029
refl 18995
law 19031
subst 18999 18994 18962 19030 19032
+ 18976 1
+ 3370 19021
= 19034 19035
+ 3373 5
+ 19037 1
+ 3373 8
= 19038 19039
all 19040
spec 23 3962 2298
spec 19041 18969 19042
spec 19036 112 19043
subst 18993 18995 18963 19033 19044
refl 18988
law 19046
subst 18992 18987 18963 19045 19047
+ 18977 1
+ 13197 19034
= 19049 19050
+ 13204 5
+ 19052 1
+ 13204 8
= 19053 19054
all 19055
spec 23 18959 2298
spec 19056 18970 19057
spec 19051 112 19058
subst 18986 18988 18964 19048 19059
refl 18982
law 19061
subst 18985 18981 18964 19060 19062
+ 18978 1
+ 5 19049
= 19064 19065
spec 23 1 2298
spec 22 18971 19067
spec 19066 112 19068
subst 18980 18982 18965 19063 19069
= 18942 5271
= 18941 1
+ 12026 435
+ 51 19073
* 13 19074
+ 5 17
+ 12018 583
+ 51 19077
* 19076 19078
= 19079 1
+ 18959 3962
+ 1 19081
+ 19082 18969
+ 13197 3370
+ 5 19084
+ 19085 18975
= 19086 1
+ 19081 18969
+ 1 19088
+ 19084 18975
+ 5 19090
= 19091 8
+ 19084 1
+ 13197 18998
= 19093 19094
spec 19056 3962 19057
spec 19095 18969 19096
refl 19089
law 19098
subst 19092 19088 18971 19097 19099
+ 19085 1
+ 5 19093
= 19101 19102
spec 22 19081 19067
spec 19103 18969 19104
subst 19087 19089 18972 19100 19105
* 1 19074
* 5 19074
+ 19107 19108
* 5 19078
* 17 19078
+ 19110 19111
= 19112 1
+ 19082 19108
+ 19085 19111
= 19115 19101
= 19111 1
* 5 19073
+ 3453 19118
* 17 19077
+ 3455 19120
= 19121 1
+ 5 19118
+ 17 19120
= 19124 25
+ 12018 1
* 17 19126
+ 12047 70
= 19127 19128
spec 3469 12026 3470
spec 19129 435 19130
refl 19123
law 19132
subst 19125 19118 18968 19131 19133
+ 1 19120
= 19121 19135
refl 19119
law 19137
subst 19136 3453 5 3459 19138
subst 19122 19123 18969 19134 19139
spec 3465 19073 3471
subst 19117 19119 18969 19140 19141
refl 19114
law 19143
subst 19116 19108 18969 19142 19144
+ 1 19111
= 19112 19146
= 19110 1
* 1 19073
+ 52 19149
* 5 19077
+ 3453 19151
= 19152 1
+ 1 19149
+ 5 19151
= 19155 8
* 5 19126
+ 13197 59
= 19157 19158
spec 73 12026 3978
spec 19159 435 19160
refl 19154
law 19162
subst 19156 19149 19081 19161 19163
+ 1 19151
= 19152 19165
refl 19150
law 19167
subst 19166 52 1 3971 19168
subst 19153 19154 19082 19164 19169
spec 3977 19073 3979
subst 19148 19150 19082 19170 19171
refl 19109
law 19173
subst 19147 19107 19082 19172 19174
subst 19113 19114 19083 19145 19175
* 19076 1
+ 59 70
= 19177 19178
spec 80 1 2298
spec 79 5 19180
spec 19179 19074 19181
subst 19080 19109 19083 19176 19182
subst 19080 19083 18972 19106 19183
* 13 17208
* 19076 17243
= 19186 19177
= 17243 1
+ 19073 51
+ 19077 51
= 19190 1
+ 12026 3965
+ 12018 302
+ 51 19126
= 19193 19194
+ 12049 8
+ 12049 1
+ 5 19197
= 19196 19198
all 19199
spec 34 12026 2298
spec 19200 51 19201
spec 19195 435 19202
+ 12026 2425
+ 12018 2184
= 19205 19126
refl 19204
law 19207
subst 19206 2425 3965 3986 19208
+ 19077 1
+ 12018 1104
= 19210 19211
+ 12049 5
+ 19213 1
= 19214 19196
all 19215
spec 23 12026 2298
spec 19216 435 19217
spec 19212 51 19218
subst 19191 19204 19192 19209 19219
subst 19191 19192 19074 19203 19220
s 19073
= 1 19190
+ 19073 0
s 19224
+ 19077 0
s 19226
= 19227 193
add0 19073
law 19229
refl 19225
law 19231
subst 19228 19224 19073 19230 19232
addS 19073 0
law 19234
subst 19191 19225 19222 19233 19235
refl 19189
law 19237
subst 19223 19189 19222 19236 19238
= 17243 193
= 17242 1
* 5302 435
* 3965 583
= 19243 1
+ 435 12026
spec 3984 12026 3985
+ 18622 12026
+ 7853 12018
+ 1 12018
= 19248 19249
spec 56 435 2298
refl 19247
law 19252
subst 19250 18622 435 19251 19253
= 13152 13154
spec 3562 127 3563
spec 19255 435 19256
subst 19244 19247 19245 19254 19257
subst 19244 19245 19073 19246 19258
= 17242 4050
= 634 1
spec 13598 51 13599
= 1 2425
= 2425 1
= 3997 193
add0 127
law 19266
refl 5277
law 19268
subst 19265 5276 127 19267 19269
addS 127 0
law 19271
subst 19264 5277 632 19270 19272
refl 2170
law 19274
subst 19263 2170 632 19273 19275
subst 19261 2170 5302 19262 19276
refl 17207
law 19278
subst 19260 632 5302 19277 19279
subst 19241 19242 19073 19259 19280
refl 17208
law 19282
subst 19240 17207 19073 19281 19283
subst 19188 19222 19189 19239 19284
subst 19188 19189 19074 19221 19285
refl 19185
law 19287
subst 19187 17208 19074 19286 19288
= 18941 17248
spec 18478 1 18479
refl 18937
law 19292
subst 19290 8 13 19291 19293
subst 19072 19185 19075 19289 19294
subst 19072 19075 18972 19184 19295
refl 18938
law 19297
subst 19071 18937 18972 19296 19298
subst 18967 18973 18965 19070 19299
subst 18966 18938 18965 19300 19298
+ 18962 19082
+ 3365 127
+ 12047 19303
+ 17 19304
+ 19305 19085
= 19306 1
+ 3962 18961
+ 18959 19308
+ 1 19309
+ 5 19310
+ 3370 19304
+ 13197 19312
+ 5 19313
+ 17 19314
= 19315 1
+ 5 19309
+ 1 19317
+ 17 19313
+ 5 19319
= 19320 8
= 19319 1
+ 5 19308
+ 18959 19323
+ 17 19312
+ 13197 19325
= 19326 18991
+ 17 18998
+ 3370 25
= 19328 19329
+ 5 113
= 19024 19331
all 19332
spec 34 5 2298
spec 19333 3962 19334
spec 19330 18961 19335
refl 19324
law 19337
subst 19327 19323 18963 19336 19338
+ 17 18991
+ 13197 25
= 19340 19341
spec 19333 18959 19334
spec 19342 19308 19343
subst 19322 19324 18964 19339 19344
refl 19318
law 19346
subst 19321 19317 18964 19345 19347
spec 19333 1 19334
spec 32 19309 19349
subst 19316 19318 18965 19348 19350
+ 18961 19082
+ 5 19352
+ 19304 19085
+ 17 19354
= 19355 25
= 19354 1
+ 3962 18960
+ 18959 19358
+ 1 19359
+ 12027 19360
+ 3370 19303
+ 13197 19362
+ 5 19363
+ 12047 19364
= 19365 1
+ 12027 19359
+ 1 19367
+ 12047 19363
+ 5 19369
= 19370 8
= 19369 1
+ 12027 19358
+ 18959 19373
+ 12047 19362
+ 13197 19375
= 19376 18991
+ 12047 18998
+ 12047 1
+ 3370 19379
= 19378 19380
+ 12179 1
+ 5 19382
= 19012 19383
all 19384
spec 34 12027 2298
spec 19385 3962 19386
spec 19381 18960 19387
refl 19374
law 19389
subst 19377 19373 19308 19388 19390
+ 12047 18991
+ 13197 19379
= 19392 19393
spec 19385 18959 19386
spec 19394 19358 19395
subst 19372 19374 19309 19391 19396
refl 19368
law 19398
subst 19371 19367 19309 19397 19399
+ 12047 8
+ 5 19379
= 19401 19402
spec 19385 1 19386
spec 19403 19359 19404
subst 19366 19368 19310 19400 19405
+ 18960 19082
+ 12027 19407
+ 19303 19085
+ 12047 19409
= 19410 19379
= 19409 1
+ 3962 112
+ 18959 19413
+ 1 19414
+ 5594 19415
+ 3370 127
+ 13197 19417
+ 5 19418
+ 3365 19419
= 19420 1
+ 5594 19414
+ 1 19422
+ 3365 19418
+ 5 19424
= 19425 8
= 19424 1
+ 5594 19413
+ 18959 19428
+ 3365 19417
+ 13197 19430
= 19431 18991
+ 3365 18998
+ 3370 19007
= 19433 19434
+ 7574 8
+ 5 11525
= 19436 19437
all 19438
spec 34 5594 2298
spec 19439 3962 19440
spec 19435 112 19441
refl 19429
law 19443
subst 19432 19428 19358 19442 19444
+ 3365 18991
+ 13197 19007
= 19446 19447
spec 19439 18959 19440
spec 19448 19413 19449
subst 19427 19429 19359 19445 19450
refl 19423
law 19452
subst 19426 19422 19359 19451 19453
+ 3365 8
+ 5 19007
= 19455 19456
spec 19439 1 19440
spec 19457 19414 19458
subst 19421 19423 19360 19454 19459
+ 112 19082
+ 5594 19461
+ 127 19085
+ 3365 19463
= 19464 19007
= 19463 1
+ 112 19081
+ 1 19467
+ 127 19084
+ 5 19469
= 19470 8
= 19469 1
+ 112 3962
+ 18959 19473
+ 127 3370
+ 13197 19475
= 19476 18991
spec 5272 3962 5273
refl 19474
law 19479
subst 19477 19473 19413 19478 19480
+ 127 18991
+ 13197 128
= 19482 19483
+ 435 8
+ 5 2308
= 19485 19486
all 19487
spec 34 112 2298
spec 19488 18959 19489
spec 19484 3962 19490
subst 19472 19474 19414 19481 19491
refl 19468
law 19493
subst 19471 19467 19414 19492 19494
+ 5 128
= 11552 19496
spec 19488 1 19489
spec 19497 19081 19498
subst 19466 19468 19415 19495 19499
refl 19462
law 19501
subst 19465 19461 19415 19500 19502
+ 19303 1
+ 3365 128
= 19504 19505
+ 7574 5
+ 19507 1
= 19508 19436
all 19509
spec 23 5594 2298
spec 19510 112 19511
spec 19506 19082 19512
subst 19412 19462 19416 19503 19513
subst 19412 19416 19360 19460 19514
refl 19408
law 19516
subst 19411 19407 19360 19515 19517
+ 19304 1
+ 12047 19504
= 19519 19520
spec 19014 18960 19015
spec 19521 19082 19522
subst 19357 19408 19361 19518 19523
subst 19357 19361 19310 19406 19524
refl 19353
law 19526
subst 19356 19352 19310 19525 19527
+ 19305 1
+ 17 19519
= 19529 19530
spec 19026 18961 19027
spec 19531 19082 19532
subst 19307 19353 19311 19528 19533
subst 19307 19311 18965 19351 19534
+ 18962 17792
+ 19305 18951
= 19537 19529
= 18951 1
* 19074 1
* 19078 5
= 19541 1
* 19073 1
+ 55 19543
* 19077 5
+ 233 19545
= 19546 1
+ 1 19543
+ 5 19545
= 19549 8
= 19545 1
* 12026 1
+ 19552 4092
* 12018 5
+ 19554 3520
= 19555 1
+ 18959 4092
+ 13197 3520
= 19558 18991
refl 19557
law 19560
subst 19559 4092 3962 4099 19561
= 19555 13161
= 19554 1
* 127 3962
* 435 3370
= 19566 1
* 5311 435
* 5594 1
* 5 4092
= 19569 19570
spec 85 127 4045
spec 19571 435 19572
* 3438 435
* 5601 583
= 19575 4050
= 4092 3962
spec 66 127 2298
spec 19577 1 19578
refl 19574
law 19580
subst 19576 3438 5311 19579 19581
= 1 19575
spec 12891 1 12892
spec 12504 435 19584
subst 19583 19574 19565 19585 19581
subst 19567 19574 19568 19582 19586
subst 19567 19568 18959 19573 19587
* 127 4092
* 435 3520
= 19590 4092
refl 19589
law 19592
subst 19591 4092 3962 4099 19593
spec 13365 1 13366
subst 19564 19589 19565 19594 19595
subst 19564 19565 18959 19588 19596
refl 19553
law 19598
subst 19563 19552 18959 19597 19599
subst 19556 19557 19081 19562 19600
* 19077 1
+ 13363 4096
= 19602 19603
* 19213 1
+ 13389 59
= 19605 19606
all 19607
spec 80 12026 2298
spec 19608 435 19609
spec 19604 1 19610
subst 19551 19553 19081 19601 19611
refl 19548
law 19613
subst 19550 19543 19081 19612 19614
+ 1 19545
= 19546 19616
refl 19544
law 19618
subst 19617 55 1 13163 19619
subst 19547 19548 19082 19615 19620
* 19078 1
+ 55 19602
= 19622 19623
spec 3562 19073 3563
spec 19624 1 19625
subst 19542 19544 19082 19621 19626
= 18951 64
subst 19628 17208 19074 19286 18954
subst 19539 19540 19082 19627 19629
refl 19536
law 19631
subst 19538 17792 19082 19630 19632
+ 1 18951
= 18957 19634
= 18948 1
= 18948 5271
= 18947 1
= 18947 70
refl 18944
law 19640
subst 19639 17208 19074 19286 19641
subst 19638 19108 18969 19142 19642
refl 18945
law 19644
subst 19637 18944 18969 19643 19645
subst 19636 18994 18962 19030 19646
+ 18945 17792
refl 19648
law 19649
subst 19635 18945 18962 19647 19650
subst 18958 19536 19302 19633 19651
subst 18958 19302 18965 19535 19652
subst 18958 18965 18938 19301 19653
subst 18950 17792 17 18956 19654
subst 18943 18945 583 18946 19655
mp 18939 18940 19656
intro 19657
mp 18936 2298 19658
intro 19659
gen 19660
mp 18931 2298 19661
intro 19662
dne 19663
mp 18928 2298 19664
intro 19665
gen 19666
mp 536 18923 19667
intro 19668
dne 19669
mp 550 18917 19670
intro 19671
intro 19672
intro 19673
gen 19674
gen 19675
gen 19676
gen 19677
gen 19678
mp 560 18910 19679
intro 19680
+ 8062 17
* 737 19682
+ 112 19683
= 19684 1
* 1 3383
* 112 112
* 17 19687
* 1 19688
+ 17 3383
+ 5 19690
+ 19689 19691
+ 19686 19692
+ 12014 19693
+ 64 19694
* 5 19682
+ 19696 112
* 19697 632
+ 19698 17
= 1 19699
= 19699 1
+ 19689 19690
+ 19686 19702
+ 12014 19703
+ 64 19704
+ 19705 5
* 5 5848
* 127 127
* 112 19708
* 5 19709
+ 112 5848
+ 19710 19711
+ 19707 19712
+ 12057 19713
+ 3364 19714
+ 19715 17
= 19716 1
+ 19704 5
+ 64 19718
+ 19714 17
+ 3364 19720
= 19721 12754
= 19720 1
+ 19703 5
+ 12014 19724
+ 19713 17
+ 12057 19726
= 19727 12086
= 19726 1
+ 19702 5
+ 19686 19730
+ 19712 17
+ 19707 19732
+ 19707 1
= 19733 19734
= 19732 1
+ 19690 5
+ 19689 19737
+ 19711 17
+ 19710 19739
+ 19710 1
= 19740 19741
= 19739 1
+ 5 3383
+ 17 19744
+ 112 25
+ 17 113
= 19746 19747
all 19497
spec 34 17 2298
spec 19749 5 19750
spec 19748 3383 19751
+ 17 12738
+ 5848 17
+ 112 19754
= 19755 113
+ 5848 1
+ 1 5848
= 19757 19758
spec 15 3383 2298
spec 19759 5 19760
refl 19753
law 19762
subst 19756 12738 19744 19761 19763
+ 19711 1
+ 112 19757
= 19765 19766
spec 11554 3383 11555
spec 19767 5 19768
subst 19743 19753 19745 19764 19769
subst 19743 19745 19691 19752 19770
refl 19738
law 19772
subst 19742 19737 19691 19771 19773
+ 19712 1
+ 19710 19765
= 19775 19776
* 435 435
* 127 19778
* 17 19779
+ 19780 5
+ 19781 1
+ 19780 8
= 19782 19783
all 19784
spec 23 19689 2298
spec 19785 19690 19786
spec 19777 5 19787
subst 19736 19738 19692 19774 19788
refl 19731
law 19790
subst 19735 19730 19692 19789 19791
+ 19713 1
+ 19707 19775
= 19793 19794
* 17 12026
+ 19796 5
+ 19797 1
+ 19796 8
= 19798 19799
all 19800
spec 23 19686 2298
spec 19801 19702 19802
spec 19795 5 19803
subst 19729 19731 19693 19792 19804
refl 19725
law 19806
subst 19728 19724 19693 19805 19807
+ 19714 1
+ 12057 19793
= 19809 19810
spec 12459 19703 12460
spec 19811 5 19812
subst 19723 19725 19694 19808 19813
refl 19719
law 19815
subst 19722 19718 19694 19814 19816
+ 19715 1
+ 3364 19809
= 19818 19819
spec 13618 19704 13619
spec 19820 5 19821
subst 19717 19719 19695 19817 19822
= 19699 42
= 19698 1
+ 19686 17
+ 64 19826
* 19827 4859
+ 19707 112
+ 3364 19829
* 19830 5302
= 19831 1
+ 64 12014
+ 19833 19703
+ 3364 12057
+ 19835 1
+ 3364 12086
= 19836 19837
spec 13618 12014 13619
spec 19838 19703 19839
* 64 4859
* 19826 4859
+ 19841 19842
* 3364 5302
* 19829 5302
+ 19844 19845
= 19846 1
+ 19833 19842
+ 19835 19845
= 19849 19836
= 19845 1
+ 19686 19689
+ 19852 19690
+ 19707 19710
+ 19854 1
+ 19707 19741
= 19855 19856
spec 19801 19689 19802
spec 19857 19690 19858
* 19686 4859
* 17 4859
+ 19860 19861
* 19707 5302
* 112 5302
+ 19863 19864
= 19865 1
+ 19852 19861
+ 19854 19864
= 19868 19855
= 19864 1
+ 3455 3383
* 112 51
+ 19872 5848
= 19873 19758
spec 53 17 2298
refl 19871
law 19876
subst 19874 3455 17 19875 19877
* 112 302
+ 19872 324
= 19879 19880
spec 3441 51 3442
spec 19881 112 19882
subst 19870 19871 19690 19878 19883
refl 19867
law 19885
subst 19869 19861 19690 19884 19886
+ 1 19864
= 19865 19888
= 19863 1
* 19686 51
* 19686 112
+ 19891 19892
* 19707 51
* 19707 127
+ 19894 19895
= 19896 1
+ 19686 19892
+ 19707 19895
= 19899 19734
= 19895 1
* 3383 112
* 1 19902
* 5848 127
* 5 19904
= 19905 59
* 112 3438
= 5851 19907
spec 3418 112 3419
spec 19908 112 19909
refl 19903
law 19911
subst 19906 19902 19688 19910 19912
* 19707 1
* 5 5851
= 19914 19915
spec 85 3383 4045
spec 19916 112 19917
subst 19901 19903 19689 19913 19918
refl 19898
law 19920
subst 19900 19892 19689 19919 19921
+ 1 19895
= 19896 19923
spec 53 19686 2298
refl 19893
law 19926
subst 19924 19891 19686 19925 19927
subst 19897 19898 19852 19922 19928
* 19707 302
+ 19894 19914
= 19930 19931
* 19796 8
* 19796 5
* 19796 1
+ 19934 19935
= 19933 19936
all 19937
spec 74 19686 2298
spec 19938 51 19939
spec 19932 112 19940
subst 19890 19893 19852 19929 19941
refl 19862
law 19943
subst 19889 19860 19852 19942 19944
subst 19866 19867 19853 19887 19945
* 19829 1
+ 19914 324
= 19947 19948
* 19797 1
+ 19935 59
= 19950 19951
all 19952
spec 80 19686 2298
spec 19953 17 19954
spec 19949 4859 19955
subst 19851 19862 19853 19946 19956
subst 19851 19853 19703 19859 19957
refl 19848
law 19959
subst 19850 19842 19703 19958 19960
+ 1 19845
= 19846 19962
= 19844 1
* 64 51
+ 19965 12685
* 3364 51
+ 19967 12688
= 19968 1
+ 64 12685
+ 3364 12688
= 19971 12754
refl 19970
law 19973
subst 19972 12685 12014 12730 19974
+ 1 12688
= 19968 19976
spec 53 64 2298
refl 19966
law 19979
subst 19977 19965 64 19978 19980
subst 19969 19970 19833 19975 19981
* 3364 302
+ 19967 12726
= 19983 19984
spec 13579 51 13580
spec 19985 112 19986
subst 19964 19966 19833 19982 19987
refl 19843
law 19989
subst 19963 19841 19833 19988 19990
subst 19847 19848 19834 19961 19991
* 19830 1
+ 12726 19947
= 19993 19994
spec 12742 19826 12743
spec 19995 4859 19996
subst 19832 19843 19834 19992 19997
subst 19832 19834 19705 19840 19998
* 19827 369
* 19830 632
= 20001 19993
refl 20000
law 20003
subst 20002 369 4859 5290 20004
= 19698 5079
= 19697 1
+ 64 19686
+ 20008 17
+ 3364 19707
+ 20010 1
+ 3364 19734
= 20011 20012
spec 13618 19686 13619
spec 20013 17 20014
= 19697 4872
= 19696 1
* 1 19744
* 5 25
+ 3364 59
= 20019 20020
spec 73 5 3978
spec 20021 3383 20022
= 19696 59
= 19682 1
= 19682 42
spec 5312 17 5313
refl 516
law 20028
subst 20026 419 3383 20027 20029
subst 20025 12738 19744 19761 20030
refl 519
law 20032
subst 20024 516 19744 20031 20033
subst 20017 20018 20008 20023 20034
refl 520
law 20036
subst 20016 519 20008 20035 20037
subst 20007 20009 19827 20015 20038
refl 521
law 20040
subst 20006 520 19827 20039 20041
subst 19825 20000 19828 20005 20042
subst 19825 19828 19705 19999 20043
refl 522
law 20045
subst 19824 521 19705 20044 20046
subst 19701 19706 19695 19823 20047
subst 19700 522 19695 20048 20046
+ 19689 19744
+ 19686 20050
+ 12014 20051
+ 64 20052
+ 17 20053
+ 17 5848
+ 19710 20055
+ 19707 20056
+ 12057 20057
+ 3364 20058
+ 112 20059
= 20060 1
+ 17 20052
+ 64 20062
+ 112 20058
+ 3364 20064
= 20065 12754
= 20064 1
+ 17 20051
+ 12014 20068
+ 112 20057
+ 12057 20070
= 20071 12086
= 20070 1
+ 17 20050
+ 19686 20074
+ 112 20056
+ 19707 20076
= 20077 19734
= 20076 1
+ 19689 19745
+ 112 20055
+ 19710 20081
= 20082 19741
refl 20080
law 20084
subst 20083 19745 19691 19752 20085
+ 112 19741
+ 19710 113
= 20087 20088
spec 19749 19689 19750
spec 20089 19744 20090
subst 20079 20080 19692 20086 20091
refl 20075
law 20093
subst 20078 20074 19692 20092 20094
+ 112 19734
+ 19707 113
= 20096 20097
spec 19749 19686 19750
spec 20098 20050 20099
subst 20073 20075 19693 20095 20100
refl 20069
law 20102
subst 20072 20068 19693 20101 20103
+ 112 12086
+ 12057 113
= 20105 20106
spec 19749 12014 19750
spec 20107 20051 20108
subst 20067 20069 19694 20104 20109
refl 20063
law 20111
subst 20066 20062 19694 20110 20112
+ 112 12754
+ 3364 113
= 20114 20115
spec 19749 64 19750
spec 20116 20052 20117
subst 20061 20063 19695 20113 20118
= 19684 113
= 19683 1
+ 1 3403
+ 51 20122
* 20123 19744
+ 5 12024
+ 51 20125
* 20126 20055
= 20127 1
+ 12014 19852
+ 64 20129
+ 19744 20130
+ 12057 19854
+ 3364 20132
+ 20055 20133
= 20134 1
+ 19689 3383
+ 19686 20136
+ 12014 20137
+ 64 20138
+ 5 20139
+ 19710 5848
+ 19707 20141
+ 12057 20142
+ 3364 20143
+ 17 20144
= 20145 1
+ 5 20138
+ 64 20147
+ 17 20143
+ 3364 20149
= 20150 12754
= 20149 1
+ 5 20137
+ 12014 20153
+ 17 20142
+ 12057 20155
= 20156 12086
= 20155 1
+ 5 20136
+ 19686 20159
+ 17 20141
+ 19707 20161
= 20162 19734
+ 17 19741
+ 19710 25
= 20164 20165
spec 19333 19689 19334
spec 20166 3383 20167
refl 20160
law 20169
subst 20163 20159 20050 20168 20170
+ 17 19734
+ 19707 25
= 20172 20173
spec 19333 19686 19334
spec 20174 20136 20175
subst 20158 20160 20051 20171 20176
refl 20154
law 20178
subst 20157 20153 20051 20177 20179
+ 17 12086
+ 12057 25
= 20181 20182
spec 19333 12014 19334
spec 20183 20137 20184
subst 20152 20154 20052 20180 20185
refl 20148
law 20187
subst 20151 20147 20052 20186 20188
+ 17 12754
+ 3364 25
= 20190 20191
spec 19333 64 19334
spec 20192 20138 20193
subst 20146 20148 20053 20189 20194
+ 3383 20130
+ 5 20196
+ 5848 20133
+ 17 20198
= 20199 25
= 20198 1
+ 3383 20129
+ 64 20202
+ 5848 20132
+ 3364 20204
= 20205 12754
= 20204 1
+ 3383 19852
+ 12014 20208
+ 5848 19854
+ 12057 20210
= 20211 12086
= 20210 1
+ 3383 19689
+ 19686 20214
+ 5848 19710
+ 19707 20216
= 20217 19734
spec 19759 19689 19760
refl 20215
law 20220
subst 20218 20214 20136 20219 20221
+ 5848 19734
+ 19707 19757
= 20223 20224
+ 12026 8
+ 12026 1
+ 5 20227
= 20226 20228
all 20229
spec 34 3383 2298
spec 20230 19686 20231
spec 20225 19689 20232
subst 20213 20215 20137 20222 20233
refl 20209
law 20235
subst 20212 20208 20137 20234 20236
+ 5848 12086
+ 12057 19757
= 20238 20239
spec 20230 12014 20231
spec 20240 19852 20241
subst 20207 20209 20138 20237 20242
refl 20203
law 20244
subst 20206 20202 20138 20243 20245
+ 5848 12754
+ 3364 19757
= 20247 20248
spec 20230 64 20231
spec 20249 20129 20250
subst 20201 20203 20139 20246 20251
refl 20197
law 20253
subst 20200 20196 20139 20252 20254
+ 20055 1
+ 17 19757
= 20256 20257
spec 19026 3383 19027
spec 20258 20130 20259
subst 20135 20197 20140 20255 20260
subst 20135 20140 20053 20195 20261
* 51 19744
* 20122 19744
+ 20263 20264
* 51 20055
* 20125 20055
+ 20266 20267
= 20268 1
+ 19744 20264
+ 20055 20267
= 20271 20256
= 20267 1
+ 12014 19689
+ 20008 20274
+ 12057 19710
+ 20010 20276
= 20277 1
+ 19686 20274
+ 64 20279
+ 19707 20276
+ 3364 20281
= 20282 12754
+ 19707 12086
+ 12057 19734
= 20284 20285
+ 19796 1
+ 5 20287
= 19799 20288
all 20289
spec 34 19686 2298
spec 20290 12014 20291
spec 20286 19689 20292
refl 20280
law 20294
subst 20283 20279 20129 20293 20295
spec 20013 20274 20014
subst 20278 20280 20130 20296 20297
* 3403 19744
+ 20018 20299
* 5 20055
* 12024 20055
+ 20301 20302
= 20303 1
+ 20008 20299
+ 20010 20302
= 20306 20011
= 20302 1
* 3403 5
* 3403 3383
+ 20309 20310
* 12024 17
* 12024 5848
+ 20312 20313
= 20314 1
+ 12014 20310
+ 12057 20313
= 20317 12086
= 20313 1
* 112 3383
* 1 20320
* 127 5848
* 5 20322
= 20323 59
= 20322 1
* 419 112
* 8062 127
= 20327 5311
refl 20326
law 20329
subst 20328 419 3383 20027 20330
= 1 20327
* 8062 1
* 127 324
= 20333 20334
spec 12505 17 12506
spec 20335 112 20336
subst 20332 20326 20320 20337 20330
subst 20325 20326 19902 20331 20338
subst 20325 19902 19688 19910 20339
refl 20321
law 20341
subst 20324 20320 19688 20340 20342
* 12024 1
* 5 3438
= 20344 20345
spec 85 112 4045
spec 20346 3383 20347
subst 20319 20321 19689 20343 20348
refl 20316
law 20350
subst 20318 20310 19689 20349 20351
+ 1 20313
= 20314 20353
= 20312 1
* 1 148
* 5 146
= 20357 59
refl 20356
law 20359
subst 20358 148 4036 5314 20360
spec 20346 5 20347
subst 20355 20356 12014 20361 20362
refl 20311
law 20364
subst 20354 20309 12014 20363 20365
subst 20315 20316 20274 20352 20366
* 12024 25
+ 20312 20344
= 20368 20369
* 4023 8
* 4023 5
+ 20372 4083
= 20371 20373
all 20374
spec 74 3403 2298
spec 20375 5 20376
spec 20370 3383 20377
subst 20308 20311 20274 20367 20378
refl 20305
law 20380
subst 20307 20299 20274 20379 20381
+ 1 20302
= 20303 20383
refl 20300
law 20385
subst 20384 20018 20008 20023 20386
subst 20304 20305 20275 20382 20387
* 20125 1
+ 59 20344
= 20389 20390
spec 79 3403 19180
spec 20391 19744 20392
subst 20273 20300 20275 20388 20393
subst 20273 20275 20130 20298 20394
refl 20270
law 20396
subst 20272 20264 20130 20395 20397
+ 1 20267
= 20268 20399
= 20266 1
+ 233 3494
* 51 5848
+ 3599 20403
= 20404 1
+ 5 3494
+ 17 20403
= 20407 25
spec 56 3383 2298
refl 20406
law 20410
subst 20408 3494 3383 20409 20411
+ 1 20403
= 20404 20413
refl 20402
law 20415
subst 20414 233 5 3610 20416
subst 20405 20406 19744 20412 20417
* 51 25
+ 3599 55
= 20419 20420
spec 12664 5 12665
spec 20421 3383 20422
subst 20401 20402 19744 20418 20423
refl 20265
law 20425
subst 20400 20263 19744 20424 20426
subst 20269 20270 20131 20398 20427
* 20126 1
+ 55 20389
= 20429 20430
spec 3562 20122 3563
spec 20431 19744 20432
subst 20128 20265 20131 20428 20433
subst 20128 20131 20053 20262 20434
* 20123 516
* 20126 19682
= 20437 20429
refl 20436
law 20439
subst 20438 516 19744 20031 20440
* 1 19682
= 19683 20442
= 737 1
+ 20122 51
+ 20125 51
= 20446 1
+ 51 3403
+ 1 20448
+ 5 302
= 20450 6967
spec 34 1 2298
spec 33 51 20452
spec 20451 3403 20453
+ 3403 51
+ 1 20455
+ 12024 51
+ 5 20457
= 20458 8
+ 12024 1
+ 1 12024
= 20460 20461
spec 15 3403 2298
spec 20462 51 20463
refl 20456
law 20465
subst 20459 20455 20448 20464 20466
+ 20125 1
+ 5 20460
= 20468 20469
spec 22 3403 19067
spec 20470 51 20471
subst 20447 20456 20449 20467 20472
subst 20447 20449 20123 20454 20473
s 20122
= 1 20446
+ 20122 0
s 20477
+ 20125 0
s 20479
= 20480 193
add0 20122
law 20482
refl 20478
law 20484
subst 20481 20477 20122 20483 20485
addS 20122 0
law 20487
subst 20447 20478 20475 20486 20488
refl 20445
law 20490
subst 20476 20445 20475 20489 20491
= 737 193
= 639 1
* 4859 1
* 5302 5
= 20496 1
+ 55 324
+ 233 3414
= 20499 1
+ 1 324
+ 5 3414
= 20502 8
spec 5312 1 5313
refl 20501
law 20505
subst 20503 324 3403 20504 20506
+ 1 3414
= 20499 20508
refl 20498
law 20510
subst 20509 55 1 13163 20511
subst 20500 20501 20122 20507 20512
spec 5326 1 5327
subst 20497 20498 20122 20513 20514
= 639 64
refl 374
law 20517
subst 20516 369 4859 5290 20518
subst 20494 20495 20122 20515 20519
refl 515
law 20521
subst 20493 374 20122 20520 20522
subst 20444 20475 20445 20492 20523
subst 20444 20445 20123 20474 20524
refl 517
law 20526
subst 20443 515 20123 20525 20527
subst 20121 20436 20124 20441 20528
subst 20121 20124 20053 20435 20529
refl 518
law 20531
subst 20120 517 20053 20530 20532
subst 19685 20054 19695 20119 20533
subst 19685 19695 522 20049 20534
gen 20535
gen 20536
gen 20537
gen 20538
mp 527 19681 20539
intro 20540
imp 494 18505
all 20542
imp 20543 89
all 20544
imp 20545 89
imp 204 20546
all 20547
spec 20547 1 2298
spec 92 1 2298
mp 92 20549 20550
intro 20551
imp 373 18505
all 20553
imp 20554 89
all 20555
imp 20556 89
imp 450 20557
imp 20547 20558
all 20559
imp 1230 505
all 20561
imp 20562 89
all 20563
imp 20564 89
imp 97 20565
ind 20547
* 6 112
s 20568
* 20569 1
* 253 0
s 20571
= 20570 20572
imp 20573 89
all 20574
imp 20575 89
imp 1230 20576
all 20577
spec 20563 0 2298
spec 181 1 2298
imp 97 186
imp 251 20581
all 15462
spec 125 193 2298
spec 20583 0 20584
spec 20582 1 20585
mp 1230 20586 2298
mp 97 20587 8403
mp 180 20580 20588
intro 20589
dne 20590
intro 20591
gen 20592
mp 20578 20579 20593
intro 20594
intro 20595
mp 20566 20567 20596
spec 17751 5 17752
mp 102 20598 17754
mp 450 20599 2298
mp 204 2298 20600
* 17243 17
s 20602
= 18515 20603
imp 20604 89
all 20605
imp 20606 89
imp 9913 20607
all 20608
imp 20609 89
all 20610
imp 20611 89
* 455 5
= 20613 18706
imp 20614 89
all 20615
imp 20616 89
imp 20617 89
all 20618
* 585 5
= 20620 18717
imp 20621 89
all 20622
imp 20623 89
imp 20624 89
all 20625
imp 20626 89
imp 9876 20627
imp 9709 20628
imp 17241 20629
imp 17234 20630
imp 16807 17291
imp 315 20632
all 20633
* 756 5
s 18742
= 20635 20636
imp 20637 89
all 20638
imp 20639 89
imp 20640 89
all 20641
imp 20642 89
imp 450 20643
imp 8528 20644
imp 20634 20645
imp 17287 20646
all 20647
= 302 590
imp 20649 89
all 20650
imp 20651 89
= 59 761
imp 20653 89
all 20654
imp 20655 89
imp 434 20656
imp 315 20657
all 20658
* 789 5
* 16531 1
s 20661
= 20660 20662
imp 20663 89
all 20664
imp 20665 89
imp 20666 89
all 20667
imp 20668 89
imp 450 20669
imp 446 20670
imp 20659 20671
imp 20652 20672
all 20673
all 20674
spec 471 112 2298
spec 20675 17 20676
spec 20648 17 20677
spec 20631 5 20678
mp 430 20679 2298
mp 442 20680 2298
spec 92 17 2298
mp 9653 20681 20682
mp 811 20683 2298
= 7 634
imp 20685 89
all 20686
imp 20687 89
* 18846 17
s 20689
= 18878 20690
imp 20691 89
all 20692
imp 20693 89
imp 20688 20694
all 20695
imp 20696 89
all 20697
imp 20698 89
= 7 844
imp 20700 89
all 20701
imp 20702 89
* 17504 1
* 17535 17
s 20705
= 20704 20706
imp 20707 89
all 20708
imp 20709 89
imp 20703 20710
all 20711
imp 20712 89
all 20713
imp 20714 89
* 127 20690
+ 20716 17
* 18846 20717
s 20718
= 18878 20719
imp 20720 89
all 20721
imp 20722 89
imp 20688 20723
all 20724
* 17 18706
+ 20726 1
spec 20713 20727 2298
* 789 1
= 20729 5
imp 20730 89
all 20731
imp 20732 89
s 18951
* 18564 20734
* 112 20734
+ 20736 5
* 17243 20737
s 20738
= 1 20719
* 18846 1
s 20741
* 127 20742
+ 20743 1
* 18846 20744
s 20745
* 18848 20742
= 20746 20747
* 17535 1
s 20749
* 5 20750
+ 20751 1
* 17535 20752
s 20753
* 17535 5
s 20755
* 20756 20750
= 20754 20757
all 20758
spec 482 17243 2298
spec 20759 112 20760
spec 20748 5 20761
refl 20739
law 20763
subst 20740 20739 20735 20762 20764
imp 2638 89
* 18848 20690
= 18878 20767
imp 20768 89
all 20769
imp 20770 89
* 17535 435
s 20772
= 20729 20773
imp 20774 89
all 20775
imp 20776 89
* 20773 5
= 20729 20778
imp 20779 89
all 20780
imp 20781 89
imp 20777 20782
= 18798 17
imp 20784 89
all 20785
imp 20786 89
= 18798 69
imp 20788 89
all 20789
imp 20790 89
imp 20787 20791
all 20792
* 193 583
s 20794
spec 335 20795 2298
spec 20793 18564 20796
spec 20783 20734 20797
= 7 435
imp 20799 89
all 20800
imp 20801 89
= 20704 20773
imp 20803 89
all 20804
imp 20805 89
imp 18875 20806
spec 20807 1 2298
spec 209 127 18452
spec 338 1 2298
spec 337 127 20810
mp 20688 20811 2298
mp 5360 20809 20812
mp 20766 20813 2298
mp 20802 20808 20814
mp 18882 20798 20815
mp 20771 2298 20816
intro 20817
* 17535 112
s 20819
* 20773 20820
= 20704 20821
imp 20822 89
all 20823
imp 20824 89
subst 7968 1 127 2298 8019
* 844 761
s 20827
* 20828 1
= 20829 5
imp 20830 89
all 20831
imp 20832 89
* 20734 18564
= 1 20767
* 18848 1
* 1 18848
= 20836 20837
spec 66 18564 2298
spec 20838 20734 20839
refl 20735
law 20841
subst 20835 20735 20834 20840 20842
* 16501 1
= 20844 20690
imp 20845 89
all 20846
imp 20847 89
= 20829 20820
imp 20849 89
all 20850
imp 20851 89
* 20820 5
= 20829 20853
imp 20854 89
all 20855
imp 20856 89
imp 20852 20857
* 938 794
s 20859
* 20860 1
= 20861 17
imp 20862 89
all 20863
imp 20864 89
= 20861 69
imp 20866 89
all 20867
imp 20868 89
imp 20865 20869
all 20870
spec 335 16472 2298
spec 20871 20734 20872
spec 20858 18564 20873
* 16472 17
= 20875 20734
spec 20846 17 2298
mp 20876 20877 2298
intro 20878
mp 20848 20874 20879
subst 20833 20834 20735 20843 20880
subst 20825 127 1 20826 20881
mp 20771 2298 20882
intro 20883
mp 20766 20818 20884
intro 20885
dne 20886
subst 20733 20735 20739 20765 20887
intro 20888
gen 20889
mp 20725 20728 20890
intro 20891
mp 20715 2298 20892
intro 20893
gen 20894
mp 20616 2298 20895
intro 20896
dne 20897
mp 20699 2298 20898
intro 20899
gen 20900
mp 20619 20684 20901
intro 20902
dne 20903
mp 20612 2298 20904
intro 20905
gen 20906
mp 20545 20601 20907
intro 20908
dne 20909
intro 20910
intro 20911
gen 20912
mp 20560 20597 20913
mp 20548 20552 20914
intro 20915
intro 20916
gen 20917
gen 20918
mp 514 20541 20919
intro 20920
s 148
* 17 20922
+ 20923 5
* 112 20924
s 20925
= 20926 1
* 17 17
* 5 20928
* 1 20929
+ 3617 3364
+ 20930 20931
+ 51 20932
s 419
* 20934 20922
= 1 20935
= 20935 1
+ 51 3364
+ 51 3617
* 20938 20939
+ 51 3383
+ 51 4036
* 20941 20942
= 20943 1
+ 20930 3364
+ 20939 20945
* 5 19688
+ 20947 3383
+ 20942 20948
= 20949 1
+ 3617 20945
+ 51 20951
+ 4036 20948
+ 51 20953
= 20954 302
+ 20947 1
+ 4036 20956
+ 20947 4038
= 20957 20958
+ 12056 8
+ 12056 1
+ 5 20961
= 20960 20962
all 20963
spec 34 3617 2298
spec 20964 20930 20965
spec 20959 3364 20966
refl 20952
law 20968
subst 20955 20951 20932 20967 20969
+ 20942 1
+ 51 4038
= 20971 20972
spec 6969 3617 6970
spec 20973 20945 20974
subst 20950 20952 20933 20970 20975
* 51 20939
* 3364 20939
+ 20977 20978
* 51 20942
* 3383 20942
+ 20980 20981
= 20982 1
+ 20939 20978
+ 20942 20981
= 20985 20971
= 20981 1
+ 3364 20930
+ 1 3383
= 3385 20989
spec 15 3364 2298
spec 20990 20930 20991
* 3364 3617
+ 19967 20993
* 3383 51
* 3383 4036
+ 20995 20996
= 20997 1
+ 3364 20993
+ 3383 20996
= 21000 3385
= 20996 1
* 1 20928
* 5 21003
* 5 19687
* 17 21005
= 21006 1
* 64 20928
spec 12728 20928 12729
* 59 20928
* 69 19687
* 1 19687
= 21011 21012
refl 21010
law 21014
subst 21013 59 64 12764 21015
= 1 21011
spec 84 20928 12769
subst 21017 21010 21004 21018 21015
subst 21007 21010 21008 21016 21019
subst 21007 21008 20930 21009 21020
* 17 3617
* 5 21022
* 112 4036
* 17 21024
= 21025 70
= 21024 1
* 3617 17
spec 4044 17 4046
* 70 17
* 148 112
= 21031 3403
refl 21030
law 21033
subst 21032 70 3617 4052 21034
= 1 21031
spec 3394 17 4057
subst 21036 21030 21022 21037 21034
subst 21027 21030 21028 21035 21038
subst 21027 21028 21003 21029 21039
refl 21023
law 21041
subst 21026 21022 21003 21040 21042
spec 3391 3617 3397
subst 21002 21023 21004 21043 21044
subst 21002 21004 20930 21021 21045
refl 20999
law 21047
subst 21001 20993 20930 21046 21048
+ 1 20996
= 20997 21050
spec 53 3364 2298
refl 20994
law 21053
subst 21051 19967 3364 21052 21054
subst 20998 20999 20988 21049 21055
* 3383 302
+ 20995 3389
= 21057 21058
* 5848 8
* 5848 5
+ 21061 5851
= 21060 21062
all 21063
spec 74 3364 2298
spec 21064 51 21065
spec 21059 3617 21066
subst 20987 20994 20988 21056 21067
subst 20987 20988 20945 20992 21068
refl 20984
law 21070
subst 20986 20978 20945 21069 21071
+ 1 20981
= 20982 21073
= 20980 1
* 51 51
* 51 3617
+ 21076 21077
* 51 4036
+ 21076 21079
= 21080 1
+ 51 21077
+ 51 21079
= 21083 302
spec 56 3617 2298
refl 21082
law 21086
subst 21084 21077 3617 21085 21087
+ 1 21079
= 21080 21089
spec 56 51 2298
refl 21078
law 21092
subst 21090 21076 51 21091 21093
subst 21081 21082 20939 21088 21094
* 51 302
+ 21076 55
= 21096 21097
spec 12664 51 12665
spec 21098 3617 21099
subst 21075 21078 20939 21095 21100
refl 20979
law 21102
subst 21074 20977 20939 21101 21103
subst 20983 20984 20946 21072 21104
* 20941 1
+ 55 3389
= 21106 21107
spec 3562 3364 3563
spec 21108 20939 21109
subst 20944 20979 20946 21105 21110
subst 20944 20946 20933 20976 21111
* 20938 473
* 20941 20922
= 21114 21106
= 20922 1
+ 3617 51
= 4038 4864
spec 15 3617 2298
spec 21118 51 21119
s 3617
+ 4036 51
= 1 21122
= 21122 1
+ 3617 0
s 21125
+ 4036 0
s 21127
= 21128 193
add0 3617
law 21130
refl 21126
law 21132
subst 21129 21125 3617 21131 21133
addS 3617 0
law 21135
subst 21124 21126 21121 21134 21136
refl 21117
law 21138
subst 21123 21117 21121 21137 21139
= 20922 193
refl 473
law 21142
subst 21141 70 3617 4052 21143
subst 21116 21121 21117 21140 21144
subst 21116 21117 20939 21120 21145
refl 21113
law 21147
subst 21115 473 20939 21146 21148
* 1 20922
= 20935 21150
= 20934 1
+ 3364 51
spec 20990 51 20991
s 3364
+ 3383 51
= 1 21156
= 21156 1
+ 3364 0
s 21159
+ 3383 0
s 21161
= 21162 193
add0 3364
law 21164
refl 21160
law 21166
subst 21163 21159 3364 21165 21167
addS 3364 0
law 21169
subst 21158 21160 21155 21168 21170
refl 21153
law 21172
subst 21157 21153 21155 21171 21173
= 20934 193
refl 478
law 21176
subst 21175 69 3364 3406 21177
subst 21152 21155 21153 21174 21178
subst 21152 21153 20938 21154 21179
refl 479
law 21181
subst 21151 478 20938 21180 21182
subst 20937 21113 20940 21149 21183
subst 20937 20940 20933 21112 21184
subst 20936 479 20933 21185 21182
+ 20932 51
+ 4036 3383
+ 20947 21188
+ 21189 51
= 21190 1
+ 51 20931
+ 20930 21192
+ 20947 302
+ 51 20956
= 21194 21195
* 17 19709
+ 21197 8
+ 21197 1
+ 5 21199
= 21198 21200
all 21201
spec 34 20930 2298
spec 21202 51 21203
spec 21196 20931 21204
+ 20931 51
+ 20930 21206
+ 21188 51
+ 20947 21208
= 21209 20956
= 21208 1
+ 3617 20938
+ 4036 302
= 21213 20972
spec 20964 51 20965
spec 21214 3364 21215
+ 3617 21153
+ 4036 21156
= 21218 4038
refl 21217
law 21220
subst 21219 21153 20938 21154 21221
+ 21188 1
+ 4036 3385
= 21223 21224
+ 12056 5
+ 21226 1
= 21227 20960
all 21228
spec 23 3617 2298
spec 21229 3364 21230
spec 21225 51 21231
subst 21211 21217 21212 21222 21232
subst 21211 21212 21192 21216 21233
refl 21207
law 21235
subst 21210 21206 21192 21234 21236
+ 21189 1
+ 20947 21223
= 21238 21239
+ 21197 5
+ 21241 1
= 21242 21198
all 21243
spec 23 20930 2298
spec 21244 20931 21245
spec 21240 51 21246
subst 21191 21207 21193 21237 21247
subst 21191 21193 20933 21205 21248
s 20932
= 1 21190
+ 20932 0
s 21252
+ 21189 0
s 21254
= 21255 193
add0 20932
law 21257
refl 21253
law 21259
subst 21256 21252 20932 21258 21260
addS 20932 0
law 21262
subst 21191 21253 21250 21261 21263
refl 21187
law 21265
subst 21251 21187 21250 21264 21266
= 20926 193
= 20925 1
* 1 3364
+ 21270 5
+ 1 21271
* 17 21272
* 5 3383
+ 21274 17
+ 5 21275
* 112 21276
= 21277 1
* 17 21271
+ 70 21279
* 112 21275
+ 148 21281
= 21282 1
+ 3617 21279
+ 4036 21281
= 21285 4038
= 21281 1
* 17 21270
+ 21288 69
* 112 21274
+ 21290 419
= 21291 1
+ 20930 69
+ 20947 419
= 21294 20956
refl 21293
law 21296
subst 21295 69 3364 3406 21297
+ 1 419
= 21291 21299
= 21290 1
* 17 3364
* 1 21302
* 5 20320
= 21304 59
= 20320 1
* 3364 17
spec 3391 17 3397
* 69 17
= 20326 3403
refl 21309
law 21311
subst 21310 69 3364 3406 21312
= 1 20326
spec 3413 17 3420
subst 21314 21309 21302 21315 21312
subst 21306 21309 21307 21313 21316
subst 21306 21307 20929 21308 21317
refl 21303
law 21319
subst 21305 21302 20929 21318 21320
* 3617 3364
spec 4044 3364 4046
* 70 3364
* 148 3383
= 21325 19686
refl 21324
law 21327
subst 21326 70 3617 4052 21328
= 1 21325
spec 3394 3364 4057
subst 21330 21324 21288 21331 21328
subst 21301 21324 21322 21329 21332
subst 21301 21322 21303 21323 21333
subst 21301 21303 20930 21321 21334
refl 21289
law 21336
subst 21300 21288 20930 21335 21337
subst 21292 21293 20945 21298 21338
+ 21274 1
* 112 21340
+ 21290 324
= 21341 21342
spec 3441 21270 3442
spec 21343 5 21344
subst 21287 21289 20945 21339 21345
refl 21284
law 21347
subst 21286 21279 20945 21346 21348
+ 1 21281
= 21282 21350
refl 21280
law 21352
subst 21351 70 3617 4052 21353
subst 21283 21284 20951 21349 21354
spec 3468 21271 4071
subst 21278 21280 20951 21355 21356
subst 21278 20951 20932 20967 21357
= 20925 324
= 20924 1
+ 21271 1
+ 21275 5
= 21362 1
+ 21270 13
+ 21274 8
+ 5 21340
= 21365 21366
* 17 5848
+ 21368 8
+ 21368 1
+ 5 21370
= 21369 21371
all 21372
spec 34 21270 2298
spec 21373 1 21374
spec 21367 5 21375
+ 21270 8
+ 21274 18
= 21378 21340
refl 21377
law 21380
subst 21379 8 13 19291 21381
+ 21275 1
+ 21274 25
= 21383 21384
+ 21368 5
+ 21386 1
= 21387 21369
all 21388
spec 23 21270 2298
spec 21389 5 21390
spec 21385 1 21391
subst 21363 21377 21364 21382 21392
subst 21363 21364 21272 21376 21393
= 20924 13
= 20923 1
* 5 20939
* 17 20942
= 21398 1
+ 5 21270
spec 18478 21270 18479
* 5 3617
+ 3453 21402
* 17 4036
+ 3455 21404
= 21405 1
+ 5 21402
+ 17 21404
= 21408 25
= 21404 1
* 64 17
spec 12728 17 12729
* 59 17
* 69 112
= 21414 3403
refl 21413
law 21416
subst 21415 59 64 12764 21417
= 1 21414
spec 84 17 12769
subst 21419 21413 21402 21420 21417
subst 21410 21413 21411 21418 21421
subst 21410 21411 21270 21412 21422
refl 21407
law 21424
subst 21409 21402 21270 21423 21425
+ 1 21404
= 21405 21427
refl 21403
law 21429
subst 21428 3453 5 3459 21430
subst 21406 21407 21400 21426 21431
spec 3465 3617 3471
subst 21399 21403 21400 21432 21433
subst 21399 21400 21271 21401 21434
= 20923 70
refl 474
law 21437
subst 21436 473 20939 21146 21438
subst 21396 21397 21271 21435 21439
refl 475
law 21441
subst 21395 474 21271 21440 21442
subst 21360 21361 21272 21394 21443
refl 476
law 21445
subst 21359 475 21272 21444 21446
subst 21269 21273 20932 21358 21447
refl 477
law 21449
subst 21268 476 20932 21448 21450
subst 20927 21250 21187 21267 21451
subst 20927 21187 20933 21249 21452
subst 20927 20933 479 21186 21453
gen 21454
gen 21455
gen 21456
mp 483 20921 21457
intro 21458
* 15866 5
* 16472 1
s 21461
= 21460 21462
imp 21463 89
all 21464
imp 21465 89
imp 21466 89
all 21467
imp 21468 89
= 58 435
imp 21470 89
all 21471
spec 17240 193 2298
spec 306 1 2298
mp 306 21473 21474
imp 706 186
imp 17104 21476
spec 20583 17 20584
spec 21477 112 21478
+ 193 5
= 21480 17
spec 492 5 2298
+ 6 17
= 21483 1
+ 51 13
+ 168 5
= 1 21486
= 21486 1
+ 4857 5
= 21489 1
+ 51 18
= 21491 302
refl 6967
law 21493
subst 21492 8 13 19291 21494
+ 4857 1
+ 51 25
= 21496 21497
spec 6969 5 6970
spec 21498 1 21499
subst 21490 6967 21485 21495 21500
= 21486 13
= 168 1
+ 5 51
spec 18478 51 18479
= 1 2287
= 2287 1
s 10071
= 4886 193
refl 21508
law 21510
subst 21509 10071 5 10303 21511
addS 5 0
law 21513
subst 21507 21508 6 21512 21514
refl 21504
law 21516
subst 21506 21504 6 21515 21517
subst 21503 21504 3558 21505 21518
refl 7
law 21520
subst 21502 6 3558 21519 21521
subst 21488 6966 21485 21501 21522
subst 21487 7 21485 21523 21521
+ 302 5
spec 6969 1 6970
spec 6968 5 21526
= 21483 42
= 6 1
+ 1 51
spec 15 1 2298
spec 14 51 21531
= 1 21504
= 21504 1
+ 1 0
s 21535
= 21508 193
add0 1
law 21538
refl 21536
law 21540
subst 21537 21535 1 21539 21541
addS 1 0
law 21543
subst 21534 21536 193 21542 21544
refl 21530
law 21546
subst 21533 21530 193 21545 21547
subst 21529 21530 302 21532 21548
refl 21480
law 21550
subst 21528 193 302 21549 21551
subst 21484 21525 21485 21527 21552
subst 21484 21485 7 21524 21553
subst 21484 7 17 2298 21554
mp 21481 21482 21555
intro 21556
mp 494 21479 21557
mp 1770 21558 2298
mp 9876 21475 21559
* 17386 5
s 20844
= 21561 21562
imp 21563 89
all 21564
imp 21565 89
imp 21566 89
all 21567
imp 21568 89
* 15866 1
* 15865 15865
* 15865 21571
s 21572
= 21570 21573
imp 21574 89
all 21575
= 302 15865
imp 21577 89
all 21578
imp 21579 89
spec 417 451 2298
spec 10681 435 10682
mp 10671 21582 10684
mp 17287 21583 2298
mp 21580 21581 21584
* 634 761
s 21586
* 21587 5
s 20829
= 21588 21589
imp 21590 89
all 21591
imp 21592 89
imp 21593 89
all 21594
imp 21595 89
* 632 17385
* 4849 21597
+ 21598 5
* 17386 21599
= 21600 21562
imp 21601 89
all 21602
imp 21603 89
* 369 15865
* 2161 21605
+ 21606 1
spec 21594 21607 2298
* 15866 21607
* 16472 21606
s 21610
= 21609 21611
spec 21602 21606 2298
= 21600 1
* 15866 21606
+ 21615 21570
* 17386 21598
+ 21617 21561
= 21618 1
+ 21615 21573
* 17385 17385
* 17385 21621
s 21622
+ 21617 21623
= 21624 1
* 584 21606
s 21626
+ 21615 21627
* 16410 21598
s 21629
+ 21617 21630
= 21631 1
+ 15866 584
* 21633 21606
s 21634
+ 17386 16410
* 21636 21598
s 21637
* 1 21598
s 21639
= 21638 21640
= 1 16501
= 16501 1
+ 369 168
* 21644 583
s 21645
+ 632 369
* 21647 590
s 21648
= 21649 1
+ 15865 584
s 21651
= 1 21636
+ 17386 1
+ 17385 1
s 21655
= 21654 21656
spec 11 15865 2298
spec 21657 584 21658
refl 21633
law 21660
subst 21653 21633 21652 21659 21661
= 21649 193
* 21647 1
+ 642 374
= 21664 21665
+ 634 5
* 21667 1
+ 10813 59
= 21668 21669
all 21670
spec 80 369 2298
spec 21671 168 21672
spec 21666 583 21673
refl 21646
law 21675
subst 21663 21645 21651 21674 21676
subst 21650 21652 21633 21662 21677
s 3401
= 16501 21679
s 1455
= 1 21647
addS 369 17
law 21683
refl 21644
law 21685
subst 21682 21644 21681 21684 21686
= 634 193
+ 632 112
= 1 21689
refl 1455
law 21691
subst 21690 1455 127 2298 21692
refl 632
law 21694
subst 21688 127 1455 21693 21695
subst 19261 21681 21644 21687 21696
refl 16472
law 21698
subst 21680 632 21644 21697 21699
subst 21643 21646 21633 21678 21700
subst 21642 16472 21633 21701 21699
refl 21635
law 21703
subst 21641 21633 16472 21702 21704
+ 21615 21626
s 21706
+ 21617 21629
s 21708
= 21709 193
= 1 21637
* 21636 1
* 17386 1
* 16410 1
+ 21713 21714
= 21712 21715
+ 21587 5
* 21717 1
* 21587 1
+ 21719 59
= 21718 21720
all 21721
spec 80 15866 2298
spec 21722 584 21723
spec 21716 21606 21724
refl 21634
law 21726
subst 21711 21634 21706 21725 21727
refl 21707
law 21729
subst 21710 21706 21634 21728 21730
addS 21615 21626
law 21732
subst 21632 21707 21635 21731 21733
subst 21632 21635 21611 21705 21734
+ 21617 193
= 21624 21736
= 1 21629
= 21629 1
* 168 2161
* 583 21605
* 21740 21741
* 590 21597
* 1 21743
= 21744 21622
* 369 4849
= 1 21746
= 21746 1
* 369 267
* 632 15630
= 21750 642
refl 21749
law 21752
subst 21751 267 583 2298 21753
+ 21274 4036
+ 3364 21755
+ 5 21756
= 1 21750
= 21750 1
+ 5 3364
* 4859 21760
* 5302 19690
= 21762 1
+ 21760 21755
+ 19690 1
+ 17 3385
= 21765 21766
spec 19026 3364 19027
spec 21767 21755 21768
* 51 21760
* 112 21760
+ 21770 21771
* 51 19690
* 127 19690
+ 21773 21774
= 21775 1
+ 21760 21771
+ 19690 21774
= 21778 21765
= 21774 1
+ 4036 21274
+ 1 12056
= 20961 21782
spec 15 4036 2298
spec 21783 21274 21784
* 112 3364
+ 148 21786
* 127 3383
+ 146 21788
= 21789 1
+ 4036 21786
+ 12056 21788
= 21792 20961
= 21788 1
* 5 419
* 17 8062
= 21796 70
refl 21795
law 21798
subst 21797 419 3383 20027 21799
* 4036 17
* 12056 1
* 17 3438
= 21802 21803
spec 3395 112 3396
spec 21804 17 21805
* 148 17
* 146 112
= 21808 3403
refl 21807
law 21810
subst 21809 148 4036 5314 21811
= 1 21808
* 146 1
* 127 70
= 21814 21815
spec 12505 5 12506
spec 21816 17 21817
subst 21813 21807 21786 21818 21811
subst 21794 21807 21801 21812 21819
subst 21794 21801 21795 21806 21820
subst 21794 21795 21274 21800 21821
refl 21791
law 21823
subst 21793 21786 21274 21822 21824
+ 1 21788
= 21789 21826
refl 21787
law 21828
subst 21827 148 4036 5314 21829
subst 21790 21791 21781 21825 21830
* 127 25
+ 146 3438
= 21832 21833
* 435 8
+ 5601 4092
= 21835 21836
all 21837
spec 74 112 2298
spec 21838 5 21839
spec 21834 3364 21840
subst 21780 21787 21781 21831 21841
subst 21780 21781 21755 21785 21842
refl 21777
law 21844
subst 21779 21771 21755 21843 21845
+ 1 21774
= 21775 21847
= 21773 1
+ 233 3491
+ 3599 3494
= 21851 1
+ 5 3491
+ 17 3494
= 21854 25
refl 21853
law 21856
subst 21855 3491 3364 3550 21857
+ 1 3494
= 21851 21859
refl 21850
law 21861
subst 21860 233 5 3610 21862
subst 21852 21853 21760 21858 21863
spec 20421 3364 20422
subst 21849 21850 21760 21864 21865
refl 21772
law 21867
subst 21848 21770 21760 21866 21868
subst 21776 21777 21764 21846 21869
spec 5326 21760 5327
subst 21763 21772 21764 21870 21871
subst 21763 21764 21757 21769 21872
* 4859 267
* 5302 15630
= 21875 5324
= 15630 1
* 4857 5
* 4859 17
= 21879 1
+ 233 69
+ 3599 419
= 21882 1
+ 5 69
+ 17 419
= 21885 25
refl 21884
law 21887
subst 21886 69 3364 3406 21888
= 21882 21299
refl 21881
law 21891
subst 21890 233 5 3610 21892
subst 21883 21884 21760 21889 21893
= 20495 20498
spec 3562 17 3563
spec 21895 5 21896
subst 21880 21881 21760 21894 21897
= 15630 3617
refl 267
law 21900
subst 21899 168 4857 4901 21901
subst 21877 21878 21760 21898 21902
refl 21874
law 21904
subst 21876 267 21760 21903 21905
* 1 15630
= 21750 21907
subst 21908 369 4859 5290 21753
subst 21759 21874 21761 21906 21909
subst 21759 21761 21757 21873 21910
subst 21758 21749 21757 21911 21753
* 4857 5299
+ 17 12056
* 4859 21914
= 21915 1
+ 3364 21274
+ 5299 21917
+ 3383 21368
+ 21914 21919
= 21920 1
+ 4036 21917
+ 5 21922
+ 12056 21919
+ 17 21924
= 21925 25
= 21924 1
+ 3364 21781
+ 12056 21368
+ 3383 21929
= 21930 3385
refl 21928
law 21932
subst 21931 21781 21755 21785 21933
+ 12056 3385
+ 3383 20961
= 21935 21936
+ 12015 8
+ 12015 1
+ 5 21939
= 21938 21940
all 21941
spec 34 4036 2298
spec 21942 3364 21943
spec 21937 21274 21944
subst 21927 21928 21756 21934 21945
refl 21923
law 21947
subst 21926 21922 21756 21946 21948
+ 21914 1
+ 17 20961
= 21950 21951
spec 19026 4036 19027
spec 21952 21917 21953
subst 21921 21923 21757 21949 21954
* 51 5299
* 17 5299
+ 21956 21957
* 51 21914
* 112 21914
+ 21959 21960
= 21961 1
+ 5299 21957
+ 21914 21960
= 21964 21950
= 21960 1
+ 69 21404
* 112 12056
+ 419 21968
= 21969 1
+ 3364 21404
+ 3383 21968
= 21972 3385
= 21968 1
* 3364 112
spec 3391 112 3397
* 419 127
= 21977 5311
refl 21414
law 21979
subst 21978 69 3364 3406 21980
= 1 21977
spec 3413 112 3420
subst 21982 21414 21404 21983 21980
subst 21974 21414 21975 21981 21984
subst 21974 21975 21274 21976 21985
refl 21971
law 21987
subst 21973 21404 21274 21986 21988
+ 1 21968
= 21969 21990
refl 21967
law 21992
subst 21991 69 3364 3406 21993
subst 21970 21971 21917 21989 21994
spec 3436 4036 3443
subst 21966 21967 21917 21995 21996
refl 21963
law 21998
subst 21965 21957 21917 21997 21999
+ 1 21960
= 21961 22001
= 21959 1
+ 233 21079
* 51 12056
+ 3599 22005
= 22006 1
+ 5 21079
+ 17 22005
= 22009 25
spec 56 4036 2298
refl 22008
law 22012
subst 22010 21079 4036 22011 22013
+ 1 22005
= 22006 22015
refl 22004
law 22017
subst 22016 233 5 3610 22018
subst 22007 22008 5299 22014 22019
spec 20421 4036 20422
subst 22003 22004 5299 22020 22021
refl 21958
law 22023
subst 22002 21956 5299 22022 22024
subst 21962 21963 21918 22000 22025
spec 21895 5299 21896
subst 21916 21958 21918 22026 22027
subst 21916 21918 21757 21955 22028
* 4857 2161
* 4859 4849
= 22031 20495
refl 22030
law 22033
subst 22032 2161 5299 5334 22034
* 1 4849
= 21746 22036
refl 21740
law 22038
subst 22037 168 4857 4901 22039
subst 21748 22030 21913 22035 22040
subst 21748 21913 21757 22029 22041
subst 21748 21757 21749 21912 22042
subst 21748 21749 15865 21754 22043
subst 21747 21740 15865 22044 22039
* 17385 1
= 22046 21622
= 1 21743
= 21743 1
* 583 369
* 22050 15865
* 590 632
* 22052 17385
* 1 17385
= 22053 22054
spec 3508 369 3509
refl 22051
law 22057
subst 22055 22050 15865 22056 22058
= 1 22053
* 22052 1
* 590 642
= 22061 22062
spec 3537 369 3538
spec 22063 15865 22064
subst 22060 22051 21741 22065 22058
subst 22049 22051 21571 22059 22066
refl 21741
law 22068
subst 22048 21741 21571 22067 22069
refl 21572
law 22071
subst 22047 21571 21741 22070 22072
subst 21745 15865 21740 22045 22073
* 4849 1
* 16410 22075
* 21746 3507
= 22076 22077
* 16456 59
* 639 5630
= 22079 22080
all 22081
* 2620 59
* 1376 70
= 22083 22084
all 22085
all 22086
spec 425 168 2298
spec 22087 583 22088
spec 22082 2161 22089
spec 22078 21605 22090
subst 21739 21742 21572 22074 22091
refl 21626
law 22093
subst 21738 21626 21572 22092 22094
refl 21620
law 22096
subst 21737 21572 21626 22095 22097
subst 21625 21628 21611 21735 22098
+ 21617 1
= 21618 22100
refl 21616
law 22102
subst 22101 21570 21573 2298 22103
subst 21619 21620 21611 22099 22104
+ 21598 1
* 17386 22106
+ 21617 21713
= 22107 22108
* 21587 8
+ 21588 21719
= 22110 22111
all 22112
spec 74 15866 2298
spec 22113 21606 22114
spec 22109 1 22115
subst 21614 21616 21611 22105 22116
mp 21612 21613 22117
intro 22118
mp 21604 21608 22119
intro 22120
mp 21596 2298 22121
intro 22122
gen 22123
mp 21576 21585 22124
intro 22125
dne 22126
mp 21569 2298 22127
intro 22128
gen 22129
mp 21472 21560 22130
intro 22131
dne 22132
mp 21469 2298 22133
intro 22134
gen 22135
mp 449 2298 22136
intro 22137
dne 22138
intro 22139
intro 22140
intro 22141
intro 22142
gen 22143
gen 22144
gen 22145
gen 22146
mp 472 21459 22147
intro 22148
* 8062 69
= 22150 1
* 112 83
* 112 69
* 127 22153
= 22154 1
* 112 12727
* 146 148
= 1 22157
spec 21816 70 21817
refl 421
law 22160
subst 22158 421 22156 22159 22161
= 22154 3438
= 22153 1
* 17 148
= 1 22165
= 22165 1
= 22165 70
refl 12727
law 22169
subst 22168 70 3617 4052 22170
subst 22167 21402 21270 21423 22171
subst 22166 12727 21270 22172 22170
* 17 64
= 21786 1
* 1 69
= 21795 59
refl 22176
law 22178
subst 22177 69 3364 3406 22179
* 3617 5
spec 4044 5 4046
* 70 5
= 21807 3617
refl 22183
law 22185
subst 22184 70 3617 4052 22186
= 1 21807
spec 3394 5 4057
subst 22188 22183 22174 22189 22186
subst 22175 22183 22181 22187 22190
subst 22175 22181 22176 22182 22191
subst 22175 22176 21270 22180 22192
= 22153 324
refl 83
law 22195
subst 22194 59 64 12764 22196
subst 22164 22174 21270 22193 22197
subst 22164 21270 12727 22173 22198
refl 22152
law 22200
subst 22163 83 12727 22199 22201
subst 22155 22156 421 22162 22202
spec 20335 59 20336
subst 22151 22152 421 22203 22204
gen 22205
gen 22206
gen 22207
gen 22208
mp 426 22149 22209
intro 22210
spec 408 1 2298
mp 315 22212 2298
* 17 20928
s 22214
= 1403 22215
imp 22216 89
all 22217
imp 22218 89
s 59
* 6 22220
= 22221 412
spec 22217 22220 2298
s 64
* 193 22224
* 1 1
* 1 22226
s 22227
= 22225 22228
subst 7921 5 193 2298 7964
* 6 5
s 22231
* 16102 22232
= 22233 1
+ 22226 22227
+ 22226 22235
+ 22226 22236
+ 1 22237
+ 1 22238
+ 1 22239
+ 51 22240
+ 51 22241
* 193 193
* 193 22243
s 22244
* 6 6
* 6 22246
s 22247
= 1 22248
= 22248 1
+ 22241 51
+ 410 411
+ 410 22252
+ 410 22253
+ 5 22254
+ 5 22255
+ 5 22256
+ 51 22257
+ 22258 51
= 22259 1
+ 22240 51
+ 51 22261
+ 22257 51
+ 51 22263
= 22264 302
= 22263 1
+ 51 22239
+ 1 22267
spec 20451 22239 20453
+ 22239 51
+ 1 22270
+ 22256 51
+ 5 22272
= 22273 8
= 22272 1
+ 51 22238
+ 1 22276
spec 20451 22238 20453
+ 22238 51
+ 1 22279
+ 22255 51
+ 5 22281
= 22282 8
= 22281 1
+ 51 22237
+ 1 22285
spec 20451 22237 20453
+ 22237 51
+ 1 22288
+ 22254 51
+ 5 22290
= 22291 8
= 22290 1
+ 51 22236
+ 22226 22294
+ 410 302
+ 410 1
+ 51 22297
= 22296 22298
+ 20928 8
+ 20928 1
+ 5 22301
= 22300 22302
all 22303
spec 34 22226 2298
spec 22304 51 22305
spec 22299 22236 22306
+ 22236 51
+ 22226 22308
+ 22253 51
+ 410 22310
= 22311 22297
= 22310 1
+ 51 22235
+ 22226 22314
spec 22299 22235 22306
+ 22235 51
+ 22226 22317
+ 22252 51
+ 410 22319
= 22320 22297
= 22319 1
+ 51 22227
+ 22226 22323
spec 22299 22227 22306
+ 22227 51
+ 22226 22326
+ 411 51
+ 410 22328
= 22329 22297
+ 411 1
+ 1 411
= 22331 22332
spec 15 22227 2298
spec 22333 51 22334
refl 22327
law 22336
subst 22330 22326 22323 22335 22337
+ 22252 1
+ 410 22331
= 22339 22340
+ 20928 5
+ 22342 1
= 22343 22300
all 22344
spec 23 22226 2298
spec 22345 22227 22346
spec 22341 51 22347
subst 22322 22327 22324 22338 22348
subst 22322 22324 22314 22325 22349
refl 22318
law 22351
subst 22321 22317 22314 22350 22352
+ 22253 1
+ 410 22339
= 22354 22355
spec 22345 22235 22346
spec 22356 51 22357
subst 22313 22318 22315 22353 22358
subst 22313 22315 22294 22316 22359
refl 22309
law 22361
subst 22312 22308 22294 22360 22362
+ 22254 1
+ 410 22354
= 22364 22365
spec 22345 22236 22346
spec 22366 51 22367
subst 22293 22309 22295 22363 22368
subst 22293 22295 22285 22307 22369
refl 22289
law 22371
subst 22292 22288 22285 22370 22372
+ 22255 1
+ 5 22364
= 22374 22375
spec 22 22237 19067
spec 22376 51 22377
subst 22284 22289 22286 22373 22378
subst 22284 22286 22276 22287 22379
refl 22280
law 22381
subst 22283 22279 22276 22380 22382
+ 22256 1
+ 5 22374
= 22384 22385
spec 22 22238 19067
spec 22386 51 22387
subst 22275 22280 22277 22383 22388
subst 22275 22277 22267 22278 22389
refl 22271
law 22391
subst 22274 22270 22267 22390 22392
+ 22257 1
+ 5 22384
= 22394 22395
spec 22 22239 19067
spec 22396 51 22397
subst 22266 22271 22268 22393 22398
subst 22266 22268 22241 22269 22399
refl 22262
law 22401
subst 22265 22261 22241 22400 22402
+ 22258 1
+ 51 22394
= 22404 22405
spec 6969 22240 6970
spec 22406 51 22407
subst 22260 22262 22242 22403 22408
s 22241
= 1 22259
+ 22241 0
s 22412
+ 22258 0
s 22414
= 22415 193
add0 22241
law 22417
refl 22413
law 22419
subst 22416 22412 22241 22418 22420
addS 22241 0
law 22422
subst 22260 22413 22410 22421 22423
refl 22251
law 22425
subst 22411 22251 22410 22424 22426
= 22248 193
= 22247 1
+ 1 22226
+ 1 22430
+ 51 22431
* 302 22432
+ 5 410
+ 5 22434
+ 51 22435
* 3558 22436
= 22437 1
+ 1 22236
+ 22432 22439
+ 5 22253
+ 22436 22441
= 22442 1
+ 22431 22439
+ 51 22444
+ 22435 22441
+ 51 22446
= 22447 302
= 22446 1
+ 22430 22439
+ 1 22450
+ 22434 22441
+ 5 22452
= 22453 8
= 22452 1
+ 22226 22439
+ 1 22456
+ 410 22441
+ 5 22458
= 22459 8
+ 410 8
+ 5 22297
= 22461 22462
spec 22304 1 22305
spec 22463 22236 22464
refl 22457
law 22466
subst 22460 22456 22238 22465 22467
+ 22434 1
= 22469 22462
spec 22 22226 19067
spec 22470 22439 22471
subst 22455 22457 22239 22468 22472
refl 22451
law 22474
subst 22454 22450 22239 22473 22475
+ 22435 1
+ 5 22469
= 22477 22478
spec 22 22430 19067
spec 22479 22439 22480
subst 22449 22451 22240 22476 22481
refl 22445
law 22483
subst 22448 22444 22240 22482 22484
+ 22436 1
+ 51 22477
= 22486 22487
spec 6969 22431 6970
spec 22488 22439 22489
subst 22443 22445 22241 22485 22490
* 51 22432
* 1 22432
+ 22492 22493
* 51 22436
* 5 22436
+ 22495 22496
= 22497 1
+ 22432 22493
+ 22436 22496
= 22500 22486
= 22496 1
* 1 22431
+ 52 22503
* 5 22435
+ 3453 22505
= 22506 1
+ 1 22503
+ 5 22505
= 22509 8
= 22505 1
* 1 22430
+ 22226 22512
* 5 22434
+ 410 22514
= 22515 22297
* 5 8
+ 410 59
= 22517 22518
spec 73 1 3978
spec 22519 22226 22520
refl 22513
law 22522
subst 22516 22512 22235 22521 22523
spec 22519 22430 22520
subst 22511 22513 22236 22524 22525
refl 22508
law 22527
subst 22510 22503 22236 22526 22528
+ 1 22505
= 22506 22530
refl 22504
law 22532
subst 22531 52 1 3971 22533
subst 22507 22508 22439 22529 22534
spec 3977 22431 3979
subst 22502 22504 22439 22535 22536
refl 22499
law 22538
subst 22501 22493 22439 22537 22539
+ 1 22496
= 22497 22541
= 22495 1
* 51 22431
+ 21076 22544
* 51 22435
+ 21076 22546
= 22547 1
+ 51 22544
+ 51 22546
= 22550 302
= 22546 1
* 51 22430
+ 55 22553
* 51 22434
+ 233 22555
= 22556 1
+ 1 22553
+ 5 22555
= 22559 8
= 22555 1
* 51 22226
+ 55 22562
* 51 410
+ 233 22564
= 22565 1
+ 1 22562
+ 5 22564
= 22568 8
spec 56 22226 2298
refl 22567
law 22571
subst 22569 22562 22226 22570 22572
+ 1 22564
= 22565 22574
refl 22563
law 22576
subst 22575 55 1 13163 22577
subst 22566 22567 22430 22573 22578
spec 12664 1 12665
spec 12663 22226 22580
subst 22561 22563 22430 22579 22581
refl 22558
law 22583
subst 22560 22553 22430 22582 22584
+ 1 22555
= 22556 22586
refl 22554
law 22588
subst 22587 55 1 13163 22589
subst 22557 22558 22431 22585 22590
spec 12663 22430 22580
subst 22552 22554 22431 22591 22592
refl 22549
law 22594
subst 22551 22544 22431 22593 22595
+ 1 22546
= 22547 22597
refl 22545
law 22599
subst 22598 21076 51 21091 22600
subst 22548 22549 22432 22596 22601
spec 21098 22431 21099
subst 22543 22545 22432 22602 22603
refl 22494
law 22605
subst 22542 22492 22432 22604 22606
subst 22498 22499 22440 22540 22607
spec 3562 1 3563
spec 3561 22432 22609
subst 22438 22494 22440 22608 22610
subst 22438 22440 22241 22491 22611
* 302 22243
* 3558 22246
= 22614 3559
= 22246 1
* 302 302
* 3558 3558
= 22618 1
+ 302 22430
spec 6968 22430 21526
* 1 302
+ 21096 22622
* 51 3558
* 5 3558
+ 22624 22625
= 22626 1
+ 302 22622
+ 3558 22625
= 22629 6966
= 22625 1
+ 52 22226
+ 3453 410
+ 1 410
= 22633 22634
refl 22632
law 22636
subst 22635 52 1 3971 22637
spec 3977 1 3979
subst 22631 22632 22430 22638 22639
refl 22628
law 22641
subst 22630 22622 22430 22640 22642
+ 1 22625
= 22626 22644
= 22624 1
+ 21076 233
= 22647 1
+ 51 55
+ 51 233
= 22650 302
refl 22649
law 22652
subst 22651 55 1 13163 22653
+ 1 233
= 22647 22655
refl 21097
law 22657
subst 22656 21076 51 21091 22658
subst 22648 22649 302 22654 22659
spec 21098 1 21099
subst 22646 21097 302 22660 22661
refl 22623
law 22663
subst 22645 21096 302 22662 22664
subst 22627 22628 22620 22643 22665
spec 3561 302 22609
subst 22619 22623 22620 22666 22667
subst 22619 22620 22432 22621 22668
* 302 193
* 3558 6
= 22671 3559
refl 22670
law 22673
subst 22672 193 302 21549 22674
* 1 6
= 22246 22676
refl 22243
law 22678
subst 22677 193 302 21549 22679
subst 22616 22670 22617 22675 22680
subst 22616 22617 22432 22669 22681
refl 22613
law 22683
subst 22615 22243 22432 22682 22684
* 1 22246
= 22247 22686
refl 22244
law 22688
subst 22687 193 302 21549 22689
subst 22429 22613 22433 22685 22690
subst 22429 22433 22241 22612 22691
refl 22245
law 22693
subst 22428 22244 22241 22692 22694
subst 22250 22410 22251 22427 22695
subst 22250 22251 22242 22409 22696
subst 22249 22245 22242 22697 22694
+ 51 302
+ 51 22430
* 22699 22700
+ 51 3558
+ 51 22434
* 22702 22703
= 22704 1
+ 1 22439
+ 51 22706
+ 22700 22707
+ 5 22441
+ 51 22709
+ 22703 22710
= 22711 1
+ 22430 22707
+ 51 22713
+ 22434 22710
+ 51 22715
= 22716 302
= 22715 1
+ 22226 22707
+ 1 22719
+ 410 22710
+ 5 22721
= 22722 8
= 22721 1
+ 22226 22706
+ 51 22725
+ 410 22709
+ 51 22727
= 22728 302
= 22727 1
spec 22463 22439 22464
subst 22730 22457 22239 22468 22731
refl 22726
law 22733
subst 22729 22725 22239 22732 22734
spec 22299 22706 22306
subst 22724 22726 22267 22735 22736
refl 22720
law 22738
subst 22723 22719 22267 22737 22739
spec 22470 22707 22471
subst 22718 22720 22268 22740 22741
subst 22718 22268 22241 22269 22742
refl 22714
law 22744
subst 22717 22713 22241 22743 22745
+ 22703 1
+ 51 22469
= 22747 22748
spec 6969 22430 6970
spec 22749 22707 22750
subst 22712 22714 22242 22746 22751
* 51 22700
* 302 22700
+ 22753 22754
* 51 22703
* 3558 22703
+ 22756 22757
= 22758 1
+ 22700 22754
+ 22703 22757
= 22761 22747
= 22757 1
+ 1 22235
+ 22700 22764
+ 5 22252
+ 22703 22766
= 22767 1
+ 22430 22764
+ 51 22769
+ 22434 22766
+ 51 22771
= 22772 302
= 22771 1
+ 22226 22764
+ 1 22775
+ 410 22766
+ 5 22777
= 22778 8
spec 22463 22235 22464
refl 22776
law 22781
subst 22779 22775 22439 22780 22782
spec 22470 22764 22471
subst 22774 22776 22706 22783 22784
refl 22770
law 22786
subst 22773 22769 22706 22785 22787
spec 22749 22764 22750
subst 22768 22770 22707 22788 22789
* 1 22700
+ 22753 22791
* 5 22703
+ 22756 22793
= 22794 1
+ 22700 22791
+ 22703 22793
= 22797 22747
= 22793 1
+ 52 22512
+ 3453 22514
= 22801 1
+ 1 22512
+ 5 22514
= 22804 8
refl 22803
law 22806
subst 22805 22512 22235 22521 22807
+ 1 22514
= 22801 22809
refl 22800
law 22811
subst 22810 52 1 3971 22812
subst 22802 22803 22764 22808 22813
spec 3977 22430 3979
subst 22799 22800 22764 22814 22815
refl 22796
law 22817
subst 22798 22791 22764 22816 22818
+ 1 22793
= 22794 22820
= 22756 1
+ 21076 22553
+ 21076 22555
= 22824 1
+ 51 22553
+ 51 22555
= 22827 302
refl 22826
law 22829
subst 22828 22553 22430 22582 22830
= 22824 22586
refl 22823
law 22833
subst 22832 21076 51 21091 22834
subst 22825 22826 22700 22831 22835
spec 21098 22430 21099
subst 22822 22823 22700 22836 22837
refl 22792
law 22839
subst 22821 22753 22700 22838 22840
subst 22795 22796 22765 22819 22841
spec 3561 22700 22609
subst 22763 22792 22765 22842 22843
subst 22763 22765 22707 22790 22844
refl 22760
law 22846
subst 22762 22754 22707 22845 22847
+ 1 22757
= 22758 22849
refl 22755
law 22851
subst 22850 22753 22700 22838 22852
subst 22759 22760 22708 22848 22853
* 22702 1
+ 55 3559
= 22855 22856
spec 3562 302 3563
spec 22857 22700 22858
subst 22705 22755 22708 22854 22859
subst 22705 22708 22242 22752 22860
* 193 1
s 22862
* 22699 22863
* 22702 22232
= 22865 22855
= 22232 1
+ 22430 51
+ 22434 51
= 22869 1
+ 51 22226
+ 1 22871
spec 20451 22226 20453
+ 22226 51
+ 1 22874
+ 410 51
+ 5 22876
= 22877 8
= 22297 22634
spec 15 22226 2298
spec 22879 51 22880
refl 22875
law 22882
subst 22878 22874 22871 22881 22883
spec 22470 51 22471
subst 22870 22875 22872 22884 22885
subst 22870 22872 22700 22873 22886
s 22430
= 1 22869
+ 22430 0
s 22890
+ 22434 0
s 22892
= 22893 193
add0 22430
law 22895
refl 22891
law 22897
subst 22894 22890 22430 22896 22898
addS 22430 0
law 22900
subst 22870 22891 22888 22899 22901
refl 22868
law 22903
subst 22889 22868 22888 22902 22904
= 22232 193
= 22231 1
* 302 1
* 3558 5
= 22909 1
+ 55 22226
+ 233 410
= 22912 22634
refl 22911
law 22914
subst 22913 55 1 13163 22915
spec 3561 1 22609
subst 22910 22911 22430 22916 22917
= 22231 64
refl 22862
law 22920
subst 22919 193 302 21549 22921
subst 22907 22908 22430 22918 22922
refl 22863
law 22924
subst 22906 22862 22430 22923 22925
subst 22867 22888 22868 22905 22926
subst 22867 22868 22700 22887 22927
refl 22864
law 22929
subst 22866 22863 22700 22928 22930
* 1 22232
= 22233 22932
s 193
= 16102 1
+ 302 51
+ 3558 51
= 22937 1
+ 51 21530
+ 51 21504
= 22940 302
refl 22939
law 22942
subst 22941 21530 302 21532 22943
spec 6968 51 21526
subst 22938 22939 22699 22944 22945
s 302
= 1 22937
+ 302 0
s 22949
+ 3558 0
s 22951
= 22952 193
add0 302
law 22954
refl 22950
law 22956
subst 22953 22949 302 22955 22957
addS 302 0
law 22959
subst 22938 22950 22947 22958 22960
refl 22936
law 22962
subst 22948 22936 22947 22961 22963
= 16102 193
refl 22934
law 22966
subst 22965 193 302 21549 22967
subst 22935 22947 22936 22964 22968
subst 22935 22936 22699 22946 22969
* 22934 22863
refl 22971
law 22972
subst 22933 22934 22699 22970 22973
subst 22234 22864 22701 22931 22974
subst 22234 22701 22242 22861 22975
subst 22234 22242 22245 22698 22976
subst 22229 193 5 22230 22977
mp 22222 22223 22978
intro 22979
mp 22219 2298 22980
intro 22981
gen 22982
mp 196 22213 22983
intro 22984
dne 22985
intro 22986
gen 22987
mp 418 22211 22988
intro 22989
spec 5411 1 5412
mp 315 22991 2298
mp 5409 22992 8439
intro 22993
mp 192 8451 22994
intro 22995
gen 22996
mp 409 22990 22997
intro 22998
imp 396 89
all 23000
= 17772 17
imp 23002 89
all 23003
imp 23004 89
imp 23005 89
imp 687 23006
imp 23007 89
imp 23008 89
all 23009
imp 23010 89
* 193 5
spec 386 23012 2298
spec 23011 17 23013
imp 695 89
all 23015
imp 23016 89
spec 23015 1 2298
imp 17779 695
* 452 1
+ 23020 5
= 23021 583
imp 23022 89
all 23023
imp 23024 89
imp 23025 89
imp 15595 23026
imp 23027 89
imp 23028 15604
all 23029
= 389 590
imp 23031 89
all 23032
imp 23033 89
imp 23034 89
imp 257 23035
imp 23036 89
= 590 259
imp 23038 89
all 23039
imp 23040 89
imp 23041 89
imp 257 23042
imp 23043 89
imp 23037 23044
all 23045
all 23046
spec 400 112 2298
spec 23047 17 23048
spec 23030 5 23049
spec 23019 1 23050
mp 396 23051 2298
mp 266 23018 23052
intro 23053
mp 23017 2298 23054
intro 23055
gen 23056
mp 23001 23014 23057
intro 23058
dne 23059
gen 23060
gen 23061
gen 23062
mp 407 22999 23063
intro 23064
mp 395 2298 17918
intro 23066
dne 23067
mp 257 2298 23068
mp 393 2298 2298
intro 23070
intro 23071
mp 395 2298 23072
intro 23073
dne 23074
spec 535 1 2298
= 1 17931
subst 23077 389 127 2298 17939
subst 2619 389 259 17940 23078
mp 260 23076 23079
intro 23080
mp 537 2298 23081
intro 23082
gen 23083
mp 392 23075 23084
intro 23085
dne 23086
mp 263 23069 23087
intro 23088
intro 23089
gen 23090
gen 23091
gen 23092
gen 23093
mp 401 23065 23094
intro 23095
= 375 168
imp 23097 89
all 23098
imp 23099 89
imp 23100 89
imp 373 23101
imp 23102 89
imp 23103 89
all 23104
imp 23105 89
imp 385 23106
all 23107
= 7 168
imp 23109 89
all 23110
imp 23111 89
+ 1403 5
= 23113 0
imp 23114 89
all 23115
imp 23116 89
imp 23117 89
imp 23112 23118
imp 23119 89
imp 23120 89
all 23121
imp 23122 89
ind 385
+ 58 0
= 23125 0
imp 23126 89
all 23127
imp 23128 89
imp 23129 89
imp 306 23130
imp 23131 89
spec 23121 0 2298
mp 306 2298 21474
* 193 0
+ 23135 0
= 23136 0
spec 23127 0 2298
* 6 0
+ 23139 0
= 23140 1
mul0 193
law 23142
add0 23135
law 23144
subst 23141 23135 0 23143 23145
mp 23137 23138 23146
intro 23147
mp 23129 23134 23148
intro 23149
mp 23132 23133 23150
intro 23151
mp 23123 23124 23152
+ 642 5
= 23154 369
imp 23155 89
all 23156
imp 23157 89
imp 23158 89
imp 9913 23159
imp 23160 89
imp 23161 89
all 23162
imp 23163 89
mp 379 2298 2298
intro 23165
intro 23166
mp 381 2298 23167
intro 23168
dne 23169
+ 10813 5
= 23171 632
imp 23172 89
all 23173
imp 23174 89
imp 23175 89
imp 20688 23176
imp 23177 89
imp 23178 89
all 23179
imp 23180 89
= 6 369
imp 23182 89
= 9092 632
imp 23184 89
all 23185
imp 23186 89
+ 642 168
= 23188 369
imp 23189 89
all 23190
imp 23191 89
imp 23192 89
imp 23187 23193
imp 23194 89
spec 23179 6 2298
imp 21503 89
imp 23197 9162
imp 14619 23198
spec 210 6 2298
spec 23199 369 23200
mp 17121 23201 2298
mp 23183 23202 2298
mp 23187 2298 23203
+ 374 6
= 23205 168
spec 23190 1 2298
+ 639 168
= 23208 1
s 375
s 17961
= 23211 193
refl 23210
law 23213
subst 23212 375 17 2298 23214
addS 374 5
law 23216
subst 23209 23210 168 23215 23217
mp 23206 23207 23218
intro 23219
mp 23192 23204 23220
intro 23221
mp 23195 23196 23222
intro 23223
mp 23181 2298 23224
intro 23225
+ 642 0
= 23227 369
imp 23228 89
all 23229
imp 23230 89
imp 23231 89
imp 10675 23232
imp 23233 89
spec 23179 0 2298
spec 306 112 2298
mp 10675 2298 23236
* 369 193
+ 23238 0
= 23239 168
spec 23229 193 2298
+ 18364 0
= 23242 1
+ 374 369
= 18209 1
+ 64 1
+ 64 168
= 23246 23247
= 1 168
refl 6
law 23250
subst 23249 6 369 2298 23251
subst 5269 369 6 23252 5292
+ 58 6
refl 23254
law 23255
subst 23248 6 369 23253 23256
subst 23245 23205 168 23218 23257
mulS 369 1
law 23259
add0 23238
law 23261
subst 23243 23238 23244 23260 23262
subst 23243 23244 168 23258 23263
mp 23240 23241 23264
intro 23265
mp 23231 23237 23266
intro 23267
mp 23234 23235 23268
intro 23269
mp 23181 2298 23270
intro 23271
mp 23183 23226 23272
intro 23273
dne 23274
mp 23181 2298 23275
intro 23276
gen 23277
mp 378 23170 23278
intro 23279
dne 23280
intro 23281
mp 381 2298 18100
intro 23283
dne 23284
mp 373 23282 23285
mp 23164 2298 23286
intro 23287
gen 23288
mp 384 2298 23289
intro 23290
dne 23291
intro 23292
gen 23293
mp 23108 23153 23294
gen 23295
mp 387 23096 23296
intro 23297
imp 9167 354
imp 315 23299
all 23300
imp 23301 358
imp 23302 89
imp 23303 89
imp 315 23304
imp 23305 89
imp 23306 89
all 23307
imp 23308 89
imp 366 23309
all 23310
imp 8372 354
imp 315 23312
all 23313
imp 23314 200
imp 23315 89
imp 23316 89
imp 315 23317
imp 23318 89
imp 23319 89
all 23320
imp 23321 89
ind 366
= 59 168
imp 23324 89
all 23325
imp 23326 89
imp 8372 23327
imp 315 23328
all 23329
imp 102 89
imp 23330 23331
imp 23332 89
imp 23333 89
imp 306 23334
imp 23335 89
spec 23320 193 2298
= 302 0
imp 23338 89
all 23339
imp 23340 89
spec 181 0 2298
imp 108 315
imp 311 23343
all 23344
spec 125 51 2298
spec 23345 1 23346
spec 23344 0 23347
mp 315 23348 2298
mp 8372 23349 2298
mp 23341 23342 23350
intro 23351
dne 23352
intro 23353
intro 23354
gen 23355
mp 23330 2298 23356
mp 102 23357 17754
intro 23358
mp 23333 23134 23359
intro 23360
mp 23336 23337 23361
intro 23362
mp 23322 23323 23363
= 8 632
imp 23365 89
all 23366
imp 23367 89
imp 23368 354
imp 315 23369
all 23370
imp 706 89
imp 23371 23372
imp 23373 89
imp 23374 89
imp 315 23375
imp 23376 89
imp 23377 89
all 23378
imp 23379 89
* 5 168
= 302 23381
imp 23382 89
all 23383
imp 23384 89
* 17 369
= 59 23386
imp 23387 89
all 23388
imp 23389 89
imp 9167 23390
imp 315 23391
all 23392
= 113 23381
imp 23394 89
all 23395
imp 23396 89
imp 23397 89
imp 23393 23398
imp 23399 89
imp 23400 89
imp 23385 23401
imp 23402 89
spec 23378 22676 2298
= 302 168
imp 23405 89
all 23406
imp 23407 89
spec 322 1 2298
spec 321 6 23409
mp 315 23410 2298
spec 306 5 2298
mp 23408 23411 23412
mp 23385 2298 23413
imp 23249 89
= 70 112
imp 23416 89
all 23417
imp 23418 89
= 70 148
imp 23420 89
all 23421
imp 23422 89
imp 23419 23423
spec 335 1 2298
spec 334 5 23425
spec 23424 168 23426
imp 434 487
imp 315 23428
spec 23429 1 2298
mp 315 23430 2298
spec 337 17 20810
spec 209 168 18452
mp 9167 23433 2298
mp 23415 23434 2298
mp 373 23432 23435
mp 350 23431 23436
mp 354 23427 23437
mp 23390 2298 23438
intro 23439
= 64 23381
spec 23388 5 2298
= 3617 23386
subst 7968 1 168 2298 8019
= 374 4954
spec 66 168 2298
spec 23445 5 23446
subst 23443 168 1 23444 23447
mp 23441 23442 23448
intro 23449
mp 23390 2298 23450
intro 23451
mp 23415 23440 23452
intro 23453
dne 23454
intro 23455
intro 23456
gen 23457
mp 23393 2298 23458
= 8 23381
imp 23460 89
all 23461
imp 23462 89
spec 16914 1 16915
spec 18607 22676 23464
mp 121 23465 2298
spec 345 1 2298
spec 344 6 23467
mp 23408 23468 23412
mp 23463 23466 23469
mp 23397 23459 23470
intro 23471
mp 23400 23414 23472
intro 23473
mp 23403 23404 23474
intro 23475
intro 23476
mp 121 2298 2298
intro 23478
intro 23479
mp 359 2298 23480
intro 23481
dne 23482
mp 121 23477 23483
intro 23484
mp 357 2298 2298
intro 23486
intro 23487
mp 359 2298 23488
intro 23489
dne 23490
mp 357 23485 23491
intro 23492
mp 360 2298 2298
intro 23494
intro 23495
mp 362 2298 23496
intro 23497
dne 23498
mp 360 23493 23499
intro 23500
mp 362 2298 17082
intro 23502
dne 23503
mp 315 23501 23504
intro 23505
mp 363 23506 2298
mp 23380 2298 23507
intro 23508
gen 23509
mp 365 2298 23510
intro 23511
dne 23512
intro 23513
gen 23514
mp 23311 23364 23515
gen 23516
mp 368 23298 23517
intro 23518
+ 3455 1
= 23520 69
imp 23521 89
all 23522
imp 23523 89
= 25 3455
imp 23525 89
all 23526
imp 23527 89
= 113 19872
imp 23529 89
all 23530
imp 23531 89
+ 19872 1
= 23533 5
imp 23534 89
all 23535
imp 23536 89
imp 23537 121
imp 23532 23538
spec 18608 3453 18609
spec 23539 59 23540
= 5 3453
spec 18459 3453 18460
= 1 3455
refl 3453
law 23545
subst 23544 3453 5 3459 23546
mp 23542 23543 23547
mp 23528 23541 23548
= 23533 148
imp 23550 89
all 23551
imp 23552 89
imp 315 23553
imp 9653 23554
= 147 3414
imp 23556 89
all 23557
imp 23558 89
imp 108 23559
imp 9709 23560
all 23561
= 2308 112
imp 23563 89
all 23564
imp 23565 89
+ 4136 1
= 23567 148
imp 23568 89
all 23569
imp 23570 89
imp 108 23571
imp 23566 23572
all 23573
all 23574
spec 157 5 2298
spec 23575 5 23576
spec 23562 51 23577
spec 23555 1 23578
mp 10043 23579 17115
mp 315 23580 2298
mp 23524 23549 23581
intro 23582
gen 23583
gen 23584
mp 346 23519 23585
intro 23586
+ 2287 1
= 23588 21504
imp 23589 89
all 23590
imp 23591 89
= 11551 18
imp 23593 89
all 23594
imp 23595 89
imp 23596 18605
all 23597
spec 166 5 2298
spec 23598 1 23599
spec 164 51 23600
= 169 21504
imp 23602 89
all 23603
imp 23604 89
= 23588 168
imp 23606 89
all 23607
imp 23608 89
= 2179 369
imp 23610 89
all 23611
imp 23612 89
= 2179 5
imp 23614 89
all 23615
imp 23616 89
imp 14619 23617
imp 23613 23618
= 5237 17
imp 23620 89
all 23621
imp 23622 89
imp 108 5241
imp 23623 23624
all 23625
spec 125 21504 2298
spec 23626 6 23627
spec 23619 21530 23628
= 21504 6
imp 21507 23617
spec 110 21504 2298
spec 23631 6 23632
subst 23249 6 3558 21519 23251
subst 21507 3558 6 23634 21505
mp 23630 23633 23635
mp 23609 23629 23636
= 7 21504
imp 23638 89
all 23639
imp 23640 89
= 736 168
imp 23642 89
all 23643
imp 23644 89
imp 186 14619
imp 23645 23646
spec 14624 193 14625
spec 23647 21530 23648
mp 173 23649 2298
= 193 21530
imp 21529 186
spec 110 193 2298
spec 23652 21530 23653
subst 21533 21530 302 21532 21547
subst 21529 302 21530 23655 21549
mp 23651 23654 23656
mp 23641 23650 23657
mp 23605 23637 23658
mp 23592 23601 23659
intro 23660
gen 23661
gen 23662
mp 339 23587 23663
intro 23664
= 3438 419
imp 23666 89
all 23667
imp 23668 89
* 112 64
= 23670 69
spec 23667 64 2298
* 127 3364
= 23673 1
* 324 5
* 3414 17
= 23676 3617
refl 23675
law 23678
subst 23677 324 17 2298 23679
= 1 23676
spec 12505 1 12506
spec 3417 5 23682
subst 23681 23675 23670 23683 23679
subst 23674 23675 69 23680 23684
mp 23671 23672 23685
intro 23686
mp 23669 2298 23687
intro 23688
gen 23689
mp 327 2298 23690
intro 23691
dne 23692
intro 23693
gen 23694
gen 23695
gen 23696
mp 336 23665 23697
intro 23698
+ 21076 1
= 23700 69
imp 23701 89
all 23702
imp 23703 89
= 302 21076
imp 23705 89
all 23706
imp 23707 89
= 23700 5
imp 23709 89
all 23710
imp 23711 89
imp 23712 315
imp 23708 23713
spec 23345 21076 23346
spec 23714 59 23715
= 51 21076
= 51 1
imp 23718 315
spec 110 51 2298
spec 23719 21076 23720
= 1 21076
refl 21076
law 23723
subst 23722 21076 51 21091 23724
mp 23717 23721 23725
mp 23708 23716 23726
= 23700 148
imp 23728 89
all 23729
imp 23730 89
imp 315 23731
imp 564 23732
= 18665 3414
imp 23734 89
all 23735
imp 23736 89
imp 108 23737
imp 430 23738
all 23739
spec 18680 5 18681
spec 23740 51 23741
spec 23733 1 23742
mp 311 23743 2298
mp 315 23744 2298
mp 23704 23727 23745
intro 23746
intro 23747
gen 23748
gen 23749
mp 323 23699 23750
intro 23751
imp 97 306
spec 175 0 2298
spec 23753 1 23754
mp 97 23755 8403
gen 23756
mp 307 23752 23757
intro 23758
= 51 240
imp 23760 89
all 23761
imp 23762 89
imp 23763 89
imp 238 23764
imp 23765 89
= 51 259
imp 23767 89
all 23768
imp 23769 89
imp 23770 89
imp 257 23771
imp 23772 89
= 51 278
imp 23774 89
all 23775
imp 23776 89
imp 23777 89
imp 276 23778
imp 23779 89
imp 23773 23780
imp 251 23781
all 23782
all 23783
imp 23766 89
imp 23784 23785
imp 23786 89
imp 23787 89
imp 23766 23788
imp 23789 89
imp 23790 89
all 23791
imp 23792 89
spec 299 51 2298
s 21076
= 232 23795
imp 23796 89
all 23797
imp 23798 89
* 1 23795
+ 23800 51
= 51 23801
imp 23802 89
all 23803
imp 23804 89
imp 23805 89
imp 23799 23806
imp 23807 89
* 168 51
s 23809
= 7 23810
imp 23811 89
all 23812
imp 23813 89
* 1 23810
+ 23815 5
= 51 23816
imp 23817 89
all 23818
imp 23819 89
imp 23820 89
imp 23814 23821
imp 23822 89
* 270 51
s 23824
= 269 23825
imp 23826 89
all 23827
imp 23828 89
* 1 23825
+ 23830 267
= 51 23831
imp 23832 89
all 23833
imp 23834 89
imp 23835 89
imp 23829 23836
imp 23837 89
imp 23823 23838
imp 251 23839
all 23840
all 23841
imp 23808 89
imp 23842 23843
imp 23844 89
imp 23845 89
imp 23808 23846
imp 23847 89
spec 23791 51 2298
+ 231 0
= 23850 23795
spec 23797 0 2298
= 23850 1
+ 51 51
= 1 23795
= 23795 1
= 1 23854
= 23854 1
+ 51 0
s 23859
= 23860 193
refl 23860
law 23862
subst 23861 23859 51 9921 23863
addS 51 0
law 23865
subst 23858 23860 231 23864 23866
refl 23854
law 23868
subst 23857 23854 231 23867 23869
= 23795 193
refl 23795
law 23872
subst 23871 21076 51 21091 23873
subst 23856 231 23854 23870 23874
subst 23855 23795 23854 23875 23873
+ 23854 0
add0 23854
law 23878
= 23850 21535
refl 23850
law 23881
subst 23880 231 23854 23870 23882
subst 23853 23877 23854 23879 23883
subst 23853 23854 23795 23876 23884
mp 23851 23852 23885
intro 23886
mp 23799 2298 23887
* 0 23795
+ 23889 51
= 51 23890
spec 23803 0 2298
= 1 23890
= 23890 1
+ 0 51
spec 3 51 2298
= 23890 21530
= 23889 1
* 0 23854
spec 49 23854 2298
= 23889 48
refl 23889
law 23902
subst 23901 23795 23854 23875 23903
subst 23898 23899 0 23900 23904
refl 23890
law 23906
subst 23897 23889 0 23905 23907
subst 23894 23895 51 23896 23908
subst 23893 23890 51 23909 23907
mp 23891 23892 23910
intro 23911
mp 23805 23888 23912
intro 23913
mp 23808 2298 23914
mp 23842 2298 17164
mp 23808 23916 23914
intro 23917
mp 23845 23915 23918
intro 23919
mp 23848 23849 23920
intro 23921
mp 23793 23794 23922
intro 23923
mp 301 23759 23924
intro 23925
imp 117 89
= 221 220
* 112 193
= 220 23929
imp 23930 9207
imp 1770 23931
= 23929 221
= 112 5
imp 23933 23934
imp 18605 23935
all 23936
spec 226 5 2298
spec 23937 17 23938
spec 23932 1 23939
imp 23372 434
spec 206 17 2298
spec 23941 5 23942
mp 23927 23943 2298
mp 446 23940 23944
* 112 6
= 1 23946
refl 220
law 23948
subst 23947 220 221 2298 23949
mp 23928 23945 23950
subst 7921 5 17 23951 7964
mp 37 2298 23952
intro 23953
= 23929 220
imp 23955 9205
imp 132 23956
* 127 193
= 23958 221
= 127 5
imp 23959 23960
imp 16911 23961
all 23962
spec 226 17 2298
spec 23963 5 23964
spec 23957 1 23965
mp 117 23966 2298
mp 222 23967 2298
mp 37 2298 23968
intro 23969
mp 23927 23954 23970
intro 23971
dne 23972
intro 23973
gen 23974
gen 23975
gen 23976
mp 230 23926 23977
intro 23978
= 22676 0
= 127 128
= 1 5276
refl 4887
law 23983
subst 23982 4887 112 5280 23984
subst 23981 0 1 8439 23985
subst 10347 113 17 2298 23986
intro 23987
= 23246 0
= 12754 0
imp 23990 191
spec 218 64 2298
spec 23991 1 23992
+ 3364 5
= 23994 1
= 1 23381
mulS 1 5
law 23997
refl 22676
law 23999
subst 23996 22676 23246 23998 24000
subst 23995 22676 0 2298 24001
mp 23989 23993 24002
mp 191 23988 24003
intro 24004
+ 23946 22676
+ 23946 0
= 24006 24007
+ 1 23381
= 24009 21535
= 23381 0
imp 24010 24011
+ 1 23386
= 24013 13
= 23386 5
imp 24014 24015
all 24016
spec 46 22676 2298
spec 24017 0 24018
spec 24012 23946 24019
* 127 168
+ 24021 23381
= 24022 1
* 113 6
* 4122 168
= 24025 1
* 17 6
* 112 168
= 24028 1
+ 24021 0
= 1 24030
add0 23946
law 24032
refl 24007
law 24034
subst 24031 24007 23946 24033 24035
= 1 24021
refl 23946
law 24038
subst 24037 23946 24027 2298 24039
subst 24029 23946 24007 24036 24040
= 24025 2162
refl 24024
law 24043
subst 24042 113 17 2298 24044
subst 24026 24027 24007 24041 24045
+ 4036 112
+ 64 24047
+ 1 24048
= 1 24025
* 4872 3558
+ 5 127
* 24052 4857
= 24053 1
+ 1 64
+ 24055 24047
+ 21760 1
+ 5 12754
= 24057 24058
spec 22 64 19067
spec 24059 24047 24060
* 1 3558
* 112 3558
+ 24062 24063
* 5 4857
* 127 4857
+ 24065 24066
= 24067 1
+ 24055 24063
+ 21760 24066
= 24070 24057
= 24066 1
+ 112 4036
spec 5272 4036 5273
+ 19872 148
* 127 51
+ 24076 146
= 24077 1
+ 112 148
+ 127 146
= 24080 128
refl 24079
law 24082
subst 24081 148 4036 5314 24083
= 24077 5318
spec 53 112 2298
refl 24075
law 24087
subst 24085 19872 112 24086 24088
subst 24078 24079 24073 24084 24089
* 127 302
+ 24076 3438
= 24091 24092
spec 21838 51 21839
spec 24093 5 24094
subst 24072 24075 24073 24090 24095
subst 24072 24073 24047 24074 24096
refl 24069
law 24098
subst 24071 24063 24047 24097 24099
+ 1 24066
= 24067 24101
= 24065 1
+ 52 64
+ 3453 3364
+ 1 3364
= 24105 24106
refl 24104
law 24108
subst 24107 52 1 3971 24109
spec 3977 5 3979
subst 24103 24104 24055 24110 24111
refl 24064
law 24113
subst 24102 24062 24055 24112 24114
subst 24068 24069 24056 24100 24115
* 24052 1
+ 59 3438
= 24117 24118
spec 79 112 19180
spec 24119 3558 24120
subst 24054 24064 24056 24116 24121
subst 24054 24056 24049 24061 24122
* 4872 6
* 24052 168
= 24125 24117
refl 24124
law 24127
subst 24126 6 3558 21519 24128
spec 5272 1 5273
subst 24042 113 4872 24130 24044
subst 24026 24124 24051 24129 24131
subst 24026 24051 24049 24123 24132
subst 24050 24024 24049 24133 24044
+ 24047 24055
+ 12056 127
+ 24136 21760
= 24137 1
+ 64 112
+ 1 24139
+ 4036 24140
+ 3364 127
+ 5 24142
+ 12056 24143
= 24144 1
+ 4036 24139
+ 1 24146
+ 12056 24142
+ 5 24148
= 24149 8
+ 12056 12754
+ 3364 20961
= 24151 24152
spec 21942 64 21943
spec 24153 112 24154
refl 24147
law 24156
subst 24150 24146 24048 24155 24157
spec 21942 1 21943
spec 20963 24139 24159
subst 24145 24147 24049 24158 24160
+ 112 24055
+ 4036 24162
+ 127 21760
+ 12056 24164
= 24165 20961
= 24164 1
+ 112 64
+ 1 24168
+ 127 3364
+ 5 24170
= 24171 8
spec 5272 64 5273
refl 24169
law 24174
subst 24172 24168 24139 24173 24175
spec 19497 64 19498
subst 24167 24169 24140 24176 24177
refl 24163
law 24179
subst 24166 24162 24140 24178 24180
+ 24136 1
+ 12056 128
= 24182 24183
+ 12015 5
+ 24185 1
= 24186 21938
all 24187
spec 23 4036 2298
spec 24188 112 24189
spec 24184 24055 24190
subst 24138 24163 24141 24181 24191
subst 24138 24141 24049 24161 24192
+ 24047 22676
+ 24136 23381
= 24195 24182
= 23381 1
= 23381 59
subst 24198 6 3558 21519 24000
subst 24197 24062 24055 24112 24199
refl 24194
law 24201
subst 24196 22676 24055 24200 24202
= 24022 24009
= 24021 1
= 24021 3438
subst 24206 6 3558 21519 24039
subst 24205 24063 24047 24097 24207
refl 24006
law 24209
subst 24204 23946 24047 24208 24210
subst 24023 24194 24135 24203 24211
subst 24023 24135 24049 24193 24212
subst 24023 24049 24024 24134 24213
subst 24023 24024 24007 24046 24214
mp 24008 24020 24215
mp 23980 24005 24216
mp 9205 2298 24217
intro 24218
gen 24219
mp 116 2298 24220
intro 24221
dne 24222
intro 24223
intro 24224
gen 24225
gen 24226
gen 24227
mp 227 23979 24228
intro 24229
+ 5 193
= 24231 0
= 193 0
imp 24232 24233
imp 217 24234
all 24235
= 21535 0
imp 24237 890
ind 217
mp 24238 24239 15458
= 9 0
nz 8
law 24242
s 18
= 24244 1
+ 17 6
= 1 24246
addS 5 1
law 24248
refl 24231
law 24250
subst 24247 24231 9 24249 24251
subst 24245 24231 0 2298 24252
mp 24241 24243 24253
intro 24254
dne 24255
intro 24256
intro 24257
gen 24258
mp 24236 24240 24259
gen 24260
mp 219 24230 24261
intro 24262
spec 16083 1 16084
mp 108 24264 2298
mp 187 24265 2298
mp 186 15464 24266
mp 204 24267 2298
mp 10038 15460 24268
intro 24269
dne 24270
intro 24271
intro 24272
gen 24273
gen 24274
mp 215 24263 24275
intro 24276
spec 1763 1 2298
= 9277 1
= 1 133
refl 135
law 24281
subst 24280 135 17 2298 24282
subst 9220 17 135 24283 9222
= 9277 128
+ 51 4872
+ 112 193
+ 127 6
= 1 24288
= 24288 1
+ 112 302
+ 127 3558
= 24292 1
+ 51 113
+ 51 4122
= 24295 302
refl 24294
law 24297
subst 24296 113 4872 24130 24298
+ 127 302
+ 51 128
= 24300 24301
spec 19488 51 19489
spec 24302 1 24303
subst 24293 24294 24286 24299 24304
= 24288 128
refl 24287
law 24307
subst 24306 193 302 21549 24308
subst 24290 24291 24286 24305 24309
subst 24289 24287 24286 24310 24308
+ 4859 1
+ 5302 5
= 24313 1
+ 5302 1
= 24315 24301
spec 6969 112 6970
spec 24316 1 24317
subst 24314 24294 24286 24299 24318
= 9277 13
refl 736
law 24321
subst 24320 369 4859 5290 24322
subst 24279 24312 24286 24319 24323
subst 24279 24286 24287 24311 24324
subst 24285 193 5 22230 24325
subst 24279 135 17 24284 24326
mp 1728 24278 24327
intro 24328
mp 1765 2298 24329
intro 24330
gen 24331
mp 196 8452 24332
intro 24333
dne 24334
mp 1731 2298 24335
intro 24336
= 112 113
= 1 4887
refl 4885
law 24340
subst 24339 4885 17 4891 24341
subst 24338 0 1 8439 24342
subst 9209 25 5 2298 24343
mp 37 2298 24344
intro 24345
dne 24346
mp 1731 2298 24347
intro 24348
mp 192 24337 24349
intro 24350
dne 24351
mp 1731 2298 24352
intro 24353
gen 24354
mp 107 2298 24355
intro 24356
dne 24357
intro 24358
intro 24359
gen 24360
gen 24361
mp 211 24277 24362
intro 24363
imp 1314 9101
all 24365
imp 206 24366
all 24367
imp 97 89
imp 24369 8372
all 24370
ind 206
mp 97 2298 8403
intro 24373
dne 24374
intro 24375
gen 24376
mp 24371 24372 24377
spec 175 1 2298
spec 174 17 24379
spec 23941 1 2298
= 633 6
imp 24382 89
all 24383
imp 24384 89
imp 706 24385
spec 175 17 2298
spec 24386 1 24387
mp 121 24388 2298
subst 9214 193 5 22230 24389
mp 1731 2298 24390
intro 24391
mp 358 24381 24392
mp 350 24380 24393
subst 23368 193 5 22230 24394
mp 8260 2298 24395
intro 24396
gen 24397
mp 196 8452 24398
intro 24399
dne 24400
mp 9101 2298 24401
intro 24402
spec 97 6 2298
subst 9167 0 1 8439 24404
mp 9101 2298 24405
intro 24406
mp 192 24403 24407
intro 24408
dne 24409
intro 24410
gen 24411
intro 24412
gen 24413
mp 24368 24378 24414
mp 207 24364 24415
intro 24416
imp 24233 89
= 6 193
imp 24419 89
all 24420
imp 24421 89
imp 24418 24422
imp 198 24423
all 24424
imp 890 89
= 0 193
imp 24427 89
all 24428
imp 24429 89
imp 24426 24430
ind 198
mp 890 2298 8406
intro 24433
dne 24434
intro 24435
mp 24431 24432 24436
= 193 193
spec 24420 1 2298
refl 193
law 24440
mp 24438 24439 24441
intro 24442
intro 24443
intro 24444
gen 24445
mp 24425 24437 24446
mp 199 24417 24447
intro 24448
spec 110 1 2298
spec 109 5 24450
subst 7921 5 1 2298 7964
mp 7968 24451 24452
mp 204 15465 24453
mp 10038 15460 24454
intro 24455
intro 24456
gen 24457
gen 24458
mp 190 24449 24459
intro 24460
nz 1
law 24462
= 24231 10071
+ 1 6
= 24465 21535
= 6 0
imp 24466 24467
+ 1 168
= 24469 13
= 168 5
imp 24470 24471
all 24472
spec 46 193 2298
spec 24473 0 24474
spec 24468 5 24475
= 24246 1
= 1 4885
refl 10071
law 24479
subst 24478 10071 5 10303 24480
subst 21488 5 10071 24481 2298
+ 17 3558
= 24483 1
+ 17 302
= 24485 21497
spec 19333 51 19334
spec 24486 1 24487
subst 24484 6967 21485 21495 24488
= 24246 25
subst 24490 193 302 21549 24251
subst 24477 20450 21485 24489 24491
subst 24477 21485 7 21524 24492
subst 24477 7 10071 24482 24493
mp 24464 24476 24494
mp 24233 24463 24495
mp 89 2298 24496
intro 24497
gen 24498
mp 179 2298 24499
intro 24500
dne 24501
intro 24502
gen 24503
mp 182 24461 24504
intro 24505
spec 23643 1 2298
+ 369 5
= 24508 193
= 1 135
refl 25
law 24511
subst 24510 25 5 2298 24512
subst 7921 5 25 24513 7964
= 24508 1
+ 51 42
s 25
s 135
= 1 24518
= 24518 1
+ 42 51
+ 5 112
+ 24522 51
= 24523 1
+ 1 4857
spec 20451 17 20453
+ 1 2287
+ 5 2173
= 24528 8
refl 24527
law 24530
subst 24529 2287 4857 4875 24531
+ 24522 1
= 24533 19331
spec 22 17 19067
spec 24534 51 24535
subst 24524 24527 24525 24532 24536
subst 24524 24525 24516 24526 24537
s 42
= 1 24523
+ 42 0
s 24541
+ 24522 0
s 24543
= 24544 193
add0 42
law 24546
refl 24542
law 24548
subst 24545 24541 42 24547 24549
addS 42 0
law 24551
subst 24524 24542 24539 24550 24552
refl 24521
law 24554
subst 24540 24521 24539 24553 24555
= 24518 193
spec 4873 1 4874
refl 24517
law 24559
subst 24557 25 42 24558 24560
subst 24520 24539 24521 24556 24561
subst 24520 24521 24516 24538 24562
subst 24519 24517 24516 24563 24560
+ 4859 5
= 24565 1
+ 51 135
= 24567 302
refl 21497
law 24569
subst 24568 25 42 24558 24570
= 24312 24294
spec 6969 17 6970
spec 24572 1 24573
subst 24566 21497 24516 24571 24574
= 24508 13
refl 169
law 24577
subst 24576 168 4857 4901 24578
subst 24515 21496 24516 24575 24579
subst 24515 24516 24517 24564 24580
subst 24509 25 5 24514 24581
mp 170 24507 24582
intro 24583
mp 23645 2298 24584
intro 24585
gen 24586
mp 107 2298 24587
intro 24588
dne 24589
intro 24590
gen 24591
gen 24592
mp 176 24506 24593
intro 24594
spec 130 1 2298
+ 113 5
= 24597 18
= 11551 113
= 4122 112
imp 24599 24600
= 16618 8
= 16617 5
imp 24602 24603
all 24604
spec 40 113 2298
spec 24605 17 24606
spec 24601 5 24607
+ 4122 17
= 24609 1
+ 1 24522
+ 133 5
= 1 24612
= 24612 1
+ 17 127
+ 24615 5
= 24616 1
+ 5 4872
spec 32 112 19349
+ 17 4122
= 24620 25
refl 19331
law 24622
subst 24621 113 4872 24130 24623
+ 24615 1
+ 17 128
= 24625 24626
spec 19026 112 19027
spec 24627 1 24628
subst 24617 19331 24618 24624 24629
subst 24617 24618 24611 24619 24630
= 24612 13
spec 5272 5 5273
refl 159
law 24634
subst 24632 135 24522 24633 24635
subst 24614 24533 24611 24631 24636
subst 24613 159 24611 24637 24635
+ 4872 5
+ 24052 17
= 24640 1
+ 1 135
+ 5 133
= 24643 8
refl 24642
law 24645
subst 24644 135 24522 24633 24646
+ 24052 1
= 24648 19496
spec 22 112 19067
spec 24649 5 24650
subst 24641 24642 24611 24647 24651
= 24609 42
refl 24597
law 24654
subst 24653 113 4872 24130 24655
subst 24610 24639 24611 24652 24656
subst 24610 24611 159 24638 24657
subst 24610 159 18 2298 24658
mp 24598 24608 24659
mp 114 24596 24660
intro 24661
mp 132 2298 24662
intro 24663
gen 24664
mp 162 2298 24665
intro 24666
dne 24667
intro 24668
gen 24669
gen 24670
gen 24671
mp 167 24595 24672
intro 24673
+ 12509 1
= 24675 146
imp 24676 89
all 24677
imp 24678 89
+ 12511 1
= 24680 12509
imp 24681 89
all 24682
imp 24683 89
+ 4036 3438
+ 12509 24685
= 24686 146
spec 24682 24685 2298
+ 12056 64
+ 12511 24689
= 24690 3403
= 1 18924
refl 546
law 24693
subst 24692 546 127 2298 24694
subst 13975 127 546 24695 14081
* 18924 5
+ 12056 24697
+ 12511 24698
* 18924 1
= 24699 24700
= 1 4122
refl 113
law 24703
subst 24702 113 17 2298 24704
subst 9220 17 113 24705 9222
= 24699 1
+ 4036 12015
+ 3962 24708
+ 64 24709
* 546 113
* 18924 4122
= 1 24712
= 24712 1
+ 5 435
* 24715 4872
+ 17 583
* 24717 24052
= 24718 1
+ 64 4036
+ 3962 12015
+ 24720 24721
+ 3364 12056
+ 3370 12032
+ 24723 24724
= 24725 1
+ 4036 24721
+ 64 24727
+ 12056 24724
+ 3364 24729
= 24730 12754
+ 12056 18998
+ 3370 20961
= 24732 24733
spec 21942 3962 21943
spec 24734 12015 24735
refl 24728
law 24737
subst 24731 24727 24709 24736 24738
+ 24723 1
= 24740 24152
spec 13618 4036 13619
spec 24741 24721 24742
subst 24726 24728 24710 24739 24743
* 5 4872
* 435 4872
+ 24745 24746
* 17 24052
* 583 24052
+ 24748 24749
= 24750 1
+ 24720 24746
+ 24723 24749
= 24753 24740
= 24749 1
+ 4092 12509
+ 3520 12511
= 24757 1
+ 3962 12509
+ 3370 12511
= 24760 18998
refl 24759
law 24762
subst 24761 12509 12015 12514 24763
+ 1 12511
= 24757 24765
refl 24756
law 24767
subst 24766 4092 3962 4099 24768
subst 24758 24759 24721 24764 24769
* 583 8
+ 3520 4096
= 24771 24772
spec 5749 1 5750
spec 24773 112 24774
subst 24755 24756 24721 24770 24775
refl 24752
law 24777
subst 24754 24746 24721 24776 24778
+ 1 24749
= 24750 24780
= 24748 1
+ 59 4036
+ 69 12056
= 24784 21782
refl 24783
law 24786
subst 24785 59 64 12764 24787
spec 72 112 13147
subst 24782 24783 24720 24788 24789
refl 24747
law 24791
subst 24781 24745 24720 24790 24792
subst 24751 24752 24722 24779 24793
* 24717 1
+ 70 4096
= 24795 24796
spec 12797 435 12798
spec 24797 4872 24798
subst 24719 24747 24722 24794 24799
subst 24719 24722 24710 24744 24800
* 24715 113
* 24717 4122
= 24803 24795
refl 24802
law 24805
subst 24804 113 4872 24130 24806
* 1 4122
= 24712 24808
spec 3984 5 3985
refl 24711
law 24811
subst 24809 546 24715 24810 24812
subst 24714 24802 24716 24807 24813
subst 24714 24716 24710 24801 24814
subst 24713 24711 24710 24815 24812
+ 3962 4036
+ 64 24817
+ 12015 24818
+ 3370 12056
+ 3364 24820
+ 12032 24821
= 24822 1
+ 12015 24817
+ 64 24824
+ 12032 24820
+ 3364 24826
= 24827 12754
= 24826 1
+ 12015 4036
+ 3962 24830
+ 12032 12056
+ 3370 24832
= 24833 18998
+ 12032 1
+ 1 12032
= 24835 24836
spec 15 12015 2298
spec 24837 4036 24838
refl 24831
law 24840
subst 24834 24830 24708 24839 24841
+ 12032 18998
+ 3370 24835
= 24843 24844
+ 5529 8
+ 5529 1
+ 5 24847
= 24846 24848
all 24849
spec 34 12015 2298
spec 24850 3962 24851
spec 24845 4036 24852
subst 24829 24831 24709 24842 24853
refl 24825
law 24855
subst 24828 24824 24709 24854 24856
+ 12032 12754
+ 3364 24835
= 24858 24859
spec 24850 64 24851
spec 24860 24817 24861
subst 24823 24825 24710 24857 24862
* 546 1
+ 4036 24864
+ 12015 24865
+ 12032 24698
= 24867 24835
= 24698 1
+ 64 3962
+ 4036 24870
+ 3364 3370
+ 12056 24872
= 24873 1
+ 4036 3962
+ 64 24875
+ 12056 3370
+ 3364 24877
= 24878 12754
spec 21783 3962 21784
refl 24876
law 24881
subst 24879 24875 24817 24880 24882
spec 24153 3962 24154
subst 24874 24876 24818 24883 24884
= 24698 20961
= 24697 1
* 24715 1
* 24717 5
= 24889 1
+ 59 4092
+ 69 3520
= 24892 1
+ 64 4092
+ 3364 3520
= 24895 12754
refl 24894
law 24897
subst 24896 4092 3962 4099 24898
= 24892 13161
refl 24891
law 24901
subst 24900 59 64 12764 24902
subst 24893 24894 24870 24899 24903
spec 24797 1 24798
subst 24890 24891 24870 24904 24905
= 24697 64
refl 24864
law 24908
subst 24907 546 24715 24810 24909
subst 24887 24888 24870 24906 24910
refl 24865
law 24912
subst 24886 24864 24870 24911 24913
subst 24869 24871 24818 24885 24914
refl 24866
law 24916
subst 24868 24865 24818 24915 24917
+ 1 24698
= 24699 24919
+ 12509 24865
refl 24921
law 24922
subst 24920 12509 12015 12514 24923
subst 24707 24866 24819 24918 24924
subst 24707 24819 24710 24863 24925
subst 24707 24710 24711 24816 24926
subst 24701 113 17 24706 24927
subst 24691 546 127 24696 24928
mp 24687 24688 24929
intro 24930
mp 24684 2298 24931
intro 24932
gen 24933
mp 116 2298 24934
intro 24935
dne 24936
mp 24679 2298 24937
intro 24938
gen 24939
mp 131 2298 24940
intro 24941
dne 24942
intro 24943
intro 24944
gen 24945
gen 24946
gen 24947
gen 24948
mp 158 24674 24949
intro 24950
+ 1033 1
= 24952 133
imp 24953 89
all 24954
imp 24955 89
+ 8832 1
= 24957 1033
imp 24958 89
all 24959
imp 24960 89
+ 1033 8
= 24962 133
spec 24959 8 2298
+ 8832 18
= 24965 4872
+ 18924 1
= 24965 24967
= 24965 1
+ 112 435
+ 5 24970
+ 1 24971
+ 546 113
+ 18924 4122
= 1 24974
= 24974 1
+ 24715 4872
+ 24717 24052
= 24978 1
+ 1 24970
+ 5 24980
spec 32 24970 19349
+ 435 4872
+ 5 24983
+ 583 24052
+ 17 24985
= 24986 25
= 24985 1
+ 1 1033
+ 5 8832
= 24990 8
spec 3984 112 3985
refl 24989
law 24993
subst 24991 1033 24970 24992 24994
spec 11226 1 11227
spec 6908 112 24996
subst 24988 24989 24980 24995 24997
refl 24984
law 24999
subst 24987 24983 24980 24998 25000
+ 24717 1
+ 17 1104
= 25002 25003
spec 19026 435 19027
spec 25004 4872 25005
subst 24979 24984 24981 25001 25006
subst 24979 24981 24972 24982 25007
+ 24715 113
+ 24717 4122
= 25010 25002
refl 25009
law 25012
subst 25011 113 4872 24130 25013
+ 1 4122
= 24974 25015
refl 24973
law 25017
subst 25016 546 24715 24810 25018
subst 24976 25009 24977 25014 25019
subst 24976 24977 24972 25008 25020
subst 24975 24973 24972 25021 25018
+ 24970 13
+ 127 583
+ 25024 19076
= 25025 1
+ 1 24715
+ 112 25027
+ 5 24717
+ 127 25029
= 25030 1
+ 112 24715
+ 1 25032
+ 127 24717
+ 5 25034
= 25035 8
+ 127 25
= 25037 24626
spec 19488 5 19489
spec 25038 435 25039
refl 25033
law 25041
subst 25036 25032 24971 25040 25042
spec 19497 24715 19498
subst 25031 25033 24972 25043 25044
+ 435 13
+ 112 25046
+ 583 19076
+ 127 25048
= 25049 128
= 25048 1
+ 1 546
+ 5 18924
= 25053 8
refl 25052
law 25055
subst 25054 546 24715 24810 25056
spec 6908 5 24996
subst 25051 25052 25027 25057 25058
refl 25047
law 25060
subst 25050 25046 25027 25059 25061
+ 25024 1
+ 127 1104
= 25063 25064
+ 546 1
= 25066 19485
all 25067
spec 23 112 2298
spec 25068 435 25069
spec 25065 13 25070
subst 25026 25047 25028 25062 25071
subst 25026 25028 24972 25045 25072
+ 24970 8
+ 25024 18
= 25075 25063
refl 25074
law 25077
subst 25076 8 13 19291 25078
+ 1 18
= 24965 25080
refl 24962
law 25082
subst 25081 1033 24970 24992 25083
subst 24969 25074 25023 25079 25084
subst 24969 25023 24972 25073 25085
subst 24969 24972 24973 25022 25086
subst 24968 113 17 24706 25087
subst 24966 546 127 24696 25088
mp 24963 24964 25089
intro 25090
mp 24961 2298 25091
intro 25092
gen 25093
mp 116 2298 25094
intro 25095
dne 25096
mp 24956 2298 25097
intro 25098
gen 25099
mp 131 2298 25100
intro 25101
dne 25102
intro 25103
intro 25104
gen 25105
gen 25106
gen 25107
gen 25108
mp 145 24951 25109
intro 25110
= 11552 17
spec 23564 8 2298
+ 435 18
= 25114 1
= 25114 13
= 1 16617
subst 25117 4122 112 2298 16746
subst 2638 112 4122 25118 3360
+ 1 24052
+ 16617 5
= 1 25121
= 25121 1
+ 16918 5
= 25124 1
+ 5 5271
spec 32 127 19349
+ 17 546
= 25128 25
spec 13598 1 13599
refl 19496
law 25131
subst 25129 128 5271 25130 25132
+ 16918 1
+ 17 2308
= 25134 25135
spec 19026 127 19027
spec 25136 1 25137
subst 25125 19496 25126 25133 25138
subst 25125 25126 25120 25127 25139
= 25121 13
spec 13598 5 13599
refl 11551
law 25143
subst 25141 4122 24052 25142 25144
subst 25123 24648 25120 25140 25145
subst 25122 11551 25120 25146 25144
+ 127 13
+ 435 19076
= 25149 1
+ 5 16617
= 25151 8
refl 25015
law 25153
subst 25152 4122 24052 25142 25154
spec 6909 1 6910
spec 19487 5 25156
subst 25150 25015 25120 25155 25157
= 25114 2308
refl 11552
law 25160
subst 25159 8 13 19291 25161
subst 25115 25148 25120 25158 25162
subst 25115 25120 11551 25147 25163
subst 25116 4122 112 25119 25164
subst 25115 113 17 24706 25165
mp 25112 25113 25166
intro 25167
mp 23566 2298 25168
intro 25169
gen 25170
mp 116 2298 25171
intro 25172
dne 25173
mp 18605 2298 25174
intro 25175
gen 25176
mp 116 2298 25177
intro 25178
dne 25179
intro 25180
intro 25181
gen 25182
gen 25183
gen 25184
mp 126 25111 25185
intro 25186
= 10071 1
spec 106 0 2298
= 4885 1
subst 25190 5 1 2298 10303
mp 25188 25189 25191
intro 25192
intro 25193
gen 25194
gen 25195
mp 111 25187 25196
intro 25197
= 21530 193
spec 100 51 2298
= 1 6
subst 25201 193 302 21549 24441
subst 21534 302 193 25202 21532
mp 25199 25200 25203
intro 25204
gen 25205
mp 103 25198 25206
intro 25207
spec 95 1 2298
spec 3 1 2298
mp 3 25209 25210
intro 25211
gen 25212
mp 98 25208 25213
intro 25214
= 21535 1
spec 90 0 2298
mp 25216 25217 21539
intro 25218
gen 25219
mp 93 25215 25220
intro 25221
* 69 193
* 17 221
= 25223 25224
imp 84 25225
all 25226
* 5 8037
= 1000 25228
ind 84
* 69 0
= 25231 1
* 5 0
* 17 0
= 25234 70
= 1 25233
mul0 1
law 25237
refl 8037
law 25239
subst 25236 8037 0 25238 25240
refl 25233
law 25242
subst 25235 0 8037 25241 25243
= 1 25234
mul0 5
law 25246
subst 25245 25233 0 25247 25243
subst 5409 25233 25228 25244 25248
mul0 59
law 25250
subst 25232 0 25228 25249 25251
mp 25229 25230 25252
* 419 6
= 25254 1
+ 82 69
* 419 5
+ 25257 419
= 25258 1
+ 83 69
+ 22153 419
= 25261 1
+ 59 5
* 17 25263
+ 69 17
* 112 25265
= 25266 324
= 1 24027
mulS 5 1
law 25269
refl 221
law 25271
subst 25268 221 25263 25270 25272
refl 25264
law 25274
subst 25267 25263 221 25273 25275
= 1 25266
+ 69 1
* 112 25278
+ 22153 324
= 25279 25280
spec 3441 59 3442
spec 25281 5 25282
subst 25277 25264 25260 25283 25275
subst 25262 25264 25224 25276 25284
= 25258 21299
refl 25256
law 25287
subst 25286 82 83 2298 25288
subst 25259 25260 25224 25285 25289
mulS 69 1
law 25291
subst 25255 25256 25224 25290 25292
intro 25293
gen 25294
mp 25227 25253 25295
gen 25296
gen 25297
mp 87 25222 25298
intro 25299
* 10747 5
= 25301 1
* 1 18
* 5 10747
= 25304 1
+ 3617 64
+ 4036 3364
= 25307 1
+ 70 64
+ 148 3364
+ 148 1
= 25310 25311
spec 66 1 2298
spec 65 5 25313
refl 25309
law 25315
subst 25312 64 59 25314 25316
= 25307 24106
spec 65 17 25313
refl 25306
law 25320
subst 25318 3617 70 25319 25321
subst 25308 25309 77 25317 25322
* 5 113
+ 4036 59
= 25324 25325
spec 73 17 3978
spec 25326 5 25327
subst 25305 25306 77 25323 25328
* 10747 1
* 1 10747
= 25330 25331
spec 66 18 2298
spec 25332 1 25333
subst 25302 25303 77 25329 25334
gen 25335
gen 25336
gen 25337
mp 81 25300 25338
intro 25339
* 17 24231
+ 69 220
= 25341 25342
imp 72 25343
all 25344
* 5 21535
+ 59 25233
= 25346 25347
ind 72
* 17 10071
= 25350 1
= 69 1
+ 59 0
+ 69 0
= 25354 25278
refl 25353
law 25356
subst 25355 0 25233 25248 25357
= 1 25354
add0 59
law 25360
subst 25359 25353 59 25361 25357
subst 25352 25353 25347 25358 25362
= 25350 70
refl 25346
law 25365
subst 25364 21535 1 21539 25366
subst 25351 59 25347 25363 25367
mp 25348 25349 25368
* 112 24246
= 25370 1
* 17 9
* 112 24244
= 25373 1
+ 68 17
* 112 18
+ 25376 112
= 25377 1
+ 71 17
+ 419 148
+ 25380 112
= 25381 1
+ 70 17
+ 69 25383
+ 148 112
+ 419 25385
+ 419 1
= 25386 25387
mulS 17 1
law 25389
subst 23947 220 25383 25390 23949
refl 25384
law 25392
subst 25388 25383 220 25391 25393
+ 25380 1
+ 419 25311
= 25395 25396
+ 8062 5
+ 25398 1
+ 8062 8
= 25399 25400
all 25401
spec 23 69 2298
spec 25402 70 25403
spec 25397 17 25404
subst 25382 25384 25342 25394 25405
= 25377 4872
refl 25375
law 25408
subst 25407 68 71 2298 25409
subst 25378 25379 25342 25406 25410
mulS 17 8
law 25412
subst 25374 25375 25342 25411 25413
= 25370 324
refl 25341
law 25416
subst 25415 24231 9 24249 25417
subst 25371 25372 25342 25414 25418
intro 25419
gen 25420
mp 25345 25369 25421
gen 25422
gen 25423
mp 75 25340 25424
intro 25425
= 221 23012
imp 65 25427
all 25428
= 8037 48
ind 65
= 25233 1
* 0 5
= 1 25433
spec 49 1 2298
refl 48
law 25436
subst 25434 48 0 25435 25437
subst 25432 0 48 25438 25238
mp 25430 25431 25439
= 24027 1
= 25265 1
+ 64 5
= 1 16099
spec 62 1 2298
spec 61 5 25445
refl 23012
law 25447
subst 25444 23012 25443 25446 25448
= 25265 42
refl 25263
law 25451
subst 25450 59 64 2298 25452
subst 25442 25443 23012 25449 25453
subst 25441 25263 23012 25454 25270
intro 25455
gen 25456
mp 25429 25440 25457
gen 25458
mp 67 25426 25459
intro 25460
* 6 193
+ 221 193
= 25462 25463
imp 61 25464
all 25465
+ 8037 0
= 23135 25467
ind 61
= 23139 1
+ 25233 0
= 1 25471
add0 8037
law 25473
refl 25467
law 25475
subst 25472 25467 8037 25474 25476
subst 5409 8037 25467 25477 25241
subst 25470 0 25467 25478 23143
mp 25468 25469 25479
* 168 6
= 25481 1
+ 267 168
= 25483 1
+ 60 6
+ 69 5
+ 25486 168
= 25487 1
+ 60 5
s 25489
+ 25486 17
s 25491
= 25492 1
+ 25263 1
s 25494
+ 25265 5
s 25496
= 25497 1
+ 25263 193
+ 25265 6
= 25500 24465
refl 25499
law 25502
subst 25501 25263 221 25273 25503
= 1 25500
addS 25263 1
law 25506
subst 25505 25499 25495 25507 25503
subst 25498 25499 25463 25504 25508
= 25492 193
+ 25486 1
+ 25278 5
= 25511 25512
+ 516 1
+ 25387 5
= 25514 25515
all 25516
spec 29 59 2298
spec 25517 1 25518
spec 25513 5 25519
refl 25490
law 25521
subst 25510 25489 25494 25520 25522
subst 25493 25495 25463 25509 25523
addS 60 5
law 25525
subst 25488 25490 25463 25524 25526
= 25483 24469
subst 25528 58 60 2298 23256
subst 25484 25485 25463 25527 25529
mulS 6 1
law 25531
subst 25482 23254 25463 25530 25532
intro 25533
gen 25534
mp 25466 25480 25535
gen 25536
mp 63 25461 25537
intro 25538
* 51 193
= 25540 193
imp 56 25541
all 25542
* 51 0
= 25544 0
ind 56
mul0 51
law 25547
mp 25545 25546 25548
* 51 6
= 25550 1
+ 55 51
+ 233 51
= 25553 1
+ 55 0
s 25555
+ 233 0
s 25557
= 25558 1
s 55
= 234 193
refl 25560
law 25562
subst 25561 55 1 2298 25563
= 25558 193
add0 55
law 25566
refl 25556
law 25568
subst 25565 25555 55 25567 25569
subst 25559 25560 193 25564 25570
addS 55 0
law 25572
subst 25554 25556 193 25571 25573
mulS 51 1
law 25575
subst 25551 25552 193 25574 25576
intro 25577
gen 25578
mp 25543 25549 25579
mp 57 25539 25580
intro 25581
= 3453 1
+ 8037 1
+ 25233 5
= 25585 1
= 25585 13
refl 25584
law 25588
subst 25587 8037 0 25238 25589
subst 25586 2 1 25210 25590
mulS 1 0
law 25592
subst 25583 25584 1 25591 25593
gen 25594
mp 54 25582 25595
intro 25596
* 0 193
= 25598 0
imp 49 25599
all 25600
* 0 0
= 25602 0
ind 49
mul0 0
law 25605
mp 25603 25604 25606
* 0 6
= 25608 1
+ 48 0
+ 25433 0
= 25611 1
add0 48
law 25613
subst 25612 48 0 2298 25614
mulS 0 1
law 25616
subst 25609 25610 0 25615 25617
intro 25618
gen 25619
mp 25601 25607 25620
mp 50 25597 25621
intro 25622
= 113 25
imp 25624 9205
= 128 8
imp 25626 23960
all 25627
spec 40 17 2298
spec 25628 5 25629
spec 25625 1 25630
= 135 1
= 24522 1
spec 14 5 21531
subst 25633 13 8 25634 2298
subst 25632 42 8 25635 24558
mp 36 25631 25636
intro 25637
gen 25638
gen 25639
gen 25640
mp 47 25623 25641
intro 25642
+ 17 193
= 25644 24231
imp 25645 37
imp 38 25646
all 25647
= 10071 21535
imp 25649 104
ind 38
subst 25190 21535 1 21539 2298
subst 8088 10071 1 25652 24481
intro 25653
mp 25650 25651 25654
= 24517 9
inj 25 8
law 25657
+ 112 6
= 25659 1
subst 25660 24231 9 24249 2298
= 1 25659
addS 17 1
law 25663
refl 25644
law 25665
subst 25662 25644 24517 25664 25666
subst 24520 25644 9 25661 25667
mp 25656 25658 25668
mp 36 2298 25669
intro 25670
intro 25671
gen 25672
mp 25648 25655 25673
gen 25674
gen 25675
mp 41 25643 25676
intro 25677
+ 112 18
= 25679 1
+ 10747 5
= 25681 1
+ 19076 1
+ 17 112
+ 25684 1
= 25685 19747
spec 19026 17 19027
spec 25686 1 25687
= 25681 13
spec 4873 5 4874
refl 19
law 25691
subst 25689 18 19076 25690 25692
subst 25682 25683 31 25688 25693
= 1 25681
+ 10747 1
= 25696 19746
spec 11554 5 11555
spec 25697 1 25698
subst 25695 19 20 25699 25692
subst 25680 19 31 25694 25700
gen 25701
gen 25702
gen 25703
mp 35 25678 25704
intro 25705
+ 17 13
+ 135 17
= 1 25708
spec 11554 1 11555
spec 19025 5 25710
refl 26
law 25712
subst 25709 26 25707 25711 25713
= 25679 113
refl 20
law 25716
subst 25715 8 13 19291 25717
subst 25680 25707 26 25714 25718
subst 25682 20 26 25719 25699
gen 25720
gen 25721
gen 25722
mp 30 25706 25723
intro 25724
+ 18 193
+ 17 24231
= 25726 25727
imp 21 25728
all 25729
+ 8 0
+ 5 21535
= 25731 25732
ind 21
+ 18 0
= 25735 1
= 18 25
= 1 10071
refl 21535
law 25739
subst 25738 21535 1 21539 25740
subst 25737 1 21535 25741 9925
add0 8
law 25743
subst 25736 8 25732 25742 25744
mp 25733 25734 25745
+ 10747 6
= 25747 1
s 19
s 25681
= 25750 1
s 20
s 25679
= 25753 1
+ 17 9
+ 112 24244
= 25756 113
refl 25755
law 25758
subst 25757 9 24231 24252 25759
= 1 25756
addS 17 8
law 25762
subst 25761 25755 25752 25763 25759
subst 25754 25755 25727 25760 25764
= 25750 193
refl 25749
law 25767
subst 25766 19 20 2298 25768
subst 25751 25752 25727 25765 25769
addS 18 1
law 25771
subst 25748 25749 25727 25770 25772
intro 25773
gen 25774
mp 25730 25746 25775
gen 25776
gen 25777
mp 24 25725 25778
intro 25779
= 24231 21480
imp 14 25781
all 25782
= 21535 2
ind 14
= 1 15052
refl 2
law 25787
subst 25786 2 1 25210 25788
subst 25188 1 2 25789 21539
mp 25784 25785 25790
s 13
= 1 21483
spec 11 1 2298
spec 10 5 25794
subst 25793 21480 25792 25795 21551
= 24244 193
refl 9
law 25798
subst 25797 8 13 2298 25799
subst 24245 25792 21480 25796 25800
subst 24477 9 21480 25801 24249
intro 25802
gen 25803
mp 25783 25791 25804
gen 25805
mp 16 25780 25806
intro 25807
+ 6 193
s 24231
= 25809 25810
imp 10 25811
all 25812
+ 193 0
= 25814 21536
ind 10
+ 6 0
= 25817 1
subst 24419 1 21535 25741 24441
add0 193
law 25820
subst 25818 193 21536 25819 25821
mp 25815 25816 25822
+ 168 6
= 25824 1
s 7
s 21486
= 25827 1
s 9
s 24244
= 25830 193
refl 25829
law 25832
subst 25831 9 24231 24252 25833
= 25827 193
refl 25826
law 25836
subst 25835 7 9 2298 25837
subst 25828 25829 25810 25834 25838
addS 6 1
law 25840
subst 25825 25826 25810 25839 25841
intro 25842
gen 25843
mp 25813 25823 25844
gen 25845
mp 12 25808 25846
intro 25847
+ 0 193
= 25849 193
imp 3 25850
all 25851
+ 0 0
= 25853 0
ind 3
mp 25854 25855 9990
+ 0 6
= 25857 1
s 2
s 15052
= 25860 193
refl 25859
law 25862
subst 25861 2 1 2298 25863
addS 0 1
law 25865
subst 25858 25859 193 25864 25866
intro 25867
gen 25868
mp 25852 25856 25869
mp 4 25848 25870"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 1 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (n0 + (Nat.succ 0))) + n6) = (n1 + (Nat.succ 0))) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, ((((n1 + (Nat.succ 0)) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, ((((((n1 + (Nat.succ 0)) + n6) = (n0 + (Nat.succ 0))) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = ((n0 + (Nat.succ 0)) * n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n1 + (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (n0 + (Nat.succ 0))) + n6) = (n1 + (Nat.succ 0)))) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((n1 + (Nat.succ 0)) + n6) = (n0 + (Nat.succ 0)))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((((n1 + (Nat.succ 0)) + n6) = (n0 + (Nat.succ 0))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n0 + (Nat.succ 0)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n1 + (Nat.succ 0)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n2 = (n4 * n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n3 = (n4 * n5)))))) → (n2 = ((n0 + (Nat.succ 0)) * n3)))))))) :=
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
