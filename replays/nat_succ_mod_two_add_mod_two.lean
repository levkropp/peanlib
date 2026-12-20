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
= 2 0
v n1
v n2
+ 5 1
= 4 6
imp 3 7
v n0
+ 1 9
= 10 2
bot
imp 11 12
all 13
imp 14 12
s 5
+ 16 9
= 17 2
imp 18 12
all 19
imp 20 12
* 2 9
+ 22 5
v n3
+ 24 1
= 23 25
imp 26 12
all 27
imp 28 12
imp 29 12
imp 21 30
imp 31 12
imp 15 32
imp 33 12
imp 8 34
imp 35 12
= 9 5
imp 3 37
s 4
+ 39 9
= 40 2
imp 41 12
all 42
imp 43 12
+ 22 4
= 45 24
imp 46 12
all 47
imp 48 12
imp 49 12
imp 44 50
imp 51 12
imp 15 52
imp 53 12
imp 38 54
imp 55 12
+ 4 9
= 57 1
imp 56 58
imp 36 59
all 60
all 61
all 62"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
= 111 5
= 17 1
+ 111 17
= 217 8
imp 216 218
imp 215 219
all 220
all 221
all 222
all 223
imp 172 107
all 225
all 226
+ 51 1
= 228 6
imp 229 83
all 230
imp 231 83
all 232
s 51
= 234 0
= 1 5
imp 235 236
= 228 234
imp 238 83
all 239
imp 240 83
= 7 234
imp 242 83
all 243
imp 244 83
* 234 1
+ 246 5
= 247 17
imp 248 83
all 249
imp 250 83
imp 251 83
imp 245 252
imp 253 83
imp 241 254
imp 255 83
imp 237 256
imp 257 83
= 1 51
imp 191 259
imp 258 260
all 261
all 262
+ 1 1
= 5 264
imp 265 83
all 266
imp 267 83
= 246 5
imp 269 83
all 270
imp 271 83
imp 268 272
imp 272 268
imp 274 83
imp 273 275
imp 276 83
all 277
= 8 0
imp 279 83
all 280
imp 281 83
imp 282 190
all 283
* 111 1
= 285 17
imp 286 83
all 287
imp 288 83
= 285 18
imp 290 83
all 291
imp 292 83
= 285 5
imp 294 83
all 295
imp 296 83
imp 293 297
imp 289 298
all 299
all 300
all 301
imp 293 289
imp 297 303
all 304
all 305
all 306
+ 17 147
+ 0 285
= 308 309
imp 310 83
all 311
imp 312 83
imp 313 83
all 314
imp 315 83
= 70 5
imp 317 83
all 318
imp 319 83
imp 316 320
all 321
all 322
* 126 5
+ 111 324
* 126 1
+ 17 326
= 325 327
imp 328 83
all 329
imp 330 83
imp 331 83
all 332
imp 333 83
+ 17 324
+ 111 326
= 335 336
imp 337 83
all 338
imp 339 83
imp 340 83
all 341
imp 342 83
imp 334 343
all 344
all 345
all 346
= 228 5
imp 348 83
all 349
imp 350 83
imp 351 196
all 352
s 111
= 7 354
imp 355 83
all 356
imp 357 83
* 354 1
+ 359 5
= 360 17
imp 361 83
all 362
imp 363 83
imp 364 83
imp 358 365
imp 366 83
imp 367 83
all 368
imp 369 83
all 370
all 371
= 7 111
imp 373 83
all 374
imp 375 83
+ 69 1
= 377 111
imp 378 83
imp 376 379
imp 380 83
imp 381 83
all 382
imp 383 83
imp 384 83
all 385
imp 386 83
imp 351 387
all 388
all 389
= 17 0
= 5 0
imp 391 392
= 228 111
imp 394 83
all 395
imp 396 83
= 7 126
imp 398 83
all 399
imp 400 83
* 111 17
+ 402 1
= 403 126
imp 404 83
imp 401 405
imp 406 83
imp 407 83
all 408
imp 409 83
imp 397 410
imp 411 83
imp 393 412
imp 413 83
imp 381 414
all 415
all 416
all 417
all 418
imp 392 190
= 228 17
imp 421 83
all 422
imp 423 83
imp 424 384
imp 425 83
imp 420 426
imp 427 83
imp 428 83
all 429
imp 430 83
all 431
all 432
= 7 17
imp 434 83
all 435
imp 436 83
imp 199 437
all 438
all 439
s 126
+ 441 1
v n5
s 443
= 442 444
imp 445 83
all 446
imp 447 83
* 441 5
+ 449 111
= 450 443
* 441 1
+ 452 17
= 453 443
imp 454 203
imp 451 455
imp 448 456
all 457
all 458
all 459
all 460
all 461
all 462
+ 354 1
= 464 443
imp 465 83
all 466
imp 467 83
* 126 111
+ 469 17
= 470 443
imp 471 83
imp 468 472
imp 473 83
= 7 443
imp 475 83
all 476
imp 477 83
+ 324 1
= 479 443
imp 480 83
imp 478 481
imp 482 83
imp 216 83
imp 215 484
imp 485 83
imp 483 486
imp 474 487
all 488
all 489
all 490
all 491
all 492
all 493
= 1 111
imp 391 495
+ 285 5
= 497 126
imp 498 83
all 499
imp 500 83
imp 501 83
imp 376 502
imp 503 83
imp 397 504
imp 505 83
imp 496 506
imp 507 83
imp 508 381
imp 414 509
imp 397 510
all 511
all 512
all 513
all 514
imp 508 378
imp 414 516
all 517
all 518
all 519
all 520
= 1 17
imp 392 522
+ 70 5
= 524 111
imp 525 83
all 526
imp 527 83
imp 528 83
imp 437 529
imp 530 83
imp 424 531
imp 532 83
imp 523 533
imp 534 83
+ 126 285
= 308 536
imp 537 83
all 538
imp 539 83
imp 540 83
all 541
imp 542 83
imp 535 543
all 544
all 545
all 546
imp 381 508
all 548
all 549
all 550
all 551
imp 535 83
all 553
imp 554 83
all 555
all 556
= 25 69
imp 558 83
all 559
imp 560 83
imp 351 561
all 562
all 563
imp 191 107
imp 320 565
all 566
all 567
+ 17 126
* 443 5
+ 569 570
+ 17 111
* 443 1
+ 572 573
= 571 574
imp 575 83
all 576
imp 577 83
imp 578 83
all 579
imp 580 83
+ 126 570
+ 111 573
= 582 583
imp 584 83
all 585
imp 586 83
imp 587 83
all 588
imp 589 83
imp 581 590
all 591
all 592
all 593
all 594
imp 590 581
all 596
all 597
all 598
all 599
imp 320 316
all 601
all 602
+ 217 326
= 325 604
imp 605 83
all 606
imp 607 83
imp 608 83
all 609
imp 610 83
imp 611 297
imp 297 611
imp 613 83
imp 612 614
imp 615 83
all 616
all 617
all 618
+ 572 1
= 620 5
imp 621 83
all 622
imp 623 83
imp 185 624
imp 334 625
all 626
all 627
all 628
+ 5 111
= 168 630
imp 631 83
all 632
imp 633 83
imp 634 107
imp 334 635
all 636
all 637
all 638
= 168 111
imp 640 83
all 641
imp 642 83
imp 376 103
imp 643 644
imp 334 645
all 646
all 647
all 648
+ 111 570
+ 17 573
= 650 651
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
= 582 651
imp 659 83
all 660
imp 661 83
imp 662 83
all 663
imp 664 83
imp 658 665
imp 590 666
all 667
all 668
all 669
all 670
+ 17 285
= 308 672
imp 673 83
all 674
imp 675 83
imp 676 83
all 677
imp 678 83
all 679
all 680
* 0 5
+ 111 682
+ 17 48
= 683 684
imp 685 83
all 686
imp 687 83
imp 688 83
all 689
imp 690 83
imp 691 103
imp 103 691
imp 693 83
imp 692 694
imp 695 83
all 696
all 697
= 126 0
= 5 111
imp 699 700
= 228 443
imp 702 83
all 703
imp 704 83
= 168 443
imp 706 83
all 707
imp 708 83
+ 573 17
= 710 126
imp 711 83
all 712
imp 713 83
imp 714 83
imp 709 715
imp 716 83
imp 705 717
imp 718 83
imp 701 719
imp 720 83
imp 699 522
+ 573 5
= 723 111
imp 724 83
all 725
imp 726 83
imp 727 83
imp 478 728
imp 729 83
imp 705 730
imp 731 83
imp 722 732
imp 733 83
v n6
* 735 5
+ 443 736
* 735 1
+ 126 738
= 737 739
imp 740 83
all 741
imp 742 83
imp 743 83
all 744
imp 745 83
imp 746 103
imp 103 746
imp 748 83
imp 747 749
imp 750 83
imp 734 751
imp 721 752
all 753
all 754
all 755
all 756
all 757
imp 391 700
+ 285 17
= 760 126
imp 761 83
all 762
imp 763 83
imp 764 83
imp 643 765
imp 766 83
imp 397 767
imp 768 83
imp 759 769
imp 770 83
imp 508 103
imp 771 772
all 773
all 774
all 775
all 776
= 524 0
imp 778 83
all 779
imp 780 83
imp 781 83
imp 437 782
imp 783 83
imp 424 784
imp 785 83
imp 420 786
imp 787 83
imp 788 190
all 789
all 790
= 70 111
imp 792 83
all 793
imp 794 83
imp 190 795
imp 795 190
imp 797 83
imp 796 798
imp 799 83
imp 535 800
all 801
all 802
all 803
+ 126 69
+ 111 70
= 805 806
imp 807 83
all 808
imp 809 83
imp 810 83
all 811
imp 812 83
imp 392 495
= 524 126
imp 815 83
all 816
imp 817 83
imp 818 83
imp 437 819
imp 820 83
imp 424 821
imp 822 83
imp 814 823
imp 824 83
imp 825 522
all 826
imp 185 827
imp 813 828
all 829
all 830
all 831
imp 258 190
all 833
imp 268 834
imp 834 268
imp 836 83
imp 835 837
imp 838 83
all 839
imp 268 83
imp 258 259
all 842
imp 841 843
imp 843 841
imp 845 83
imp 844 846
imp 847 83
all 848
= 51 264
imp 850 83
all 851
imp 852 83
imp 853 83
* 234 5
+ 111 855
+ 17 246
= 856 857
imp 858 83
all 859
imp 860 83
imp 861 83
all 862
imp 863 83
= 17 264
imp 865 83
all 866
imp 867 83
imp 868 268
imp 268 868
imp 870 83
imp 869 871
imp 872 83
imp 864 873
imp 873 864
imp 875 83
imp 874 876
imp 877 83
all 878
all 879
+ 132 570
+ 217 573
= 881 882
imp 883 83
all 884
imp 885 83
imp 886 83
all 887
imp 888 83
imp 889 590
all 890
all 891
all 892
all 893
imp 590 889
all 895
all 896
all 897
all 898
= 18 264
imp 900 83
all 901
imp 902 83
imp 903 873
imp 873 903
imp 905 83
imp 904 906
imp 907 83
all 908
all 909
+ 5 51
= 911 264
imp 912 83
all 913
imp 914 83
imp 915 841
imp 841 915
imp 917 83
imp 916 918
imp 919 83
all 920
= 5 17
imp 235 922
= 168 234
imp 924 83
all 925
imp 926 83
+ 246 17
= 928 111
imp 929 83
all 930
imp 931 83
imp 932 83
imp 927 933
imp 934 83
imp 241 935
imp 936 83
imp 923 937
imp 938 83
+ 17 51
= 1 940
imp 235 941
+ 111 51
= 247 943
imp 944 83
all 945
imp 946 83
imp 947 83
imp 245 948
imp 949 83
imp 241 950
imp 951 83
imp 942 952
imp 953 83
= 8 51
imp 954 955
imp 939 956
all 957
all 958
all 959
= 18 1
= 5 940
imp 235 962
= 928 943
imp 964 83
all 965
imp 966 83
imp 967 83
imp 927 968
imp 969 83
imp 241 970
imp 971 83
imp 963 972
imp 973 83
imp 235 522
= 247 111
imp 976 83
all 977
imp 978 83
imp 979 83
imp 245 980
imp 981 83
imp 241 982
imp 983 83
imp 975 984
imp 985 83
imp 235 700
= 928 126
imp 988 83
all 989
imp 990 83
imp 991 83
imp 927 992
imp 993 83
imp 241 994
imp 995 83
imp 987 996
imp 997 83
= 1 943
imp 235 999
+ 126 51
= 247 1001
imp 1002 83
all 1003
imp 1004 83
imp 1005 83
imp 245 1006
imp 1007 83
imp 241 1008
imp 1009 83
imp 1000 1010
imp 1011 83
imp 1012 955
imp 998 1013
= 5 126
imp 235 1015
= 928 443
imp 1017 83
all 1018
imp 1019 83
imp 1020 83
imp 927 1021
imp 1022 83
imp 241 1023
imp 1024 83
imp 1016 1025
imp 1026 83
= 1 1001
imp 235 1028
+ 443 51
= 247 1030
imp 1031 83
all 1032
imp 1033 83
imp 1034 83
imp 245 1035
imp 1036 83
imp 241 1037
imp 1038 83
imp 1029 1039
imp 1040 83
imp 1041 955
imp 1027 1042
all 1043
hyp
spec 959 17 1045
spec 1044 1 1046
spec 1014 5 1047
mp 986 1048 1045
mp 974 1049 1045
= 25 42
spec 15 5 1045
spec 1051 1 1052
subst 961 13 51 1050 1053
intro 1054
intro 1055
gen 1056
gen 1057
gen 1058
intro 1059
= 111 264
imp 1061 83
all 1062
imp 1063 83
imp 1064 83
+ 51 0
add0 51
law 1067
= 5 51
= 17 51
= 18 228
imp 103 1071
imp 1070 1072
= 126 5
= 132 8
imp 216 1075
imp 1074 1076
all 1077
all 1078
spec 223 5 1045
spec 1079 1 1080
spec 221 51 1081
spec 1073 0 1082
imp 235 495
= 247 126
imp 1085 83
all 1086
imp 1087 83
imp 1088 83
imp 245 1089
imp 1090 83
imp 241 1091
imp 1092 83
imp 1084 1093
imp 1094 83
imp 1095 259
all 1096
imp 1065 1097
imp 1097 1065
imp 1099 83
imp 1098 1100
spec 848 17 1045
mp 1098 1045 1045
intro 1103
intro 1104
mp 1101 1102 1105
intro 1106
dne 1107
mp 1065 1108 1045
spec 1096 5 1109
mp 939 1110 1045
mp 1069 1083 1111
imp 1012 190
= 943 264
imp 1114 83
all 1115
imp 1116 83
all 1113
imp 1117 1118
imp 1118 1117
imp 1120 83
imp 1119 1121
spec 839 940 1045
mp 1119 1045 1045
intro 1124
intro 1125
mp 1122 1123 1126
intro 1127
dne 1128
imp 1117 1065
imp 1065 1117
imp 1131 83
imp 1130 1132
spec 920 17 1045
mp 1131 1045 1045
intro 1135
intro 1136
mp 1133 1134 1137
intro 1138
dne 1139
mp 1065 1140 1045
mp 1117 1129 1141
spec 1113 1 1142
mp 954 1143 1045
mp 190 1112 1144
subst 961 1066 51 1068 1145
mp 955 1045 1146
intro 1147
+ 0 51
spec 3 51 1045
= 18 2
imp 103 1151
imp 391 1152
spec 221 0 1081
spec 1153 51 1154
imp 1095 190
all 1156
imp 1064 1157
imp 1157 1064
imp 1159 83
imp 1158 1160
spec 839 17 1045
mp 1158 1045 1045
intro 1163
intro 1164
mp 1161 1162 1165
intro 1166
dne 1167
mp 1064 1168 1045
spec 1156 5 1169
mp 939 1170 1045
mp 392 1155 1171
imp 1012 259
imp 1117 83
all 1173
imp 1174 1175
imp 1175 1174
imp 1177 83
imp 1176 1178
spec 848 940 1045
mp 1176 1045 1045
intro 1181
intro 1182
mp 1179 1180 1183
intro 1184
dne 1185
mp 1130 1045 1045
intro 1187
intro 1188
mp 1133 1134 1189
intro 1190
dne 1191
mp 1117 1192 1045
mp 1064 1193 1045
intro 1194
mp 1174 1186 1195
spec 1173 1 1196
mp 954 1197 1045
mp 259 1172 1198
subst 961 1149 51 1150 1199
mp 955 1045 1200
intro 1201
mp 1065 1148 1202
intro 1203
dne 1204
intro 1205
intro 1206
gen 1207
gen 1208
gen 1209
mp 960 1060 1210
intro 1211
imp 268 853
imp 853 268
imp 1214 83
imp 1213 1215
imp 1216 83
imp 915 1217
imp 1217 915
imp 1219 83
imp 1218 1220
spec 909 1 1045
spec 908 51 1222
mp 1218 1045 1045
intro 1224
intro 1225
mp 1221 1223 1226
intro 1227
dne 1228
mp 915 1229 1045
mp 1213 1045 1045
intro 1231
intro 1232
mp 1216 1230 1233
intro 1234
dne 1235
mp 268 1236 1045
mp 853 1045 1237
intro 1238
intro 1239
mp 916 1045 1240
mp 1219 1045 1045
intro 1242
intro 1243
mp 1221 1223 1244
intro 1245
dne 1246
mp 268 1045 1045
intro 1248
dne 1249
intro 1250
mp 1213 1045 1251
mp 853 1045 1045
intro 1253
dne 1254
intro 1255
mp 1214 1252 1256
intro 1257
mp 1217 1247 1258
intro 1259
mp 917 1241 1260
intro 1261
gen 1262
mp 921 1212 1263
intro 1264
+ 126 855
= 1266 857
imp 1267 83
all 1268
imp 1269 83
imp 1270 83
all 1271
imp 1272 83
imp 1064 268
imp 268 1064
imp 1275 83
imp 1274 1276
imp 1277 83
imp 1273 1278
imp 1278 1273
imp 1280 83
imp 1279 1281
imp 1282 83
spec 879 5 1045
spec 1283 1 1284
mp 874 1045 1045
intro 1286
intro 1287
mp 877 1285 1288
intro 1289
dne 1290
+ 217 855
+ 17 17
+ 1293 246
= 1292 1294
imp 1295 83
all 1296
imp 1297 83
imp 1298 83
all 1299
imp 1300 83
+ 132 855
+ 217 246
= 1302 1303
imp 1304 83
all 1305
imp 1306 83
imp 1307 83
all 1308
imp 1309 83
+ 111 246
= 1266 1311
imp 1312 83
all 1313
imp 1314 83
imp 1315 83
all 1316
imp 1317 83
imp 1310 1318
+ 443 17
+ 1320 855
= 1321 1303
imp 1322 83
all 1323
imp 1324 83
imp 1325 83
all 1326
imp 1327 83
+ 443 855
= 1329 1311
imp 1330 83
all 1331
imp 1332 83
imp 1333 83
all 1334
imp 1335 83
imp 1328 1336
all 1337
all 1319
all 1339
spec 893 234 1045
spec 1340 5 1341
spec 1338 1 1342
spec 1319 1 1343
+ 0 855
= 1345 1294
imp 1346 83
all 1347
imp 1348 83
imp 1349 83
all 1350
imp 1351 83
+ 0 246
= 1292 1353
imp 1354 83
all 1355
imp 1356 83
imp 1357 83
all 1358
imp 1359 83
+ 126 111
+ 1361 855
= 1362 1353
imp 1363 83
all 1364
imp 1365 83
imp 1366 83
all 1367
imp 1368 83
= 1345 857
imp 1370 83
all 1371
imp 1372 83
imp 1373 83
all 1374
imp 1375 83
= 1362 857
imp 1377 83
all 1378
imp 1379 83
imp 1380 83
all 1381
imp 1382 83
imp 1376 1383
imp 1369 1384
+ 443 126
+ 1386 855
= 1387 1311
imp 1388 83
all 1389
imp 1390 83
imp 1391 83
all 1392
imp 1393 83
= 1387 857
imp 1395 83
all 1396
imp 1397 83
imp 1398 83
all 1399
imp 1400 83
imp 864 1401
imp 1394 1402
all 1403
imp 864 1273
imp 1318 1405
all 1406
all 1407
spec 670 234 1045
spec 1408 8 1409
spec 1404 0 1410
spec 1385 264 1411
= 246 18
imp 1413 83
all 1414
imp 1415 83
+ 17 855
= 1417 1353
imp 1418 83
all 1419
imp 1420 83
imp 1421 83
all 1422
imp 1423 83
imp 272 1424
spec 602 234 1045
spec 1425 8 1426
imp 903 1416
imp 1416 903
imp 1429 83
imp 1428 1430
spec 277 8 1045
mp 1428 1045 1045
intro 1433
intro 1434
mp 1431 1432 1435
intro 1436
dne 1437
mp 903 1438 1045
mp 1416 1427 1439
mp 1360 1412 1440
+ 1293 855
= 1442 1353
imp 1443 83
all 1444
imp 1445 83
imp 1446 83
all 1447
imp 1448 83
+ 111 111
+ 1450 855
= 1451 857
imp 1452 83
all 1453
imp 1454 83
imp 1455 83
all 1456
imp 1457 83
+ 1450 246
= 1417 1459
imp 1460 83
all 1461
imp 1462 83
imp 1463 83
all 1464
imp 1465 83
imp 1458 1466
= 1417 1311
imp 1468 83
all 1469
imp 1470 83
imp 1471 83
all 1472
imp 1473 83
imp 864 1474
all 1475
spec 346 234 1045
spec 1476 264 1477
spec 1467 0 1478
+ 5 5
= 246 1480
imp 1481 83
all 1482
imp 1483 83
spec 1425 264 1426
= 1480 264
imp 1486 83
all 1487
imp 1488 83
imp 1489 1484
imp 1484 1489
imp 1491 83
imp 1490 1492
spec 277 264 1045
mp 1490 1045 1045
intro 1495
intro 1496
mp 1493 1494 1497
intro 1498
dne 1499
= 264 264
spec 1487 1 1045
refl 264
law 1503
mp 1501 1502 1504
intro 1505
mp 1489 1500 1506
mp 1484 1485 1507
mp 1449 1479 1508
mp 1352 1441 1509
mp 1301 1344 1510
mp 864 1291 1511
intro 1512
mp 904 1045 1513
mp 1429 1045 1045
intro 1515
intro 1516
mp 1431 1432 1517
intro 1518
dne 1519
imp 1424 272
spec 322 234 1045
spec 1521 8 1522
= 1362 1459
imp 1524 83
all 1525
imp 1526 83
imp 1527 83
all 1528
imp 1529 83
imp 1458 1383
imp 1530 1531
spec 1404 264 1410
spec 1532 0 1533
imp 1318 1310
imp 1336 1328
all 1536
all 1535
all 1538
spec 898 234 1045
spec 1539 5 1540
spec 1537 1 1541
spec 1535 1 1542
mp 875 1045 1045
intro 1544
intro 1545
mp 877 1285 1546
intro 1547
dne 1548
mp 873 1549 1045
mp 864 1543 1550
mp 1301 1534 1551
mp 1449 1552 1508
mp 1360 1523 1553
mp 1416 1520 1554
intro 1555
mp 905 1514 1556
intro 1557
gen 1558
gen 1559
mp 910 1265 1560
intro 1561
+ 443 111
+ 1563 736
+ 1361 738
= 1564 1565
imp 1566 83
all 1567
imp 1568 83
imp 1569 83
all 1570
imp 1571 83
+ 735 126
v n7
* 1574 5
+ 1573 1575
* 1574 1
+ 1386 1577
= 1576 1578
imp 1579 83
all 1580
imp 1581 83
imp 1582 83
all 1583
imp 1584 83
* 735 17
+ 1563 1586
= 1587 1565
imp 1588 83
all 1589
imp 1590 83
spec 1583 5 1045
spec 1589 1 1045
= 1587 1
+ 582 17
+ 443 1586
+ 1596 111
= 1597 1
+ 583 17
+ 126 736
+ 1600 111
= 1601 1
* 1 443
+ 1603 572
+ 1361 736
= 1 1605
= 1605 1
+ 572 1603
+ 111 126
* 5 735
+ 1609 1610
= 1611 1
+ 1603 111
+ 17 1613
+ 1610 1
+ 111 1615
+ 1610 112
= 1616 1617
+ 126 8
+ 5 127
= 1619 1620
all 1621
spec 34 17 1045
spec 1622 1603 1623
spec 1618 111 1624
+ 111 1603
+ 17 1626
+ 126 1610
+ 111 1628
= 1629 112
+ 1 126
= 127 1631
spec 15 111 1045
spec 1632 1603 1633
refl 1627
law 1635
subst 1630 1626 1613 1634 1636
+ 1609 1
+ 111 127
= 1638 1639
+ 126 5
+ 1641 1
= 1642 1619
all 1643
spec 23 17 1045
spec 1644 111 1645
spec 1640 1603 1646
subst 1612 1627 1614 1637 1647
subst 1612 1614 1604 1625 1648
+ 1609 736
= 1650 1638
* 1 735
= 738 1652
spec 66 443 1045
spec 1653 1 1654
refl 574
law 1656
subst 1651 573 1603 1655 1657
+ 1 736
= 1605 1659
spec 1632 17 1633
refl 882
law 1662
subst 1660 217 572 1661 1663
subst 1607 574 1608 1658 1664
subst 1607 1608 1604 1649 1665
subst 1606 882 1604 1666 1663
+ 1613 17
+ 1610 126
+ 1669 111
= 1670 1
+ 1603 217
+ 1610 1361
= 1673 1615
refl 1672
law 1675
subst 1674 217 572 1661 1676
+ 1669 1
+ 1610 127
= 1678 1679
* 17 1574
+ 1681 5
+ 1682 1
+ 1681 8
= 1683 1684
all 1685
spec 23 1603 1045
spec 1686 111 1687
spec 1680 17 1688
subst 1671 1672 1604 1677 1689
+ 1 111
= 1601 1691
= 1600 1
= 1600 127
refl 583
law 1695
subst 1694 573 1603 1655 1696
subst 1693 1626 1613 1634 1697
refl 1599
law 1699
subst 1692 583 1613 1698 1700
subst 1602 1668 1604 1690 1701
subst 1602 1604 882 1667 1702
= 1597 1691
refl 1595
law 1705
subst 1704 582 583 1045 1706
subst 1598 1599 882 1703 1707
* 5 443
+ 1709 569
= 1 1597
+ 1709 126
+ 1712 17
* 17 735
+ 1714 443
+ 1715 111
= 1716 1
+ 1709 132
+ 1714 1563
+ 1714 1
= 1719 1720
+ 443 1
+ 1 443
= 1722 1723
spec 15 126 1045
spec 1724 17 1725
refl 1718
law 1727
subst 1721 132 569 1726 1728
+ 1715 1
+ 1714 1722
= 1730 1731
* 111 1574
+ 1733 5
+ 1734 1
+ 1733 8
= 1735 1736
all 1737
spec 23 1709 1045
spec 1738 126 1739
spec 1732 17 1740
subst 1717 1718 1710 1729 1741
= 1596 1
+ 126 1709
spec 1724 1709 1725
= 1596 1722
spec 1653 5 1654
refl 582
law 1748
subst 1746 570 1709 1747 1749
subst 1743 1744 1712 1745 1750
subst 1704 582 1712 1751 1706
subst 1598 1713 1710 1742 1752
subst 1711 1595 1710 1753 1706
+ 569 1709
+ 111 443
+ 1756 1714
= 1757 1
+ 17 1712
+ 111 1720
+ 1714 112
= 1760 1761
spec 1622 1709 1623
spec 1762 126 1763
+ 17 1744
+ 443 1714
+ 111 1766
= 1767 112
refl 1765
law 1769
subst 1768 1744 1712 1745 1770
+ 1756 1
+ 111 1722
= 1772 1773
spec 1644 126 1645
spec 1774 1709 1775
subst 1758 1765 1759 1771 1776
subst 1758 1759 1710 1764 1777
+ 1756 1586
= 1779 1772
refl 571
law 1781
subst 1780 570 1709 1747 1782
+ 1 1586
= 1587 1784
refl 881
law 1786
subst 1785 132 569 1726 1787
subst 1594 571 1755 1783 1788
subst 1594 1755 1710 1778 1789
subst 1594 1710 1595 1754 1790
subst 1594 1595 882 1708 1791
mp 883 1593 1792
intro 1793
mp 1591 1592 1794
intro 1795
mp 1585 1045 1796
intro 1797
gen 1798
mp 586 1045 1799
intro 1800
dne 1801
mp 1572 1045 1802
intro 1803
gen 1804
mp 589 1045 1805
intro 1806
dne 1807
intro 1808
gen 1809
gen 1810
gen 1811
gen 1812
mp 899 1562 1813
intro 1814
+ 735 1575
+ 443 1577
= 1816 1817
imp 1818 83
all 1819
imp 1820 83
imp 1821 83
all 1822
imp 1823 83
= 1596 739
imp 1825 83
all 1826
imp 1827 83
spec 1822 5 1045
spec 1826 1 1045
+ 17 582
+ 17 583
= 1831 1832
+ 1 1596
+ 1 1600
= 1834 1835
= 1596 1600
imp 1836 1837
* 1574 111
+ 735 1839
+ 1 1840
= 1841 13
= 1840 5
imp 1842 1843
all 1844
spec 46 582 1045
spec 1845 583 1846
spec 1838 17 1847
+ 111 1596
= 1849 1
+ 111 1600
= 1 1851
= 1851 1
= 1851 112
refl 1832
law 1855
subst 1854 583 1613 1698 1856
subst 1853 1614 1604 1625 1857
subst 1852 1832 1604 1858 1856
subst 1607 1604 1832 1859 1666
subst 1594 882 1832 1860 1045
= 1 1587
subst 1862 881 1710 1790 1787
= 1849 112
refl 1831
law 1865
subst 1864 582 1712 1751 1866
subst 1850 1759 1710 1764 1867
subst 1850 1710 881 1863 1868
subst 1850 881 1832 1861 1869
mp 1833 1848 1870
mp 584 1830 1871
intro 1872
mp 1828 1829 1873
intro 1874
mp 1824 1045 1875
intro 1876
gen 1877
mp 885 1045 1878
intro 1879
dne 1880
mp 746 1045 1881
intro 1882
gen 1883
mp 888 1045 1884
intro 1885
dne 1886
intro 1887
gen 1888
gen 1889
gen 1890
gen 1891
mp 894 1815 1892
intro 1893
spec 277 1 1045
mp 274 1045 1045
intro 1896
intro 1897
mp 276 1895 1898
intro 1899
dne 1900
spec 1521 1 1522
= 856 1353
imp 1903 83
all 1904
imp 1905 83
imp 1906 83
all 1907
imp 1908 83
+ 126 246
= 856 1910
imp 1911 83
all 1912
imp 1913 83
imp 1914 83
all 1915
imp 1916 83
imp 1273 864
imp 1917 1918
spec 1408 1 1409
spec 1407 5 1920
spec 1919 0 1921
= 1417 1910
imp 1923 83
all 1924
imp 1925 83
imp 1926 83
all 1927
imp 1928 83
imp 1273 1929
spec 1476 5 1477
spec 1930 1 1931
mp 864 1932 1045
mp 1474 1922 1933
= 246 17
imp 1935 83
all 1936
imp 1937 83
spec 1425 5 1426
imp 868 1938
imp 1938 868
imp 1941 83
imp 1940 1942
spec 277 5 1045
mp 1940 1045 1045
intro 1945
intro 1946
mp 1943 1944 1947
intro 1948
dne 1949
mp 868 1950 1045
mp 1938 1939 1951
mp 1909 1934 1952
mp 1424 1902 1953
mp 272 1901 1954
intro 1955
mp 869 1045 1956
mp 1941 1045 1045
intro 1958
intro 1959
mp 1943 1944 1960
intro 1961
dne 1962
spec 1521 5 1522
= 1329 857
imp 1965 83
all 1966
imp 1967 83
imp 1968 83
all 1969
imp 1970 83
imp 864 1971
imp 1336 1972
all 1973
spec 1408 5 1409
spec 1974 1 1975
spec 1406 0 1976
spec 1476 1 1477
spec 1475 5 1978
mp 1474 1979 1933
mp 864 1977 1980
spec 1425 1 1426
mp 273 1045 1045
intro 1983
intro 1984
mp 276 1895 1985
intro 1986
dne 1987
mp 268 1988 1045
mp 272 1982 1989
mp 1424 1981 1990
mp 1909 1964 1991
mp 1938 1963 1992
intro 1993
mp 870 1957 1994
intro 1995
intro 1996
mp 874 1045 1997
imp 868 83
+ 51 855
= 2000 857
imp 2001 83
all 2002
imp 2003 83
imp 2004 83
all 2005
imp 2006 83
+ 51 246
= 856 2008
imp 2009 83
all 2010
imp 2011 83
imp 2012 83
all 2013
imp 2014 83
= 1266 2008
imp 2016 83
all 2017
imp 2018 83
imp 2019 83
all 2020
imp 2021 83
imp 2007 1273
imp 2022 2023
spec 1974 51 1975
spec 2024 1 2025
imp 986 83
all 2027
imp 825 83
all 2029
imp 2030 83
spec 556 5 1045
spec 2031 234 2032
spec 1096 1 1109
mp 986 2034 1045
spec 1475 17 1978
+ 443 246
= 1417 2037
imp 2038 83
all 2039
imp 2040 83
imp 2041 83
all 2042
imp 2043 83
imp 1095 2044
= 1 126
imp 392 2046
= 524 443
imp 2048 83
all 2049
imp 2050 83
imp 2051 83
imp 437 2052
imp 2053 83
imp 424 2054
imp 2055 83
imp 2047 2056
imp 2057 83
+ 735 285
= 308 2059
imp 2060 83
all 2061
imp 2062 83
imp 2063 83
all 2064
imp 2065 83
imp 2058 2066
all 2067
spec 546 17 1045
spec 2068 234 2069
spec 2045 1 2070
mp 986 2071 1045
mp 1929 2036 2072
subst 1971 1 51 2035 2073
mp 2022 1045 2074
intro 2075
gen 2076
mp 2028 2033 2077
intro 2078
dne 2079
mp 2015 2026 2080
= 1417 2008
imp 2082 83
all 2083
imp 2084 83
imp 2085 83
all 2086
imp 2087 83
spec 1475 51 1978
imp 258 83
all 2090
spec 556 1 1045
spec 555 234 2092
imp 986 259
all 2094
imp 1999 2095
imp 2095 1999
imp 2097 83
imp 2096 2098
spec 848 5 1045
mp 2096 1045 1045
intro 2101
intro 2102
mp 2099 2100 2103
intro 2104
dne 2105
imp 1064 868
imp 868 1064
imp 2108 83
imp 2107 2109
mp 2108 1045 1045
intro 2111
intro 2112
mp 2110 1045 2113
intro 2114
dne 2115
mp 868 2116 1045
mp 1064 1045 2117
intro 2118
mp 1999 2106 2119
spec 2094 1 2120
mp 258 2121 1045
imp 986 1929
+ 443 285
= 308 2124
imp 2125 83
all 2126
imp 2127 83
imp 2128 83
all 2129
imp 2130 83
imp 825 2131
all 2132
spec 546 5 1045
spec 2133 234 2134
spec 2123 1 2135
mp 258 2136 1045
mp 1474 1979 2137
subst 1273 1 51 2122 2138
mp 2015 1045 2139
intro 2140
gen 2141
mp 2091 2093 2142
intro 2143
dne 2144
mp 2088 2089 2145
mp 2007 2081 2146
mp 864 1045 2147
intro 2148
= 1266 1353
imp 2150 83
all 2151
imp 2152 83
imp 2153 83
all 2154
imp 2155 83
imp 1376 1273
imp 2156 2157
spec 1974 0 1975
spec 2158 1 2159
mp 1909 2160 1952
spec 1475 0 1978
mp 869 1045 1045
intro 2163
intro 2164
mp 872 1045 2165
intro 2166
dne 2167
mp 868 2168 1045
mp 268 1988 2169
mp 272 1982 2170
mp 1424 2162 2171
mp 1376 2161 2172
mp 864 1045 2173
intro 2174
mp 1999 2149 2175
intro 2176
dne 2177
intro 2178
mp 875 1998 2179
intro 2180
gen 2181
gen 2182
mp 880 1894 2183
intro 2184
imp 235 259
= 247 51
imp 2187 83
all 2188
imp 2189 83
imp 2190 83
imp 245 2191
imp 2192 83
imp 241 2193
imp 2194 83
imp 2186 2195
imp 2196 83
imp 2197 259
all 2198
imp 854 2199
imp 2199 854
imp 2201 83
imp 2200 2202
spec 848 51 1045
mp 2201 1045 1045
intro 2205
intro 2206
mp 2203 2204 2207
intro 2208
dne 2209
+ 234 1
= 2211 234
imp 2212 83
all 2213
imp 2214 83
= 2000 2008
imp 2216 83
all 2217
imp 2218 83
imp 2219 83
all 2220
imp 2221 83
+ 51 69
+ 51 70
= 2223 2224
imp 2225 83
all 2226
imp 2227 83
imp 2228 83
all 2229
imp 2230 83
= 2211 5
imp 2232 83
all 2233
imp 2234 83
imp 392 259
= 524 51
imp 2237 83
all 2238
imp 2239 83
imp 2240 83
imp 437 2241
imp 2242 83
imp 424 2243
imp 2244 83
imp 2236 2245
imp 2246 83
imp 2247 259
all 2248
imp 2235 2249
imp 2231 2250
= 2223 806
imp 2252 83
all 2253
imp 2254 83
imp 2255 83
all 2256
imp 2257 83
imp 2247 522
all 2259
imp 185 2260
imp 2258 2261
all 2262
spec 831 51 1045
spec 2263 51 2264
spec 2251 234 2265
= 1417 857
imp 2267 83
all 2268
imp 2269 83
imp 2270 83
all 2271
imp 2272 83
spec 680 234 1045
spec 2273 51 2274
mp 2222 2266 2275
+ 234 0
= 2277 234
spec 2213 0 1045
= 2277 1
+ 51 51
= 1 234
= 1 2281
= 2281 1
s 1066
= 2285 192
refl 2285
law 2287
subst 2286 1066 51 1068 2288
addS 51 0
law 2290
subst 2284 2285 234 2289 2291
refl 2281
law 2293
subst 2283 2281 234 2292 2294
refl 234
law 2296
subst 2282 234 2281 2295 2297
+ 2281 0
add0 2281
law 2300
+ 1 0
= 2277 2302
refl 2277
law 2304
subst 2303 234 2281 2295 2305
subst 2280 2299 2281 2301 2306
subst 2280 2281 234 2298 2307
mp 2278 2279 2308
intro 2309
mp 2215 2276 2310
mp 2199 2210 2311
mp 854 2185 2312
intro 2313
imp 986 260
spec 262 5 1045
spec 2315 1 2316
mp 258 2317 1045
imp 190 1938
imp 1938 190
imp 2320 83
imp 2319 2321
= 246 111
imp 2323 83
all 2324
imp 2325 83
imp 190 2326
imp 2326 190
imp 2328 83
imp 2327 2329
imp 2330 83
imp 986 2331
= 70 126
imp 2333 83
all 2334
imp 2335 83
imp 190 2336
imp 2336 190
imp 2338 83
imp 2337 2339
imp 2340 83
imp 825 2341
all 2342
spec 803 5 1045
spec 2343 234 2344
spec 2332 1 2345
mp 258 2346 1045
mp 2319 1045 1045
intro 2348
intro 2349
mp 2322 2347 2350
intro 2351
dne 2352
mp 190 2353 1045
mp 1938 1963 2354
mp 868 1045 2355
intro 2356
mp 191 2318 2357
intro 2358
gen 2359
intro 2360
mp 844 1045 2361
= 0 51
= 228 51
imp 2364 83
all 2365
imp 2366 83
= 0 1
imp 2368 83
imp 351 2369
spec 188 0 1045
spec 2370 51 2371
spec 232 0 1045
mp 2367 2372 2373
spec 2094 1 1045
mp 258 2375 1045
imp 986 190
all 2377
imp 868 2378
imp 2378 868
imp 2380 83
imp 2379 2381
spec 839 5 1045
mp 2379 1045 1045
intro 2384
intro 2385
mp 2382 2383 2386
intro 2387
dne 2388
mp 868 2389 1045
spec 2377 1 2390
mp 258 2391 1045
refl 1
law 2393
subst 236 1 0 2392 2394
subst 2368 1 51 2376 2395
mp 2363 2374 2396
mp 83 1045 2397
intro 2398
gen 2399
mp 2091 2093 2400
intro 2401
dne 2402
intro 2403
intro 2404
mp 845 2362 2405
intro 2406
gen 2407
mp 849 2314 2408
intro 2409
+ 111 69
+ 0 70
= 2411 2412
imp 2413 83
all 2414
imp 2415 83
imp 2416 83
all 2417
imp 2418 83
imp 535 190
all 2420
imp 351 2421
imp 2419 2422
spec 831 1 1045
spec 830 0 2424
spec 2423 234 2425
mp 1424 2426 1990
= 2281 234
spec 239 51 1045
mp 2428 2429 2298
intro 2430
mp 241 2427 2431
intro 2432
mp 835 1045 2433
spec 2377 1 1045
mp 258 2435 1045
subst 1273 1 0 2436 2138
mp 1909 1045 2437
intro 2438
gen 2439
mp 2091 2093 2440
intro 2441
dne 2442
mp 1424 1902 2443
mp 272 1901 2444
intro 2445
mp 836 2434 2446
intro 2447
gen 2448
mp 840 2410 2449
intro 2450
= 464 17
imp 2452 83
all 2453
imp 2454 83
= 168 126
imp 2456 83
all 2457
imp 2458 83
imp 401 103
imp 2459 2460
imp 658 2461
all 2462
spec 648 5 1045
spec 2463 1 2464
spec 646 17 2465
+ 443 147
= 2467 536
imp 2468 83
all 2469
imp 2470 83
imp 2471 83
all 2472
imp 2473 83
+ 735 326
= 325 2475
imp 2476 83
all 2477
imp 2478 83
imp 2479 83
all 2480
imp 2481 83
+ 735 324
= 2483 327
imp 2484 83
all 2485
imp 2486 83
imp 2487 83
all 2488
imp 2489 83
imp 2490 334
imp 2482 2491
+ 111 738
= 1600 2493
imp 2494 83
all 2495
imp 2496 83
imp 2497 83
all 2498
imp 2499 83
+ 111 736
+ 17 738
= 2501 2502
imp 2503 83
all 2504
imp 2505 83
imp 2506 83
all 2507
imp 2508 83
= 1600 2502
imp 2510 83
all 2511
imp 2512 83
imp 2513 83
all 2514
imp 2515 83
imp 2509 2516
imp 2500 2517
all 2518
all 2519
spec 670 5 1045
spec 2520 1 2521
spec 668 111 2522
spec 2492 17 2523
imp 391 2046
= 497 443
imp 2526 83
all 2527
imp 2528 83
imp 2529 83
imp 376 2530
imp 2531 83
imp 397 2532
imp 2533 83
imp 2525 2534
imp 2535 83
= 335 2475
imp 2537 83
all 2538
imp 2539 83
imp 2540 83
all 2541
imp 2542 83
imp 2536 2543
= 1 443
imp 392 2545
= 524 735
imp 2547 83
all 2548
imp 2549 83
imp 2550 83
imp 437 2551
imp 2552 83
imp 424 2553
imp 2554 83
imp 2546 2555
imp 2556 83
+ 1574 285
= 308 2558
imp 2559 83
all 2560
imp 2561 83
imp 2562 83
all 2563
imp 2564 83
imp 2557 2565
all 2566
spec 546 111 1045
spec 2567 5 2568
spec 2544 1 2569
mp 825 2570 1045
mp 2131 2524 2571
mp 2474 2572 1045
mp 543 2466 2573
mp 822 1045 1045
intro 2575
intro 2576
mp 824 1045 2577
intro 2578
dne 2579
= 228 354
imp 2581 83
all 2582
imp 2583 83
= 228 441
imp 2585 83
all 2586
imp 2587 83
= 442 5
imp 2589 83
all 2590
imp 2591 83
imp 2592 351
imp 2588 2593
imp 107 351
imp 424 2595
all 2596
spec 124 51 1045
spec 2597 167 2598
spec 2594 5 2599
= 2 111
imp 2601 83
all 2602
imp 2603 83
imp 96 232
spec 174 0 1045
spec 2605 17 2606
spec 96 17 1045
mp 2604 2607 2608
mp 2584 2600 2609
mp 2455 2610 1045
mp 424 2580 2611
mp 437 1045 1045
intro 2613
intro 2614
mp 820 2612 2615
intro 2616
dne 2617
mp 437 2574 2618
mp 2455 2619 1045
intro 2620
gen 2621
intro 2622
intro 2623
gen 2624
gen 2625
gen 2626
mp 832 2451 2627
intro 2628
+ 126 147
= 2630 309
imp 2631 83
all 2632
imp 2633 83
imp 2634 83
all 2635
imp 2636 83
+ 0 326
= 335 2638
imp 2639 83
all 2640
imp 2641 83
imp 2642 83
all 2643
imp 2644 83
imp 2645 297
spec 322 5 1045
spec 2646 17 2647
+ 443 324
= 2649 327
imp 2650 83
all 2651
imp 2652 83
imp 2653 83
all 2654
imp 2655 83
+ 17 570
= 2657 583
imp 2658 83
all 2659
imp 2660 83
imp 2661 83
all 2662
imp 2663 83
imp 658 2664
all 2665
spec 346 5 1045
spec 2666 1 2667
spec 344 17 2668
+ 443 326
= 335 2670
imp 2671 83
all 2672
imp 2673 83
imp 2674 83
all 2675
imp 2676 83
imp 508 2677
spec 2068 5 2069
spec 2678 1 2679
mp 535 2680 1045
mp 543 2669 2681
subst 2656 1 0 1045 2682
mp 2637 2648 2683
intro 2684
mp 796 1045 2685
imp 391 190
= 497 0
imp 2688 83
all 2689
imp 2690 83
imp 2691 83
imp 376 2692
imp 2693 83
imp 397 2694
imp 2695 83
imp 2687 2696
imp 2697 83
imp 2698 83
all 2699
imp 788 83
all 2701
imp 2702 83
spec 556 0 1045
spec 2703 5 2704
= 111 0
imp 2706 190
= 228 126
imp 2708 83
all 2709
imp 2710 83
+ 326 5
= 2712 0
imp 2713 83
all 2714
imp 2715 83
imp 2716 83
imp 401 2717
imp 2718 83
imp 2711 2719
imp 2720 83
imp 2707 2721
imp 2722 83
imp 2723 190
spec 790 17 1045
spec 2724 1 2725
mp 2698 2726 1045
= 2649 2638
imp 2728 83
all 2729
imp 2730 83
imp 2731 83
all 2732
imp 2733 83
imp 2734 103
imp 103 2734
imp 2736 83
imp 2735 2737
= 17 126
imp 2706 2739
= 464 126
imp 2741 83
all 2742
imp 2743 83
+ 326 111
= 2745 443
imp 2746 83
all 2747
imp 2748 83
imp 2749 83
imp 2744 2750
imp 2751 83
imp 2711 2752
imp 2753 83
imp 2740 2754
imp 2755 83
+ 735 570
+ 0 573
= 2757 2758
imp 2759 83
all 2760
imp 2761 83
imp 2762 83
all 2763
imp 2764 83
imp 2765 216
imp 216 2765
imp 2767 83
imp 2766 2768
imp 2769 83
imp 2723 2770
imp 2756 2771
= 5 443
imp 699 2773
= 710 735
imp 2775 83
all 2776
imp 2777 83
imp 2778 83
imp 709 2779
imp 2780 83
imp 705 2781
imp 2782 83
imp 2774 2783
imp 2784 83
imp 699 190
= 723 0
imp 2787 83
all 2788
imp 2789 83
imp 2790 83
imp 478 2791
imp 2792 83
imp 705 2793
imp 2794 83
imp 2786 2795
imp 2796 83
+ 1574 736
+ 0 738
= 2798 2799
imp 2800 83
all 2801
imp 2802 83
imp 2803 83
all 2804
imp 2805 83
imp 2806 103
imp 103 2806
imp 2808 83
imp 2807 2809
imp 2810 83
imp 2797 2811
imp 2785 2812
all 2813
= 443 0
= 5 735
imp 2815 2816
= 228 735
imp 2818 83
all 2819
imp 2820 83
= 168 735
imp 2822 83
all 2823
imp 2824 83
+ 738 17
= 2826 1574
imp 2827 83
all 2828
imp 2829 83
imp 2830 83
imp 2825 2831
imp 2832 83
imp 2821 2833
imp 2834 83
imp 2817 2835
imp 2836 83
imp 2815 522
= 7 735
imp 2839 83
all 2840
imp 2841 83
+ 738 5
= 2843 111
imp 2844 83
all 2845
imp 2846 83
imp 2847 83
imp 2842 2848
imp 2849 83
imp 2821 2850
imp 2851 83
imp 2838 2852
imp 2853 83
v n8
+ 2855 1575
+ 126 1577
= 2856 2857
imp 2858 83
all 2859
imp 2860 83
imp 2861 83
all 2862
imp 2863 83
imp 2864 103
imp 103 2864
imp 2866 83
imp 2865 2867
imp 2868 83
imp 2854 2869
imp 2837 2870
all 2871
all 2872
= 735 0
imp 2874 700
= 228 1574
imp 2876 83
all 2877
imp 2878 83
= 168 1574
imp 2880 83
all 2881
imp 2882 83
+ 1577 17
= 2884 126
imp 2885 83
all 2886
imp 2887 83
imp 2888 83
imp 2883 2889
imp 2890 83
imp 2879 2891
imp 2892 83
imp 2875 2893
imp 2894 83
imp 2874 522
= 7 1574
imp 2897 83
all 2898
imp 2899 83
+ 1577 5
= 2901 111
imp 2902 83
all 2903
imp 2904 83
imp 2905 83
imp 2900 2906
imp 2907 83
imp 2879 2908
imp 2909 83
imp 2896 2910
imp 2911 83
* 2855 5
+ 443 2913
* 2855 1
+ 126 2915
= 2914 2916
imp 2917 83
all 2918
imp 2919 83
imp 2920 83
all 2921
imp 2922 83
imp 2923 103
imp 103 2923
imp 2925 83
imp 2924 2926
imp 2927 83
imp 2912 2928
imp 2895 2929
all 2930
all 2931
all 2932
spec 757 17 1045
spec 2933 111 2934
spec 2873 0 2935
spec 2814 5 2936
spec 2772 1 2937
mp 771 2938 1045
mp 2698 2939 1045
mp 2735 1045 1045
intro 2941
intro 2942
mp 2738 2940 2943
intro 2944
dne 2945
= 285 126
imp 2947 83
all 2948
imp 2949 83
= 326 5
imp 2951 83
all 2952
imp 2953 83
= 2657 2758
imp 2955 83
all 2956
imp 2957 83
imp 2958 83
all 2959
imp 2960 83
imp 2954 2961
spec 602 17 1045
spec 2962 111 2963
mp 2950 2964 1045
mp 2734 2946 2965
subst 216 1 0 2727 2966
mp 392 1045 2967
intro 2968
gen 2969
mp 2700 2705 2970
intro 2971
dne 2972
intro 2973
mp 797 2686 2974
intro 2975
intro 2976
gen 2977
gen 2978
gen 2979
mp 804 2629 2980
intro 2981
= 0 0
imp 392 2983
+ 70 0
= 2985 0
imp 2986 83
all 2987
imp 2988 83
imp 2989 83
imp 424 2990
imp 2991 83
imp 424 2992
imp 2993 83
imp 2984 2994
imp 2995 83
= 760 0
imp 2997 83
all 2998
imp 2999 83
imp 3000 83
imp 643 3001
imp 3002 83
imp 397 3003
imp 3004 83
imp 393 3005
imp 3006 83
imp 2698 103
imp 3007 3008
imp 2706 392
+ 326 17
= 3011 0
imp 3012 83
all 3013
imp 3014 83
imp 3015 83
imp 2459 3016
imp 3017 83
imp 2711 3018
imp 3019 83
imp 3010 3020
imp 3021 83
imp 2723 103
imp 3022 3023
all 3024
all 3009
all 3026
spec 776 0 1045
spec 3027 5 3028
spec 3025 1 3029
spec 3009 0 3030
mp 788 3031 1045
refl 0
law 3033
intro 3034
mp 2984 1045 3035
mp 424 1045 1045
* 5 0
+ 3038 0
= 3039 0
spec 2987 0 1045
* 17 0
+ 3042 0
= 3043 1
+ 0 0
add0 0
law 3046
= 3043 2302
mul0 5
law 3049
refl 3039
law 3051
subst 3048 3038 0 3050 3052
subst 3044 3045 0 3047 3053
mp 3040 3041 3054
intro 3055
mp 2989 3037 3056
intro 3057
intro 3058
mp 2993 3036 3059
intro 3060
mp 2996 3032 3061
intro 3062
gen 3063
gen 3064
mp 791 2982 3065
intro 3066
imp 391 83
imp 2744 762
imp 3069 83
= 3011 443
imp 3071 83
all 3072
imp 3073 83
imp 3074 83
imp 2459 3075
imp 3076 83
= 111 17
imp 468 3072
imp 3079 83
imp 3078 83
imp 103 3081
= 442 443
imp 3083 83
all 3084
imp 3085 83
+ 324 111
= 3087 443
imp 3088 83
imp 3086 3089
imp 3090 83
+ 444 1
= 3092 735
imp 3093 83
all 3094
imp 3095 83
* 443 17
+ 3097 126
= 3098 735
imp 3099 83
imp 3096 3100
imp 3101 83
+ 570 1
= 3103 735
imp 3104 83
imp 2842 3105
imp 3106 83
= 126 1
imp 3108 83
imp 37 3109
imp 3110 83
imp 3107 3111
imp 3102 3112
s 735
+ 3114 1
= 3115 1574
imp 3116 83
all 3117
imp 3118 83
* 735 111
+ 3120 443
= 3121 1574
imp 3122 83
imp 3119 3123
imp 3124 83
+ 736 1
= 3126 1574
imp 3127 83
imp 2900 3128
imp 3129 83
= 443 1
imp 3131 83
imp 215 3132
imp 3133 83
imp 3130 3134
imp 3125 3135
all 3136
= 464 2855
imp 3138 83
all 3139
imp 3140 83
* 1574 126
+ 3142 17
= 3143 2855
imp 3144 83
imp 3141 3145
imp 3146 83
= 7 2855
imp 3148 83
all 3149
imp 3150 83
+ 1575 1
= 3152 2855
imp 3153 83
imp 3151 3154
imp 3155 83
imp 1074 484
imp 3157 83
imp 3156 3158
imp 3147 3159
all 3160
all 3161
v n9
= 464 3163
imp 3164 83
all 3165
imp 3166 83
* 2855 111
+ 3168 17
= 3169 3163
imp 3170 83
imp 3167 3171
imp 3172 83
= 7 3163
imp 3174 83
all 3175
imp 3176 83
+ 2913 1
= 3178 3163
imp 3179 83
imp 3177 3180
imp 3181 83
imp 3182 486
imp 3173 3183
all 3184
all 3185
all 3186
v n10
= 470 3188
imp 3189 83
imp 468 3190
imp 3191 83
= 479 3188
imp 3193 83
imp 478 3194
imp 3195 83
imp 3196 486
imp 3192 3197
all 3198
all 3199
all 3200
all 3201
spec 493 443 1045
spec 3202 126 3203
spec 3187 5 3204
spec 3162 111 3205
spec 3137 1 3206
spec 3113 17 3207
mp 3091 3208 1045
mp 3080 3209 1045
mp 3078 1045 1045
intro 3211
intro 3212
mp 3082 3210 3213
intro 3214
dne 3215
intro 3216
mp 468 1045 1045
mp 3071 3218 1045
intro 3219
mp 3080 3217 3220
mp 3078 1045 3221
intro 3222
gen 3223
mp 3073 1045 3224
intro 3225
dne 3226
intro 3227
mp 3074 1045 1045
intro 3229
intro 3230
mp 3076 1045 3231
intro 3232
dne 3233
mp 3074 3228 3234
intro 3235
mp 2459 1045 1045
intro 3237
intro 3238
mp 3076 1045 3239
intro 3240
dne 3241
mp 2459 3236 3242
intro 3243
imp 2706 1015
imp 2711 3077
imp 3246 83
imp 3245 3247
mp 3246 1045 1045
intro 3249
intro 3250
mp 3248 1045 3251
intro 3252
dne 3253
= 0 111
imp 3255 83
= 2 126
imp 3257 83
all 3258
imp 3259 83
imp 2369 351
imp 96 3261
spec 209 0 1045
spec 3262 111 3263
spec 96 111 1045
mp 3260 3264 3265
subst 190 0 111 1045 3034
mp 2706 1045 3267
intro 3268
mp 3256 3266 3269
mp 2711 3254 3270
mp 3077 3244 3271
intro 3272
mp 2744 1045 1045
mp 761 3274 1045
intro 3275
mp 3070 3273 3276
mp 37 1045 3277
intro 3278
gen 3279
mp 763 1045 3280
intro 3281
dne 3282
intro 3283
mp 764 1045 1045
intro 3285
intro 3286
mp 766 1045 3287
intro 3288
dne 3289
mp 764 3284 3290
intro 3291
mp 643 1045 1045
intro 3293
intro 3294
mp 766 1045 3295
intro 3296
dne 3297
mp 643 3292 3298
intro 3299
mp 768 1045 1045
intro 3301
intro 3302
mp 770 1045 3303
intro 3304
dne 3305
= 0 17
imp 3307 83
spec 3262 17 3263
mp 2604 3309 2608
subst 190 0 17 1045 3034
mp 391 1045 3311
intro 3312
mp 3308 3310 3313
mp 397 3306 3314
mp 767 3300 3315
mp 103 1045 3316
intro 3317
mp 496 1045 1045
intro 3319
intro 3320
mp 507 1045 3321
intro 3322
dne 3323
mp 391 3324 1045
subst 236 1 111 3325 2394
mp 759 1045 1045
intro 3327
intro 3328
mp 770 1045 3329
intro 3330
dne 3331
mp 391 3332 1045
subst 216 111 1 3326 3333
mp 103 1045 3334
intro 3335
mp 3068 3318 3336
intro 3337
dne 3338
intro 3339
intro 3340
gen 3341
gen 3342
gen 3343
gen 3344
mp 777 3067 3345
intro 3346
imp 699 83
+ 126 1575
+ 17 1577
= 3349 3350
imp 3351 83
all 3352
imp 3353 83
imp 3354 83
all 3355
imp 3356 83
= 464 735
imp 3358 83
all 3359
imp 3360 83
imp 2842 216
imp 3361 3362
imp 3357 3363
+ 111 2913
+ 17 2915
= 3365 3366
imp 3367 83
all 3368
imp 3369 83
imp 3370 83
all 3371
imp 3372 83
imp 2900 103
imp 2883 3374
imp 3373 3375
all 3376
spec 648 126 1045
spec 3377 5 3378
spec 3364 1 3379
= 737 2502
imp 3381 83
all 3382
imp 3383 83
imp 3384 83
all 3385
imp 3386 83
+ 443 738
= 2501 3388
imp 3389 83
all 3390
imp 3391 83
imp 3392 83
all 3393
imp 3394 83
+ 735 1577
= 3349 3396
imp 3397 83
all 3398
imp 3399 83
imp 3400 83
all 3401
imp 3402 83
= 1816 3350
imp 3404 83
all 3405
imp 3406 83
imp 3407 83
all 3408
imp 3409 83
imp 3410 3357
imp 3403 3411
+ 111 2915
= 2914 3413
imp 3414 83
all 3415
imp 3416 83
imp 3417 83
all 3418
imp 3419 83
= 2914 3366
imp 3421 83
all 3422
imp 3423 83
imp 3424 83
all 3425
imp 3426 83
imp 3373 3427
imp 3420 3428
all 3429
* 3163 5
+ 126 3431
* 3163 1
+ 111 3433
= 3432 3434
imp 3435 83
all 3436
imp 3437 83
imp 3438 83
all 3439
imp 3440 83
+ 111 3431
+ 17 3433
= 3442 3443
imp 3444 83
all 3445
imp 3446 83
imp 3447 83
all 3448
imp 3449 83
= 3432 3443
imp 3451 83
all 3452
imp 3453 83
imp 3454 83
all 3455
imp 3456 83
imp 3450 3457
imp 3441 3458
all 3459
all 3460
spec 670 126 1045
spec 3461 5 3462
spec 3430 111 3463
spec 3412 1 3464
imp 2815 2046
= 2843 443
imp 3467 83
all 3468
imp 3469 83
imp 3470 83
imp 2842 3471
imp 3472 83
imp 2821 3473
imp 3474 83
imp 3466 3475
imp 3476 83
+ 17 1575
= 3478 3396
imp 3479 83
all 3480
imp 3481 83
imp 3482 83
all 3483
imp 3484 83
imp 3477 3485
spec 2567 126 2568
spec 3486 5 3487
mp 721 3488 1045
mp 3395 3465 3489
+ 443 1575
= 3491 3350
imp 3492 83
all 3493
imp 3494 83
imp 3495 83
all 3496
imp 3497 83
imp 3498 3410
imp 1824 3499
+ 1574 2913
= 3501 3413
imp 3502 83
all 3503
imp 3504 83
imp 3505 83
all 3506
imp 3507 83
= 3501 3366
imp 3509 83
all 3510
imp 3511 83
imp 3512 83
all 3513
imp 3514 83
imp 3373 3515
imp 3508 3516
all 3517
spec 3461 111 3462
spec 3518 17 3519
spec 3500 1 3520
mp 746 3521 1045
+ 17 736
= 3523 739
imp 3524 83
all 3525
imp 3526 83
imp 3527 83
all 3528
imp 3529 83
+ 111 1575
= 3531 3350
imp 3532 83
all 3533
imp 3534 83
imp 3535 83
all 3536
imp 3537 83
+ 111 1577
= 3478 3539
imp 3540 83
all 3541
imp 3542 83
imp 3543 83
all 3544
imp 3545 83
imp 3538 3546
+ 17 2913
= 3548 3413
imp 3549 83
all 3550
imp 3551 83
imp 3552 83
all 3553
imp 3554 83
imp 3373 3555
all 3556
spec 346 126 1045
spec 3557 1 3558
spec 3547 17 3559
imp 2815 495
= 2843 126
imp 3562 83
all 3563
imp 3564 83
imp 3565 83
imp 2842 3566
imp 3567 83
imp 2821 3568
imp 3569 83
imp 3561 3570
imp 3571 83
= 3478 1817
imp 3573 83
all 3574
imp 3575 83
imp 3576 83
all 3577
imp 3578 83
imp 3572 3579
spec 2068 126 2069
spec 3580 1 3581
mp 734 3582 1045
mp 3530 3560 3583
mp 2516 3522 3584
mp 3387 3490 3585
mp 2509 3380 3586
mp 718 1045 1045
intro 3588
intro 3589
mp 720 1045 3590
intro 3591
dne 3592
= 0 126
imp 3594 83
= 2 443
imp 3596 83
all 3597
imp 3598 83
spec 3262 126 3263
spec 96 126 1045
mp 3599 3600 3601
subst 190 0 126 1045 3034
mp 699 1045 3603
intro 3604
mp 3595 3602 3605
mp 705 3593 3606
mp 709 1045 1045
intro 3608
intro 3609
mp 716 3607 3610
intro 3611
dne 3612
mp 709 3587 3613
mp 731 1045 1045
intro 3615
intro 3616
mp 733 1045 3617
intro 3618
dne 3619
mp 705 3620 3606
mp 478 1045 1045
intro 3622
intro 3623
mp 729 3621 3624
intro 3625
dne 3626
mp 478 3614 3627
mp 103 1045 3628
intro 3629
mp 722 1045 1045
intro 3631
intro 3632
mp 733 1045 3633
intro 3634
dne 3635
mp 699 3636 1045
subst 236 1 17 3637 2394
+ 443 682
+ 126 48
= 3639 3640
imp 3641 83
all 3642
imp 3643 83
imp 3644 83
all 3645
imp 3646 83
imp 3647 3078
imp 3078 3647
imp 3649 83
imp 3648 3650
+ 735 682
= 3652 684
imp 3653 83
all 3654
imp 3655 83
imp 3656 83
all 3657
imp 3658 83
imp 3659 3108
imp 3108 3659
imp 3661 83
imp 3660 3662
imp 3663 83
spec 697 111 1045
spec 3664 17 3665
mp 3648 1045 1045
intro 3667
intro 3668
mp 3651 3666 3669
intro 3670
dne 3671
+ 735 69
+ 443 70
= 3673 3674
imp 3675 83
all 3676
imp 3677 83
imp 3678 83
all 3679
imp 3680 83
subst 3681 126 0 1045 1045
mp 3647 3672 3682
subst 3108 17 1 3638 3683
mp 701 1045 1045
intro 3685
intro 3686
mp 720 1045 3687
intro 3688
dne 3689
mp 699 3690 1045
subst 216 111 1 3684 3691
mp 103 1045 3692
intro 3693
mp 3348 3630 3694
intro 3695
dne 3696
intro 3697
mp 747 1045 3698
= 2501 739
imp 3700 83
all 3701
imp 3702 83
imp 3703 83
all 3704
imp 3705 83
= 737 2493
imp 3707 83
all 3708
imp 3709 83
imp 3710 83
all 3711
imp 3712 83
= 1816 2857
imp 3714 83
all 3715
imp 3716 83
imp 3717 83
all 3718
imp 3719 83
imp 3357 3410
imp 3720 3721
spec 3518 5 3519
spec 3722 17 3723
= 3478 2857
imp 3725 83
all 3726
imp 3727 83
imp 3728 83
all 3729
imp 3730 83
imp 3357 3731
spec 3557 5 3558
spec 3732 111 3733
mp 3395 3734 3489
mp 3713 3724 3735
refl 5
law 3737
subst 522 5 1 1045 3738
subst 3579 1 5 3739 3583
mp 3706 3736 3740
intro 3741
mp 748 3699 3742
intro 3743
intro 3744
intro 3745
gen 3746
gen 3747
gen 3748
gen 3749
gen 3750
mp 758 3347 3751
intro 3752
* 0 17
+ 126 3754
= 3755 1
= 683 1
+ 17 0
add0 17
law 3759
= 683 112
spec 49 1 1045
refl 684
law 3763
subst 3761 48 0 3762 3764
subst 3757 3758 17 3760 3765
subst 3756 684 17 3766 1045
= 1 3755
+ 111 0
add0 111
law 3770
= 3755 127
spec 49 5 1045
refl 683
law 3774
subst 3772 682 0 3773 3775
subst 3756 3769 111 3771 3776
subst 3768 683 111 3777 3775
subst 3108 683 17 3767 3778
mp 3078 1045 3779
intro 3780
gen 3781
mp 687 1045 3782
intro 3783
dne 3784
mp 37 1045 3785
intro 3786
gen 3787
mp 690 1045 3788
intro 3789
dne 3790
intro 3791
mp 692 1045 3792
+ 126 682
= 3794 684
imp 3795 83
all 3796
imp 3797 83
imp 3798 83
all 3799
imp 3800 83
+ 17 682
= 3802 684
imp 3803 83
all 3804
imp 3805 83
imp 3806 83
all 3807
imp 3808 83
spec 680 0 1045
spec 3809 5 3810
subst 3801 5 1 1045 3811
intro 3812
mp 693 3793 3813
intro 3814
gen 3815
gen 3816
mp 698 3753 3817
intro 3818
+ 5 3042
+ 5 70
= 3820 3821
imp 3822 83
all 3823
imp 3824 83
spec 677 0 1045
+ 1 3038
= 3827 3827
spec 3823 0 1045
refl 3827
law 3830
mp 3828 3829 3831
intro 3832
mp 3825 3826 3833
intro 3834
gen 3835
gen 3836
mp 681 3819 3837
intro 3838
= 3491 2857
imp 3840 83
all 3841
imp 3842 83
imp 3843 83
all 3844
+ 443 2915
= 3501 3846
imp 3847 83
all 3848
imp 3849 83
imp 3850 83
all 3851
imp 3852 83
+ 2855 3431
+ 735 3433
= 3854 3855
imp 3856 83
all 3857
imp 3858 83
imp 3859 83
all 3860
imp 3861 83
* 2855 132
+ 1574 3863
= 3864 3846
imp 3865 83
all 3866
imp 3867 83
spec 3860 134 1045
* 1574 134
+ 735 3870
* 1574 25
+ 126 3872
= 3871 3873
spec 3866 25 1045
= 3864 1
+ 1840 1575
* 2855 126
+ 1574 3878
* 2855 17
+ 3879 3880
= 3881 1
* 1574 17
+ 443 3883
+ 3884 1575
+ 735 3168
+ 3886 3880
= 3887 1
+ 3491 3883
+ 735 3880
+ 3890 3168
= 3891 1
+ 2857 3883
+ 2914 3168
= 3894 1
* 1 1574
+ 1681 126
+ 3896 3897
* 2855 134
+ 443 3899
= 1 3900
= 3900 1
+ 3896 1681
+ 126 3903
* 5 2855
* 111 2855
+ 3905 3906
+ 443 3907
= 3908 1
+ 126 1681
+ 3896 3910
+ 443 3906
+ 3905 3912
+ 3905 1
= 3913 3914
spec 1724 1681 1725
refl 3911
law 3917
subst 3915 3910 3897 3916 3918
+ 443 3914
+ 3905 1722
= 3920 3921
+ 735 8
+ 735 1
+ 5 3924
= 3923 3925
all 3926
spec 34 126 1045
spec 3927 3896 3928
spec 3922 1681 3929
subst 3909 3911 3898 3919 3930
= 3900 1722
= 3899 1
* 1574 42
* 2855 630
= 3935 1
+ 1577 3883
+ 2913 3168
= 3938 1
+ 3896 3883
+ 3905 3168
= 3941 3914
* 1 2855
= 2915 3943
spec 66 1574 1045
spec 3944 17 3945
refl 3940
law 3947
subst 3942 3883 1681 3946 3948
+ 1 3168
= 3938 3950
spec 3944 1 3945
refl 3937
law 3953
subst 3951 1577 3896 3952 3954
subst 3939 3940 3903 3949 3955
* 2855 8
+ 2913 2915
= 3957 3958
* 3163 8
+ 3431 3433
= 3960 3961
all 3962
spec 74 1574 1045
spec 3963 1 3964
spec 3959 17 3965
subst 3936 3937 3903 3956 3966
= 3899 2915
= 112 1691
spec 15 17 1045
spec 3969 1 3970
refl 3872
law 3972
subst 3968 25 42 3971 3973
subst 3933 3934 3903 3967 3974
refl 3873
law 3976
subst 3932 3872 3903 3975 3977
subst 3902 3904 3898 3931 3978
subst 3901 3873 3898 3979 3977
+ 3896 126
+ 3981 1681
+ 3905 443
+ 3983 3906
= 3984 1
+ 3983 1
= 3986 3921
* 17 3163
+ 3988 5
+ 3989 1
+ 3988 8
= 3990 3991
all 3992
spec 23 3896 1045
spec 3993 126 3994
spec 3987 1681 3995
subst 3985 3911 3898 3919 3996
+ 3981 3883
+ 3983 3168
= 3999 3986
refl 3998
law 4001
subst 4000 3883 1681 3946 4002
= 3894 3950
= 2914 1
+ 126 3896
spec 1724 3896 1725
= 2914 1722
refl 2857
law 4009
subst 4008 1577 3896 3952 4010
subst 4005 4006 3981 4007 4011
refl 3893
law 4013
subst 4004 2857 3981 4012 4014
subst 3895 3998 3982 4003 4015
subst 3895 3982 3898 3997 4016
subst 3895 3898 3873 3980 4017
= 3891 3950
refl 3889
law 4020
subst 4019 3491 2857 1045 4021
subst 3892 3893 3873 4018 4022
* 5 1574
+ 1681 443
+ 4024 4025
= 1 3891
+ 4024 443
+ 4028 1681
* 17 2855
+ 4030 735
+ 4031 3906
= 4032 1
+ 443 1681
+ 4024 4034
+ 735 3906
+ 4030 4036
+ 4030 1
= 4037 4038
+ 1 735
= 3924 4040
spec 15 443 1045
spec 4041 1681 4042
refl 4035
law 4044
subst 4039 4034 4025 4043 4045
+ 4031 1
+ 4030 3924
= 4047 4048
* 111 3163
+ 4050 5
+ 4051 1
+ 4050 8
= 4052 4053
all 4054
spec 23 4024 1045
spec 4055 443 4056
spec 4049 1681 4057
subst 4033 4035 4026 4046 4058
+ 4028 3883
+ 4031 3168
= 4061 4047
refl 4060
law 4063
subst 4062 3883 1681 3946 4064
= 3890 1
+ 443 4024
spec 4041 4024 4042
= 3890 3924
spec 3944 5 3945
refl 3491
law 4071
subst 4069 1575 4024 4070 4072
subst 4066 4067 4028 4068 4073
subst 4019 3491 4028 4074 4021
subst 3892 4060 4029 4065 4075
subst 3892 4029 4026 4059 4076
subst 4027 3889 4026 4077 4021
+ 4025 4024
+ 3906 735
+ 4080 4030
= 4081 1
+ 1681 4028
+ 3906 4038
+ 3906 1
+ 4030 4085
= 4084 4086
* 126 3163
+ 4088 8
+ 4088 1
+ 5 4090
= 4089 4091
all 4092
spec 34 1681 1045
spec 4093 4024 4094
spec 4087 443 4095
+ 1681 4067
+ 735 4030
+ 3906 4098
= 4099 4085
refl 4097
law 4101
subst 4100 4067 4028 4068 4102
+ 4080 1
+ 3906 3924
= 4104 4105
+ 4088 5
+ 4107 1
= 4108 4089
all 4109
spec 23 1681 1045
spec 4110 443 4111
spec 4106 4024 4112
subst 4082 4097 4083 4103 4113
subst 4082 4083 4026 4096 4114
+ 4025 1575
+ 4080 3880
= 4117 4104
refl 4116
law 4119
subst 4118 1575 4024 4070 4120
+ 1 3880
= 3887 4122
= 3886 1
= 3886 3924
refl 3884
law 4126
subst 4125 3883 1681 3946 4127
subst 4124 4034 4025 4043 4128
refl 3885
law 4130
subst 4123 3884 4025 4129 4131
subst 3888 4116 4079 4121 4132
subst 3888 4079 4026 4115 4133
subst 3888 4026 3889 4078 4134
subst 3888 3889 3873 4023 4135
= 3881 4122
refl 3877
law 4138
subst 4137 1840 3884 1045 4139
subst 3882 3885 3873 4136 4140
+ 1733 735
+ 4024 4142
= 1 3881
+ 4142 4024
* 126 2855
+ 4146 1574
+ 4147 4030
= 4148 1
+ 4024 735
+ 1733 4150
+ 4146 4038
+ 4146 1
+ 4030 4153
= 4152 4154
* 443 3163
+ 4156 8
+ 4156 1
+ 5 4158
= 4157 4159
all 4160
spec 34 1733 1045
spec 4161 4024 4162
spec 4155 735 4163
+ 735 4024
+ 1733 4165
+ 1574 4030
+ 4146 4167
= 4168 4153
+ 1574 1
+ 1 1574
= 4170 4171
spec 15 735 1045
spec 4172 4024 4173
refl 4166
law 4175
subst 4169 4165 4150 4174 4176
+ 4147 1
+ 4146 4170
= 4178 4179
+ 4156 5
+ 4181 1
= 4182 4157
all 4183
spec 23 1733 1045
spec 4184 735 4185
spec 4180 4024 4186
subst 4149 4166 4151 4177 4187
subst 4149 4151 4143 4164 4188
+ 4142 1575
+ 4147 3880
= 4191 4178
refl 4190
law 4193
subst 4192 1575 4024 4070 4194
= 3879 1
+ 735 1733
spec 4172 1733 4173
= 3879 4170
spec 3944 111 3945
refl 1840
law 4201
subst 4199 1839 1733 4200 4202
subst 4196 4197 4142 4198 4203
subst 4137 1840 4142 4204 4139
subst 3882 4190 4145 4195 4205
subst 3882 4145 4143 4189 4206
subst 4144 3877 4143 4207 4139
+ 4024 1733
+ 735 4209
+ 4030 4146
+ 1574 4211
= 4212 1
+ 4024 4197
+ 1574 4146
+ 4030 4215
= 4216 4038
refl 4214
law 4218
subst 4217 4197 4142 4198 4219
+ 1574 4038
+ 4030 4170
= 4221 4222
+ 2855 8
+ 2855 1
+ 5 4225
= 4224 4226
all 4227
spec 34 735 1045
spec 4228 4024 4229
spec 4223 1733 4230
subst 4213 4214 4143 4220 4231
= 3864 4170
= 3863 1
* 1574 630
* 2855 569
= 4236 1
+ 1575 1839
+ 3880 3878
= 4239 1
+ 4024 1839
+ 4030 3878
= 4242 4038
refl 4241
law 4244
subst 4243 1839 1733 4200 4245
+ 1 3878
= 4239 4247
refl 4238
law 4249
subst 4248 1575 4024 4070 4250
subst 4240 4241 4209 4246 4251
* 2855 25
+ 3880 2915
= 4253 4254
spec 3963 5 3964
spec 4255 111 4256
subst 4237 4238 4209 4252 4257
= 3863 2915
spec 1632 5 1633
refl 3870
law 4261
subst 4259 134 630 4260 4262
subst 4234 4235 4209 4258 4263
refl 3871
law 4265
subst 4233 3870 4209 4264 4266
subst 3876 4210 4143 4232 4267
subst 3876 4143 3877 4208 4268
subst 3876 3877 3873 4141 4269
mp 3874 3875 4270
intro 4271
mp 3868 3869 4272
intro 4273
mp 3862 1045 4274
intro 4275
gen 4276
mp 3842 1045 4277
intro 4278
dne 4279
mp 3853 1045 4280
intro 4281
gen 4282
mp 3845 1045 4283
intro 4284
dne 4285
mp 3720 1045 4286
intro 4287
gen 4288
mp 586 1045 4289
intro 4290
dne 4291
mp 3713 1045 4292
intro 4293
gen 4294
mp 589 1045 4295
intro 4296
dne 4297
intro 4298
intro 4299
gen 4300
gen 4301
gen 4302
gen 4303
mp 671 3839 4304
intro 4305
= 8 111
imp 4307 83
all 4308
imp 4309 83
imp 4310 216
imp 120 4311
spec 213 5 1045
spec 4312 1 4313
+ 5 126
= 464 4315
imp 4316 83
all 4317
imp 4318 83
imp 4319 120
imp 665 4320
+ 5 443
= 168 4322
imp 4323 83
all 4324
imp 4325 83
imp 4326 107
imp 2509 4327
all 4328
spec 638 17 1045
spec 4329 5 4330
spec 4321 1 4331
mp 334 4332 1045
= 112 630
imp 4334 83
all 4335
imp 4336 83
= 127 5
imp 4338 83
all 4339
imp 4340 83
= 464 5
imp 4342 83
all 4343
imp 4344 83
imp 4341 4345
imp 2744 4346
= 442 17
imp 4348 83
all 4349
imp 4350 83
imp 107 2592
imp 4351 4352
all 4353
spec 124 6 1045
spec 4354 17 4355
spec 4347 42 4356
mp 643 4357 1045
spec 4335 1 1045
mp 1051 4359 3971
intro 4360
mp 4337 4358 4361
mp 634 4333 4362
mp 107 4314 4363
= 7 572
imp 4365 83
all 4366
imp 4367 83
= 168 4315
imp 4369 83
all 4370
imp 4371 83
imp 4372 107
imp 658 4373
spec 4329 1 4330
spec 4374 5 4375
+ 126 573
= 2657 4377
imp 4378 83
all 4379
imp 4380 83
imp 4381 83
all 4382
imp 4383 83
imp 665 4384
= 3523 2493
imp 4386 83
all 4387
imp 4388 83
imp 4389 83
all 4390
imp 4391 83
imp 2509 4392
all 4393
spec 346 17 1045
spec 4394 5 4395
spec 4385 1 4396
mp 334 4397 1045
mp 343 4376 4398
= 112 572
imp 4400 83
all 4401
imp 4402 83
imp 4341 185
imp 2459 4404
+ 5 17
imp 107 4345
imp 2455 4407
all 4408
spec 124 192 1045
spec 4409 17 4410
spec 4405 4406 4411
mp 376 4412 1045
= 18 4406
spec 4401 5 1045
spec 3969 5 3970
mp 4414 4415 4416
intro 4417
mp 4403 4413 4418
mp 4368 4399 4419
mp 203 4364 4420
intro 4421
intro 4422
intro 4423
gen 4424
gen 4425
gen 4426
mp 649 4306 4427
intro 4428
= 168 17
imp 4430 83
all 4431
imp 4432 83
spec 180 5 1045
+ 630 1
= 4435 17
imp 4436 83
all 4437
imp 4438 83
= 464 569
imp 4440 83
all 4441
imp 4442 83
+ 569 1
= 4444 5
imp 4445 83
all 4446
imp 4447 83
imp 4448 4345
imp 4443 4449
spec 4354 42 4355
spec 4450 5 4451
mp 634 4452 1045
imp 185 4448
imp 658 4454
+ 17 443
+ 4456 1
= 4457 5
imp 4458 83
all 4459
imp 4460 83
imp 185 4461
imp 2509 4462
all 4463
spec 628 17 1045
spec 4464 1 4465
spec 4455 5 4466
mp 343 4467 4398
imp 120 83
imp 4469 376
spec 439 5 1045
spec 4470 1 4471
mp 199 4472 1045
mp 437 4468 4473
mp 4439 4453 4474
mp 4433 4434 4475
intro 4476
dne 4477
intro 4478
intro 4479
gen 4480
gen 4481
gen 4482
mp 639 4429 4483
intro 4484
= 25 167
imp 4486 83
all 4487
imp 4488 83
= 112 354
imp 4490 83
all 4491
imp 4492 83
imp 4345 120
imp 4493 4494
= 127 17
imp 4496 83
all 4497
imp 4498 83
imp 107 4341
imp 4499 4500
all 4501
spec 124 5 1045
spec 4502 6 4503
spec 4495 1 4504
spec 101 5 1045
mp 4489 4505 4506
mp 185 4507 1045
= 1638 17
imp 4509 83
all 4510
imp 4511 83
= 158 17
imp 4513 83
all 4514
imp 4515 83
= 1638 134
imp 4517 83
all 4518
imp 4519 83
+ 126 443
+ 4521 1
= 4522 132
imp 4523 83
all 4524
imp 4525 83
= 133 5
imp 4527 83
all 4528
imp 4529 83
= 4522 5
imp 4531 83
all 4532
imp 4533 83
imp 4530 4534
imp 4526 4535
+ 443 735
+ 4537 1
= 4538 17
imp 4539 83
all 4540
imp 4541 83
= 4538 5
imp 4543 83
all 4544
imp 4545 83
imp 107 4546
imp 4542 4547
all 4548
spec 124 572 1045
spec 4549 25 4550
spec 4536 5 4551
= 112 111
imp 4553 83
all 4554
imp 4555 83
= 127 126
imp 4557 83
all 4558
imp 4559 83
= 1722 5
imp 4561 83
all 4562
imp 4563 83
= 4522 1641
imp 4565 83
all 4566
imp 4567 83
imp 4564 4568
imp 4560 4569
= 1722 443
imp 4571 83
all 4572
imp 4573 83
+ 1320 1
+ 443 5
= 4575 4576
imp 4577 83
all 4578
imp 4579 83
imp 107 4580
imp 4574 4581
all 4582
= 3924 111
imp 4584 83
all 4585
imp 4586 83
+ 735 17
+ 4588 1
= 4589 134
imp 4590 83
all 4591
imp 4592 83
imp 107 4593
imp 4587 4594
all 4595
all 4596
spec 143 17 1045
spec 4597 17 4598
spec 4583 111 4599
spec 4570 1 4600
spec 91 17 1045
mp 4556 4601 4602
= 573 5
imp 4604 83
all 4605
imp 4606 83
imp 191 4564
imp 4607 4608
spec 567 111 1045
spec 4609 1 4610
+ 132 573
= 582 4612
imp 4613 83
all 4614
imp 4615 83
imp 4616 83
all 4617
imp 4618 83
imp 4619 2954
imp 2954 4619
imp 4621 83
imp 4620 4622
+ 1320 738
= 737 4624
imp 4625 83
all 4626
imp 4627 83
imp 4628 83
all 4629
imp 4630 83
imp 4631 4607
imp 4607 4631
imp 4633 83
imp 4632 4634
imp 4635 83
+ 217 1577
= 3531 4637
imp 4638 83
all 4639
imp 4640 83
imp 4641 83
all 4642
imp 4643 83
= 738 5
imp 4645 83
all 4646
imp 4647 83
imp 4644 4648
imp 4648 4644
imp 4650 83
imp 4649 4651
imp 4652 83
all 4653
spec 618 111 1045
spec 4654 17 4655
spec 4636 1 4656
mp 4620 1045 1045
intro 4658
intro 4659
mp 4623 4657 4660
intro 4661
dne 4662
= 1 134
refl 25
law 4665
subst 4664 25 5 1045 4666
subst 3387 5 25 4667 1045
mp 4619 4663 4668
mp 2954 4611 4669
mp 191 4670 1045
mp 4341 4603 4671
mp 4520 4552 4672
= 134 1
imp 4674 4530
spec 109 25 1045
spec 4675 5 4676
mp 104 4677 1045
mp 4516 4673 4678
intro 4679
= 111 1
imp 4681 83
imp 2592 4682
spec 188 17 1045
spec 4683 5 4684
mp 2455 4685 1045
= 3769 1
= 3769 112
subst 236 1 0 1045 2394
refl 3758
law 4690
subst 4688 0 1 4689 4691
subst 4687 25 5 1045 4692
= 1 3769
subst 4694 3758 17 3760 4691
subst 4681 3758 5 4693 4695
mp 37 4686 4696
intro 4697
mp 191 4680 4698
mp 4512 1045 4699
intro 4700
gen 4701
mp 106 4508 4702
intro 4703
dne 4704
intro 4705
intro 4706
gen 4707
gen 4708
gen 4709
mp 629 4485 4710
intro 4711
imp 2961 2954
spec 322 17 1045
spec 4713 1 4714
+ 217 324
+ 3769 326
= 4716 4717
imp 4718 83
all 4719
imp 4720 83
imp 4721 83
all 4722
imp 4723 83
+ 572 570
+ 3758 573
= 4725 4726
imp 4727 83
all 4728
imp 4729 83
imp 4730 83
all 4731
imp 4732 83
= 650 2758
imp 4734 83
all 4735
imp 4736 83
imp 4737 83
all 4738
imp 4739 83
imp 4733 4740
+ 569 736
+ 572 738
= 4742 4743
imp 4744 83
all 4745
imp 4746 83
imp 4747 83
all 4748
imp 4749 83
imp 4750 2500
all 4751
+ 569 1575
+ 572 1577
= 4753 4754
imp 4755 83
all 4756
imp 4757 83
imp 4758 83
all 4759
imp 4760 83
= 3349 3539
imp 4762 83
all 4763
imp 4764 83
imp 4765 83
all 4766
imp 4767 83
imp 4761 4768
all 4769
all 4770
spec 594 17 1045
spec 4771 1 4772
spec 4752 0 4773
spec 4741 5 4774
+ 1361 570
= 4776 651
imp 4777 83
all 4778
imp 4779 83
imp 4780 83
all 4781
imp 4782 83
+ 5 0
= 1 3758
add0 5
law 4786
refl 4784
law 4788
subst 4785 4784 5 4787 4789
refl 8
law 4791
spec 4385 8 4396
mp 611 4793 1045
subst 4384 8 8 4792 4794
subst 4783 5 4784 4790 4795
mp 4724 4775 4796
mp 2645 4715 4797
intro 4798
mp 612 1045 4799
= 4716 336
imp 4801 83
all 4802
imp 4803 83
imp 4804 83
all 4805
imp 4806 83
+ 1361 573
= 2657 4808
imp 4809 83
all 4810
imp 4811 83
imp 4812 83
all 4813
imp 4814 83
imp 4783 4815
spec 4394 8 4395
spec 4816 5 4817
+ 126 0
+ 4819 573
= 2657 4820
imp 4821 83
all 4822
imp 4823 83
imp 4824 83
all 4825
imp 4826 83
imp 4740 4733
imp 2500 4750
all 4829
imp 4768 4761
all 4831
all 4832
spec 599 17 1045
spec 4833 1 4834
spec 4830 0 4835
spec 4828 5 4836
spec 2962 1 2963
mp 297 4838 1045
mp 2645 4837 4839
subst 4827 8 8 4792 4840
subst 4783 4784 5 4787 4841
mp 4807 4818 4842
intro 4843
mp 613 4800 4844
intro 4845
gen 4846
gen 4847
gen 4848
mp 619 4712 4849
intro 4850
= 325 2638
imp 4852 83
all 4853
imp 4854 83
imp 4855 83
all 4856
imp 4857 83
* 111 0
+ 17 4859
= 4860 309
imp 4861 83
all 4862
imp 4863 83
spec 4856 0 1045
= 3820 2412
spec 4862 1 1045
= 4860 1
= 147 1
* 1 17
+ 0 147
= 1 4871
= 4871 1
+ 0 4870
spec 3 4870 1045
= 4871 2
* 1 111
= 285 4877
spec 66 17 1045
spec 4878 1 4879
refl 2412
law 4881
subst 4876 70 4870 4880 4882
subst 4873 4874 4870 4875 4883
subst 4872 2412 4870 4884 4882
subst 4869 4870 2412 4885 4880
= 1 147
refl 70
law 4888
subst 4887 70 5 1045 4889
subst 216 70 2412 4886 4890
= 4860 25
mul0 17
law 4893
refl 3820
law 4895
subst 4892 3042 0 4894 4896
subst 4868 4784 5 4787 4897
subst 4868 5 2412 4891 4898
mp 4866 4867 4899
intro 4900
mp 4864 4865 4901
intro 4902
mp 4858 1045 4903
intro 4904
gen 4905
mp 319 1045 4906
intro 4907
dne 4908
intro 4909
gen 4910
gen 4911
mp 603 4851 4912
intro 4913
+ 1756 736
+ 1609 738
= 4915 4916
imp 4917 83
all 4918
imp 4919 83
imp 4920 83
all 4921
imp 4922 83
+ 126 735
+ 4924 1575
+ 4521 1577
= 4925 4926
imp 4927 83
all 4928
imp 4929 83
imp 4930 83
all 4931
imp 4932 83
= 1779 4916
imp 4934 83
all 4935
imp 4936 83
spec 4931 5 1045
spec 4935 1 1045
= 1779 1
= 1 1650
= 1650 1
subst 4942 1608 1604 1649 1658
subst 4941 574 1604 4943 1657
subst 1853 1604 574 4944 1858
subst 1864 582 583 1045 1866
subst 1850 1832 574 4945 4946
= 1 1849
subst 4948 1831 1710 1868 1866
subst 4940 1755 1710 1778 1783
subst 4940 1710 1831 4949 4950
subst 4940 1831 574 4947 4951
mp 575 4939 4952
intro 4953
mp 4937 4938 4954
intro 4955
mp 4933 1045 4956
intro 4957
gen 4958
mp 586 1045 4959
intro 4960
dne 4961
mp 4923 1045 4962
intro 4963
gen 4964
mp 589 1045 4965
intro 4966
dne 4967
intro 4968
gen 4969
gen 4970
gen 4971
gen 4972
mp 600 4914 4973
intro 4974
subst 4942 1604 1832 1859 4943
subst 4940 574 1832 4976 1045
= 1 1779
subst 4978 571 1710 4950 1782
subst 1850 1710 571 4979 1868
subst 1850 571 1832 4977 4980
mp 1833 1848 4981
mp 584 1830 4982
intro 4983
mp 1828 1829 4984
intro 4985
mp 1824 1045 4986
intro 4987
gen 4988
mp 577 1045 4989
intro 4990
dne 4991
mp 746 1045 4992
intro 4993
gen 4994
mp 580 1045 4995
intro 4996
dne 4997
intro 4998
gen 4999
gen 5000
gen 5001
gen 5002
mp 595 4975 5003
intro 5004
+ 147 1
= 5006 17
imp 5007 83
all 5008
imp 5009 83
= 112 147
imp 5011 83
all 5012
imp 5013 83
= 127 145
imp 5015 83
all 5016
imp 5017 83
= 146 5
imp 5019 83
all 5020
imp 5021 83
imp 5022 4341
imp 5018 5023
= 1722 17
imp 5025 83
all 5026
imp 5027 83
imp 107 4564
imp 5028 5029
all 5030
spec 124 17 1045
spec 5031 70 5032
spec 5024 5 5033
= 127 324
imp 5035 83
all 5036
imp 5037 83
imp 351 5038
spec 563 17 1045
spec 5039 1 5040
spec 3262 1 3263
spec 96 1 1045
mp 96 5042 5043
subst 190 0 1 1045 3034
mp 190 1045 5045
intro 5046
mp 2369 5044 5047
mp 351 5041 5048
mp 5014 5034 5049
imp 4869 5022
spec 109 70 1045
spec 5051 5 5052
mp 317 5053 1045
mp 5010 5050 5054
intro 5055
= 147 285
subst 5057 1 0 1045 4889
subst 4869 3042 0 4894 5058
subst 216 70 0 5059 4890
mp 392 1045 5060
intro 5061
mp 191 5056 5062
mp 116 1045 5063
intro 5064
gen 5065
mp 319 1045 5066
intro 5067
dne 5068
intro 5069
intro 5070
gen 5071
gen 5072
mp 568 5005 5073
intro 5074
* 17 51
+ 5076 1
= 5077 69
imp 5078 83
all 5079
imp 5080 83
= 25 5076
imp 5082 83
all 5083
imp 5084 83
* 111 51
= 112 5086
imp 5087 83
all 5088
imp 5089 83
+ 5086 1
= 5091 5
imp 5092 83
all 5093
imp 5094 83
imp 5095 120
imp 5090 5096
* 5 51
spec 4502 5098 4503
spec 5097 59 5099
= 5 5098
imp 216 120
spec 109 5 1045
spec 5102 5098 5103
= 1 5076
spec 53 5 1045
refl 5098
law 5107
subst 5105 5098 5 5106 5108
mp 5101 5104 5109
mp 5085 5100 5110
= 25 17
imp 5112 83
all 5113
imp 5114 83
= 5091 147
imp 5116 83
all 5117
imp 5118 83
imp 351 5119
imp 4556 5120
= 146 324
imp 5122 83
all 5123
imp 5124 83
imp 107 5125
imp 4560 5126
all 5127
= 1722 111
imp 5129 83
all 5130
imp 5131 83
+ 3097 1
= 5133 147
imp 5134 83
all 5135
imp 5136 83
imp 107 5137
imp 5132 5138
all 5139
all 5140
spec 156 5 1045
spec 5141 5 5142
spec 5128 51 5143
spec 5121 1 5144
spec 91 5 1045
mp 5115 5145 5146
mp 351 5147 1045
mp 5081 5111 5148
intro 5149
gen 5150
gen 5151
mp 564 5075 5152
intro 5153
= 377 126
imp 5155 83
imp 376 5156
imp 5157 83
imp 5158 83
all 5159
imp 5160 83
imp 5161 83
all 5162
imp 5163 83
imp 351 5164
spec 389 5 1045
spec 5165 1 5166
mp 351 5167 5048
imp 508 83
all 5169
imp 5170 83
imp 2706 2046
= 2712 443
imp 5173 83
all 5174
imp 5175 83
imp 5176 83
imp 401 5177
imp 5178 83
imp 2711 5179
imp 5180 83
imp 5172 5181
imp 5182 83
imp 5183 83
all 5184
imp 5185 83
spec 5184 1 1045
imp 407 5183
imp 699 2545
= 723 735
imp 5190 83
all 5191
imp 5192 83
imp 5193 83
imp 478 5194
imp 5195 83
imp 705 5196
imp 5197 83
imp 5189 5198
imp 5199 83
imp 483 5200
all 5201
= 377 735
imp 5203 83
imp 376 5204
imp 5205 83
= 1 735
imp 391 5207
= 497 1574
imp 5209 83
all 5210
imp 5211 83
imp 5212 83
imp 376 5213
imp 5214 83
imp 397 5215
imp 5216 83
imp 5208 5217
imp 5218 83
imp 5206 5219
all 5220
all 5221
spec 551 111 1045
spec 5222 17 5223
spec 5202 5 5224
spec 5188 1 5225
mp 381 5226 1045
mp 508 5187 5227
intro 5228
mp 5186 1045 5229
intro 5230
gen 5231
mp 383 1045 5232
intro 5233
dne 5234
mp 5171 1045 5235
intro 5236
gen 5237
mp 386 5168 5238
intro 5239
dne 5240
mp 555 1045 5241
intro 5242
= 5 5
imp 190 5244
+ 59 17
= 5246 17
imp 5247 83
all 5248
imp 5249 83
imp 5250 83
imp 185 5251
imp 5252 83
imp 351 5253
imp 5254 83
imp 5245 5255
imp 5256 83
spec 553 5 1045
intro 3738
mp 5245 1045 5259
spec 2370 1 2371
mp 351 5261 1045
mp 2368 5262 4689
intro 5263
dne 5264
intro 5265
mp 5254 5260 5266
intro 5267
mp 5257 5258 5268
intro 5269
mp 555 1045 5270
intro 5271
mp 191 5243 5272
intro 5273
dne 5274
gen 5275
gen 5276
mp 557 5154 5277
intro 5278
spec 2370 17 2371
= 228 167
imp 5281 83
all 5282
imp 5283 83
imp 185 351
imp 5284 5285
spec 2597 192 2598
spec 5286 17 5287
spec 2605 1 2606
mp 96 5289 5043
mp 232 5288 5290
mp 376 1045 1045
intro 5292
intro 5293
mp 380 1045 5294
intro 5295
dne 5296
mp 376 5291 5297
mp 397 5280 5298
refl 17
law 5300
subst 495 17 0 1045 5301
mp 3307 5299 5302
intro 5303
dne 5304
intro 5305
mp 496 1045 5306
mp 376 1045 5297
spec 499 5 1045
mp 378 1045 1045
intro 5310
intro 5311
mp 380 1045 5312
intro 5313
dne 5314
mp 378 5309 5315
intro 5316
mp 501 5308 5317
intro 5318
intro 5319
mp 505 5307 5320
intro 5321
intro 5322
gen 5323
gen 5324
gen 5325
gen 5326
mp 552 5279 5327
intro 5328
= 5006 126
imp 5330 83
imp 401 5331
imp 5332 83
imp 5333 83
all 5334
imp 5335 83
imp 397 5336
imp 5337 83
imp 2687 5338
imp 5339 83
imp 5340 83
all 5341
= 377 443
imp 5343 83
imp 376 5344
imp 5345 83
imp 5346 83
all 5347
imp 5348 83
imp 424 5349
imp 5350 83
imp 420 5351
imp 5352 83
imp 5353 83
all 5354
imp 5355 83
spec 432 17 1045
spec 5356 5 5357
= 325 2670
imp 5359 83
all 5360
imp 5361 83
imp 5362 83
all 5363
imp 5364 83
spec 5363 1 1045
+ 111 3042
= 3821 5367
spec 538 0 1045
= 308 1
+ 147 17
= 5371 1
+ 126 4859
= 1 5373
= 5373 1
= 5373 127
refl 5367
law 5377
subst 5376 3042 0 4894 5378
subst 5375 3769 111 3771 5379
subst 5374 5367 111 5380 5378
= 146 443
imp 5382 83
imp 478 5383
imp 5384 83
imp 5385 83
all 5386
imp 5387 83
imp 2711 5388
imp 5389 83
imp 3010 5390
imp 5391 83
imp 5183 5330
imp 5392 5393
imp 699 392
= 5133 735
imp 5396 83
imp 2842 5397
imp 5398 83
imp 5399 83
all 5400
imp 5401 83
imp 705 5402
imp 5403 83
imp 5395 5404
imp 5405 83
imp 5200 480
imp 5406 5407
all 5408
= 403 1574
imp 5410 83
imp 401 5411
imp 5412 83
imp 5413 83
all 5414
imp 5415 83
imp 397 5416
imp 5417 83
imp 393 5418
imp 5419 83
imp 5219 5203
imp 5420 5421
all 5422
all 5423
spec 520 111 1045
spec 5424 17 5425
spec 5409 1 5426
spec 5394 5 5427
mp 5340 5428 1045
mp 771 5429 1045
subst 5372 111 5367 5381 5430
+ 4870 5
= 1 5371
= 5371 42
refl 524
law 5435
subst 5434 70 4870 4880 5436
subst 5433 524 5432 5437 5436
+ 5 4870
spec 1051 4870 1052
= 308 25
refl 3821
law 5442
subst 5441 70 4870 4880 5443
subst 5370 5439 5432 5440 5444
subst 5370 5432 524 5438 5445
subst 5370 524 5367 5431 5446
mp 5368 5369 5447
intro 5448
mp 540 5366 5449
intro 5450
mp 5365 1045 5451
intro 5452
gen 5453
mp 5342 5358 5454
intro 5455
dne 5456
intro 5457
gen 5458
gen 5459
gen 5460
mp 547 5329 5461
intro 5462
imp 2706 391
+ 469 1
= 5465 443
imp 5466 83
imp 478 5467
imp 5468 83
imp 5469 83
all 5470
imp 5471 83
imp 2711 5472
imp 5473 83
imp 5464 5474
imp 5475 83
imp 5183 407
imp 5476 5477
imp 2711 5478
imp 5200 483
imp 5406 5480
imp 705 5481
all 5482
imp 5219 5206
imp 5420 5484
imp 397 5485
all 5486
all 5487
spec 514 111 1045
spec 5488 17 5489
spec 5483 5 5490
spec 5479 1 5491
mp 397 5492 3314
mp 414 5493 1045
mp 508 5494 1045
mp 380 5495 5312
intro 5496
dne 5497
mp 378 1045 5498
intro 5499
+ 402 5
= 5501 1
spec 3 1 1045
= 5501 13
= 402 1
= 402 4870
refl 69
law 5507
subst 5506 17 0 1045 5508
subst 5505 682 0 3773 5509
refl 377
law 5511
subst 5504 69 0 5510 5512
subst 5502 2 1 5503 5513
subst 5502 1 111 3325 5514
mp 378 1045 5515
intro 5516
mp 3068 5500 5517
intro 5518
dne 5519
intro 5520
intro 5521
gen 5522
gen 5523
gen 5524
gen 5525
mp 521 5463 5526
intro 5527
mp 411 1045 1045
intro 5529
intro 5530
mp 413 1045 5531
intro 5532
dne 5533
mp 397 5534 1045
= 5501 126
imp 5536 83
imp 2459 5537
imp 5538 83
* 443 126
+ 5540 1
= 5541 735
imp 5542 83
imp 2842 5543
imp 5544 83
imp 922 83
imp 4681 5546
+ 469 5
= 5548 443
imp 5549 83
imp 709 5550
imp 5551 83
+ 5540 17
= 5553 735
imp 5554 83
imp 3361 5555
imp 5556 83
imp 3107 3158
imp 5557 5558
= 442 1574
imp 5560 83
all 5561
imp 5562 83
* 735 443
+ 5564 111
= 5565 1574
imp 5566 83
imp 5563 5567
imp 5568 83
= 443 5
imp 5570 4682
imp 5571 83
imp 3130 5572
imp 5569 5573
all 5574
* 1574 735
+ 5576 17
= 5577 2855
imp 5578 83
imp 3141 5579
imp 5580 83
= 735 5
imp 5582 484
imp 5583 83
imp 3156 5584
imp 5581 5585
all 5586
all 5587
spec 3187 111 3204
spec 5588 5 5589
spec 5575 1 5590
spec 5559 17 5591
mp 5552 5592 1045
mp 3080 5593 1045
mp 922 1045 1045
intro 5595
intro 5596
mp 5547 5594 5597
intro 5598
dne 5599
subst 5545 5 17 5600 1045
intro 5601
mp 3080 5602 3220
mp 474 1045 5603
intro 5604
gen 5605
mp 3073 1045 5606
intro 5607
dne 5608
intro 5609
mp 3074 5610 3234
intro 5611
mp 2459 5612 3242
intro 5613
mp 2711 3254 1045
mp 3077 5614 5615
intro 5616
mp 404 1045 1045
intro 5618
intro 5619
mp 406 1045 5620
intro 5621
dne 5622
mp 404 5617 5623
intro 5624
mp 401 1045 1045
intro 5626
intro 5627
mp 406 1045 5628
intro 5629
dne 5630
mp 401 5625 5631
intro 5632
mp 407 5633 1045
mp 5539 1045 5634
intro 5635
gen 5636
mp 409 5535 5637
intro 5638
dne 5639
intro 5640
intro 5641
intro 5642
gen 5643
gen 5644
gen 5645
gen 5646
mp 515 5528 5647
intro 5648
= 443 192
imp 5650 83
all 5651
spec 352 126 1045
spec 2594 126 2599
mp 2584 5654 2609
intro 3218
intro 5656
mp 473 1045 5657
intro 5658
dne 5659
mp 468 5655 5660
mp 705 5653 5661
= 126 17
imp 215 83
imp 5663 5664
imp 5665 83
= 442 6
imp 5667 83
all 5668
imp 5669 83
* 192 126
+ 5671 111
= 5672 735
imp 5673 83
imp 5670 5674
imp 5675 83
* 192 17
+ 5677 5
= 5678 735
imp 5679 83
imp 172 5680
imp 5681 83
= 112 443
imp 5683 83
all 5684
imp 5685 83
= 3924 5
imp 5687 83
all 5688
imp 5689 83
= 8 735
imp 5691 83
all 5692
imp 5693 83
imp 5694 3131
imp 5690 5695
spec 213 126 1045
spec 5696 17 5697
= 464 167
imp 5699 83
all 5700
imp 5701 83
* 6 111
+ 5703 17
= 5704 1574
+ 58 126
= 5706 1574
= 8 126
imp 5708 83
all 5709
imp 5710 83
imp 5707 5711
imp 5705 5712
imp 5702 5713
= 442 354
imp 5715 83
all 5716
imp 5717 83
* 167 5
+ 5719 111
= 5720 2855
* 167 1
+ 5722 443
= 5723 2855
imp 5724 203
imp 5721 5725
imp 5718 5726
all 5727
= 3092 441
imp 5729 83
all 5730
imp 5731 83
* 354 5
+ 5733 126
= 5734 3163
+ 359 17
= 5736 3163
imp 5737 203
imp 5735 5738
imp 5732 5739
all 5740
all 5741
= 450 3188
= 453 3188
imp 5744 203
imp 5743 5745
imp 448 5746
all 5747
all 5748
all 5749
v n11
= 450 5751
= 453 5751
imp 5753 203
imp 5752 5754
imp 448 5755
all 5756
all 5757
all 5758
all 5759
spec 462 735 1045
spec 5760 1 5761
spec 5750 5 5762
spec 5742 111 5763
spec 5728 17 5764
spec 5714 126 5765
mp 172 5766 1045
mp 5679 5767 1045
mp 5673 5768 1045
mp 5132 5698 5769
= 3092 167
imp 5771 83
all 5772
imp 5773 83
* 6 443
+ 5775 126
= 5776 1574
+ 58 17
= 5778 1574
imp 5779 5694
imp 5777 5780
imp 5774 5781
= 3115 354
imp 5783 83
all 5784
imp 5785 83
+ 5719 443
= 5787 2855
+ 5722 111
= 5789 2855
imp 5790 203
imp 5788 5791
imp 5786 5792
all 5793
s 1574
+ 5795 1
= 5796 441
imp 5797 83
all 5798
imp 5799 83
+ 5733 735
= 5801 3163
imp 5802 5738
imp 5800 5803
all 5804
all 5805
spec 5750 111 5762
spec 5806 5 5807
spec 5794 126 5808
spec 5782 17 5809
mp 5670 5810 1045
mp 5673 5811 1045
mp 5679 5812 1045
mp 5686 5770 5813
mp 5663 1045 5814
+ 5671 5
= 5672 5816
= 1631 42
imp 5818 5663
= 1723 13
imp 5820 5570
all 5821
spec 46 111 1045
spec 5822 5 5823
spec 5819 5671 5824
= 5776 1
= 1574 1
= 5704 5778
refl 126
law 5829
subst 2545 126 17 5814 5830
refl 5678
law 5832
subst 5828 17 126 5831 5833
= 1 5704
subst 5835 5678 735 1045 5833
subst 5827 5678 5816 5834 5836
subst 5826 735 5816 5837 1045
mp 5817 5825 5838
mp 215 5815 5839
intro 5840
intro 5841
mp 5679 1045 1045
intro 5843
intro 5844
mp 5681 1045 5845
intro 5846
dne 5847
mp 5679 5842 5848
intro 5849
mp 172 1045 1045
intro 5851
intro 5852
mp 5681 1045 5853
intro 5854
dne 5855
mp 172 5850 5856
intro 5857
+ 4877 17
= 5859 1574
imp 5860 83
imp 4345 5861
imp 5862 83
subst 5863 443 192 1045 1045
mp 5682 5858 5864
intro 5865
mp 5673 1045 1045
intro 5867
intro 5868
mp 5675 1045 5869
intro 5870
dne 5871
mp 5673 5866 5872
intro 5873
mp 5670 1045 1045
intro 5875
intro 5876
mp 5675 1045 5877
intro 5878
dne 5879
mp 5670 5874 5880
intro 5881
= 3092 5
imp 5883 83
all 5884
imp 5885 83
+ 1603 126
= 5887 1574
imp 5888 83
imp 5886 5889
imp 5890 83
subst 5891 443 192 1045 1045
mp 5676 5882 5892
mp 5666 1045 5893
intro 5894
gen 5895
mp 5652 5662 5896
intro 5897
dne 5898
intro 5899
intro 5900
gen 5901
gen 5902
gen 5903
gen 5904
gen 5905
gen 5906
mp 494 5649 5907
intro 5908
* 444 17
+ 5910 126
s 5911
+ 5912 1
= 5913 5911
imp 5914 83
all 5915
imp 5916 83
spec 180 450 1045
* 444 5
+ 5919 111
+ 5920 1
= 5921 5911
imp 5922 83
all 5923
imp 5924 83
= 5913 5920
imp 5926 83
all 5927
imp 5928 83
* 3114 111
+ 5930 443
s 5931
+ 5932 1
* 3114 17
+ 5934 126
= 5933 5935
imp 5936 83
all 5937
imp 5938 83
+ 5935 1
= 5940 5
imp 5941 83
all 5942
imp 5943 83
= 5933 5
imp 5945 83
all 5946
imp 5947 83
imp 5944 5948
imp 5939 5949
* 5795 126
+ 5951 735
s 5952
+ 5953 1
= 5954 17
imp 5955 83
all 5956
imp 5957 83
= 5954 5
imp 5959 83
all 5960
imp 5961 83
imp 107 5962
imp 5958 5963
all 5964
s 450
spec 124 5966 1045
spec 5965 453 5967
spec 5950 450 5968
+ 5910 444
+ 5970 1
= 5971 5920
imp 5972 83
all 5973
imp 5974 83
= 5913 5970
imp 5976 83
all 5977
imp 5978 83
+ 5930 3114
= 5933 5980
imp 5981 83
all 5982
imp 5983 83
+ 5980 1
= 5985 5
imp 5986 83
all 5987
imp 5988 83
imp 5989 5948
imp 5984 5990
+ 449 441
spec 5965 5992 5967
spec 5991 453 5993
+ 5910 441
+ 5995 1
= 5996 5970
imp 5997 83
all 5998
imp 5999 83
= 5913 5995
imp 6001 83
all 6002
imp 6003 83
+ 5930 444
= 5933 6005
imp 6006 83
all 6007
imp 6008 83
+ 6005 1
= 6010 5
imp 6011 83
all 6012
imp 6013 83
imp 6014 5948
imp 6009 6015
+ 449 354
spec 5965 6017 5967
spec 6016 5992 6018
= 5966 6017
= 5912 1
imp 6021 5948
spec 109 5966 1045
spec 6022 6017 6023
= 1 5995
addS 449 111
law 6026
refl 6017
law 6028
subst 6025 6017 5966 6027 6029
mp 6020 6024 6030
mp 6004 6019 6031
+ 5910 1
= 6033 5910
imp 6034 83
all 6035
imp 6036 83
+ 5930 1
= 6038 5930
imp 6039 83
all 6040
imp 6041 83
+ 5930 5
= 6010 6043
imp 6044 83
all 6045
imp 6046 83
imp 5886 6047
imp 6042 6048
+ 5951 1
= 6050 5951
imp 6051 83
all 6052
imp 6053 83
+ 5951 17
+ 6055 1
+ 5951 5
= 6056 6057
imp 6058 83
all 6059
imp 6060 83
imp 107 6061
imp 6054 6062
all 6063
s 2855
* 6065 443
+ 6066 1
= 6067 111
imp 6068 83
all 6069
imp 6070 83
+ 6066 17
+ 6072 1
= 6073 134
imp 6074 83
all 6075
imp 6076 83
imp 107 6077
imp 6071 6078
all 6079
all 6080
spec 143 449 1045
spec 6081 449 6082
spec 6064 354 6083
spec 6049 441 6084
spec 91 449 1045
mp 6037 6085 6086
mp 448 6087 1045
mp 6000 6032 6088
mp 5979 5994 6089
+ 5919 1
= 6091 5920
imp 6092 83
all 6093
imp 6094 83
= 5971 5919
imp 6096 83
all 6097
imp 6098 83
= 5985 5934
imp 6100 83
all 6101
imp 6102 83
+ 5934 1
= 6104 5
imp 6105 83
all 6106
imp 6107 83
imp 6108 5989
imp 6103 6109
+ 5951 5795
+ 6111 1
= 6112 17
imp 6113 83
all 6114
imp 6115 83
= 6112 5
imp 6117 83
all 6118
imp 6119 83
imp 107 6120
imp 6116 6121
all 6122
spec 124 5992 1045
spec 6123 452 6124
spec 6110 453 6125
* 444 167
+ 6127 1
= 6128 5919
imp 6129 83
all 6130
imp 6131 83
= 5971 6127
imp 6133 83
all 6134
imp 6135 83
* 3114 354
= 5985 6137
imp 6138 83
all 6139
imp 6140 83
+ 6137 1
= 6142 5
imp 6143 83
all 6144
imp 6145 83
imp 6146 5989
imp 6141 6147
* 441 6
spec 6123 6149 6124
spec 6148 452 6150
= 5992 6149
= 5970 1
imp 6153 5989
spec 109 5992 1045
spec 6154 6149 6155
= 1 6127
mulS 441 5
law 6158
refl 6149
law 6160
subst 6157 6149 5992 6159 6161
mp 6152 6156 6162
mp 6136 6151 6163
= 3092 444
imp 6165 83
all 6166
imp 6167 83
= 3115 3114
imp 6169 83
all 6170
imp 6171 83
* 3114 5
= 6142 6173
imp 6174 83
all 6175
imp 6176 83
imp 4345 6177
imp 6172 6178
= 5796 5795
imp 6180 83
all 6181
imp 6182 83
* 5795 17
+ 6184 1
* 5795 5
= 6185 6186
imp 6187 83
all 6188
imp 6189 83
imp 107 6190
imp 6183 6191
all 6192
+ 6065 1
= 6194 111
imp 6195 83
all 6196
imp 6197 83
* 6065 17
+ 6199 1
= 6200 147
imp 6201 83
all 6202
imp 6203 83
imp 107 6204
imp 6198 6205
all 6206
all 6207
spec 156 441 1045
spec 6208 441 6209
spec 6193 6 6210
spec 6179 1 6211
spec 91 441 1045
mp 6168 6212 6213
mp 185 6214 1045
mp 6132 6164 6215
mp 6099 6126 6216
= 453 453
spec 6093 17 1045
refl 453
law 6220
mp 6218 6219 6221
intro 6222
mp 6095 6217 6223
mp 5975 6090 6224
mp 5929 5969 6225
= 453 450
= 5920 1
imp 6228 5944
spec 109 453 1045
spec 6229 450 6230
= 1 5911
refl 450
law 6233
subst 6232 450 443 1045 6234
subst 6228 443 450 6235 1045
mp 6227 6231 6236
mp 5925 6226 6237
mp 5917 5918 6238
intro 6239
imp 203 83
spec 439 1 1045
spec 438 5 6242
mp 6241 6243 1045
mp 185 6240 6244
intro 6245
dne 6246
intro 6247
intro 6248
intro 6249
gen 6250
gen 6251
gen 6252
gen 6253
gen 6254
gen 6255
mp 463 5909 6256
intro 6257
imp 236 83
spec 209 1 1045
spec 208 5 6260
imp 4469 4310
spec 205 5 1045
spec 6262 1 6263
mp 199 6264 1045
mp 203 6261 6265
spec 5102 1 5103
subst 236 1 5 1045 2394
mp 103 6267 6268
mp 107 1045 6269
intro 6270
mp 6259 6266 6271
intro 6272
gen 6273
gen 6274
mp 440 6258 6275
intro 6276
imp 5342 83
imp 483 83
all 6279
imp 6280 83
imp 2711 6281
imp 6282 83
imp 2707 6283
imp 6284 83
imp 6285 83
all 6286
imp 6287 83
spec 6286 5 1045
imp 407 5476
imp 483 5406
all 6291
imp 5206 5420
all 6293
all 6294
spec 418 111 1045
spec 6295 17 6296
spec 6292 5 6297
spec 6290 1 6298
mp 381 6299 1045
mp 414 6289 6300
intro 6301
mp 6288 1045 6302
intro 6303
gen 6304
mp 383 1045 6305
intro 6306
dne 6307
mp 6278 1045 6308
intro 6309
gen 6310
mp 386 5168 6311
intro 6312
dne 6313
mp 431 1045 6314
intro 6315
imp 190 2983
+ 3038 1
= 6318 17
imp 6319 83
imp 437 6320
imp 6321 83
imp 6322 83
all 6323
imp 6324 83
imp 351 6325
imp 6326 83
imp 6317 6327
imp 6328 83
spec 429 0 1045
mp 6317 1045 3035
mp 6326 6331 5266
intro 6332
mp 6329 6330 6333
intro 6334
mp 431 1045 6335
intro 6336
mp 191 6316 6337
intro 6338
dne 6339
gen 6340
gen 6341
mp 433 6277 6342
intro 6343
mp 393 1045 5306
spec 408 1 1045
mp 381 6346 1045
intro 6347
intro 6348
mp 411 6345 6349
intro 6350
intro 6351
gen 6352
gen 6353
gen 6354
gen 6355
mp 419 6344 6356
intro 6357
spec 352 1 1045
mp 351 6359 1045
imp 5336 83
all 6361
imp 6362 83
imp 5349 83
all 6364
imp 6365 83
subst 522 5 192 1045 3738
= 7 167
imp 6368 83
all 6369
imp 6370 83
+ 5722 5
= 6372 126
imp 6373 83
all 6374
imp 6375 83
imp 6376 83
imp 6371 6377
imp 6378 83
imp 6379 83
all 6380
spec 371 1 1045
spec 370 17 6382
= 7 441
imp 6384 83
all 6385
imp 6386 83
+ 5733 1
= 6388 443
imp 6389 83
imp 6387 6390
imp 6391 83
imp 6392 83
all 6393
imp 6394 83
imp 6395 83
all 6396
imp 6397 83
= 7 444
imp 6399 83
all 6400
imp 6401 83
+ 449 1
= 6403 735
imp 6404 83
imp 6402 6405
imp 6406 83
imp 6407 83
all 6408
imp 6409 83
imp 6410 83
all 6411
imp 6412 83
spec 6411 1 1045
= 168 354
imp 6415 83
all 6416
imp 6417 83
imp 6418 6374
imp 6419 83
spec 6393 5 1045
mp 6418 1045 1045
mp 6373 6422 1045
intro 6423
mp 6420 6421 6424
intro 6425
mp 6395 6414 6426
intro 6427
mp 6413 1045 6428
intro 6429
gen 6430
mp 6375 1045 6431
intro 6432
dne 6433
intro 6434
mp 6376 1045 1045
intro 6436
intro 6437
mp 6378 1045 6438
intro 6439
dne 6440
mp 6376 6435 6441
intro 6442
mp 6371 1045 1045
intro 6444
intro 6445
mp 6378 1045 6446
intro 6447
dne 6448
mp 6371 6443 6449
intro 6450
mp 6379 6451 1045
mp 6398 1045 6452
intro 6453
gen 6454
mp 6381 6383 6455
intro 6456
dne 6457
subst 6366 192 5 6367 6458
mp 6363 1045 6459
intro 6460
gen 6461
mp 195 6360 6462
intro 6463
dne 6464
intro 6465
gen 6466
gen 6467
mp 390 6358 6468
intro 6469
= 360 167
imp 6471 83
all 6472
imp 6473 83
imp 6474 83
imp 358 6475
imp 6476 83
imp 6477 83
all 6478
imp 6479 83
imp 370 6480
all 6481
= 6372 0
imp 6483 83
all 6484
imp 6485 83
imp 6486 83
imp 6371 6487
imp 6488 83
imp 6489 83
all 6490
imp 6491 83
ind 370
+ 58 0
= 6494 0
imp 6495 83
all 6496
imp 6497 83
imp 6498 83
imp 232 6499
imp 6500 83
spec 6490 0 1045
spec 232 1 1045
mp 232 1045 6503
* 192 0
+ 6505 0
= 6506 0
spec 6496 0 1045
* 6 0
+ 6509 0
= 6510 1
mul0 192
law 6512
add0 6505
law 6514
subst 6511 6505 0 6513 6515
mp 6507 6508 6516
intro 6517
mp 6498 6504 6518
intro 6519
mp 6501 6502 6520
intro 6521
mp 6492 6493 6522
+ 452 5
= 6524 354
imp 6525 83
all 6526
imp 6527 83
imp 6528 83
imp 6387 6529
imp 6530 83
imp 6531 83
all 6532
imp 6533 83
mp 364 1045 1045
intro 6535
intro 6536
mp 366 1045 6537
intro 6538
dne 6539
* 444 1
+ 6541 5
= 6542 441
imp 6543 83
all 6544
imp 6545 83
imp 6546 83
imp 6402 6547
imp 6548 83
imp 6549 83
all 6550
imp 6551 83
= 6 354
imp 6553 83
s 167
+ 6555 1
= 6556 441
imp 6557 83
all 6558
imp 6559 83
+ 452 167
= 6561 354
imp 6562 83
all 6563
imp 6564 83
imp 6565 83
imp 6560 6566
imp 6567 83
spec 6550 6 1045
= 168 441
imp 6570 83
all 6571
imp 6572 83
= 167 1
imp 6574 83
s 354
+ 6576 1
= 6577 5
imp 6578 83
all 6579
imp 6580 83
imp 6575 6581
imp 4345 6582
spec 209 6 1045
spec 6583 354 6584
mp 6573 6585 1045
mp 6554 6586 1045
mp 6560 1045 6587
+ 359 6
= 6589 167
spec 6563 1 1045
+ 449 167
= 6592 1
s 360
+ 449 17
s 6595
= 6596 192
refl 6594
law 6598
subst 6597 360 17 1045 6599
addS 359 5
law 6601
subst 6593 6594 167 6600 6602
mp 6590 6591 6603
intro 6604
mp 6565 6588 6605
intro 6606
mp 6568 6569 6607
intro 6608
mp 6552 1045 6609
intro 6610
+ 452 0
= 6612 354
imp 6613 83
all 6614
imp 6615 83
imp 6616 83
imp 2588 6617
imp 6618 83
spec 6550 0 1045
spec 232 111 1045
mp 2588 1045 6621
* 354 192
+ 6623 0
= 6624 167
spec 6614 192 1045
+ 6149 0
= 6627 1
+ 359 354
= 5992 1
+ 64 1
+ 64 167
= 6631 6632
= 1 441
= 1 167
refl 6
law 6636
subst 6635 6 354 1045 6637
refl 354
law 6639
subst 6634 354 6 6638 6640
+ 58 6
refl 6642
law 6643
subst 6633 6 354 6641 6644
subst 6630 6589 167 6603 6645
mulS 354 1
law 6647
add0 6623
law 6649
subst 6628 6623 6629 6648 6650
subst 6628 6629 167 6646 6651
mp 6625 6626 6652
intro 6653
mp 6616 6622 6654
intro 6655
mp 6619 6620 6656
intro 6657
mp 6552 1045 6658
intro 6659
mp 6554 6611 6660
intro 6661
dne 6662
mp 6552 1045 6663
intro 6664
gen 6665
mp 363 6540 6666
intro 6667
dne 6668
intro 6669
mp 358 1045 1045
intro 6671
intro 6672
mp 366 1045 6673
intro 6674
dne 6675
mp 358 6670 6676
mp 6534 1045 6677
intro 6678
gen 6679
mp 369 1045 6680
intro 6681
dne 6682
intro 6683
gen 6684
mp 6482 6523 6685
gen 6686
mp 372 6470 6687
intro 6688
spec 197 1 1045
mp 191 6690 5264
intro 6691
gen 6692
mp 353 6689 6693
intro 6694
= 650 4377
imp 6696 83
all 6697
imp 6698 83
imp 6699 83
all 6700
imp 6701 83
= 1600 3388
imp 6703 83
all 6704
imp 6705 83
imp 6706 83
all 6707
imp 6708 83
spec 6707 1 1045
= 327 325
spec 6697 5 1045
+ 126 3097
= 1 6713
refl 325
law 6715
subst 6714 325 327 1045 6716
mp 6711 6712 6717
intro 6718
mp 6699 6710 6719
intro 6720
mp 6709 1045 6721
intro 6722
gen 6723
mp 330 1045 6724
intro 6725
dne 6726
mp 6702 1045 6727
intro 6728
gen 6729
mp 333 1045 6730
intro 6731
dne 6732
intro 6733
gen 6734
gen 6735
gen 6736
mp 347 6695 6737
intro 6738
= 326 111
imp 6740 83
all 6741
imp 6742 83
+ 111 145
= 326 6744
imp 6745 83
all 6746
imp 6747 83
= 326 145
imp 6749 83
all 6750
imp 6751 83
= 573 1641
imp 6753 83
all 6754
imp 6755 83
= 573 126
imp 6757 83
all 6758
imp 6759 83
imp 6756 6760
imp 4607 6761
= 738 18
imp 6763 83
all 6764
imp 6765 83
= 738 17
imp 6767 83
all 6768
imp 6769 83
imp 6766 6770
imp 4648 6771
all 6772
spec 306 111 1045
spec 6773 17 6774
spec 6762 147 6775
= 147 147
spec 6750 5 1045
refl 147
law 6779
mp 6777 6778 6780
intro 6781
mp 6752 6776 6782
= 285 308
spec 6746 1 1045
= 324 1
= 1 6744
refl 308
law 6788
subst 6787 308 309 1045 6789
+ 0 324
= 1 6791
= 6791 1
+ 0 4877
spec 3 4877 1045
= 6791 2
* 1 126
= 326 6797
spec 66 111 1045
spec 6798 1 6799
refl 309
law 6801
subst 6796 285 4877 6800 6802
subst 6793 6794 4877 6795 6803
subst 6792 309 4877 6804 6802
subst 6786 4877 309 6805 6800
subst 6786 309 308 6790 6806
mp 6784 6785 6807
intro 6808
mp 6748 6783 6809
mp 6743 1045 6810
intro 6811
gen 6812
mp 312 1045 6813
intro 6814
dne 6815
mp 289 1045 6816
intro 6817
gen 6818
mp 315 1045 6819
intro 6820
dne 6821
intro 6822
gen 6823
gen 6824
mp 323 6739 6825
intro 6826
= 285 4406
imp 6828 83
all 6829
imp 6830 83
= 326 17
imp 6832 83
all 6833
imp 6834 83
= 326 18
imp 6836 83
all 6837
imp 6838 83
imp 6839 2954
imp 6835 6840
= 573 17
imp 6842 83
all 6843
imp 6844 83
= 573 18
imp 6846 83
all 6847
imp 6848 83
imp 6849 4607
imp 6845 6850
all 6851
spec 301 17 1045
spec 6852 1 6853
spec 6841 5 6854
mp 297 6855 1045
subst 2954 8 13 1053 1045
mp 6831 6856 6857
intro 6858
intro 6859
gen 6860
gen 6861
gen 6862
mp 307 6827 6863
intro 6864
= 326 217
imp 6866 83
all 6867
= 573 111
imp 6869 83
all 6870
imp 6871 83
+ 1361 1
= 6873 126
imp 6874 83
all 6875
imp 6876 83
spec 86 126 1045
subst 4648 0 17 5302 6878
intro 6879
= 112 0
imp 6881 83
all 6882
imp 6883 83
spec 283 17 1045
+ 0 126
= 1638 6886
imp 6887 83
all 6888
imp 6889 83
+ 0 5
= 1642 6891
imp 6892 83
all 6893
imp 6894 83
= 127 0
imp 6896 83
all 6897
imp 6898 83
imp 6895 6899
+ 4576 1
= 6901 18
imp 6902 83
all 6903
imp 6904 83
imp 6905 5028
all 6906
spec 165 17 1045
spec 6907 0 6908
spec 6900 111 6909
= 6873 6886
imp 6911 83
all 6912
imp 6913 83
= 1638 1361
imp 6915 83
all 6916
imp 6917 83
= 4522 1386
imp 6919 83
all 6920
imp 6921 83
+ 1386 1
= 6923 5
imp 6924 83
all 6925
imp 6926 83
imp 6927 4534
imp 6922 6928
+ 0 111
spec 4549 217 4550
spec 6929 6930 6931
= 572 217
= 1609 1
imp 6934 4534
spec 109 572 1045
spec 6935 217 6936
= 1 1361
refl 217
law 6939
subst 6938 217 572 1661 6940
mp 6933 6937 6941
mp 6918 6932 6942
= 127 6886
imp 6944 83
all 6945
imp 6946 83
= 6923 443
imp 6948 83
all 6949
imp 6950 83
imp 4564 6927
imp 6951 6952
+ 735 443
+ 6954 1
= 6955 17
imp 6956 83
all 6957
imp 6958 83
= 6955 5
imp 6960 83
all 6961
imp 6962 83
imp 107 6963
imp 6959 6964
all 6965
spec 124 217 1045
spec 6966 111 6967
spec 6953 6930 6968
mp 6877 6969 1045
= 111 6930
imp 3108 4564
spec 109 111 1045
spec 6972 6930 6973
= 1 6886
spec 3 111 1045
refl 6930
law 6977
subst 6975 6930 111 6976 6978
mp 6971 6974 6979
mp 6947 6970 6980
mp 6914 6943 6981
mp 6890 6910 6982
mp 6884 6885 6983
mp 391 6880 6984
intro 6985
= 3103 126
imp 6987 83
all 6988
imp 6989 83
= 6873 570
imp 6991 83
all 6992
imp 6993 83
= 6923 1586
imp 6995 83
all 6996
imp 6997 83
+ 1586 1
= 6999 5
imp 7000 83
all 7001
imp 7002 83
imp 7003 6927
imp 6998 7004
spec 6966 326 6967
spec 7005 111 7006
= 217 326
= 1361 1
imp 7009 6927
spec 109 217 1045
spec 7010 326 7011
= 1 570
refl 326
law 7014
subst 7013 326 217 1045 7015
mp 7008 7012 7016
mp 6994 7007 7017
= 5133 126
imp 7019 83
all 7020
imp 7021 83
= 3103 3097
imp 7023 83
all 7024
imp 7025 83
= 6999 3120
imp 7027 83
all 7028
imp 7029 83
+ 3120 1
= 7031 5
imp 7032 83
all 7033
imp 7034 83
imp 7035 7003
imp 7030 7036
+ 1839 1
= 7038 17
imp 7039 83
all 7040
imp 7041 83
= 7038 5
imp 7043 83
all 7044
imp 7045 83
imp 107 7046
imp 7042 7047
all 7048
spec 124 326 1045
spec 7049 324 7050
spec 7037 111 7051
= 3924 735
imp 7053 83
all 7054
imp 7055 83
= 6999 736
imp 7057 83
all 7058
imp 7059 83
imp 107 7060
imp 7056 7061
= 4170 1574
imp 7063 83
all 7064
imp 7065 83
+ 3883 1
= 7067 1575
imp 7068 83
all 7069
imp 7070 83
imp 107 7071
imp 7066 7072
all 7073
= 4225 111
imp 7075 83
all 7076
imp 7077 83
+ 3880 1
= 7079 147
imp 7080 83
all 7081
imp 7082 83
imp 107 7083
imp 7078 7084
all 7085
all 7086
spec 156 126 1045
spec 7087 126 7088
spec 7074 1 7089
spec 7062 5 7090
spec 91 126 1045
mp 4574 7091 7092
mp 203 7093 6265
mp 7026 7052 7094
= 324 111
= 3097 1
imp 7097 7035
spec 109 324 1045
spec 7098 111 7099
mp 7096 7100 1045
mp 7022 7095 7101
mp 6990 7018 7102
mp 6877 6986 7103
mp 6872 1045 7104
intro 7105
= 738 126
imp 7107 83
all 7108
imp 7109 83
spec 7108 1 1045
= 4377 1361
= 1659 1631
= 736 126
imp 7113 7114
+ 1 3883
= 7116 13
= 3883 5
imp 7117 7118
all 7119
spec 46 573 1045
spec 7120 111 7121
spec 7115 126 7122
= 737 1
+ 3097 573
+ 3120 736
= 7126 1
* 443 25
* 735 134
= 7129 1
= 7129 738
refl 7128
law 7132
subst 7131 25 5 1045 7133
subst 7130 570 1361 1045 7134
= 1 7129
* 735 112
+ 3120 738
= 7137 7138
* 1574 8
+ 1575 1577
= 7140 7141
all 7142
spec 74 443 1045
spec 7143 17 7144
spec 7139 1 7145
subst 7136 7128 7125 7146 7133
subst 7127 7128 1361 7135 7147
= 737 1659
= 1 3120
refl 3097
law 7151
subst 7150 3097 126 1045 7152
refl 4377
law 7154
subst 7149 126 3097 7153 7155
subst 7124 7125 1361 7148 7156
mp 7112 7123 7157
mp 6869 7111 7158
intro 7159
mp 7110 1045 7160
intro 7161
gen 7162
mp 106 1045 7163
intro 7164
dne 7165
mp 6872 1045 7166
intro 7167
mp 199 7106 7168
intro 7169
dne 7170
mp 6872 1045 7171
intro 7172
gen 7173
mp 6868 1045 7174
intro 7175
dne 7176
mp 6835 1045 7177
intro 7178
gen 7179
mp 288 1045 7180
intro 7181
dne 7182
intro 7183
intro 7184
gen 7185
gen 7186
gen 7187
mp 302 6865 7188
intro 7189
spec 213 1 1045
spec 212 0 7191
mp 282 7192 1045
mp 96 7193 5043
intro 7194
gen 7195
mp 284 7190 7196
intro 7197
spec 1936 1 1045
= 855 1
subst 522 5 264 1045 3738
* 2281 1
* 2281 5
= 7203 1
+ 55 55
* 51 5
+ 7206 7206
= 7207 1
+ 1 55
+ 5 7206
= 7210 8
spec 56 1 1045
refl 7209
law 7213
subst 7211 55 1 7212 7214
+ 1 7206
= 7207 7216
refl 7205
law 7218
subst 7217 55 1 7212 7219
subst 7208 7209 264 7215 7220
= 7202 7205
+ 51 5
* 7223 1
+ 55 59
= 7224 7225
all 7226
spec 80 51 1045
spec 7227 51 7228
spec 7222 1 7229
subst 7204 7205 264 7221 7230
= 855 64
refl 246
law 7233
subst 7232 234 2281 2295 7234
subst 7200 7202 264 7231 7235
subst 7200 264 5 7201 7236
mp 269 7199 7237
intro 7238
mp 1938 1045 7239
intro 7240
gen 7241
mp 267 1045 7242
intro 7243
dne 7244
intro 7245
mp 273 1045 7246
spec 866 1 1045
= 1 855
subst 7249 246 5 1045 7234
subst 216 246 264 7236 7250
mp 265 7248 7251
intro 7252
mp 868 1045 7253
intro 7254
gen 7255
mp 271 1045 7256
intro 7257
dne 7258
intro 7259
mp 274 7247 7260
intro 7261
gen 7262
mp 278 7198 7263
intro 7264
imp 955 83
all 7266
imp 7267 83
spec 212 51 7191
spec 226 1 1045
spec 225 51 7270
mp 255 1045 1045
intro 7272
intro 7273
mp 257 1045 7274
intro 7275
dne 7276
spec 232 51 1045
mp 241 7277 7278
mp 245 1045 1045
intro 7280
intro 7281
mp 253 7279 7282
intro 7283
dne 7284
mp 245 7271 7285
mp 7268 7269 7286
mp 351 7287 5048
intro 7288
intro 7289
gen 7290
gen 7291
mp 263 7265 7292
intro 7293
gen 5290
mp 233 7294 7295
intro 7296
+ 940 1
= 7298 911
imp 7299 83
all 7300
imp 7301 83
= 1642 18
imp 7303 83
all 7304
imp 7305 83
imp 7306 4499
all 7307
spec 165 5 1045
spec 7308 1 7309
spec 163 51 7310
= 168 911
imp 7312 83
all 7313
imp 7314 83
= 7298 167
imp 7316 83
all 7317
imp 7318 83
+ 943 1
= 7320 354
imp 7321 83
all 7322
imp 7323 83
= 7320 5
imp 7325 83
all 7326
imp 7327 83
imp 4345 7328
imp 7324 7329
+ 1 51
+ 1001 1
= 7332 17
imp 7333 83
all 7334
imp 7335 83
= 7332 5
imp 7337 83
all 7338
imp 7339 83
imp 107 7340
imp 7336 7341
all 7342
spec 124 911 1045
spec 7343 6 7344
spec 7330 7331 7345
= 911 6
= 940 1
imp 7348 7328
spec 109 911 1045
spec 7349 6 7350
spec 1051 51 1052
s 4784
s 3758
= 7354 192
refl 7353
law 7356
subst 7355 4784 5 4787 7357
addS 5 0
law 7359
subst 7348 7353 6 7358 7360
refl 911
law 7362
subst 941 911 6 7361 7363
subst 6574 911 7223 7352 7364
subst 6635 6 7223 7365 6637
subst 7348 7223 6 7366 7352
mp 7347 7351 7367
mp 7319 7346 7368
= 7 911
imp 7370 83
all 7371
imp 7372 83
imp 185 4345
imp 5702 7374
spec 4354 192 4355
spec 7375 7331 7376
mp 172 7377 1045
= 192 7331
= 6 1
imp 7380 185
spec 109 192 1045
spec 7381 7331 7382
= 1 911
spec 15 1 1045
spec 14 51 7385
refl 7331
law 7387
subst 7384 7331 228 7386 7388
= 911 1
s 2302
= 7353 192
add0 1
law 7393
refl 7391
law 7395
subst 7392 2302 1 7394 7396
addS 1 0
law 7398
subst 7390 7391 192 7397 7399
subst 7384 7331 192 7400 7388
subst 7380 7331 228 7386 7401
subst 7380 228 7331 7389 7402
mp 7379 7383 7403
mp 7373 7378 7404
mp 7315 7369 7405
mp 7302 7311 7406
intro 7407
gen 7408
gen 7409
mp 227 7297 7410
intro 7411
= 572 25
refl 4406
law 7414
subst 7413 17 1 1045 7415
= 1361 1691
subst 7417 111 5 1045 6940
subst 7009 4406 8 7416 7418
intro 7419
intro 7420
gen 7421
gen 7422
gen 7423
gen 7424
mp 224 7412 7425
intro 7426
spec 4354 1 4355
spec 4408 5 7428
imp 484 4345
imp 120 7430
spec 209 5 1045
spec 7431 1 7432
mp 107 7433 1045
mp 186 7434 1045
mp 185 7429 7435
mp 203 7436 1045
mp 4433 4434 7437
intro 7438
dne 7439
intro 7440
intro 7441
gen 7442
gen 7443
mp 214 7427 7444
intro 7445
mp 191 6690 1045
= 442 111
imp 7448 83
all 7449
imp 7450 83
spec 7449 1 1045
+ 441 5
= 7453 1
= 1 132
refl 134
law 7456
subst 7455 134 17 1045 7457
subst 495 17 134 7458 5301
= 7453 127
+ 51 1691
+ 111 192
+ 126 6
= 1 7463
= 7463 1
+ 111 228
+ 126 7223
= 7467 1
+ 51 112
+ 51 1641
= 7470 228
spec 1632 1 1633
refl 7469
law 7473
subst 7471 112 1691 7472 7474
+ 126 228
+ 51 127
= 7476 7477
+ 443 8
+ 5 1722
= 7479 7480
all 7481
spec 34 111 1045
spec 7482 51 7483
spec 7478 1 7484
subst 7468 7469 7461 7475 7485
= 7463 127
refl 7462
law 7488
subst 7487 192 228 7402 7489
subst 7465 7466 7461 7486 7490
subst 7464 7462 7461 7491 7489
+ 51 111
+ 7493 1
+ 51 126
+ 7495 5
= 7496 1
+ 7495 1
= 7498 7477
+ 7223 1
+ 51 8
= 7500 7501
all 7502
spec 23 51 1045
spec 7503 111 7504
spec 7499 1 7505
subst 7497 7469 7461 7475 7506
= 7453 13
= 441 1
spec 1632 51 1633
= 1001 1
s 3769
s 4819
= 7513 192
refl 7512
law 7515
subst 7514 3769 111 3771 7516
addS 111 0
law 7518
subst 7511 7512 354 7517 7519
refl 943
law 7521
subst 1028 943 354 7520 7522
subst 7509 943 7493 7510 7523
refl 464
law 7525
subst 7508 354 7493 7524 7526
subst 7454 7494 7461 7507 7527
subst 7454 7461 7462 7492 7528
subst 7460 192 5 6367 7529
subst 7454 134 17 7459 7530
mp 2452 7452 7531
intro 7532
mp 7451 1045 7533
intro 7534
gen 7535
mp 195 7447 7536
intro 7537
dne 7538
mp 2455 1045 7539
intro 7540
= 111 112
subst 7542 0 1 4689 4695
subst 4681 25 5 1045 7543
mp 37 1045 7544
intro 7545
dne 7546
mp 2455 1045 7547
intro 7548
mp 191 7541 7549
intro 7550
dne 7551
mp 2455 1045 7552
intro 7553
gen 7554
mp 106 1045 7555
intro 7556
dne 7557
intro 7558
intro 7559
gen 7560
gen 7561
mp 210 7446 7562
intro 7563
imp 185 83
= 8 167
imp 7566 83
all 7567
imp 7568 83
imp 7565 7569
all 7570
imp 205 7571
all 7572
imp 96 83
imp 7574 282
all 7575
ind 205
mp 96 1045 5043
intro 7578
dne 7579
intro 7580
gen 7581
mp 7576 7577 7582
= 25 354
imp 7584 83
all 7585
imp 7586 83
= 8 441
imp 7588 83
all 7589
imp 7590 83
spec 174 1 1045
spec 173 17 7592
imp 4341 83
imp 7594 5711
spec 7595 1 1045
imp 4341 5670
spec 174 17 1045
spec 7597 1 7598
mp 120 7599 1045
subst 2592 192 5 6367 7600
mp 2455 1045 7601
intro 7602
mp 4469 7596 7603
mp 4310 7593 7604
subst 7591 192 5 6367 7605
mp 7587 1045 7606
intro 7607
gen 7608
mp 195 7447 7609
intro 7610
dne 7611
mp 7569 1045 7612
intro 7613
= 8 354
imp 7615 83
all 7616
imp 7617 83
spec 96 6 1045
subst 7618 0 1 4689 7619
mp 7569 1045 7620
intro 7621
mp 191 7614 7622
intro 7623
dne 7624
intro 7625
gen 7626
intro 7627
gen 7628
mp 7573 7583 7629
mp 206 7564 7630
intro 7631
= 192 0
imp 7633 83
= 6 192
imp 7635 83
all 7636
imp 7637 83
imp 7634 7638
imp 197 7639
all 7640
imp 2983 83
= 0 192
imp 7643 83
all 7644
imp 7645 83
imp 7642 7646
ind 197
mp 2983 1045 3034
intro 7649
dne 7650
intro 7651
mp 7647 7648 7652
= 192 192
spec 7636 1 1045
refl 192
law 7656
mp 7654 7655 7657
intro 7658
intro 7659
intro 7660
gen 7661
mp 7641 7653 7662
mp 198 7632 7663
intro 7664
mp 185 7429 1045
spec 109 1 1045
spec 108 5 7667
mp 236 7668 3739
mp 203 7666 7669
mp 4433 4434 7670
intro 7671
intro 7672
gen 7673
gen 7674
mp 189 7665 7675
intro 7676
nz 1
law 7678
+ 5 192
= 7680 4784
+ 1 6
= 7682 2302
= 6 0
imp 7683 7684
+ 1 167
= 7686 13
= 167 5
imp 7687 7688
all 7689
spec 46 192 1045
spec 7690 0 7691
spec 7685 5 7692
+ 17 6
= 7694 1
+ 167 5
= 7696 1
subst 7697 5 4784 4790 1045
+ 51 13
= 1 7696
+ 51 17
+ 7701 5
= 7702 1
+ 51 18
= 7704 228
refl 7501
law 7706
subst 7705 8 13 1053 7707
+ 7701 1
+ 51 25
= 7709 7710
spec 7503 5 7504
spec 7711 1 7712
subst 7703 7501 7699 7708 7713
= 7696 13
refl 7
law 7716
subst 7715 6 7223 7365 7717
subst 7697 7500 7699 7714 7718
subst 7700 7 7699 7719 7717
+ 5 228
+ 17 7223
= 7722 1
+ 17 228
= 7724 7710
+ 111 8
+ 5 112
= 7726 7727
all 7728
spec 34 5 1045
spec 7729 51 7730
spec 7725 1 7731
subst 7723 7501 7699 7708 7732
= 7694 25
refl 7680
law 7735
subst 7734 192 228 7402 7736
subst 7695 7721 7699 7733 7737
subst 7695 7699 7 7720 7738
subst 7695 7 4784 7698 7739
mp 7681 7693 7740
mp 7633 7679 7741
mp 83 1045 7742
intro 7743
gen 7744
mp 178 1045 7745
intro 7746
dne 7747
intro 7748
gen 7749
mp 181 7677 7750
intro 7751
spec 5700 1 1045
+ 354 5
= 7754 192
subst 522 5 25 4667 3738
= 7754 1
+ 51 42
s 25
s 134
= 1 7760
= 7760 1
+ 42 51
+ 630 51
= 7764 1
+ 1 7701
= 7721 7501
spec 34 1 1045
spec 33 51 7768
spec 7767 17 7769
+ 1 940
+ 5 943
= 7772 8
spec 3969 51 3970
refl 7771
law 7775
subst 7773 940 7701 7774 7776
= 4435 7727
spec 23 1 1045
spec 22 17 7779
spec 7778 51 7780
subst 7765 7771 7766 7777 7781
subst 7765 7766 7758 7770 7782
s 42
= 1 7764
+ 42 0
s 7786
+ 630 0
s 7788
= 7789 192
add0 42
law 7791
refl 7787
law 7793
subst 7790 7786 42 7792 7794
addS 42 0
law 7796
subst 7765 7787 7784 7795 7797
refl 7763
law 7799
subst 7785 7763 7784 7798 7800
= 7760 192
refl 7759
law 7803
subst 7802 25 42 3971 7804
subst 7762 7784 7763 7801 7805
subst 7762 7763 7758 7783 7806
subst 7761 7759 7758 7807 7804
+ 7493 5
= 7809 1
+ 51 134
= 7811 228
refl 7710
law 7813
subst 7812 25 42 3971 7814
= 7494 7469
spec 7503 17 7504
spec 7816 1 7817
subst 7810 7710 7758 7815 7818
= 7754 13
= 354 1
= 943 1
= 7512 192
refl 7354
law 7824
subst 7823 3758 17 3760 7825
addS 17 0
law 7827
subst 7822 7354 167 7826 7828
refl 940
law 7830
subst 999 940 167 7829 7831
subst 7821 940 7701 7774 7832
refl 168
law 7834
subst 7820 167 7701 7833 7835
subst 7757 7709 7758 7819 7836
subst 7757 7758 7759 7808 7837
subst 7755 25 5 7756 7838
mp 169 7753 7839
intro 7840
mp 5702 1045 7841
intro 7842
gen 7843
mp 106 1045 7844
intro 7845
dne 7846
intro 7847
gen 7848
gen 7849
mp 175 7752 7850
intro 7851
spec 129 1 1045
+ 112 5
= 7854 18
= 1642 112
= 1641 111
imp 7856 7857
= 4575 8
= 1320 5
imp 7859 7860
all 7861
spec 40 112 1045
spec 7862 17 7863
spec 7858 5 7864
+ 1641 17
= 7866 1
+ 1 630
+ 132 5
= 1 7869
= 7869 1
+ 569 5
= 7872 1
+ 5 1691
spec 7729 1 7730
spec 32 111 7875
+ 17 1641
= 7877 25
refl 7727
law 7879
subst 7878 112 1691 7472 7880
+ 17 127
= 4444 7882
= 158 7726
all 7884
spec 23 5 1045
spec 7885 111 7886
spec 7883 1 7887
subst 7873 7727 7874 7881 7888
subst 7873 7874 7868 7876 7889
= 7869 13
refl 158
law 7892
subst 7891 134 630 4260 7893
subst 7871 4435 7868 7890 7894
subst 7870 158 7868 7895 7893
+ 1691 5
+ 4315 17
= 7898 1
+ 1 134
+ 5 132
= 7901 8
refl 7900
law 7903
subst 7902 134 630 4260 7904
+ 4315 1
= 7906 1620
spec 22 111 7779
spec 7907 5 7908
subst 7899 7900 7868 7905 7909
= 7866 42
refl 7854
law 7912
subst 7911 112 1691 7472 7913
subst 7867 7897 7868 7910 7914
subst 7867 7868 158 7896 7915
subst 7867 158 18 1045 7916
mp 7855 7865 7917
mp 113 7853 7918
intro 7919
mp 131 1045 7920
intro 7921
gen 7922
mp 161 1045 7923
intro 7924
dne 7925
intro 7926
gen 7927
gen 7928
gen 7929
mp 166 7852 7930
intro 7931
* 443 111
+ 7933 1
= 7934 145
imp 7935 83
all 7936
imp 7937 83
* 735 126
+ 7939 1
= 7940 7933
imp 7941 83
all 7942
imp 7943 83
* 5 111
+ 7945 326
+ 7933 7946
= 7947 145
spec 7942 7946 1045
* 17 126
+ 7950 64
+ 7939 7951
= 7952 4877
= 1 4588
refl 4576
law 7955
subst 7954 4576 126 1045 7956
subst 2545 126 4576 7957 5830
* 4588 5
+ 7950 7959
+ 7939 7960
* 4588 1
= 7961 7962
= 1 1641
refl 112
law 7965
subst 7964 112 17 1045 7966
subst 495 17 112 7967 5301
= 7961 1
* 111 443
+ 7945 7970
+ 1603 7971
+ 64 7972
* 4576 112
* 4588 1641
= 1 7975
= 7975 1
* 4322 1691
+ 17 735
* 7979 4315
= 7980 1
+ 64 7945
+ 1603 7970
+ 7982 7983
* 5 17
+ 7985 7950
* 126 735
+ 1610 7987
+ 7986 7988
= 7989 1
+ 7945 7983
+ 64 7991
+ 7950 7988
+ 7985 7993
+ 7985 1
= 7994 7995
+ 7950 1615
+ 7950 1
+ 1610 7998
= 7997 7999
+ 7970 8
+ 7970 1
+ 5 8002
= 8001 8003
all 8004
spec 34 7945 1045
spec 8005 1603 8006
spec 8000 7970 8007
refl 7992
law 8009
subst 7996 7991 7972 8008 8010
+ 7986 1
+ 7985 7998
= 8012 8013
* 17 111
+ 8015 5
+ 8016 1
+ 8015 8
= 8017 8018
all 8019
spec 23 64 1045
spec 8020 7945 8021
spec 8014 7983 8022
subst 7990 7992 7973 8011 8023
* 5 1691
* 443 1691
+ 8025 8026
* 17 4315
* 735 4315
+ 8028 8029
= 8030 1
+ 7982 8026
+ 7986 8029
= 8033 8012
= 8029 1
+ 573 7933
+ 736 7939
= 8037 1
+ 1603 7933
+ 1610 7939
= 8040 1615
spec 1653 111 1654
refl 8039
law 8043
subst 8041 7933 7970 8042 8044
+ 1 7939
= 8037 8046
refl 8036
law 8048
subst 8047 573 1603 1655 8049
subst 8038 8039 7983 8045 8050
* 735 8
+ 736 738
= 8052 8053
spec 7143 1 7144
spec 8054 111 8055
subst 8035 8036 7983 8051 8056
refl 8032
law 8058
subst 8034 8026 7983 8057 8059
+ 1 8029
= 8030 8061
= 8028 1
+ 59 7945
+ 69 7950
+ 1 7950
= 8065 8066
= 70 4870
spec 66 5 1045
spec 8068 1 8069
refl 8064
law 8071
subst 8067 59 64 8070 8072
* 111 8
+ 147 285
= 8074 8075
all 8076
spec 74 5 1045
spec 8077 1 8078
spec 72 111 8079
subst 8063 8064 7982 8073 8080
refl 8027
law 8082
subst 8062 8025 7982 8081 8083
subst 8031 8032 7984 8060 8084
* 7979 1
+ 70 738
= 8086 8087
* 134 1
+ 285 59
= 8089 8090
all 8091
spec 80 5 1045
spec 8092 443 8093
spec 8088 1691 8094
subst 7981 8027 7984 8085 8095
subst 7981 7984 7973 8024 8096
* 4322 112
* 7979 1641
= 8099 8086
refl 8098
law 8101
subst 8100 112 1691 7472 8102
* 1 1641
= 7975 8104
spec 4041 5 4042
refl 7974
law 8107
subst 8105 4576 4322 8106 8108
subst 7977 8098 7978 8103 8109
subst 7977 7978 7973 8097 8110
subst 7976 7974 7973 8111 8108
+ 1603 7945
+ 64 8113
+ 7970 8114
+ 1610 7950
+ 7985 8116
+ 7987 8117
= 8118 1
+ 7970 8113
+ 64 8120
+ 7987 8116
+ 7985 8122
= 8123 7995
= 8122 1
+ 7970 7945
+ 1603 8126
+ 7987 7950
+ 1610 8128
= 8129 1615
+ 7987 1
+ 1 7987
= 8131 8132
spec 15 7970 1045
spec 8133 7945 8134
refl 8127
law 8136
subst 8130 8126 7971 8135 8137
+ 7987 1615
+ 1610 8131
= 8139 8140
* 443 1574
+ 8142 8
+ 8142 1
+ 5 8144
= 8143 8145
all 8146
spec 34 7970 1045
spec 8147 1603 8148
spec 8141 7945 8149
subst 8125 8127 7972 8138 8150
refl 8121
law 8152
subst 8124 8120 7972 8151 8153
+ 7987 7995
+ 7985 8131
= 8155 8156
spec 8147 64 8148
spec 8157 8113 8158
subst 8119 8121 7973 8154 8159
* 4576 1
+ 7945 8161
+ 7970 8162
+ 7987 7960
= 8164 8131
= 7960 1
+ 64 1603
+ 7945 8167
+ 7985 1610
+ 7950 8169
= 8170 1
+ 7945 1603
+ 64 8172
+ 7950 1610
+ 7985 8174
= 8175 7995
= 7998 8066
spec 15 7945 1045
spec 8177 1603 8178
refl 8173
law 8180
subst 8176 8172 8113 8179 8181
+ 7950 7995
= 8183 8013
spec 8005 64 8006
spec 8184 1603 8185
subst 8171 8173 8114 8182 8186
= 7960 7998
= 7959 1
* 4322 1
* 7979 5
= 8191 1
+ 59 573
+ 69 736
= 8194 1
+ 64 573
+ 7985 736
= 8197 7995
refl 8196
law 8199
subst 8198 573 1603 1655 8200
= 8194 1659
refl 8193
law 8203
subst 8202 59 64 8070 8204
subst 8195 8196 8167 8201 8205
spec 8088 1 8094
subst 8192 8193 8167 8206 8207
= 7959 64
refl 8161
law 8210
subst 8209 4576 4322 8106 8211
subst 8189 8190 8167 8208 8212
refl 8162
law 8214
subst 8188 8161 8167 8213 8215
subst 8166 8168 8114 8187 8216
refl 8163
law 8218
subst 8165 8162 8114 8217 8219
+ 1 7960
= 7961 8221
+ 7933 8162
refl 8223
law 8224
subst 8222 7933 7970 8042 8225
subst 7969 8163 8115 8220 8226
subst 7969 8115 7973 8160 8227
subst 7969 7973 7974 8112 8228
subst 7963 112 17 7968 8229
subst 7953 4576 126 7958 8230
mp 7948 7949 8231
intro 8232
mp 7944 1045 8233
intro 8234
gen 8235
mp 115 1045 8236
intro 8237
dne 8238
mp 7938 1045 8239
intro 8240
gen 8241
mp 130 1045 8242
intro 8243
dne 8244
intro 8245
intro 8246
gen 8247
gen 8248
gen 8249
gen 8250
mp 157 7932 8251
intro 8252
+ 1563 1
= 8254 132
imp 8255 83
all 8256
imp 8257 83
+ 1573 1
= 8259 1563
imp 8260 83
all 8261
imp 8262 83
+ 1563 8
= 8264 132
spec 8261 8 1045
+ 1573 18
= 8267 1691
= 8267 4589
= 8267 1
+ 5 1756
+ 1 8271
+ 4576 112
+ 4588 1641
= 1 8274
= 8274 1
+ 4322 1691
+ 7979 4315
= 8278 1
+ 1 1756
+ 5 8280
spec 32 1756 7875
+ 443 1691
+ 5 8283
+ 735 4315
+ 17 8285
= 8286 25
= 8285 1
+ 1 1563
+ 5 1573
= 8290 8
spec 4041 111 4042
refl 8289
law 8293
subst 8291 1563 1756 8292 8294
+ 1574 8
+ 5 4170
= 8296 8297
all 8298
spec 34 443 1045
spec 8299 1 8300
spec 3926 111 8301
subst 8288 8289 8280 8295 8302
refl 8284
law 8304
subst 8287 8283 8280 8303 8305
+ 7979 1
+ 17 3924
= 8307 8308
spec 7885 443 7886
spec 8309 1691 8310
subst 8279 8284 8281 8306 8311
subst 8279 8281 8272 8282 8312
+ 4322 112
+ 7979 1641
= 8315 8307
refl 8314
law 8317
subst 8316 112 1691 7472 8318
+ 1 1641
= 8274 8320
refl 8273
law 8322
subst 8321 4576 4322 8106 8323
subst 8276 8314 8277 8319 8324
subst 8276 8277 8272 8313 8325
subst 8275 8273 8272 8326 8323
+ 1756 13
+ 4924 4406
= 8329 1
+ 1 4322
+ 111 8331
+ 5 7979
+ 126 8333
= 8334 1
+ 111 4322
+ 1 8336
+ 126 7979
+ 5 8338
= 8339 8
+ 126 25
= 8341 7882
spec 7482 5 7483
spec 8342 443 8343
refl 8337
law 8345
subst 8340 8336 8271 8344 8346
spec 7482 1 7483
spec 1621 4322 8348
subst 8335 8337 8272 8347 8349
+ 443 13
+ 111 8351
+ 735 4406
+ 126 8353
= 8354 127
= 8353 1
+ 1 4576
+ 5 4588
= 8358 8
refl 8357
law 8360
subst 8359 4576 4322 8106 8361
spec 3926 5 8301
subst 8356 8357 8331 8362 8363
refl 8352
law 8365
subst 8355 8351 8331 8364 8366
+ 4924 1
+ 126 3924
= 8368 8369
= 6901 7479
all 8371
spec 23 111 1045
spec 8372 443 8373
spec 8370 13 8374
subst 8330 8352 8332 8367 8375
subst 8330 8332 8272 8350 8376
+ 1756 8
+ 4924 18
= 8379 8368
refl 8378
law 8381
subst 8380 8 13 1053 8382
+ 1 18
= 8267 8384
refl 8264
law 8386
subst 8385 1563 1756 8292 8387
subst 8270 8378 8328 8383 8388
subst 8270 8328 8272 8377 8389
subst 8270 8272 8273 8327 8390
subst 8269 112 17 7968 8391
subst 8268 4576 126 7958 8392
mp 8265 8266 8393
intro 8394
mp 8263 1045 8395
intro 8396
gen 8397
mp 115 1045 8398
intro 8399
dne 8400
mp 8258 1045 8401
intro 8402
gen 8403
mp 130 1045 8404
intro 8405
dne 8406
intro 8407
intro 8408
gen 8409
gen 8410
gen 8411
gen 8412
mp 144 8253 8413
intro 8414
= 1619 17
spec 5130 8 1045
+ 443 18
= 8418 1
= 8418 13
= 1 1320
refl 1641
law 8422
subst 8421 1641 111 1045 8423
refl 111
law 8425
subst 2046 111 1641 8424 8426
+ 1 4315
+ 1320 5
= 1 8429
= 8429 1
+ 4456 5
= 8432 1
+ 5 1631
spec 32 126 7875
+ 17 4576
= 8436 25
spec 1724 1 1725
refl 1620
law 8439
subst 8437 127 1631 8438 8440
+ 17 1722
= 4457 8442
spec 7885 126 7886
spec 8443 1 8444
subst 8433 1620 8434 8441 8445
subst 8433 8434 8428 8435 8446
= 8429 13
spec 1724 5 1725
refl 1642
law 8450
subst 8448 1641 4315 8449 8451
subst 8431 7906 8428 8447 8452
subst 8430 1642 8428 8453 8451
+ 126 13
+ 443 4406
= 8456 1
+ 5 1320
= 8458 8
refl 8320
law 8460
subst 8459 1641 4315 8449 8461
spec 3927 1 3928
spec 7481 5 8463
subst 8457 8320 8428 8462 8464
= 8418 1722
refl 1619
law 8467
subst 8466 8 13 1053 8468
subst 8419 8455 8428 8465 8469
subst 8419 8428 1642 8454 8470
subst 8420 1641 111 8427 8471
subst 8419 112 17 7968 8472
mp 8416 8417 8473
intro 8474
mp 5132 1045 8475
intro 8476
gen 8477
mp 115 1045 8478
intro 8479
dne 8480
mp 4499 1045 8481
intro 8482
gen 8483
mp 115 1045 8484
intro 8485
dne 8486
intro 8487
intro 8488
gen 8489
gen 8490
gen 8491
mp 125 8415 8492
intro 8493
= 4784 1
spec 105 0 1045
= 3758 1
subst 8497 5 1 1045 4787
mp 8495 8496 8498
intro 8499
intro 8500
gen 8501
gen 8502
mp 110 8494 8503
intro 8504
= 7331 192
spec 99 51 1045
= 1 6
subst 8508 192 228 7402 7657
subst 7390 228 192 8509 7386
mp 8506 8507 8510
intro 8511
gen 8512
mp 102 8505 8513
intro 8514
spec 94 1 1045
mp 3 8516 5503
intro 8517
gen 8518
mp 97 8515 8519
intro 8520
= 2302 1
spec 89 0 1045
mp 8522 8523 7394
intro 8524
gen 8525
mp 92 8521 8526
intro 8527
* 1 0
= 8529 0
spec 84 0 1045
mul0 1
law 8532
mp 8530 8531 8533
intro 8534
gen 8535
mp 87 8528 8536
intro 8537
* 217 5
= 8539 1
* 1 18
* 5 217
= 8542 1
+ 4870 64
+ 7945 7985
= 8545 1
+ 70 64
+ 147 7985
= 8548 5006
spec 66 1 1045
spec 65 5 8550
refl 8547
law 8552
subst 8549 64 59 8551 8553
+ 1 7985
= 8545 8555
spec 65 17 8550
refl 8544
law 8558
subst 8556 4870 70 8557 8559
subst 8546 8547 77 8554 8560
* 5 112
+ 7945 59
= 8562 8563
spec 74 1 1045
spec 73 17 8565
spec 8564 5 8566
subst 8543 8544 77 8561 8567
* 217 1
* 1 217
= 8569 8570
spec 66 18 1045
spec 8571 1 8572
subst 8540 8541 77 8568 8573
gen 8574
gen 8575
gen 8576
mp 81 8538 8577
intro 8578
* 17 7680
* 17 192
+ 69 8581
= 8580 8582
imp 72 8583
all 8584
* 5 2302
+ 59 3038
= 8586 8587
ind 72
* 17 4784
= 8590 1
= 69 1
+ 59 0
+ 69 0
= 8594 377
= 1 3042
refl 3038
law 8597
subst 8596 3038 0 3050 8598
refl 8593
law 8600
subst 8595 0 3038 8599 8601
= 1 8594
add0 59
law 8604
subst 8603 8593 59 8605 8601
subst 8592 8593 8587 8602 8606
= 8590 70
refl 8586
law 8609
subst 8608 2302 1 7394 8610
subst 8591 59 8587 8607 8611
mp 8588 8589 8612
* 111 7694
= 8614 1
* 17 9
s 18
* 111 8617
= 8618 1
+ 68 17
* 111 18
+ 8621 111
= 8622 1
+ 71 17
+ 402 147
+ 8625 111
= 8626 1
+ 70 17
+ 69 8628
+ 147 111
+ 402 8630
= 8631 403
* 111 6
= 1 8633
mulS 17 1
law 8635
refl 8581
law 8637
subst 8634 8581 8628 8636 8638
refl 8629
law 8640
subst 8632 8628 8581 8639 8641
+ 8625 1
+ 402 5006
= 8643 8644
+ 5548 1
+ 469 8
= 8646 8647
all 8648
spec 23 69 1045
spec 8649 70 8650
spec 8645 17 8651
subst 8627 8629 8582 8642 8652
= 8622 1691
refl 8620
law 8655
subst 8654 68 71 1045 8656
subst 8623 8624 8582 8653 8657
mulS 17 8
law 8659
subst 8619 8620 8582 8658 8660
= 8614 285
addS 5 1
law 8663
refl 8580
law 8665
subst 8662 7680 9 8664 8666
subst 8615 8616 8582 8661 8667
intro 8668
gen 8669
mp 8585 8613 8670
gen 8671
gen 8672
mp 75 8579 8673
intro 8674
* 5 192
* 192 5
= 8676 8677
imp 65 8678
all 8679
= 8529 48
ind 65
= 3038 1
= 1 682
refl 48
law 8685
subst 8684 48 0 3762 8686
subst 8683 0 48 8687 8533
mp 8681 8682 8688
* 17 6
= 8690 1
+ 59 5
+ 69 17
= 8693 1
+ 64 5
* 6 17
= 1 8696
spec 62 1 1045
spec 61 5 8698
refl 8677
law 8700
subst 8697 8677 8695 8699 8701
= 8693 42
refl 8692
law 8704
subst 8703 59 64 1045 8705
subst 8694 8695 8677 8702 8706
mulS 5 1
law 8708
subst 8691 8692 8677 8707 8709
intro 8710
gen 8711
mp 8680 8689 8712
gen 8713
mp 67 8675 8714
intro 8715
* 6 192
+ 8676 192
= 8717 8718
imp 61 8719
all 8720
+ 8529 0
= 6505 8722
ind 61
= 6509 1
= 1 3039
add0 8529
law 8727
refl 8722
law 8729
subst 8726 8722 8529 8728 8730
= 1 3038
refl 8529
law 8733
subst 8732 8529 0 8533 8734
subst 2368 8529 8722 8731 8735
subst 8725 0 8722 8736 6513
mp 8723 8724 8737
* 167 6
= 8739 1
+ 5719 167
= 8741 1
+ 60 6
+ 69 5
+ 8744 167
= 8745 1
+ 60 5
s 8747
+ 8744 17
s 8749
= 8750 1
+ 8692 1
s 8752
+ 8693 5
s 8754
= 8755 1
+ 8692 192
+ 8693 6
= 8758 7682
= 1 8690
refl 8676
law 8761
subst 8760 8676 8692 8709 8762
refl 8757
law 8764
subst 8759 8692 8676 8763 8765
= 1 8758
addS 8692 1
law 8768
subst 8767 8757 8753 8769 8765
subst 8756 8757 8718 8766 8770
= 8750 192
+ 8744 1
+ 377 5
= 8773 8774
+ 5501 1
+ 403 5
= 8776 8777
all 8778
spec 29 59 1045
spec 8779 1 8780
spec 8775 5 8781
refl 8748
law 8783
subst 8772 8747 8752 8782 8784
subst 8751 8753 8718 8771 8785
addS 60 5
law 8787
subst 8746 8748 8718 8786 8788
= 8741 7686
subst 8790 58 60 1045 6644
subst 8742 8743 8718 8789 8791
mulS 6 1
law 8793
subst 8740 6642 8718 8792 8794
intro 8795
gen 8796
mp 8721 8738 8797
gen 8798
mp 63 8716 8799
intro 8800
* 51 192
= 8802 192
imp 56 8803
all 8804
* 51 0
= 8806 0
ind 56
mul0 51
law 8809
mp 8807 8808 8810
* 51 6
= 8812 1
+ 55 51
+ 7206 51
= 8815 1
+ 55 0
s 8817
+ 7206 0
s 8819
= 8820 1
s 55
s 7206
= 8823 192
refl 8822
law 8825
subst 8824 55 1 1045 8826
= 8820 192
add0 55
law 8829
refl 8818
law 8831
subst 8828 8817 55 8830 8832
subst 8821 8822 192 8827 8833
addS 55 0
law 8835
subst 8816 8818 192 8834 8836
mulS 51 1
law 8838
subst 8813 8814 192 8837 8839
intro 8840
gen 8841
mp 8805 8811 8842
mp 57 8801 8843
intro 8844
= 5098 1
+ 8529 1
+ 3038 5
= 8848 1
= 8848 13
refl 8847
law 8851
subst 8850 8529 0 8533 8852
subst 8849 2 1 5503 8853
mulS 1 0
law 8855
subst 8846 8847 1 8854 8856
gen 8857
mp 54 8845 8858
intro 8859
* 0 192
= 8861 0
imp 49 8862
all 8863
* 0 0
= 8865 0
ind 49
mul0 0
law 8868
mp 8866 8867 8869
* 0 6
= 8871 1
+ 48 0
+ 682 0
= 8874 1
add0 48
law 8876
subst 8875 48 0 1045 8877
mulS 0 1
law 8879
subst 8872 8873 0 8878 8880
intro 8881
gen 8882
mp 8864 8870 8883
mp 50 8860 8884
intro 8885
= 112 25
imp 8887 3078
= 127 8
imp 8889 1074
all 8890
spec 40 17 1045
spec 8891 5 8892
spec 8888 1 8893
= 630 1
spec 14 5 7385
subst 8895 13 8 8896 1045
subst 4674 42 8 8897 3971
mp 36 8894 8898
intro 8899
gen 8900
gen 8901
gen 8902
mp 47 8886 8903
intro 8904
+ 17 192
= 8906 7680
imp 8907 37
imp 38 8908
all 8909
= 4784 2302
imp 8911 103
ind 38
subst 8497 2302 1 7394 1045
subst 216 4784 1 8914 4790
intro 8915
mp 8912 8913 8916
= 7759 9
inj 25 8
law 8919
+ 111 6
= 8921 1
subst 8922 7680 9 8664 1045
= 1 8921
addS 17 1
law 8925
refl 8906
law 8927
subst 8924 8906 7759 8926 8928
subst 7762 8906 9 8923 8929
mp 8918 8920 8930
mp 36 1045 8931
intro 8932
intro 8933
gen 8934
mp 8910 8917 8935
gen 8936
gen 8937
mp 41 8905 8938
intro 8939
+ 111 18
= 8941 1
+ 217 5
= 8943 1
+ 4406 1
+ 17 112
= 620 8946
spec 7885 17 7886
spec 8947 1 8948
= 8943 13
refl 19
law 8951
subst 8950 18 4406 4416 8952
subst 8944 8945 31 8949 8953
= 1 8943
+ 217 1
+ 111 25
= 8956 8957
spec 1644 5 1645
spec 8958 1 8959
subst 8955 19 20 8960 8952
subst 8942 19 31 8954 8961
gen 8962
gen 8963
gen 8964
mp 35 8940 8965
intro 8966
+ 17 13
+ 134 17
= 1 8969
spec 1644 1 1645
spec 7884 5 8971
refl 26
law 8973
subst 8970 26 8968 8972 8974
= 8941 112
refl 20
law 8977
subst 8976 8 13 1053 8978
subst 8942 8968 26 8975 8979
subst 8944 20 26 8980 8960
gen 8981
gen 8982
gen 8983
mp 30 8967 8984
intro 8985
+ 18 192
+ 17 7680
= 8987 8988
imp 21 8989
all 8990
+ 8 0
+ 5 2302
= 8992 8993
ind 21
+ 18 0
= 8996 1
= 18 25
= 1 4784
refl 2302
law 9000
subst 8999 2302 1 7394 9001
subst 8998 1 2302 9002 4792
add0 8
law 9004
subst 8997 8 8993 9003 9005
mp 8994 8995 9006
+ 217 6
= 9008 1
s 19
s 8943
= 9011 1
s 20
s 8941
= 9014 1
+ 17 9
+ 111 8617
= 9017 112
= 1 7694
subst 9019 7680 9 8664 7736
refl 9016
law 9021
subst 9018 9 7680 9020 9022
= 1 9017
addS 17 8
law 9025
subst 9024 9016 9013 9026 9022
subst 9015 9016 8988 9023 9027
= 9011 192
refl 9010
law 9030
subst 9029 19 20 1045 9031
subst 9012 9013 8988 9028 9032
addS 18 1
law 9034
subst 9009 9010 8988 9033 9035
intro 9036
gen 9037
mp 8991 9007 9038
gen 9039
gen 9040
mp 24 8986 9041
intro 9042
+ 192 5
= 7680 9044
imp 14 9045
all 9046
= 2302 2
ind 14
= 1 6891
refl 2
law 9051
subst 9050 2 1 5503 9052
subst 8495 1 2 9053 7394
mp 9048 9049 9054
= 8617 1
s 13
+ 6 17
= 1 9058
spec 11 1 1045
spec 10 5 9060
refl 9044
law 9062
subst 9059 9044 9057 9061 9063
= 8617 192
refl 9
law 9066
subst 9065 8 13 1045 9067
subst 9056 9057 9044 9064 9068
subst 7695 9 9044 9069 8664
intro 9070
gen 9071
mp 9047 9055 9072
gen 9073
mp 16 9043 9074
intro 9075
+ 6 192
s 7680
= 9077 9078
imp 10 9079
all 9080
+ 192 0
= 9082 7391
ind 10
+ 6 0
= 9085 1
subst 7635 1 2302 9002 7657
add0 192
law 9088
subst 9086 192 7391 9087 9089
mp 9083 9084 9090
+ 167 6
= 9092 1
s 7
s 7696
= 9095 1
s 9
s 8617
= 9098 192
refl 9097
law 9100
subst 9099 9 7680 9020 9101
= 9095 192
refl 9094
law 9104
subst 9103 7 9 1045 9105
subst 9096 9097 9078 9102 9106
addS 6 1
law 9108
subst 9093 9094 9078 9107 9109
intro 9110
gen 9111
mp 9081 9091 9112
gen 9113
mp 12 9076 9114
intro 9115
+ 0 192
= 9117 192
imp 3 9118
all 9119
= 3045 0
ind 3
mp 9121 9122 3047
+ 0 6
= 9124 1
s 2
s 6891
= 9127 192
refl 9126
law 9129
subst 9128 2 1 1045 9130
addS 0 1
law 9132
subst 9125 9126 192 9131 9133
intro 9134
gen 9135
mp 9120 9123 9136
mp 4 9116 9137"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 8
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 1
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 8 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 1 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n1) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((n1 + n2) = (Nat.succ 0))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n1) = (n0 + (Nat.succ 0))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = n0))))) → ((n1 + n2) = (Nat.succ 0))))))) :=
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
