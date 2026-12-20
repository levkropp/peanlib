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
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
* 10 3
s 12
= 11 13
imp 14 5
all 15
imp 16 5
* 1 13
+ 18 9
= 0 19
imp 20 5
all 21
imp 22 5
imp 23 5
imp 17 24
imp 25 5
s 0
+ 27 1
v n8
= 28 29
imp 30 5
all 31
imp 32 5
s 3
+ 34 1
v n3
* 27 36
s 37
= 35 38
imp 39 5
all 40
imp 41 5
v n4
* 1 38
+ 44 3
= 43 45
imp 46 5
all 47
imp 48 5
imp 49 5
imp 42 50
imp 51 5
* 3 1
v n9
= 53 54
imp 55 5
all 56
imp 57 5
= 53 36
imp 59 5
all 60
imp 61 5
= 1 10
imp 62 63
imp 58 64
all 65
s 34
+ 67 1
s 27
* 69 36
s 70
= 68 71
imp 72 5
all 73
imp 74 5
* 1 71
+ 76 34
= 43 77
imp 78 5
all 79
imp 80 5
imp 81 5
imp 75 82
imp 83 5
imp 66 84
imp 66 5
= 35 71
imp 87 5
all 88
imp 89 5
+ 76 3
= 43 91
imp 92 5
all 93
imp 94 5
imp 95 5
imp 90 96
imp 97 5
imp 86 98
imp 99 5
imp 85 100
imp 101 5
imp 52 102
imp 33 103
all 104
all 105
s 43
+ 107 1
v n6
s 109
* 110 3
s 111
= 108 112
imp 113 5
all 114
imp 115 5
* 1 112
+ 117 43
= 0 118
imp 119 5
all 120
imp 121 5
imp 122 5
imp 116 123
imp 124 5
imp 125 5
imp 106 126
imp 127 5
imp 128 5
imp 26 129
imp 130 5
imp 131 5
all 132
imp 133 5
imp 134 5
all 135
imp 136 5
v n7
= 28 138
imp 139 5
all 140
imp 141 5
= 53 29
imp 143 5
all 144
imp 145 5
imp 146 64
all 147
imp 148 84
imp 148 5
imp 150 98
imp 151 5
imp 149 152
imp 153 5
imp 52 154
imp 142 155
all 156
all 157
s 36
+ 159 1
v n5
s 161
* 162 3
s 163
= 160 164
imp 165 5
all 166
imp 167 5
* 1 164
+ 169 36
= 0 170
imp 171 5
all 172
imp 173 5
imp 174 5
imp 168 175
imp 176 5
imp 177 5
imp 158 178
imp 179 5
imp 180 5
imp 26 181
imp 182 5
imp 183 5
all 184
imp 185 5
imp 186 5
all 187
imp 188 5
imp 189 8
imp 137 190
all 191
all 192
imp 8 193
all 194
all 195"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
imp 188 123
all 246
all 247
s 51
+ 249 1
= 250 5
imp 251 89
all 252
imp 253 89
= 59 17
imp 255 89
all 256
imp 257 89
= 1 51
imp 259 89
= 1 5
imp 260 261
imp 258 262
all 263
imp 264 89
imp 254 265
imp 266 89
imp 267 89
imp 261 89
imp 269 89
imp 260 270
imp 271 89
imp 272 89
imp 258 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 268 278
imp 254 279
all 280
= 48 5
imp 282 89
all 283
imp 284 89
imp 285 206
all 286
= 70 5
imp 288 89
all 289
imp 290 89
= 5 0
imp 292 89
imp 207 293
imp 291 294
all 295
all 296
+ 51 1
= 298 5
imp 299 89
all 300
imp 301 89
= 25 69
imp 303 89
all 304
imp 305 89
imp 302 306
all 307
all 308
imp 207 123
imp 291 310
all 311
all 312
= 7 17
imp 314 89
all 315
imp 316 89
imp 317 89
imp 254 318
imp 319 89
imp 320 89
imp 258 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 268 326
imp 254 327
all 328
* 127 1
= 330 17
imp 331 89
all 332
imp 333 89
= 330 5
imp 335 89
all 336
imp 337 89
imp 291 338
imp 334 339
all 340
all 341
all 342
* 0 0
+ 344 1
= 345 0
imp 346 89
all 347
imp 348 89
* 51 51
= 298 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 215 317
all 358
all 359
imp 201 89
imp 361 219
all 362
all 363
* 5 5
s 365
+ 366 1
* 6 6
= 367 368
imp 369 89
all 370
imp 371 89
all 372
+ 365 1
= 374 365
imp 375 89
all 376
imp 377 89
imp 372 89
imp 378 379
imp 380 89
all 381
= 374 17
imp 383 89
all 384
imp 385 89
= 184 368
imp 387 89
all 388
imp 389 89
imp 390 89
imp 386 391
imp 392 89
s 127
= 374 394
imp 395 89
all 396
imp 397 89
s 394
+ 399 1
= 400 368
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 393 410
all 411
all 412
imp 393 89
all 414
imp 415 89
all 416
= 5 51
imp 418 89
imp 202 268
imp 419 420
imp 291 421
all 422
all 423
= 250 17
imp 425 89
all 426
imp 427 89
imp 201 268
imp 428 429
imp 291 430
all 431
all 432
s 142
+ 434 1
= 435 127
imp 436 89
all 437
imp 438 89
= 298 17
imp 440 89
all 441
imp 442 89
s 161
+ 444 1
= 445 163
imp 446 89
all 447
imp 448 89
imp 123 449
imp 443 450
imp 439 451
all 452
all 453
all 454
all 455
= 7 365
imp 457 89
all 458
imp 459 89
imp 254 460
all 461
imp 393 317
imp 428 463
all 464
all 465
all 463
imp 254 467
all 468
* 17 17
+ 470 1
= 471 127
imp 472 89
all 473
imp 474 89
= 374 127
imp 476 89
all 477
imp 478 89
+ 394 1
= 480 368
imp 481 89
all 482
imp 483 89
imp 484 89
imp 479 485
imp 486 89
imp 487 123
imp 475 488
all 489
all 490
all 491
all 488
imp 258 89
imp 493 494
imp 254 495
all 496
imp 497 89
imp 254 498
imp 499 89
imp 267 500
imp 500 267
imp 502 89
imp 501 503
imp 504 89
all 505
= 59 127
imp 507 89
all 508
imp 509 89
imp 510 89
imp 219 511
imp 254 512
all 513
= 1 17
imp 260 515
imp 510 516
all 517
imp 518 89
imp 428 519
imp 520 89
imp 514 521
imp 390 522
imp 428 523
all 524
all 525
= 250 249
imp 527 89
all 528
imp 529 89
= 59 249
imp 531 89
all 532
imp 533 89
= 1 249
imp 260 535
imp 534 536
all 537
imp 538 89
imp 530 539
imp 540 89
imp 267 494
imp 542 89
imp 543 89
all 544
imp 545 89
imp 260 546
all 547
= 7 69
imp 549 89
all 550
imp 551 89
imp 207 552
imp 521 553
all 554
all 555
* 51 5
s 557
= 298 558
imp 559 89
all 560
imp 561 89
* 1 558
+ 563 0
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 562 569
imp 570 89
= 184 0
imp 572 89
all 573
imp 574 89
* 183 127
s 576
= 7 577
imp 578 89
all 579
imp 580 89
* 1 577
+ 582 5
= 142 583
imp 584 89
all 585
imp 586 89
imp 587 89
imp 581 588
imp 589 89
v n6
= 59 591
imp 592 89
all 593
imp 594 89
imp 510 259
imp 595 596
all 597
s 6
+ 599 1
s 183
* 601 127
s 602
= 600 603
imp 604 89
all 605
imp 606 89
* 1 603
+ 608 6
= 142 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 607 614
imp 615 89
imp 598 616
imp 598 89
= 7 603
imp 619 89
all 620
imp 621 89
+ 608 5
= 142 623
imp 624 89
all 625
imp 626 89
imp 627 89
imp 622 628
imp 629 89
imp 618 630
imp 631 89
imp 617 632
imp 633 89
imp 590 634
imp 575 635
all 636
all 637
imp 571 89
imp 638 639
imp 640 89
imp 641 89
imp 571 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 647 89
all 648
imp 649 89
all 650
= 298 6
imp 652 89
all 653
imp 654 89
all 655
= 298 69
imp 657 89
all 658
imp 659 89
imp 302 660
imp 443 661
all 662
all 663
= 330 69
imp 665 89
all 666
imp 667 89
imp 334 668
all 669
all 670
all 671
= 8 127
imp 673 89
all 674
imp 675 89
imp 676 258
imp 302 677
all 678
imp 136 89
imp 679 680
imp 681 89
imp 682 89
imp 302 683
imp 684 89
imp 685 89
all 686
imp 687 89
all 688
all 689
= 7 394
imp 691 89
all 692
imp 693 89
* 394 1
+ 695 5
= 696 17
imp 697 89
all 698
imp 699 89
imp 700 89
imp 694 701
imp 702 89
imp 703 89
all 704
imp 705 89
all 706
all 707
* 577 1
+ 709 5
= 710 142
imp 711 89
all 712
imp 713 89
imp 714 89
imp 581 715
imp 716 89
imp 717 590
all 718
all 719
all 720
all 721
imp 590 89
all 723
imp 724 89
all 725
all 726
all 727
imp 302 212
all 729
* 5 365
s 731
= 58 732
imp 733 89
all 734
imp 735 89
imp 302 736
all 737
* 127 17
* 739 59
* 163 70
= 740 741
all 742
all 743
all 744
all 745
= 298 142
imp 747 89
all 748
imp 749 89
= 8 142
imp 751 89
all 752
imp 753 89
v n5
= 59 755
imp 756 89
all 757
imp 758 89
imp 754 759
imp 302 760
all 761
= 25 127
imp 763 89
all 764
imp 765 89
* 183 755
s 767
* 768 5
* 394 755
s 770
* 771 1
s 772
= 769 773
imp 774 89
all 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 317 780
imp 766 781
imp 762 782
imp 750 783
all 784
all 785
all 786
all 787
s 70
* 5 789
+ 790 1
* 17 791
s 792
s 69
* 794 789
= 793 795
all 796
all 797
all 798
imp 219 510
imp 302 800
all 801
= 7 127
imp 803 89
all 804
imp 805 89
* 6 142
s 807
* 808 1
* 394 142
s 810
* 811 17
s 812
= 809 813
imp 814 89
all 815
imp 816 89
imp 806 817
all 818
imp 819 89
all 820
imp 821 89
imp 802 822
imp 443 823
all 824
all 825
s 695
+ 739 5
* 827 828
+ 17 829
* 1 828
+ 831 17
* 832 394
+ 833 5
= 830 834
all 835
all 836
all 837
all 838
= 184 811
imp 840 89
all 841
imp 842 89
* 1 811
+ 844 17
= 755 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 843 850
imp 851 89
* 811 1
= 853 5
imp 854 89
all 855
imp 856 89
+ 755 5
= 858 845
imp 859 89
all 860
imp 861 89
imp 862 89
imp 843 863
imp 864 89
imp 857 865
imp 852 866
all 867
all 868
all 869
all 870
all 871
= 298 127
imp 873 89
all 874
imp 875 89
= 59 142
imp 877 89
all 878
imp 879 89
imp 676 880
imp 302 881
all 882
= 5 845
imp 884 89
all 885
imp 886 89
imp 887 89
imp 843 888
imp 889 89
= 184 755
imp 891 89
all 892
imp 893 89
* 183 591
s 895
= 7 896
imp 897 89
all 898
imp 899 89
v n7
* 1 896
+ 902 5
= 901 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 900 908
imp 909 89
= 127 903
imp 911 89
all 912
imp 913 89
imp 914 89
imp 900 915
imp 916 89
imp 910 917
imp 894 918
all 919
all 920
imp 921 89
imp 890 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 676 927
imp 883 928
imp 876 929
all 930
all 931
all 932
all 933
imp 590 754
all 935
all 936
all 937
all 938
s 755
= 435 940
imp 941 89
all 942
imp 943 89
* 434 5
+ 945 127
= 946 755
* 434 1
+ 948 17
= 949 755
imp 950 219
imp 947 951
imp 944 952
all 953
all 954
all 955
all 956
all 957
all 958
= 184 394
imp 960 89
all 961
imp 962 89
+ 695 17
= 964 142
imp 965 89
all 966
imp 967 89
imp 968 89
imp 963 969
imp 970 89
= 696 142
imp 972 89
all 973
imp 974 89
imp 975 89
imp 694 976
imp 977 89
imp 978 119
imp 971 979
all 980
all 981
all 982
all 983
imp 590 717
all 985
all 986
all 987
all 988
= 7 811
imp 990 89
all 991
imp 992 89
+ 844 5
= 755 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 993 999
imp 1000 89
imp 1001 119
imp 852 1002
all 1003
all 1004
all 1005
all 1006
all 1007
= 143 5
imp 1009 89
all 1010
imp 1011 89
* 183 142
s 1013
= 7 1014
imp 1015 89
all 1016
imp 1017 89
* 1 1014
+ 1019 5
= 127 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1018 1025
imp 1026 89
imp 910 1027
imp 894 1028
all 1029
all 1030
imp 1031 89
all 1032
imp 1033 89
imp 1012 1034
imp 679 1035
imp 302 1036
all 1037
all 1038
all 1039
all 1040
s 945
= 480 1042
imp 1043 89
all 1044
imp 1045 89
* 1 1042
+ 1047 127
= 17 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1046 1053
imp 1054 89
= 184 591
imp 1056 89
all 1057
imp 1058 89
* 183 901
s 1060
= 7 1061
imp 1062 89
all 1063
imp 1064 89
v n8
* 1 1061
+ 1067 5
= 1066 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1065 1073
imp 1074 89
imp 1075 590
imp 1059 1076
all 1077
all 1078
imp 1079 89
imp 1055 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
all 1088
all 1089
all 1090
all 1091
* 183 1066
s 1093
= 7 1094
imp 1095 89
all 1096
imp 1097 89
v n9
* 1 1094
+ 1100 5
= 1099 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1098 1106
imp 1107 89
imp 1108 910
imp 894 1109
all 1110
all 1111
= 184 127
imp 1113 89
all 1114
imp 1115 89
= 755 1020
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1018 1121
imp 1122 89
imp 1123 910
imp 1116 1124
imp 1112 1125
all 1126
all 1127
all 1128
all 1129
all 1130
all 1131
all 1132
= 59 1066
imp 1134 89
all 1135
imp 1136 89
imp 1137 596
all 1138
imp 1139 616
imp 1139 89
imp 1141 630
imp 1142 89
imp 1140 1143
imp 1144 89
imp 590 1145
imp 1059 1146
all 1147
all 1148
imp 1055 89
imp 1149 1150
imp 1151 89
imp 1152 89
imp 571 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 880 596
all 1162
imp 1163 89
s 591
= 184 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 1146
all 1170
all 1171
s 434
* 1173 5
s 1174
= 480 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 127
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1172 1189
imp 1190 89
imp 1191 89
imp 571 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1164 1200
imp 1161 1201
all 1202
all 1203
all 1204
= 400 1175
imp 1206 89
all 1207
imp 1208 89
+ 1180 394
= 17 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 1209 1215
imp 1216 89
imp 1217 89
imp 1172 1218
imp 1219 89
imp 1220 89
imp 571 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1163 1229
imp 1161 1230
all 1231
all 1232
all 1233
imp 1161 89
all 1235
imp 1236 89
all 1237
all 1238
= 59 901
imp 1240 89
all 1241
imp 1242 89
imp 1243 596
all 1244
imp 1245 616
imp 1245 89
imp 1247 630
imp 1248 89
imp 1246 1249
imp 1250 89
imp 590 1251
imp 575 1252
all 1253
all 1254
= 480 558
imp 1256 89
all 1257
imp 1258 89
+ 563 127
= 17 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1259 1265
imp 1266 89
imp 1267 89
imp 1255 1268
imp 1269 89
imp 1270 89
imp 571 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 206
all 1280
all 1281
= 184 901
imp 1283 89
all 1284
imp 1285 89
= 59 1099
imp 1287 89
all 1288
imp 1289 89
imp 1290 596
all 1291
imp 1292 616
imp 1292 89
imp 1294 630
imp 1295 89
imp 1293 1296
imp 1297 89
imp 590 1298
imp 1286 1299
all 1300
all 1301
* 940 5
s 1303
= 480 1304
imp 1305 89
all 1306
imp 1307 89
* 1 1304
+ 1309 127
= 17 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1308 1315
imp 1316 89
imp 1317 89
imp 1302 1318
imp 1319 89
imp 1320 89
imp 571 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 880 259
imp 759 1330
all 1331
imp 1332 209
imp 1332 89
imp 1334 119
imp 1335 89
imp 1333 1336
imp 1337 89
imp 1338 89
imp 1329 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1200 1344
all 1345
all 1346
all 1347
= 435 1304
imp 1349 89
all 1350
imp 1351 89
+ 1309 142
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1302 1361
imp 1362 89
imp 1363 89
imp 571 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1329 119
imp 1372 1373
all 1374
all 1375
all 1376
all 1377
s 901
= 184 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 1299
all 1384
all 1385
s 940
* 1387 5
s 1388
= 480 1389
imp 1390 89
all 1391
imp 1392 89
* 1 1389
+ 1394 127
= 17 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1393 1400
imp 1401 89
imp 1402 89
imp 1386 1403
imp 1404 89
imp 1405 89
imp 571 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
= 1 6
imp 1332 1415
imp 1334 261
imp 1417 89
imp 1416 1418
imp 1419 89
imp 1414 1420
imp 1372 1421
all 1422
all 1423
all 1424
all 1425
imp 258 259
imp 510 1427
all 1428
imp 880 1427
all 1430
imp 1429 1431
imp 334 1432
all 1433
all 1434
all 1435
imp 258 596
all 1437
imp 1429 1438
all 1439
all 1440
imp 231 89
all 1442
imp 1443 89
imp 1444 206
all 1445
imp 258 258
imp 102 1447
all 1448
imp 1449 89
imp 92 1450
imp 1451 89
imp 1452 89
imp 102 1453
imp 1454 89
all 1455
+ 69 1
= 1457 127
imp 1458 89
imp 806 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 302 1467
all 1468
all 1469
= 17 0
= 1 127
imp 1471 1472
+ 330 5
= 1474 142
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 806 1479
imp 1480 89
imp 876 1481
imp 1482 89
imp 1473 1483
imp 1484 89
imp 1461 1485
all 1486
all 1487
all 1488
all 1489
imp 292 515
+ 70 5
= 1492 127
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 317 1497
imp 1498 89
imp 443 1499
imp 1500 89
imp 1491 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
all 1506
all 1507
imp 510 258
imp 880 1509
all 1510
imp 1511 89
imp 258 1512
imp 1513 89
imp 1514 89
imp 510 1515
imp 1516 89
imp 880 258
imp 510 1518
all 1519
imp 1520 89
imp 510 1521
imp 1522 89
imp 1523 89
imp 258 1524
imp 1525 89
imp 1517 1526
all 1527
all 1528
all 1529
= 330 18
imp 1531 89
all 1532
imp 1533 89
imp 1534 338
imp 334 1535
all 1536
all 1537
all 1538
imp 1534 334
imp 338 1540
all 1541
all 1542
all 1543
+ 17 163
+ 0 330
= 1545 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 291
all 1554
all 1555
* 755 5
+ 142 1557
* 755 1
+ 127 1559
= 1558 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
+ 127 1557
+ 17 1559
= 1568 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
= 1558 1569
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1576 1583
imp 1567 1584
all 1585
all 1586
all 1587
all 1588
* 142 5
+ 127 1590
* 142 1
+ 17 1592
= 1591 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
+ 17 1590
+ 127 1592
= 1601 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1600 1609
all 1610
all 1611
all 1612
= 1592 127
imp 1614 89
all 1615
imp 1616 89
imp 1600 1576
imp 1617 1618
all 1619
all 1620
all 1621
all 1622
imp 291 1553
all 1624
all 1625
imp 759 258
imp 880 1627
all 1628
imp 1629 89
imp 880 1630
imp 1631 89
imp 1632 89
imp 510 1633
imp 1634 89
imp 510 1627
all 1636
imp 1637 89
imp 880 1638
imp 1639 89
imp 1640 89
imp 258 1641
imp 1642 89
imp 1635 1643
imp 1567 1644
all 1645
all 1646
all 1647
all 1648
imp 1471 292
= 7 142
imp 1651 89
all 1652
imp 1653 89
+ 739 1
= 1655 142
imp 1656 89
imp 1654 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 876 1662
imp 1663 89
imp 1650 1664
imp 1665 89
imp 1461 1666
all 1667
all 1668
all 1669
all 1670
imp 292 206
imp 443 1464
imp 1673 89
imp 1672 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
all 1679
all 1680
= 480 755
imp 1682 89
all 1683
imp 1684 89
* 142 127
+ 1686 17
= 1687 755
imp 1688 89
imp 1685 1689
imp 1690 89
= 7 755
imp 1692 89
all 1693
imp 1694 89
+ 1590 1
= 1696 755
imp 1697 89
imp 1695 1698
imp 1699 89
= 127 5
= 17 1
imp 1702 89
imp 1701 1703
imp 1704 89
imp 1700 1705
imp 1691 1706
all 1707
all 1708
all 1709
all 1710
all 1711
all 1712
imp 1485 1461
imp 1666 1714
imp 876 1715
all 1716
all 1717
all 1718
all 1719
imp 1485 1458
imp 1666 1721
all 1722
all 1723
all 1724
all 1725
+ 142 330
= 1545 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1503 1734
all 1735
all 1736
all 1737
= 127 0
= 5 17
imp 1739 1740
= 184 142
imp 1742 89
all 1743
imp 1744 89
+ 1592 17
= 1746 127
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1745 1751
imp 1752 89
imp 750 1753
imp 1754 89
imp 1741 1755
imp 1756 89
imp 759 1518
all 1758
imp 1759 89
imp 510 1760
imp 1761 89
imp 1762 89
imp 880 1763
imp 1764 89
imp 1643 1765
imp 1757 1766
all 1767
all 1768
all 1769
all 1770
imp 1517 89
all 1772
imp 1773 89
imp 766 1774
all 1775
all 1776
all 1777
all 1774
all 1779
* 739 1
= 1781 163
imp 1782 89
all 1783
imp 1784 89
imp 291 1785
all 1786
all 1787
all 1788
imp 1471 89
imp 1785 291
imp 1790 1791
all 1792
all 1793
all 1794
= 330 755
imp 1796 89
all 1797
imp 1798 89
= 330 142
imp 1800 89
all 1801
imp 1802 89
imp 759 880
imp 595 1804
all 1805
imp 1806 89
imp 1803 1807
imp 1808 89
imp 1809 89
imp 1799 1810
imp 1811 89
* 17 755
= 59 1813
imp 1814 89
all 1815
imp 1816 89
* 17 142
= 59 1818
imp 1819 89
all 1820
imp 1821 89
* 17 127
= 59 1823
imp 1824 89
all 1825
imp 1826 89
imp 1822 1827
imp 1817 1828
imp 1812 1829
all 1830
all 1831
all 1832
all 1833
all 1834
imp 119 291
all 1836
all 1837
= 55 17
imp 1839 89
all 1840
imp 1841 89
= 59 51
imp 1843 89
all 1844
imp 1845 89
imp 258 1846
imp 510 1847
all 1848
imp 1849 89
imp 97 1850
imp 1851 89
imp 1852 89
imp 1842 1853
imp 1854 89
imp 1429 1855
all 1856
all 1857
= 59 739
imp 1859 89
all 1860
imp 1861 89
imp 1862 510
imp 510 1862
imp 1864 89
imp 1863 1865
imp 1866 89
imp 1438 1867
all 1868
all 1869
all 1870
imp 258 1330
all 1872
imp 1862 258
imp 258 1862
imp 1875 89
imp 1874 1876
imp 1877 89
imp 1873 1878
all 1879
all 1880
all 1881
= 59 1686
imp 1883 89
all 1884
imp 1885 89
imp 1886 1427
all 1887
imp 1429 89
imp 1431 1889
imp 1890 89
imp 1888 1891
imp 1891 1888
imp 1893 89
imp 1892 1894
imp 1895 89
all 1896
all 1897
all 1898
= 250 127
imp 1900 89
all 1901
imp 1902 89
imp 260 1472
imp 880 1904
all 1905
imp 1906 89
imp 1903 1907
imp 1908 89
imp 334 89
* 1099 901
= 184 1911
imp 1912 89
all 1913
imp 1914 89
v n10
* 1916 1099
= 59 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 596
all 1922
imp 1923 616
imp 1923 89
imp 1925 630
imp 1926 89
imp 1924 1927
imp 1928 89
imp 590 1929
imp 1915 1930
all 1931
all 1932
* 901 755
s 1934
* 1935 5
s 1936
= 435 1937
imp 1938 89
all 1939
imp 1940 89
* 1 1937
+ 1942 142
= 17 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1941 1948
imp 1949 89
imp 1950 89
imp 1933 1951
imp 1952 89
imp 1953 89
imp 571 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1915 1299
all 1963
all 1964
+ 142 127
s 1966
+ 1967 1
= 1968 1937
imp 1969 89
all 1970
imp 1971 89
+ 1942 1966
= 17 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1972 1978
imp 1979 89
imp 1980 89
imp 1965 1981
imp 1982 89
imp 1983 89
imp 571 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1329 1992
imp 1962 1993
all 1994
all 1995
s 1911
= 184 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 1930
all 2002
all 2003
s 1935
* 2005 5
s 2006
= 435 2007
imp 2008 89
all 2009
imp 2010 89
* 1 2007
+ 2012 142
= 17 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2011 2018
imp 2019 89
imp 2020 89
imp 2004 2021
imp 2022 89
imp 2023 89
imp 571 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2001 1299
all 2033
all 2034
= 1968 2007
imp 2036 89
all 2037
imp 2038 89
+ 2012 1966
= 17 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2039 2045
imp 2046 89
imp 2047 89
imp 2035 2048
imp 2049 89
imp 2050 89
imp 571 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 1414 2059
imp 2032 2060
all 2061
all 2062
imp 1996 2063
imp 1910 2064
imp 1909 2065
all 2066
all 2067
all 2068
imp 759 596
all 2070
= 184 1066
imp 2072 89
all 2073
imp 2074 89
v n11
* 2076 1916
= 59 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 596
all 2082
imp 2083 616
imp 2083 89
imp 2085 630
imp 2086 89
imp 2084 2087
imp 2088 89
imp 590 2089
imp 2075 2090
all 2091
all 2092
* 1165 5
s 2094
= 435 2095
imp 2096 89
all 2097
imp 2098 89
* 1 2095
+ 2100 142
= 17 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 2099 2106
imp 2107 89
imp 2108 89
imp 2093 2109
imp 2110 89
imp 2111 89
imp 571 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
= 59 1916
imp 2121 89
all 2122
imp 2123 89
imp 2124 596
all 2125
imp 2126 616
imp 2126 89
imp 2128 630
imp 2129 89
imp 2127 2130
imp 2131 89
imp 590 2132
imp 1286 2133
all 2134
all 2135
imp 2136 1318
imp 2137 89
imp 2138 89
imp 571 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2075 2133
all 2148
all 2149
= 1968 2095
imp 2151 89
all 2152
imp 2153 89
+ 2100 1966
= 17 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
imp 2162 89
imp 2150 2163
imp 2164 89
imp 2165 89
imp 571 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2147 2174
imp 2120 2175
all 2176
all 2177
s 1066
= 184 2179
imp 2180 89
all 2181
imp 2182 89
imp 2183 2090
all 2184
all 2185
s 1165
* 2187 5
s 2188
= 435 2189
imp 2190 89
all 2191
imp 2192 89
* 1 2189
+ 2194 142
= 17 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2193 2200
imp 2201 89
imp 2202 89
imp 2186 2203
imp 2204 89
imp 2205 89
imp 571 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2183 2133
all 2215
all 2216
= 1968 2189
imp 2218 89
all 2219
imp 2220 89
+ 2194 1966
= 17 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2221 2227
imp 2228 89
imp 2229 89
imp 2217 2230
imp 2231 89
imp 2232 89
imp 571 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2147 2241
imp 2214 2242
all 2243
all 2244
imp 2178 2245
imp 2071 2246
all 2247
all 2248
all 2249
all 2250
* 1916 1066
+ 2252 1379
= 184 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 2090
all 2258
all 2259
* 1066 591
+ 2261 940
s 2262
* 2263 5
s 2264
= 435 2265
imp 2266 89
all 2267
imp 2268 89
* 1 2265
+ 2270 142
= 17 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
imp 2278 89
imp 2260 2279
imp 2280 89
imp 2281 89
imp 571 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
= 480 2189
imp 2291 89
all 2292
imp 2293 89
+ 2194 127
= 17 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 2302 89
imp 2217 2303
imp 2304 89
imp 2305 89
imp 571 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2257 2133
all 2315
all 2316
= 1968 2265
imp 2318 89
all 2319
imp 2320 89
+ 2270 1966
= 17 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2321 2327
imp 2328 89
imp 2329 89
imp 2317 2330
imp 2331 89
imp 2332 89
imp 571 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2314 2341
imp 2290 2342
all 2343
all 2344
imp 1654 2345
all 2346
imp 1996 2347
imp 1910 2348
imp 1909 2349
all 2350
all 2351
all 2352
imp 291 89
all 1996
imp 2354 2355
imp 521 2356
all 2357
all 2358
imp 338 1534
imp 334 2360
all 2361
all 2362
all 2363
+ 127 17
= 59 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 259
imp 510 2370
all 2371
imp 2372 1429
imp 1429 2372
imp 2374 89
imp 2373 2375
imp 2376 89
all 2377
all 2378
imp 1059 1252
all 2380
all 2381
imp 2382 1150
imp 2383 89
imp 2384 89
imp 571 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 1059 1299
all 2394
all 2395
imp 2396 1150
imp 2397 89
imp 2398 89
imp 571 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
+ 1066 591
= 184 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 1299
all 2413
all 2414
+ 755 127
s 2416
+ 2417 1
+ 591 142
s 2419
* 2420 5
s 2421
= 2418 2422
imp 2423 89
all 2424
imp 2425 89
* 1 2422
+ 2427 2416
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2426 2433
imp 2434 89
imp 2435 89
imp 2415 2436
imp 2437 89
imp 2438 89
imp 571 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2407 2447
all 2448
all 2449
imp 2393 2450
all 2451
all 2452
* 755 901
= 184 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 1146
all 2459
all 2460
* 127 142
s 2462
+ 2463 1
* 127 755
s 2465
* 2466 5
s 2467
= 2464 2468
imp 2469 89
all 2470
imp 2471 89
* 1 2468
+ 2473 2462
= 17 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2472 2479
imp 2480 89
imp 2481 89
imp 2461 2482
imp 2483 89
imp 2484 89
imp 571 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
all 2493
imp 2393 2494
all 2495
all 2496
= 250 142
imp 2498 89
all 2499
imp 2500 89
= 1 142
imp 260 2502
imp 759 2503
all 2504
imp 2505 89
imp 2501 2506
imp 2507 89
imp 1617 89
imp 1286 1146
all 2510
all 2511
imp 2512 1361
imp 2513 89
imp 2514 89
imp 571 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
* 1066 901
= 184 2524
imp 2525 89
all 2526
imp 2527 89
* 1099 1066
= 59 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 596
all 2534
imp 2535 616
imp 2535 89
imp 2537 630
imp 2538 89
imp 2536 2539
imp 2540 89
imp 590 2541
imp 2528 2542
all 2543
all 2544
* 591 755
s 2546
* 2547 5
s 2548
= 480 2549
imp 2550 89
all 2551
imp 2552 89
* 1 2549
+ 2554 127
= 17 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2553 2560
imp 2561 89
imp 2562 89
imp 2545 2563
imp 2564 89
imp 2565 89
imp 571 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
= 13 163
imp 2574 2575
imp 2523 2576
imp 2509 2577
imp 2508 2578
all 2579
all 2580
all 2581
all 2582
= 208 127
= 2464 2549
imp 2585 89
all 2586
imp 2587 89
+ 2554 2462
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
imp 2596 89
imp 2545 2597
imp 2598 89
imp 2599 89
imp 571 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2584 2608
imp 2523 2609
imp 2509 2610
imp 2508 2611
all 2612
all 2613
all 2614
all 2615
imp 1059 2542
all 2617
all 2618
imp 2619 1150
imp 2620 89
imp 2621 89
imp 571 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 1161 2630
all 2631
all 2632
imp 291 2633
all 2634
all 2635
imp 102 596
all 2637
imp 2638 616
imp 2638 89
imp 2640 630
imp 2641 89
imp 2639 2642
imp 2643 89
imp 590 2644
imp 575 2645
all 2646
all 2647
imp 2648 1268
imp 2649 89
imp 2650 89
imp 571 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 206
all 2660
imp 2574 291
imp 2523 2662
all 2663
all 2664
all 2665
all 2666
hyp
* 755 1099
= 184 2669
imp 2670 89
all 2671
imp 2672 89
* 591 1916
= 59 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 596
all 2679
imp 2680 616
imp 2680 89
imp 2682 630
imp 2683 89
imp 2681 2684
imp 2685 89
imp 590 2686
imp 2673 2687
all 2688
all 2689
* 127 901
s 2691
* 2692 5
s 2693
= 435 2694
imp 2695 89
all 2696
imp 2697 89
* 1 2694
+ 2699 142
= 17 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2698 2705
imp 2706 89
imp 2707 89
imp 2690 2708
imp 2709 89
imp 2710 89
imp 571 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
= 184 1099
imp 2720 89
all 2721
imp 2722 89
imp 2723 2133
all 2724
all 2725
+ 940 1
* 1379 5
s 2728
= 2727 2729
imp 2730 89
all 2731
imp 2732 89
* 1 2729
+ 2734 755
= 17 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2733 2740
imp 2741 89
imp 2742 89
imp 2726 2743
imp 2744 89
imp 2745 89
imp 571 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
= 184 1916
imp 2755 89
all 2756
imp 2757 89
= 59 2076
imp 2759 89
all 2760
imp 2761 89
imp 2762 596
all 2763
imp 2764 616
imp 2764 89
imp 2766 630
imp 2767 89
imp 2765 2768
imp 2769 89
imp 590 2770
imp 2758 2771
all 2772
all 2773
+ 1165 1
* 2179 5
s 2776
= 2775 2777
imp 2778 89
all 2779
imp 2780 89
* 1 2777
+ 2782 591
= 17 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2781 2788
imp 2789 89
imp 2790 89
imp 2774 2791
imp 2792 89
imp 2793 89
imp 571 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
= 184 2674
imp 2803 89
all 2804
imp 2805 89
* 901 2076
= 59 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 596
all 2812
imp 2813 616
imp 2813 89
imp 2815 630
imp 2816 89
imp 2814 2817
imp 2818 89
imp 590 2819
imp 2806 2820
all 2821
all 2822
* 142 1066
s 2824
* 2825 5
s 2826
= 480 2827
imp 2828 89
all 2829
imp 2830 89
* 1 2827
+ 2832 127
= 17 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2831 2838
imp 2839 89
imp 2840 89
imp 2823 2841
imp 2842 89
imp 2843 89
imp 571 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
= 1592 5
imp 2853 89
all 2854
imp 2855 89
imp 2852 2856
imp 2802 2857
= 184 2076
imp 2859 89
all 2860
imp 2861 89
v n12
= 59 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 596
all 2868
imp 2869 616
imp 2869 89
imp 2871 630
imp 2872 89
imp 2870 2873
imp 2874 89
imp 590 2875
imp 2862 2876
all 2877
all 2878
s 1099
* 2880 5
s 2881
= 435 2882
imp 2883 89
all 2884
imp 2885 89
* 1 2882
+ 2887 142
= 17 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2886 2893
imp 2894 89
imp 2895 89
imp 2879 2896
imp 2897 89
imp 2898 89
imp 571 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
= 184 2807
imp 2908 89
all 2909
imp 2910 89
* 1066 2863
= 59 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 596
all 2917
imp 2918 616
imp 2918 89
imp 2920 630
imp 2921 89
imp 2919 2922
imp 2923 89
imp 590 2924
imp 2911 2925
all 2926
all 2927
s 2669
* 2929 5
s 2930
= 480 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 127
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
imp 2944 89
imp 2928 2945
imp 2946 89
imp 2947 89
imp 571 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 291
imp 2907 2957
all 2958
spec 2666 1 2668
spec 2665 142 2960
spec 2959 17 2961
spec 2858 5 2962
mp 2754 2963 2668
imp 894 635
all 2965
all 2966
* 394 5
s 2968
= 2727 2969
imp 2970 89
all 2971
imp 2972 89
* 1 2969
+ 2974 755
= 17 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2973 2980
imp 2981 89
imp 2982 89
imp 2967 2983
imp 2984 89
imp 2985 89
imp 571 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
* 1 142
= 142 1
* 1 755
= 1559 2997
spec 66 142 2668
spec 2998 1 2999
= 1 1557
refl 1592
law 3002
subst 3001 1592 127 2668 3003
subst 2996 1592 2995 3000 3004
subst 2994 127 2995 3005 2668
mp 2719 2964 3006
mp 334 2668 3007
intro 3008
gen 3009
mp 1616 2668 3010
intro 3011
dne 3012
intro 3013
intro 3014
gen 3015
gen 3016
intro 3017
gen 3018
gen 3019
intro 3020
imp 317 2666
all 3022
all 3023
= 7 6
imp 3025 89
all 3026
imp 3027 89
= 7 183
imp 3029 89
all 3030
imp 3031 89
imp 3032 2666
spec 3023 208 2668
spec 3033 1 3034
spec 107 208 2668
mp 3028 3035 3036
gen 3037
intro 3038
all 3033
imp 3023 3040
all 3041
= 7 0
imp 3043 89
all 3044
imp 3045 89
imp 3046 2666
all 3047
ind 3023
spec 196 1 2668
imp 112 201
imp 575 3051
= 480 17
imp 3053 89
all 3054
imp 3055 89
= 480 5
imp 3057 89
all 3058
imp 3059 89
imp 123 3060
imp 3056 3061
all 3062
spec 140 208 2668
spec 3063 0 3064
spec 3052 1 3065
mp 3046 3066 2668
spec 112 1 2668
mp 112 3067 3068
mp 195 3050 3069
intro 3070
dne 3071
intro 3072
gen 3073
mp 3048 3049 3074
spec 547 1 2668
mp 260 3076 2668
= 59 2252
imp 3078 89
all 3079
imp 3080 89
imp 3081 596
all 3082
imp 3083 616
imp 3083 89
imp 3085 630
imp 3086 89
imp 3084 3087
imp 3088 89
imp 590 3089
imp 1915 3090
all 3091
all 3092
= 480 1937
imp 3094 89
all 3095
imp 3096 89
+ 1942 127
= 17 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 3097 3103
imp 3104 89
imp 3105 89
imp 3093 3106
imp 3107 89
imp 3108 89
imp 571 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 291
imp 2523 3118
all 3119
all 3120
all 3121
* 1916 901
= 184 3123
imp 3124 89
all 3125
imp 3126 89
* 2076 1066
= 59 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 596
all 3133
imp 3134 616
imp 3134 89
imp 3136 630
imp 3137 89
imp 3135 3138
imp 3139 89
imp 590 3140
imp 3127 3141
all 3142
all 3143
* 1066 755
s 3145
* 3146 5
s 3147
= 480 3148
imp 3149 89
all 3150
imp 3151 89
* 1 3148
+ 3153 127
= 17 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3152 3159
imp 3160 89
imp 3161 89
imp 3144 3162
imp 3163 89
imp 3164 89
imp 571 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 291
imp 2523 3174
all 3175
all 3176
all 3177
= 184 2529
imp 3179 89
all 3180
imp 3181 89
imp 3182 1930
all 3183
all 3184
* 901 591
s 3186
* 3187 5
s 3188
= 480 3189
imp 3190 89
all 3191
imp 3192 89
* 1 3189
+ 3194 127
= 17 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3193 3200
imp 3201 89
imp 3202 89
imp 3185 3203
imp 3204 89
imp 3205 89
imp 571 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 1059 2090
all 3217
all 3218
imp 3219 1150
imp 3220 89
imp 3221 89
imp 571 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
spec 1238 739 2668
spec 3233 739 3234
* 591 1
* 755 142
= 3236 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
= 591 208
imp 3243 89
all 3244
= 755 0
imp 3246 89
spec 213 755 2668
= 0 755
= 298 591
imp 3250 89
all 3251
imp 3252 89
= 0 1
imp 3254 89
imp 302 3255
spec 204 0 2668
spec 3256 755 3257
= 250 591
imp 3259 89
all 3260
imp 3261 89
= 298 249
imp 3263 89
all 3264
imp 3265 89
imp 254 302
imp 3266 3267
imp 123 302
imp 443 3269
all 3270
spec 140 51 2668
spec 3271 249 3272
spec 3268 755 3273
spec 117 51 2668
mp 3266 3274 3275
= 1 591
imp 260 3277
imp 1243 3278
all 3279
imp 3280 89
imp 3262 3281
mp 3262 2668 2668
intro 3283
intro 3284
mp 3282 2668 3285
intro 3286
dne 3287
mp 3262 3276 3288
mp 3253 3258 3289
refl 755
law 3291
subst 3277 755 0 2668 3292
mp 3249 3290 3293
intro 3294
mp 3247 3248 3295
= 1559 5
imp 3297 89
all 3298
imp 3299 89
* 2076 1917
= 184 3301
imp 3302 89
all 3303
imp 3304 89
* 2863 2077
= 59 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 596
all 3311
imp 3312 616
imp 3312 89
imp 3314 630
imp 3315 89
imp 3313 3316
imp 3317 89
imp 590 3318
imp 3305 3319
all 3320
all 3321
* 1099 2524
s 3323
* 3324 5
s 3325
= 2727 3326
imp 3327 89
all 3328
imp 3329 89
* 1 3326
+ 3331 755
= 17 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 3330 3337
imp 3338 89
imp 3339 89
imp 3322 3340
imp 3341 89
imp 3342 89
imp 571 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
= 2464 3326
imp 3352 89
all 3353
imp 3354 89
+ 3331 2462
= 17 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3355 3361
imp 3362 89
imp 3363 89
imp 3322 3364
imp 3365 89
imp 3366 89
imp 571 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
= 184 3306
imp 3376 89
all 3377
imp 3378 89
v n13
* 2863 2076
* 3380 3381
= 59 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 596
all 3387
imp 3388 616
imp 3388 89
imp 3390 630
imp 3391 89
imp 3389 3392
imp 3393 89
imp 590 3394
imp 3379 3395
all 3396
all 3397
* 142 755
s 3399
+ 3400 1
* 1916 2529
s 3402
* 3403 5
s 3404
= 3401 3405
imp 3406 89
all 3407
imp 3408 89
* 1 3405
+ 3410 3399
= 17 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3409 3416
imp 3417 89
imp 3418 89
imp 3398 3419
imp 3420 89
imp 3421 89
imp 571 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
= 480 3405
imp 3431 89
all 3432
imp 3433 89
+ 3410 127
= 17 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3434 3440
imp 3441 89
imp 3442 89
imp 3398 3443
imp 3444 89
imp 3445 89
imp 571 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
* 5 17
= 3455 1
imp 3454 3456
imp 3430 3457
= 184 3382
imp 3459 89
all 3460
imp 3461 89
v n14
* 3380 2863
* 3463 3464
= 59 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 596
all 3470
imp 3471 616
imp 3471 89
imp 3473 630
imp 3474 89
imp 3472 3475
imp 3476 89
imp 590 3477
imp 3462 3478
all 3479
all 3480
s 3301
* 3482 5
s 3483
= 435 3484
imp 3485 89
all 3486
imp 3487 89
* 1 3484
+ 3489 142
= 17 3490
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 3488 3495
imp 3496 89
imp 3497 89
imp 3481 3498
imp 3499 89
imp 3500 89
imp 571 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
= 480 3484
imp 3510 89
all 3511
imp 3512 89
+ 3489 127
= 17 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3513 3519
imp 3520 89
imp 3521 89
imp 3481 3522
imp 3523 89
imp 3524 89
imp 571 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 119
imp 3509 3534
all 3535
v n15
* 3463 3380
* 3537 3538
= 59 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 596
all 3544
imp 3545 616
imp 3545 89
imp 3547 630
imp 3548 89
imp 3546 3549
imp 3550 89
imp 590 3551
imp 1286 3552
all 3553
all 3554
imp 3555 1361
imp 3556 89
imp 3557 89
imp 571 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3555 1318
imp 3567 89
imp 3568 89
imp 571 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 119
imp 3566 3578
all 3579
all 3580
* 591 3237
spec 1377 3582 2668
spec 3581 3582 3583
spec 3536 64 3584
spec 3458 17 3585
= 208 591
= 184 1917
imp 3588 89
all 3589
imp 3590 89
imp 3591 2090
all 3592
all 3593
s 2524
* 3595 5
s 3596
= 435 3597
imp 3598 89
all 3599
imp 3600 89
* 1 3597
+ 3602 142
= 17 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 3601 3608
imp 3609 89
imp 3610 89
imp 3594 3611
imp 3612 89
imp 3613 89
imp 571 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
* 901 1
= 3623 2546
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
= 250 901
imp 3629 89
all 3630
imp 3631 89
= 1 901
imp 260 3633
imp 1137 3634
all 3635
imp 3636 89
imp 3632 3637
imp 3638 89
= 250 1066
imp 3640 89
all 3641
imp 3642 89
= 1 1066
imp 260 3644
imp 1290 3645
all 3646
imp 3647 89
imp 3643 3648
imp 3649 89
* 1066 1
= 3651 3186
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
= 184 2077
imp 3657 89
all 3658
imp 3659 89
= 59 3381
imp 3661 89
all 3662
imp 3663 89
imp 3664 596
all 3665
imp 3666 616
imp 3666 89
imp 3668 630
imp 3669 89
imp 3667 3670
imp 3671 89
imp 590 3672
imp 3660 3673
all 3674
all 3675
s 2529
* 3677 5
s 3678
= 2727 3679
imp 3680 89
all 3681
imp 3682 89
* 1 3679
+ 3684 755
= 17 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3683 3690
imp 3691 89
imp 3692 89
imp 3676 3693
imp 3694 89
imp 3695 89
imp 571 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
= 208 901
+ 2466 1
= 3706 3405
imp 3707 89
all 3708
imp 3709 89
+ 3410 2465
= 17 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3710 3716
imp 3717 89
imp 3718 89
imp 3398 3719
imp 3720 89
imp 3721 89
imp 571 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3705 3730
imp 3704 3731
imp 3656 3732
imp 3650 3733
= 250 1099
imp 3735 89
all 3736
imp 3737 89
= 1 1099
imp 260 3739
imp 2124 3740
all 3741
imp 3742 89
imp 3738 3743
imp 3744 89
* 1099 1
= 3746 2524
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
= 184 3381
imp 3752 89
all 3753
imp 3754 89
= 59 3464
imp 3756 89
all 3757
imp 3758 89
imp 3759 596
all 3760
imp 3761 616
imp 3761 89
imp 3763 630
imp 3764 89
imp 3762 3765
imp 3766 89
imp 590 3767
imp 3755 3768
all 3769
all 3770
s 1917
* 3772 5
s 3773
= 435 3774
imp 3775 89
all 3776
imp 3777 89
* 1 3774
+ 3779 142
= 17 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3778 3785
imp 3786 89
imp 3787 89
imp 3771 3788
imp 3789 89
imp 3790 89
imp 571 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
= 208 1066
= 2464 3484
imp 3801 89
all 3802
imp 3803 89
+ 3489 2462
= 17 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3804 3810
imp 3811 89
imp 3812 89
imp 3481 3813
imp 3814 89
imp 3815 89
imp 571 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3800 3824
imp 3799 3825
imp 3751 3826
imp 3745 3827
all 3828
= 250 1916
imp 3830 89
all 3831
imp 3832 89
= 1 1916
imp 260 3834
imp 2762 3835
all 3836
imp 3837 89
imp 3833 3838
imp 3839 89
* 1916 1
= 3841 127
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
= 208 1099
* 3463 901
= 184 3848
imp 3849 89
all 3850
imp 3851 89
* 3537 1066
= 59 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 596
all 3858
imp 3859 616
imp 3859 89
imp 3861 630
imp 3862 89
imp 3860 3863
imp 3864 89
imp 590 3865
imp 3852 3866
all 3867
all 3868
* 2863 755
s 3870
* 3871 5
s 3872
= 2464 3873
imp 3874 89
all 3875
imp 3876 89
* 1 3873
+ 3878 2462
= 17 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3877 3884
imp 3885 89
imp 3886 89
imp 3869 3887
imp 3888 89
imp 3889 89
imp 571 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3847 3898
imp 2523 3899
imp 3846 3900
imp 3840 3901
all 3902
all 3903
spec 2615 591 2668
spec 3904 3237 3905
spec 3829 5 3906
spec 3734 1 3907
mp 3639 3908 2668
mp 3628 3909 2668
mp 3622 3910 2668
refl 591
law 3912
subst 3633 591 208 2668 3913
mp 3587 3911 3914
mp 3375 3586 3915
= 2775 2969
imp 3917 89
all 3918
imp 3919 89
+ 2974 591
= 17 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3920 3926
imp 3927 89
imp 3928 89
imp 2967 3929
imp 3930 89
imp 3931 89
imp 571 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
* 2546 142
* 3186 755
= 3942 1
* 755 591
* 142 3944
* 901 2546
= 1 3946
= 3946 1
* 591 3399
* 901 3944
= 3950 1
* 142 2546
* 755 3186
= 3953 1559
* 1 901
= 3623 3955
spec 66 591 2668
spec 3956 755 3957
refl 3952
law 3959
subst 3954 2546 3944 3958 3960
* 142 591
* 3962 755
* 2454 1
* 755 3623
= 3964 3965
* 591 5
* 3967 1
* 591 59
= 3968 3969
all 3970
spec 86 142 2668
spec 3971 591 3972
spec 3966 755 3973
* 591 142
* 3975 755
* 1934 591
* 1 591
= 3977 3978
spec 3956 142 3957
refl 3976
law 3981
subst 3979 3975 3962 3980 3982
= 1 3977
* 1934 1
* 901 1559
= 3985 3986
* 1066 5
* 3988 1
* 1066 59
= 3989 3990
all 3991
spec 86 591 2668
spec 3992 142 3993
spec 3987 755 3994
subst 3984 3976 3949 3995 3982
subst 3951 3976 3963 3983 3996
subst 3951 3963 3952 3974 3997
subst 3951 3952 3945 3961 3998
= 3946 3623
= 3236 3978
spec 66 755 2668
spec 4001 142 4002
refl 3582
law 4004
subst 4000 3237 3399 4003 4005
subst 3948 3949 3945 3999 4006
subst 3947 3582 3945 4007 4005
* 3944 142
* 591 901
* 4010 755
= 4011 1
* 755 3962
* 591 2454
= 4014 1
* 3399 591
* 3944 1
* 755 3236
= 4017 4018
spec 3971 755 3972
spec 4019 591 4020
* 3237 591
* 2546 901
= 4023 3955
refl 4022
law 4025
subst 4024 3237 3399 4003 4026
= 1 4023
* 2546 1
* 591 1559
= 4029 4030
* 901 5
* 4032 1
* 901 59
= 4033 4034
all 4035
spec 86 755 2668
spec 4036 142 4037
spec 4031 591 4038
subst 4028 4022 4013 4039 4026
subst 4015 4022 4016 4027 4040
subst 4015 4016 3945 4021 4041
* 755 3975
* 591 1934
= 4044 3236
refl 4043
law 4046
subst 4045 3975 3962 3980 4047
* 4010 1
* 591 3623
= 4049 4050
spec 4036 591 4037
spec 4051 142 4052
subst 4012 4043 4013 4048 4053
subst 4012 4013 3945 4042 4054
= 3942 2997
refl 3941
law 4057
subst 4056 2546 3944 3958 4058
subst 3943 4009 3945 4055 4059
subst 3943 3945 3582 4008 4060
subst 3940 3941 3582 4061 2668
mp 3351 3916 4062
* 1 17
= 70 4064
spec 66 5 2668
spec 4065 1 4066
= 1592 17
imp 4068 89
all 4069
imp 4070 89
= 1559 127
imp 4072 89
all 4073
imp 4074 89
= 1559 163
imp 4076 89
all 4077
imp 4078 89
imp 4075 4079
= 3236 17
imp 4081 89
all 4082
imp 4083 89
= 3236 69
imp 4085 89
all 4086
imp 4087 89
imp 4084 4088
all 4089
spec 671 127 2668
spec 4090 5 4091
spec 4080 1 4092
= 2775 2729
imp 4094 89
all 4095
imp 4096 89
+ 2734 591
= 17 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4097 4103
imp 4104 89
imp 4105 89
imp 2726 4106
imp 4107 89
imp 4108 89
imp 571 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
+ 1379 1
= 4118 2777
imp 4119 89
all 4120
imp 4121 89
+ 2782 901
= 17 4123
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
imp 4122 4128
imp 4129 89
imp 4130 89
imp 2774 4131
imp 4132 89
imp 4133 89
imp 571 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
= 480 3679
imp 4143 89
all 4144
imp 4145 89
+ 3684 127
= 17 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 4146 4152
imp 4153 89
imp 4154 89
imp 3676 4155
imp 4156 89
imp 4157 89
imp 571 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 3300
imp 4142 4167
= 480 3774
imp 4169 89
all 4170
imp 4171 89
+ 3779 127
= 17 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4172 4178
imp 4179 89
imp 4180 89
imp 3771 4181
imp 4182 89
imp 4183 89
imp 571 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 291
imp 2907 4193
all 4194
* 3380 901
= 184 4196
imp 4197 89
all 4198
imp 4199 89
* 3463 1066
= 59 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 596
all 4206
imp 4207 616
imp 4207 89
imp 4209 630
imp 4210 89
imp 4208 4211
imp 4212 89
imp 590 4213
imp 4200 4214
all 4215
all 4216
* 2076 755
s 4218
* 4219 5
s 4220
= 480 4221
imp 4222 89
all 4223
imp 4224 89
* 1 4221
+ 4226 127
= 17 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4225 4232
imp 4233 89
imp 4234 89
imp 4217 4235
imp 4236 89
imp 4237 89
imp 571 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 291
imp 2523 4247
all 4248
all 4249
spec 4250 142 2668
spec 4195 127 4251
spec 4168 5 4252
mp 4117 4253 2668
mp 3622 4254 2668
mp 4071 4093 4255
subst 3300 59 64 4067 4256
subst 3300 64 17 4063 4257
mp 1617 2668 4258
intro 4259
gen 4260
mp 3245 3296 4261
intro 4262
dne 4263
mp 334 2668 4264
intro 4265
= 184 3402
imp 4267 89
all 4268
imp 4269 89
= 59 3301
imp 4271 89
all 4272
imp 4273 89
imp 4274 596
all 4275
imp 4276 616
imp 4276 89
imp 4278 630
imp 4279 89
imp 4277 4280
imp 4281 89
imp 590 4282
imp 4270 4283
all 4284
all 4285
* 1066 3186
s 4287
* 4288 5
s 4289
= 435 4290
imp 4291 89
all 4292
imp 4293 89
* 1 4290
+ 4295 142
= 17 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 4294 4301
imp 4302 89
imp 4303 89
imp 4286 4304
imp 4305 89
imp 4306 89
imp 571 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
* 1066 127
s 4316
+ 4317 1
= 4318 4290
imp 4319 89
all 4320
imp 4321 89
+ 4295 4316
= 17 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 4322 4328
imp 4329 89
imp 4330 89
imp 4286 4331
imp 4332 89
imp 4333 89
imp 571 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
* 1099 142
s 4343
+ 4344 1
= 4345 3326
imp 4346 89
all 4347
imp 4348 89
+ 3331 4343
= 17 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4349 4355
imp 4356 89
imp 4357 89
imp 3322 4358
imp 4359 89
imp 4360 89
imp 571 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
= 480 3326
imp 4370 89
all 4371
imp 4372 89
+ 3331 127
= 17 4374
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 4373 4379
imp 4380 89
imp 4381 89
imp 3322 4382
imp 4383 89
imp 4384 89
imp 571 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
= 3967 1
imp 4393 4394
imp 4369 4395
= 435 3405
imp 4397 89
all 4398
imp 4399 89
+ 3410 142
= 17 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 4400 4406
imp 4407 89
imp 4408 89
imp 3398 4409
imp 4410 89
imp 4411 89
imp 571 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 3454 119
imp 4420 4421
all 4422
imp 1286 3478
all 4424
all 4425
imp 4426 1361
imp 4427 89
imp 4428 89
imp 571 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4426 1318
imp 4438 89
imp 4439 89
imp 571 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 119
imp 4437 4449
all 4450
all 4451
* 755 1686
spec 1377 4453 2668
spec 4452 4453 4454
spec 4423 1559 4455
spec 4396 5 4456
imp 4270 1930
all 4458
all 4459
imp 4460 4331
imp 4461 89
imp 4462 89
imp 571 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 3305 2090
all 4472
all 4473
imp 4474 4382
imp 4475 89
imp 4476 89
imp 571 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 4393
imp 1059 3673
all 4487
all 4488
imp 4489 1150
imp 4490 89
imp 4491 89
imp 571 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 1059 3395
all 4501
all 4502
imp 4503 1150
imp 4504 89
imp 4505 89
imp 571 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4500 4514
all 4515
= 3623 5
imp 4517 89
all 4518
imp 4519 89
imp 1059 4214
all 4521
all 4522
imp 4523 1150
imp 4524 89
imp 4525 89
imp 571 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 1161 4534
all 4535
all 4536
imp 4520 4537
spec 2635 755 2668
spec 4538 1686 4539
mp 3241 4540 2668
spec 4516 4453 4541
spec 4486 1559 4542
* 755 1917
= 184 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 2090
all 4549
all 4550
* 127 2524
s 4552
* 4553 5
s 4554
= 2464 4555
imp 4556 89
all 4557
imp 4558 89
* 1 4555
+ 4560 2462
= 17 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4559 4566
imp 4567 89
imp 4568 89
imp 4551 4569
imp 4570 89
imp 4571 89
imp 571 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
= 480 3597
imp 4581 89
all 4582
imp 4583 89
+ 3602 127
= 17 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4584 4590
imp 4591 89
imp 4592 89
imp 3594 4593
imp 4594 89
imp 4595 89
imp 571 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
* 755 2077
= 184 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 3673
all 4610
all 4611
* 127 2529
s 4613
* 4614 5
s 4615
= 2464 4616
imp 4617 89
all 4618
imp 4619 89
* 1 4616
+ 4621 2462
= 17 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4620 4627
imp 4628 89
imp 4629 89
imp 4612 4630
imp 4631 89
imp 4632 89
imp 571 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
all 4641
imp 4604 4642
spec 2496 1686 2668
spec 4643 1 4644
mp 3214 4645 2668
spec 4580 755 4646
mp 4471 4543 4647
mp 4342 4457 4648
* 3237 127
= 3941 1
* 127 3399
= 1 3582
= 3582 1
* 755 2462
= 3949 1
* 127 3237
= 3952 1592
refl 4657
law 4659
subst 4658 3237 3399 4003 4660
* 2465 142
* 3962 1
* 142 3236
= 4663 4664
* 1557 1
* 755 59
= 4666 4667
all 4668
spec 86 127 2668
spec 4669 755 4670
spec 4665 142 4671
* 755 127
* 4673 142
= 3976 2997
spec 4001 127 4002
refl 4674
law 4677
subst 4675 4673 2465 4676 4678
= 1 3976
* 3975 1
* 591 1592
= 4681 4682
spec 4036 127 4037
spec 4683 142 4684
subst 4680 4674 4655 4685 4678
subst 4656 4674 4662 4679 4686
subst 4656 4662 4657 4672 4687
subst 4656 4657 4652 4661 4688
= 3582 3236
spec 2998 127 2999
refl 4453
law 4692
subst 4690 1686 2462 4691 4693
subst 4654 4655 4652 4689 4694
subst 4653 4453 4652 4695 4693
* 3399 127
= 4009 1
* 142 2465
= 4013 1
* 2462 755
* 3399 1
* 142 1559
= 4702 4703
spec 4669 142 4670
spec 4704 755 4705
* 1686 755
= 4022 3978
refl 4707
law 4709
subst 4708 1686 2462 4691 4710
= 1 4022
* 3237 1
* 755 1592
= 4713 4714
spec 3971 127 3972
spec 4715 755 4716
subst 4712 4707 4699 4717 4710
subst 4700 4707 4701 4711 4718
subst 4700 4701 4652 4706 4719
* 142 4673
= 4043 1559
refl 4721
law 4723
subst 4722 4673 2465 4676 4724
spec 4019 127 4020
subst 4698 4721 4699 4725 4726
subst 4698 4699 4652 4720 4727
= 3941 2995
refl 4650
law 4730
subst 4729 3237 3399 4003 4731
subst 4651 4697 4652 4728 4732
subst 4651 4652 4453 4696 4733
subst 2994 4650 4453 4734 2668
mp 4315 4649 4735
= 1 3967
spec 4001 1 4002
refl 1559
law 4739
subst 4737 1559 2997 4738 4740
= 1592 69
imp 4742 89
all 4743
imp 4744 89
imp 4071 4745
= 1559 17
imp 4747 89
all 4748
imp 4749 89
= 1559 69
imp 4751 89
all 4752
imp 4753 89
imp 4750 4754
all 4755
spec 671 17 2668
spec 4756 1 4757
spec 4746 755 4758
imp 2075 1299
all 4760
all 4761
= 2727 2095
imp 4763 89
all 4764
imp 4765 89
+ 2100 755
= 17 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
imp 4774 89
imp 4762 4775
imp 4776 89
imp 4777 89
imp 571 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4604 2856
imp 4117 4787
= 435 2777
imp 4789 89
all 4790
imp 4791 89
+ 2782 142
= 17 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4792 4798
imp 4799 89
imp 4800 89
imp 2774 4801
imp 4802 89
imp 4803 89
imp 571 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4166 291
imp 4812 4813
all 4814
* 2863 901
= 184 4816
imp 4817 89
all 4818
imp 4819 89
* 3380 1066
= 59 4821
imp 4822 89
all 4823
imp 4824 89
imp 4825 596
all 4826
imp 4827 616
imp 4827 89
imp 4829 630
imp 4830 89
imp 4828 4831
imp 4832 89
imp 590 4833
imp 4820 4834
all 4835
all 4836
* 1916 755
s 4838
* 4839 5
s 4840
= 480 4841
imp 4842 89
all 4843
imp 4844 89
* 1 4841
+ 4846 127
= 17 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 4845 4852
imp 4853 89
imp 4854 89
imp 4837 4855
imp 4856 89
imp 4857 89
imp 571 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 291
imp 2523 4867
all 4868
all 4869
spec 4870 127 2668
spec 4815 17 4871
spec 4788 1 4872
mp 4786 4873 2668
mp 3214 4874 2668
mp 338 4759 4875
subst 2856 2997 1559 4741 4876
subst 2856 1559 5 4736 4877
mp 334 2668 4878
intro 4879
mp 3242 4266 4880
intro 4881
dne 4882
mp 334 2668 4883
intro 4884
gen 4885
mp 3216 3235 4886
intro 4887
dne 4888
intro 4889
intro 4890
gen 4891
gen 4892
gen 4893
subst 2666 59 17 2668 4894
intro 4895
imp 1654 2666
spec 4897 1 2668
= 7 163
imp 4899 89
all 4900
imp 4901 89
imp 207 4902
imp 1909 4903
spec 555 5 2668
spec 4904 1 4905
mp 521 4906 2668
mp 207 4907 2668
subst 201 59 17 2668 4908
mp 806 4898 4909
mp 2666 4896 4910
intro 4911
spec 296 1 2668
spec 295 17 4913
= 64 17
spec 508 5 2668
= 1 69
refl 59
law 4918
subst 4917 59 64 4067 4919
subst 3456 59 17 2668 4920
mp 4915 4916 4921
intro 4922
mp 510 4914 4923
mp 1790 4924 2668
mp 207 4912 4925
mp 3178 2668 4926
intro 4927
gen 4928
mp 257 2668 4929
intro 4930
dne 4931
intro 4932
mp 258 2668 2668
intro 4934
intro 4935
mp 542 2668 4936
intro 4937
dne 4938
mp 258 4933 4939
intro 4940
mp 267 2668 2668
intro 4942
intro 4943
mp 542 2668 4944
intro 4945
dne 4946
mp 267 4941 4947
intro 4948
mp 543 4949 2668
mp 3122 2668 4950
intro 4951
gen 4952
mp 545 3077 4953
intro 4954
dne 4955
mp 2666 2668 4956
intro 4957
refl 1
law 4959
subst 261 1 51 2668 4960
imp 2512 1318
imp 4962 89
imp 4963 89
imp 571 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
= 480 2095
imp 4973 89
all 4974
imp 4975 89
+ 2100 127
= 17 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4976 4982
imp 4983 89
imp 4984 89
imp 4762 4985
imp 4986 89
imp 4987 89
imp 571 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 1702
imp 4786 4997
= 435 2729
imp 4999 89
all 5000
imp 5001 89
+ 2734 142
= 17 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 5002 5008
imp 5009 89
imp 5010 89
imp 2726 5011
imp 5012 89
imp 5013 89
imp 571 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
= 480 2729
imp 5023 89
all 5024
imp 5025 89
+ 2734 127
= 17 5027
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
imp 5026 5032
imp 5033 89
imp 5034 89
imp 2726 5035
imp 5036 89
imp 5037 89
imp 571 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 119
imp 5022 5047
all 5048
imp 1286 2771
all 5050
all 5051
imp 5052 1361
imp 5053 89
imp 5054 89
imp 571 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5052 1318
imp 5064 89
imp 5065 89
imp 571 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 119
imp 5063 5075
all 5076
all 5077
spec 1377 17 2668
spec 5078 17 5079
spec 5049 5 5080
spec 4998 1 5081
mp 2523 5082 2668
= 435 2969
imp 5084 89
all 5085
imp 5086 89
+ 2974 142
= 17 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5087 5093
imp 5094 89
imp 5095 89
imp 2967 5096
imp 5097 89
imp 5098 89
imp 571 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
* 51 17
spec 56 17 2668
subst 5107 5108 17 5109 2668
mp 4972 5083 5110
spec 92 5 2668
subst 338 5 1 5111 5112
intro 5113
intro 5114
gen 5115
gen 5116
gen 5117
subst 2666 51 1 4961 5118
mp 2666 2668 5119
intro 5120
mp 260 4958 5121
intro 5122
dne 5123
mp 2666 2668 5124
intro 5125
subst 261 1 0 2668 4960
spec 2660 1 2668
* 0 17
spec 49 17 2668
subst 5107 5129 0 5130 2668
mp 2659 5128 5131
subst 261 1 0 5132 4960
spec 102 5 2668
subst 338 0 1 5133 5134
intro 5135
intro 5136
gen 5137
gen 5138
gen 5139
subst 2666 0 1 5127 5140
mp 2666 2668 5141
intro 5142
mp 207 5126 5143
intro 5144
dne 5145
intro 5146
imp 136 201
imp 1116 5148
spec 3063 5 3064
spec 5149 17 5150
mp 317 5151 2668
= 480 6
imp 5153 89
all 5154
imp 5155 89
imp 5156 136
spec 247 5 2668
spec 5157 17 5158
mp 963 5159 2668
mp 766 5152 5160
mp 806 4898 5161
intro 5162
gen 5163
mp 3023 5147 5164
intro 5165
gen 5166
intro 5167
gen 5168
mp 3042 3075 5169
mp 3024 3039 5170
mp 2667 3021 5171
intro 5172
imp 2648 639
imp 5174 89
imp 5175 89
imp 571 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
= 435 558
imp 5185 89
all 5186
imp 5187 89
+ 563 142
= 17 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5188 5194
imp 5195 89
imp 5196 89
imp 2648 5197
imp 5198 89
imp 5199 89
imp 571 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 2659 119
imp 5208 5209
all 5210
imp 1286 2645
all 5212
all 5213
imp 5214 1361
imp 5215 89
imp 5216 89
imp 571 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5214 1318
imp 5226 89
imp 5227 89
imp 571 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 119
imp 5225 5237
all 5238
all 5239
spec 1377 0 2668
spec 5240 0 5241
spec 5211 1 5242
spec 5210 0 5243
mp 2659 5244 2668
spec 650 0 2668
mp 5184 5245 5246
intro 5247
gen 5248
mp 2661 5173 5249
intro 5250
imp 1169 2542
all 5252
all 5253
imp 5254 1189
imp 5255 89
imp 5256 89
imp 571 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 1200 5265
all 5266
imp 2632 5267
all 5268
= 59 2524
imp 5270 89
all 5271
imp 5272 89
imp 5273 596
all 5274
imp 5275 616
imp 5275 89
imp 5277 630
imp 5278 89
imp 5276 5279
imp 5280 89
imp 590 5281
imp 575 5282
all 5283
all 5284
imp 5285 1268
imp 5286 89
imp 5287 89
imp 571 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 1279 5296
all 5297
ind 2632
imp 575 2542
all 5300
all 5301
imp 5302 1268
imp 5303 89
imp 5304 89
imp 571 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 1255 639
imp 5314 89
imp 5315 89
imp 571 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 575 1146
all 5325
all 5326
imp 5327 639
imp 5328 89
imp 5329 89
imp 571 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5327 1268
imp 5339 89
imp 5340 89
imp 571 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 3254
imp 5338 5350
imp 575 1299
all 5352
all 5353
imp 5354 5197
imp 5355 89
imp 5356 89
imp 571 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5354 1268
imp 5366 89
imp 5367 89
imp 571 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 119
imp 5365 5377
all 5378
imp 2136 1361
imp 5380 89
imp 5381 89
imp 571 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 2147 119
imp 5390 5391
all 5392
all 5393
spec 1377 5 2668
spec 5394 0 5395
spec 5379 0 5396
spec 5351 1 5397
spec 650 5 2668
mp 5324 5398 5399
mp 1279 5400 2668
spec 650 69 2668
subst 5313 0 1 5401 5402
intro 5403
gen 5404
mp 5298 5299 5405
imp 1329 89
all 5407
imp 1059 2133
all 5409
all 5410
imp 5411 1150
imp 5412 89
imp 5413 89
imp 571 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
spec 1238 17 2668
spec 5425 5 5426
imp 1383 1930
all 5428
all 5429
= 435 1389
imp 5431 89
all 5432
imp 5433 89
+ 1394 142
= 17 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5434 5440
imp 5441 89
imp 5442 89
imp 5430 5443
imp 5444 89
imp 5445 89
imp 571 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 1286 1930
all 5455
all 5456
imp 5457 1318
imp 5458 89
imp 5459 89
imp 571 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 2186 2303
imp 5469 89
imp 5470 89
imp 571 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 1386 5443
imp 5480 89
imp 5481 89
imp 571 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 2150 2109
imp 5491 89
imp 5492 89
imp 571 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 759 259
imp 595 5502
all 5503
imp 5504 1415
imp 5504 89
imp 5506 261
imp 5507 89
imp 5505 5508
imp 5509 89
imp 2314 5510
imp 5501 5511
imp 2723 2771
all 5513
all 5514
imp 5515 5011
imp 5516 89
imp 5517 89
imp 571 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
= 184 2880
imp 5527 89
all 5528
imp 5529 89
imp 5530 2771
all 5531
all 5532
s 1379
* 5534 5
s 5535
= 480 5536
imp 5537 89
all 5538
imp 5539 89
* 1 5536
+ 5541 127
= 17 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5540 5547
imp 5548 89
imp 5549 89
imp 5533 5550
imp 5551 89
imp 5552 89
imp 571 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 595 259
imp 1243 5562
all 5563
imp 5564 1415
imp 5564 89
imp 5566 261
imp 5567 89
imp 5565 5568
imp 5569 89
imp 5561 5570
imp 5526 5571
all 5572
imp 1286 2876
all 5574
all 5575
imp 5576 1361
imp 5577 89
imp 5578 89
imp 571 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 1383 2876
all 5588
all 5589
imp 5590 1403
imp 5591 89
imp 5592 89
imp 571 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 1137 1330
all 5602
imp 5603 1415
imp 5603 89
imp 5605 261
imp 5606 89
imp 5604 5607
imp 5608 89
imp 5601 5609
imp 5587 5610
all 5611
all 5612
spec 1425 127 2668
spec 5613 17 5614
spec 5573 1 5615
spec 5512 5 5616
mp 1329 5617 2668
mp 5490 5618 2668
mp 1335 2668 2668
intro 5620
intro 5621
mp 1337 5619 5622
intro 5623
dne 5624
mp 1334 5625 2668
refl 5
law 5627
subst 515 5 1 5626 5628
= 59 2546
imp 5630 89
all 5631
imp 5632 89
imp 5633 1330
all 5634
imp 5635 89
imp 2093 4985
imp 5637 89
imp 5638 89
imp 571 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
= 59 3186
imp 5648 89
all 5649
imp 5650 89
imp 5651 5502
all 5652
imp 5653 89
imp 5654 5479
imp 5647 5655
imp 1169 3673
all 5657
all 5658
imp 5659 1189
imp 5660 89
imp 5661 89
imp 571 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5277 5670
imp 4500 5671
all 5672
spec 1204 1686 2668
spec 5673 17 5674
spec 5656 1 5675
mp 5468 5676 2668
= 1592 3237
imp 5678 89
all 5679
imp 5680 89
= 1559 2546
imp 5682 89
all 5683
imp 5684 89
imp 5651 1427
all 5686
imp 595 1427
all 5688
imp 5687 5689
imp 5685 5690
imp 1243 1427
all 5692
imp 1429 5693
imp 4084 5694
all 5695
spec 1435 127 2668
spec 5696 1686 5697
spec 5691 17 5698
= 2462 1686
spec 5679 142 2668
= 1 3237
refl 1686
law 5703
subst 5702 1686 2462 4691 5704
mp 5700 5701 5705
intro 5706
mp 5681 5699 5707
mp 5635 5708 2668
mp 1332 2668 5709
intro 5710
mp 5636 5677 5711
subst 5479 1 5 5629 5712
mp 5454 2668 5713
intro 5714
mp 1333 2668 2668
intro 5716
intro 5717
mp 1337 5619 5718
intro 5719
dne 5720
mp 1332 5721 2668
subst 515 5 208 5722 5628
= 400 2189
imp 5724 89
all 5725
imp 5726 89
+ 2194 394
= 17 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 5727 5733
imp 5734 89
imp 5735 89
imp 2186 5736
imp 5737 89
imp 5738 89
imp 571 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5653 5747
imp 5647 5748
imp 5659 1218
imp 5750 89
imp 5751 89
imp 571 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5275 5760
imp 4500 5761
all 5762
spec 1233 1686 2668
spec 5763 17 5764
spec 5749 1 5765
mp 5468 5766 2668
imp 595 1330
all 5768
imp 5769 1334
imp 5770 89
imp 5635 5771
imp 5771 5635
imp 5773 89
imp 5772 5774
imp 5689 89
imp 5693 5776
imp 5777 89
imp 5687 5778
imp 5778 5687
imp 5780 89
imp 5779 5781
imp 5782 89
= 59 4316
imp 5784 89
all 5785
imp 5786 89
imp 5787 1427
all 5788
imp 1137 1427
all 5790
imp 5791 1889
imp 5792 89
imp 5789 5793
imp 5793 5789
imp 5795 89
imp 5794 5796
imp 5797 89
all 5798
spec 1898 142 2668
spec 5799 127 5800
spec 5783 17 5801
mp 5773 2668 2668
intro 5803
intro 5804
mp 5775 5802 5805
intro 5806
dne 5807
= 1559 142
imp 5809 89
all 5810
imp 5811 89
= 3236 755
imp 5813 89
all 5814
imp 5815 89
imp 5689 5693
imp 5816 5817
= 3623 17
imp 5819 89
all 5820
imp 5821 89
imp 1429 5791
imp 5822 5823
all 5824
spec 1435 142 2668
spec 5825 127 5826
spec 5818 17 5827
mp 5812 5828 2668
mp 1332 5829 2668
mp 5769 2668 5830
mp 1332 5831 2668
intro 5832
mp 5771 5808 5833
mp 5635 5767 5834
subst 5479 208 5 5723 5835
mp 5454 2668 5836
intro 5837
mp 1334 5715 5838
intro 5839
dne 5840
intro 5841
imp 2150 4985
imp 5843 89
imp 5844 89
imp 571 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 5647
spec 5854 1 2668
mp 1329 5855 2668
mp 5468 5842 5856
mp 5454 2668 5857
intro 5858
gen 5859
mp 5408 5427 5860
intro 5861
dne 5862
intro 5863
gen 5864
intro 5865
gen 5866
mp 5269 5406 5867
intro 5868
gen 5869
gen 5870
mp 2636 5251 5871
intro 5872
= 3401 3189
imp 5874 89
all 5875
imp 5876 89
+ 3194 3399
= 17 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 5877 5883
imp 5884 89
imp 5885 89
imp 3185 5886
imp 5887 89
imp 5888 89
imp 571 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
+ 3455 17
= 42 5898
+ 1823 1
= 8 5900
= 5 1823
imp 5901 5902
spec 40 1 2668
spec 39 3455 5904
spec 5903 17 5905
+ 5 127
= 5907 1
* 1 127
+ 1823 127
= 5909 5910
= 1 755
= 1 183
refl 6
law 5914
subst 5913 6 142 2668 5915
refl 142
law 5917
subst 5912 142 6 5916 5918
= 576 1
+ 51 5
* 5921 17
+ 51 17
* 5923 127
= 5924 1
+ 17 3455
+ 1 127
= 128 5927
spec 15 17 2668
spec 5928 3455 5929
+ 5108 3455
* 51 127
+ 5932 1823
+ 1 1823
= 5933 5934
refl 5931
law 5936
subst 5935 5108 17 5109 5937
* 5923 1
+ 55 70
= 5939 5940
* 5921 1
+ 55 59
= 5942 5943
all 5944
spec 80 51 2668
spec 5945 5 5946
spec 5941 17 5947
subst 5925 5931 5926 5938 5948
subst 5925 5926 5898 5930 5949
= 576 5909
= 183 1
+ 5 51
= 25 42
spec 15 5 2668
spec 5954 51 5955
+ 17 51
= 1 5957
= 5957 1
+ 5 0
s 5960
+ 17 0
s 5962
= 5963 208
add0 5
law 5965
refl 5961
law 5967
subst 5964 5960 5 5966 5968
addS 5 0
law 5970
subst 5959 5961 6 5969 5971
refl 5953
law 5973
subst 5958 5953 6 5972 5974
subst 5952 5953 5921 5956 5975
* 6 17
refl 5977
law 5978
subst 5951 6 5921 5976 5979
subst 5920 5922 5898 5950 5980
subst 5911 6 142 5919 5981
imp 5812 89
= 250 755
imp 5984 89
all 5985
imp 5986 89
imp 260 5912
imp 595 5988
all 5989
imp 5990 89
imp 5987 5991
imp 5992 89
imp 3282 89
imp 5816 89
= 5927 4673
imp 4604 5996
imp 4117 5997
imp 5995 5998
imp 5994 5999
= 3623 591
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
= 13 3967
imp 4166 6006
imp 4812 6007
imp 6005 6008
imp 3639 6009
all 6010
= 3651 127
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
= 13 4032
imp 4866 6017
imp 2523 6018
imp 6016 6019
imp 3650 6020
all 6021
all 6022
spec 2582 142 2668
spec 6023 127 6024
spec 6011 17 6025
spec 6000 1 6026
mp 5993 6027 2668
mp 5983 6028 2668
mp 4786 6029 2668
mp 3214 6030 2668
subst 5908 161 5898 5982 6031
mp 5899 5906 6032
subst 4604 1 3455 6033 2668
mp 5897 2668 6034
intro 6035
gen 6036
mp 3216 3235 6037
intro 6038
dne 6039
intro 6040
intro 6041
intro 6042
intro 6043
gen 6044
gen 6045
gen 6046
gen 6047
mp 2616 5873 6048
intro 6049
imp 2528 1146
all 6051
all 6052
s 3975
+ 6054 1
= 6055 2549
imp 6056 89
all 6057
imp 6058 89
+ 2554 3975
= 17 6060
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 6059 6065
imp 6066 89
imp 6067 89
imp 6053 6068
imp 6069 89
imp 6070 89
imp 571 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
+ 127 142
s 6080
+ 6081 1
= 6082 2549
imp 6083 89
all 6084
imp 6085 89
+ 2554 6080
= 17 6087
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 6086 6092
imp 6093 89
imp 6094 89
imp 6053 6095
imp 6096 89
imp 6097 89
imp 571 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 3182 1299
all 6107
all 6108
+ 142 755
s 6110
+ 6111 1
= 6112 3189
imp 6113 89
all 6114
imp 6115 89
+ 3194 6110
= 17 6117
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 6116 6122
imp 6123 89
imp 6124 89
imp 6109 6125
imp 6126 89
imp 6127 89
imp 571 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6109 3203
imp 6137 89
imp 6138 89
imp 571 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
+ 5 17
= 6148 1
imp 6147 6149
imp 6136 6150
imp 3591 2133
all 6152
all 6153
imp 6154 3611
imp 6155 89
imp 6156 89
imp 571 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6154 4593
imp 6166 89
imp 6167 89
imp 571 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 119
imp 6165 6177
all 6178
spec 5078 739 5079
spec 6179 13 6180
spec 6151 163 6181
= 435 3189
imp 6183 89
all 6184
imp 6185 89
+ 3194 142
= 17 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6186 6192
imp 6193 89
imp 6194 89
imp 3185 6195
imp 6196 89
imp 6197 89
imp 571 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
= 1968 3189
imp 6207 89
all 6208
imp 6209 89
+ 3194 1966
= 17 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 6210 6216
imp 6217 89
imp 6218 89
imp 6109 6219
imp 6220 89
imp 6221 89
imp 571 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 4996 6230
imp 6206 6231
= 1968 3597
imp 6233 89
all 6234
imp 6235 89
+ 3602 1966
= 17 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6236 6242
imp 6243 89
imp 6244 89
imp 6154 6245
imp 6246 89
imp 6247 89
imp 571 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 5046 6256
imp 3622 6257
all 6258
* 2076 901
= 184 6260
imp 6261 89
all 6262
imp 6263 89
imp 6264 3673
all 6265
all 6266
* 1099 755
s 6268
* 6269 5
s 6270
= 435 6271
imp 6272 89
all 6273
imp 6274 89
* 1 6271
+ 6276 142
= 17 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6275 6282
imp 6283 89
imp 6284 89
imp 6267 6285
imp 6286 89
imp 6287 89
imp 571 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6264 2771
all 6297
all 6298
= 1968 6271
imp 6300 89
all 6301
imp 6302 89
+ 6276 1966
= 17 6304
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
imp 6303 6309
imp 6310 89
imp 6311 89
imp 6299 6312
imp 6313 89
imp 6314 89
imp 571 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 5074 6323
imp 6296 6324
all 6325
all 6326
imp 3300 89
* 3380 1099
= 59 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 596
all 6334
imp 6335 616
imp 6335 89
imp 6337 630
imp 6338 89
imp 6336 6339
imp 6340 89
imp 590 6341
imp 4820 6342
all 6343
all 6344
= 435 4841
imp 6346 89
all 6347
imp 6348 89
+ 4846 142
= 17 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6349 6355
imp 6356 89
imp 6357 89
imp 6345 6358
imp 6359 89
imp 6360 89
imp 571 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 4820 1299
all 6370
all 6371
= 1968 4841
imp 6373 89
all 6374
imp 6375 89
+ 4846 1966
= 17 6377
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
imp 6376 6382
imp 6383 89
imp 6384 89
imp 6372 6385
imp 6386 89
imp 6387 89
imp 571 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 1329 6396
imp 6369 6397
all 6398
all 6399
all 6400
imp 6328 6401
imp 5993 6402
spec 2358 127 2668
spec 6403 17 6404
mp 2508 6405 2668
mp 2509 6406 2668
spec 6327 17 6407
spec 6259 1 6408
spec 6232 5 6409
mp 2574 6410 2668
mp 2523 6411 2668
mp 6106 6182 6412
* 755 1066
= 184 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 1299
all 6419
all 6420
* 127 591
s 6422
* 6423 5
s 6424
= 3706 6425
imp 6426 89
all 6427
imp 6428 89
* 1 6425
+ 6430 2465
= 17 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6429 6436
imp 6437 89
imp 6438 89
imp 6421 6439
imp 6440 89
imp 6441 89
imp 571 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 2673 2133
all 6451
all 6452
= 2464 2694
imp 6454 89
all 6455
imp 6456 89
+ 2699 2462
= 17 6458
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 6457 6463
imp 6464 89
imp 6465 89
imp 6453 6466
imp 6467 89
imp 6468 89
imp 571 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
all 6477
imp 4996 6478
spec 2496 17 2668
spec 6479 5 6480
mp 2523 6481 2668
spec 6450 127 6482
mp 6079 6413 6483
intro 6484
intro 6485
intro 6486
intro 6487
gen 6488
gen 6489
gen 6490
gen 6491
mp 2583 6050 6492
intro 6493
* 940 901
= 184 6495
imp 6496 89
all 6497
imp 6498 89
imp 6499 1146
all 6500
all 6501
+ 811 1
* 771 5
s 6504
= 6503 6505
imp 6506 89
all 6507
imp 6508 89
* 1 6505
+ 6510 810
= 17 6511
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 6509 6516
imp 6517 89
imp 6518 89
imp 6502 6519
imp 6520 89
imp 6521 89
imp 571 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 2493 6530
all 6531
* 0 591
= 184 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 1252
all 6538
all 6539
* 0 127
s 6541
+ 6542 1
* 0 142
s 6544
* 6545 5
s 6546
= 6543 6547
imp 6548 89
all 6549
imp 6550 89
* 1 6547
+ 6552 6541
= 17 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 6551 6558
imp 6559 89
imp 6560 89
imp 6540 6561
imp 6562 89
imp 6563 89
imp 571 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
ind 2493
imp 894 1146
all 6574
all 6575
+ 6545 1
= 6577 2969
imp 6578 89
all 6579
imp 6580 89
+ 2974 6544
= 17 6582
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 6581 6587
imp 6588 89
imp 6589 89
imp 6576 6590
imp 6591 89
imp 6592 89
imp 571 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
* 0 5
= 1 5129
spec 49 5 2668
refl 6602
law 6605
subst 6603 6602 0 6604 6606
= 1 6602
spec 49 1 2668
refl 48
law 6610
subst 6608 48 0 6609 6611
subst 5349 0 48 6612 5399
subst 6601 0 6602 6607 6613
mp 6572 6573 6614
imp 894 1299
all 6616
all 6617
* 434 755
s 6619
+ 6620 1
= 6621 2969
imp 6622 89
all 6623
imp 6624 89
+ 2974 6619
= 17 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6625 6631
imp 6632 89
imp 6633 89
imp 6618 6634
imp 6635 89
imp 6636 89
imp 571 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
+ 17 4064
* 208 17
* 5 127
+ 127 6648
= 6649 1
+ 4064 17
* 6 127
= 1 6652
= 6652 1
* 298 17
* 5921 127
= 6656 1
spec 5928 4064 5929
+ 5108 4064
+ 5932 6648
+ 1 6648
= 6660 6661
refl 6659
law 6663
subst 6662 5108 17 5109 6664
spec 5945 1 5946
spec 5944 17 6666
subst 6657 6659 6646 6665 6667
subst 6657 6646 6651 6658 6668
= 6652 5909
= 6 1
+ 1 51
spec 15 1 2668
spec 14 51 6673
= 1 5953
= 5953 1
+ 1 0
s 6677
= 5961 208
add0 1
law 6680
refl 6678
law 6682
subst 6679 6677 1 6681 6683
addS 1 0
law 6685
subst 6676 6678 208 6684 6686
refl 6672
law 6688
subst 6675 6672 208 6687 6689
subst 6671 6672 298 6674 6690
refl 6647
law 6692
subst 6670 208 298 6691 6693
subst 6654 6655 6651 6669 6694
subst 6653 6647 6651 6695 6693
subst 6650 6651 6647 6696 6658
* 591 1066
+ 1066 6698
= 184 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 1299
all 6704
all 6705
+ 591 3962
s 6707
* 6708 5
s 6709
= 480 6710
imp 6711 89
all 6712
imp 6713 89
* 1 6710
+ 6715 127
= 17 6716
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 6714 6721
imp 6722 89
imp 6723 89
imp 6706 6724
imp 6725 89
imp 6726 89
imp 571 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
+ 5 64
* 208 5
= 5926 1
+ 64 5
= 1 5977
= 5977 1
* 298 5
= 5922 1
spec 5954 64 5955
+ 557 64
+ 1 3455
= 5931 6746
spec 56 5 2668
refl 6745
law 6749
subst 6747 557 5 6748 6750
spec 5944 5 6666
subst 6743 6745 6736 6751 6752
subst 6743 6736 6739 6744 6753
= 5977 4064
refl 6737
law 6756
subst 6755 208 298 6691 6757
subst 6741 6742 6739 6754 6758
subst 6740 6737 6739 6759 6757
subst 6738 6739 6737 6760 6744
= 184 6698
imp 6762 89
all 6763
imp 6764 89
imp 6765 1299
all 6766
all 6767
s 3962
* 6769 5
s 6770
= 480 6771
imp 6772 89
all 6773
imp 6774 89
* 1 6771
+ 6776 127
= 17 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 6775 6782
imp 6783 89
imp 6784 89
imp 6768 6785
imp 6786 89
imp 6787 89
imp 571 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
= 2418 6710
imp 6797 89
all 6798
imp 6799 89
+ 6715 2416
= 17 6801
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 6800 6806
imp 6807 89
imp 6808 89
imp 6706 6809
imp 6810 89
imp 6811 89
imp 571 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6796 6820
+ 1099 591
= 184 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 2133
all 6827
all 6828
+ 591 127
s 6830
+ 6831 1
+ 901 142
s 6833
* 6834 5
s 6835
= 6832 6836
imp 6837 89
all 6838
imp 6839 89
* 1 6836
+ 6841 6830
= 17 6842
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 6840 6847
imp 6848 89
imp 6849 89
imp 6829 6850
imp 6851 89
imp 6852 89
imp 571 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 5422 6861
all 6862
imp 1059 2771
all 6864
all 6865
imp 6866 1150
imp 6867 89
imp 6868 89
imp 571 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
+ 1916 591
= 184 6878
imp 6879 89
all 6880
imp 6881 89
imp 6882 2771
all 6883
all 6884
+ 1066 142
s 6886
* 6887 5
s 6888
= 2418 6889
imp 6890 89
all 6891
imp 6892 89
* 1 6889
+ 6894 2416
= 17 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6893 6900
imp 6901 89
imp 6902 89
imp 6885 6903
imp 6904 89
imp 6905 89
imp 571 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6877 6914
all 6915
all 6916
imp 4996 6917
spec 2452 17 2668
spec 6918 5 6919
mp 2523 6920 2668
spec 6863 4064 6921
spec 6821 64 6922
mp 2493 6923 2668
subst 6735 6736 6737 6761 6924
subst 6645 6646 6647 6697 6925
intro 6926
gen 6927
mp 6532 6615 6928
intro 6929
gen 6930
gen 6931
mp 2497 6494 6932
intro 6933
imp 1169 1299
all 6935
all 6936
imp 6937 1189
imp 6938 89
imp 6939 89
imp 571 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
+ 1066 1165
= 184 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 1299
all 6954
all 6955
+ 591 434
s 6957
* 6958 5
s 6959
= 2418 6960
imp 6961 89
all 6962
imp 6963 89
* 1 6960
+ 6965 2416
= 17 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 6964 6971
imp 6972 89
imp 6973 89
imp 6956 6974
imp 6975 89
imp 6976 89
imp 571 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6948 6985
all 6986
imp 2449 6987
all 6988
+ 901 0
= 184 6990
imp 6991 89
all 6992
imp 6993 89
imp 6994 1146
all 6995
all 6996
+ 755 0
s 6998
* 6999 5
s 7000
= 1968 7001
imp 7002 89
all 7003
imp 7004 89
* 1 7001
+ 7006 1966
= 17 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7005 7012
imp 7013 89
imp 7014 89
imp 6997 7015
imp 7016 89
imp 7017 89
imp 571 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 5349 7026
all 7027
ind 2449
+ 1066 0
= 184 7030
imp 7031 89
all 7032
imp 7033 89
imp 7034 1299
all 7035
all 7036
+ 591 0
s 7038
* 7039 5
s 7040
= 2418 7041
imp 7042 89
all 7043
imp 7044 89
* 1 7041
+ 7046 2416
= 17 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7045 7052
imp 7053 89
imp 7054 89
imp 7037 7055
imp 7056 89
imp 7057 89
imp 571 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 5354 639
imp 7067 89
imp 7068 89
imp 571 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 5376 3254
imp 7077 7078
imp 575 2133
all 7080
all 7081
imp 7082 5197
imp 7083 89
imp 7084 89
imp 571 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7082 1268
imp 7094 89
imp 7095 89
imp 571 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 7104 119
imp 7093 7105
all 7106
spec 5078 0 5079
spec 7107 0 7108
spec 7079 1 7109
spec 650 17 2668
mp 5338 7110 7111
mp 5349 7112 2668
+ 6999 1
= 7114 2969
imp 7115 89
all 7116
imp 7117 89
+ 2974 6998
= 17 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 7118 7124
imp 7125 89
imp 7126 89
imp 6618 7127
imp 7128 89
imp 7129 89
imp 571 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
+ 127 0
= 1 7139
add0 17
law 7141
refl 5962
law 7143
subst 7140 5962 17 7142 7144
= 1 5962
refl 5960
law 7147
subst 7146 5960 5 5966 7148
subst 4996 5 5960 7149 2668
subst 7138 17 5962 7145 7150
subst 7066 0 1 7113 7151
intro 7152
gen 7153
mp 7028 7029 7154
imp 2147 89
all 7156
imp 6877 89
all 7158
imp 7159 89
spec 1238 127 2668
spec 7160 5 7161
+ 1099 1379
= 184 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 2133
all 7168
all 7169
+ 2420 1
+ 901 940
s 7172
* 7173 5
s 7174
= 7171 7175
imp 7176 89
all 7177
imp 7178 89
* 1 7175
+ 7180 2419
= 17 7181
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 7179 7186
imp 7187 89
imp 7188 89
imp 7170 7189
imp 7190 89
imp 7191 89
imp 571 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
+ 1099 901
= 184 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 2133
all 7206
all 7207
+ 901 755
s 7209
* 7210 5
s 7211
= 6832 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 6830
= 17 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
imp 7225 89
imp 7208 7226
imp 7227 89
imp 7228 89
imp 571 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 5769 89
+ 1916 2179
= 184 7239
imp 7240 89
all 7241
imp 7242 89
imp 7243 2771
all 7244
all 7245
+ 901 127
s 7247
+ 7248 1
s 6949
* 7250 5
s 7251
= 7249 7252
imp 7253 89
all 7254
imp 7255 89
* 1 7252
+ 7257 7247
= 17 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
imp 7256 7263
imp 7264 89
imp 7265 89
imp 7246 7266
imp 7267 89
imp 7268 89
imp 571 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 5769 209
imp 7238 119
imp 7279 89
imp 7278 7280
imp 1383 2133
all 7282
all 7283
imp 7284 5443
imp 7285 89
imp 7286 89
imp 571 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 2075 2771
all 7296
all 7297
imp 7298 2109
imp 7299 89
imp 7300 89
imp 571 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 2183 2771
all 7310
all 7311
imp 7312 2303
imp 7313 89
imp 7314 89
imp 571 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 1243 5502
all 7324
imp 7325 1415
imp 7325 89
imp 7327 261
imp 7328 89
imp 7326 7329
imp 7330 89
imp 7323 7331
imp 7309 7332
imp 2723 2876
all 7334
all 7335
imp 7336 5011
imp 7337 89
imp 7338 89
imp 571 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 5530 2876
all 7348
all 7349
imp 7350 5550
imp 7351 89
imp 7352 89
imp 571 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 1137 5562
all 7362
imp 7363 1415
imp 7363 89
imp 7365 261
imp 7366 89
imp 7364 7367
imp 7368 89
imp 7361 7369
imp 7347 7370
all 7371
= 59 3380
imp 7373 89
all 7374
imp 7375 89
imp 7376 596
all 7377
imp 7378 616
imp 7378 89
imp 7380 630
imp 7381 89
imp 7379 7382
imp 7383 89
imp 590 7384
imp 1286 7385
all 7386
all 7387
imp 7388 1361
imp 7389 89
imp 7390 89
imp 571 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 1383 7385
all 7400
all 7401
imp 7402 1403
imp 7403 89
imp 7404 89
imp 571 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 1290 1330
all 7414
imp 7415 1415
imp 7415 89
imp 7417 261
imp 7418 89
imp 7416 7419
imp 7420 89
imp 7413 7421
imp 7399 7422
all 7423
all 7424
spec 1425 142 2668
spec 7425 17 7426
spec 7372 1 7427
spec 7333 5 7428
mp 2147 7429 2668
mp 7295 7430 2668
mp 7279 2668 2668
intro 7432
intro 7433
mp 7281 7431 7434
intro 7435
dne 7436
mp 7238 7437 2668
subst 515 5 1 7438 5628
imp 894 2771
all 7440
all 7441
+ 6834 1
= 7443 2969
imp 7444 89
all 7445
imp 7446 89
+ 2974 6833
= 17 7448
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 7447 7453
imp 7454 89
imp 7455 89
imp 7442 7456
imp 7457 89
imp 7458 89
imp 571 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
s 148
+ 142 183
= 2417 1
+ 17 142
+ 51 7471
+ 755 394
= 1 7473
= 7473 1
+ 142 5923
+ 51 127
+ 755 7477
= 7478 1
+ 51 148
+ 51 2416
= 7481 298
+ 755 1
+ 1 755
= 7483 7484
spec 15 142 2668
spec 7485 17 7486
refl 7480
law 7488
subst 7482 148 7471 7487 7489
+ 755 298
+ 51 7483
= 7491 7492
+ 591 8
+ 591 1
+ 5 7495
= 7494 7496
all 7497
spec 34 142 2668
spec 7498 51 7499
spec 7493 17 7500
subst 7479 7480 7472 7490 7501
= 7473 7483
= 394 1
spec 5928 51 5929
+ 127 51
= 1 7506
= 7506 1
s 7139
= 7509 208
refl 5963
law 7511
subst 7510 5962 17 7142 7512
addS 17 0
law 7514
subst 7508 5963 183 7513 7515
refl 5957
law 7517
subst 7507 5957 183 7516 7518
subst 7504 5957 5923 7505 7519
refl 7469
law 7521
subst 7503 183 5923 7520 7522
subst 7475 7476 7472 7502 7523
subst 7474 7469 7472 7524 7522
+ 7471 51
+ 127 755
+ 7527 51
= 7528 1
+ 51 142
+ 17 7530
+ 127 298
+ 51 128
= 7532 7533
+ 142 8
+ 5 143
= 7535 7536
all 7537
spec 34 17 2668
spec 7538 51 7539
spec 7534 142 7540
+ 142 51
+ 17 7542
+ 755 51
+ 127 7544
= 7545 128
spec 7485 51 7486
refl 7543
law 7548
subst 7546 7542 7530 7547 7549
+ 7527 1
+ 127 7483
= 7551 7552
+ 142 5
+ 7554 1
= 7555 7535
all 7556
spec 23 17 2668
spec 7557 142 7558
spec 7553 51 7559
subst 7529 7543 7531 7550 7560
subst 7529 7531 7472 7541 7561
s 7471
= 1 7528
+ 7471 0
s 7565
+ 7527 0
s 7567
= 7568 208
add0 7471
law 7570
refl 7566
law 7572
subst 7569 7565 7471 7571 7573
addS 7471 0
law 7575
subst 7529 7566 7563 7574 7576
refl 7526
law 7578
subst 7564 7526 7563 7577 7579
= 2417 208
refl 7468
law 7582
subst 7581 148 7471 7487 7583
subst 7470 7563 7526 7580 7584
subst 7470 7526 7472 7562 7585
subst 7470 7472 7469 7525 7586
+ 1916 1066
s 7588
= 184 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 2771
all 7594
all 7595
s 2408
s 7597
* 7598 5
s 7599
= 480 7600
imp 7601 89
all 7602
imp 7603 89
* 1 7600
+ 7605 127
= 17 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7604 7611
imp 7612 89
imp 7613 89
imp 7596 7614
imp 7615 89
imp 7616 89
imp 571 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
refl 128
law 7626
= 59 2419
imp 7628 89
all 7629
imp 7630 89
imp 7631 259
imp 595 7632
all 7633
imp 7634 89
= 184 7588
imp 7636 89
all 7637
imp 7638 89
imp 7639 2771
all 7640
all 7641
* 7597 5
s 7643
= 480 7644
imp 7645 89
all 7646
imp 7647 89
* 1 7644
+ 7649 127
= 17 7650
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 7648 7655
imp 7656 89
imp 7657 89
imp 7642 7658
imp 7659 89
imp 7660 89
imp 571 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
= 59 7209
imp 7670 89
all 7671
imp 7672 89
imp 7673 259
imp 1243 7674
all 7675
imp 7676 89
imp 7677 7625
imp 7669 7678
imp 1059 2876
all 7680
all 7681
imp 7682 1150
imp 7683 89
imp 7684 89
imp 571 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 1169 2876
all 7694
all 7695
imp 7696 1189
imp 7697 89
imp 7698 89
imp 571 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 1141 7707
imp 7693 7708
all 7709
spec 1204 142 2668
spec 7710 148 7711
spec 7679 128 7712
mp 7237 7713 2668
imp 7634 5769
imp 5769 7634
imp 7716 89
imp 7715 7717
+ 901 17
= 59 7719
imp 7720 89
all 7721
imp 7722 89
imp 7723 259
imp 1243 7724
all 7725
imp 7726 5693
imp 5693 7726
imp 7728 89
imp 7727 7729
imp 7730 89
spec 2378 142 2668
spec 7731 17 7732
mp 7715 2668 2668
intro 7734
intro 7735
mp 7718 7733 7736
intro 7737
dne 7738
mp 7634 7739 2668
mp 5769 2668 7740
intro 7741
mp 7635 7714 7742
subst 7625 128 128 7627 7743
subst 7467 7468 7469 7587 7744
subst 7277 1 5 7439 7745
mp 7200 2668 7746
intro 7747
mp 7278 2668 2668
intro 7749
intro 7750
mp 7281 7431 7751
intro 7752
dne 7753
mp 5769 7754 2668
subst 515 5 208 7755 5628
+ 901 434
s 7757
+ 7758 1
= 7759 2969
imp 7760 89
all 7761
imp 7762 89
+ 2974 7757
= 17 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7763 7769
imp 7770 89
imp 7771 89
imp 7442 7772
imp 7773 89
imp 7774 89
imp 571 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
s 128
+ 127 208
s 7554
= 7786 1
+ 51 5927
+ 142 6
= 1 7789
= 7789 1
+ 142 5921
= 7792 1
+ 51 7554
= 7794 298
+ 1 142
= 143 7796
spec 15 127 2668
spec 7797 1 7798
refl 7533
law 7800
subst 7795 128 5927 7799 7801
+ 142 298
+ 51 143
= 7803 7804
+ 755 8
+ 5 7483
= 7806 7807
all 7808
spec 34 127 2668
spec 7809 51 7810
spec 7805 1 7811
subst 7793 7533 7788 7802 7812
= 7789 143
refl 7785
law 7815
subst 7814 208 298 6691 7816
subst 7791 7532 7788 7813 7817
subst 7790 7785 7788 7818 7816
+ 5927 51
+ 5 142
+ 7821 51
= 7822 1
+ 1 7477
+ 5 298
+ 51 8
= 7825 7826
spec 34 1 2668
spec 33 51 7828
spec 7827 127 7829
+ 1 7506
+ 5 7542
= 7832 8
spec 7797 51 7798
refl 7831
law 7835
subst 7833 7506 7477 7834 7836
+ 7821 1
= 7838 7536
spec 23 1 2668
spec 22 127 7840
spec 7839 51 7841
subst 7823 7831 7824 7837 7842
subst 7823 7824 7788 7830 7843
s 5927
= 1 7822
+ 5927 0
s 7847
+ 7821 0
s 7849
= 7850 208
add0 5927
law 7852
refl 7848
law 7854
subst 7851 7847 5927 7853 7855
addS 5927 0
law 7857
subst 7823 7848 7845 7856 7858
refl 7820
law 7860
subst 7846 7820 7845 7859 7861
= 7786 208
refl 7784
law 7864
subst 7863 128 5927 7799 7865
subst 7787 7845 7820 7862 7866
subst 7787 7820 7788 7844 7867
subst 7787 7788 7785 7819 7868
= 400 7600
imp 7870 89
all 7871
imp 7872 89
+ 7605 394
= 17 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7873 7879
imp 7880 89
imp 7881 89
imp 7596 7882
imp 7883 89
imp 7884 89
imp 571 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7676 7893
imp 7669 7894
imp 7696 1218
imp 7896 89
imp 7897 89
imp 571 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 1139 7906
imp 7693 7907
all 7908
spec 1233 142 2668
spec 7909 148 7910
spec 7895 128 7911
mp 7237 7912 2668
mp 7716 2668 2668
intro 7914
intro 7915
mp 7718 7733 7916
intro 7917
dne 7918
mp 5769 7919 2668
mp 7634 7913 7920
subst 7625 7784 7785 7869 7921
subst 7783 7468 7469 7587 7922
subst 7277 208 5 7756 7923
mp 7200 2668 7924
intro 7925
mp 7238 7748 7926
intro 7927
dne 7928
intro 7929
imp 7298 4985
imp 7931 89
imp 7932 89
imp 571 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
= 7249 7644
imp 7942 89
all 7943
imp 7944 89
+ 7649 7247
= 17 7946
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
imp 7945 7951
imp 7952 89
imp 7953 89
imp 7642 7954
imp 7955 89
imp 7956 89
imp 571 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7941 7965
spec 7966 1 2668
mp 2147 7967 2668
mp 7237 7930 7968
mp 7200 2668 7969
intro 7970
gen 7971
mp 7157 7162 7972
intro 7973
dne 7974
intro 7975
gen 7976
intro 7977
gen 7978
mp 6989 7155 7979
intro 7980
gen 7981
gen 7982
mp 2453 6934 7983
intro 7984
= 59 1966
imp 7986 89
all 7987
imp 7988 89
imp 7989 259
imp 880 7990
spec 7991 1 2668
mp 510 7992 2668
= 70 142
imp 7994 89
all 7995
imp 7996 89
= 70 7554
imp 7998 89
all 7999
imp 8000 89
imp 291 8001
imp 7997 8002
spec 2363 1 2668
spec 2362 17 8004
spec 8003 5 8005
mp 510 8006 2668
mp 258 8007 2668
mp 2369 7993 8008
intro 8009
intro 8010
gen 8011
intro 8012
mp 2373 2668 8013
spec 1162 1 2668
mp 510 8015 2668
imp 8001 291
imp 7997 8017
spec 1538 1 2668
spec 1537 17 8019
spec 8018 5 8020
mp 510 8021 2668
mp 2369 8022 2668
mp 258 8016 8023
intro 8024
intro 8025
gen 8026
intro 8027
mp 2374 8014 8028
intro 8029
gen 8030
gen 8031
mp 2379 7985 8032
intro 8033
= 1592 2365
imp 8035 89
all 8036
imp 8037 89
= 1559 1966
imp 8039 89
all 8040
imp 8041 89
* 142 8
= 8043 2365
spec 8040 8 2668
* 755 18
= 8046 1
+ 1590 1592
* 755 17
+ 8049 1557
= 8050 1
= 1558 143
refl 1602
law 8053
subst 8052 1592 17 2668 8054
+ 1 1557
= 8050 8056
refl 8048
law 8058
subst 8057 1590 127 2668 8059
subst 8051 1602 2365 8055 8060
* 755 25
+ 8049 1559
= 8062 8063
* 591 8
+ 3967 3236
= 8065 8066
all 8067
spec 74 142 2668
spec 8068 5 8069
spec 8064 1 8070
subst 8047 8048 2365 8061 8071
mp 8044 8045 8072
intro 8073
mp 8042 2668 8074
intro 8075
gen 8076
mp 4070 2668 8077
intro 8078
dne 8079
mp 8038 2668 8080
intro 8081
gen 8082
mp 333 2668 8083
intro 8084
dne 8085
intro 8086
intro 8087
gen 8088
gen 8089
gen 8090
mp 2364 8034 8091
intro 8092
* 1099 1379
= 184 8094
imp 8095 89
all 8096
imp 8097 89
imp 8098 1930
all 8099
all 8100
* 901 940
s 8102
* 8103 5
s 8104
= 435 8105
imp 8106 89
all 8107
imp 8108 89
* 1 8105
+ 8110 142
= 17 8111
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 8109 8116
imp 8117 89
imp 8118 89
imp 8101 8119
imp 8120 89
imp 8121 89
imp 571 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8098 1299
all 8131
all 8132
= 1968 8105
imp 8134 89
all 8135
imp 8136 89
+ 8110 1966
= 17 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8137 8143
imp 8144 89
imp 8145 89
imp 8133 8146
imp 8147 89
imp 8148 89
imp 571 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 1414 8157
imp 8130 8158
all 8159
all 8160
imp 1996 8161
all 8162
* 1066 0
= 184 8164
imp 8165 89
all 8166
imp 8167 89
imp 8168 2542
all 8169
all 8170
* 591 0
s 8172
* 8173 5
s 8174
= 435 8175
imp 8176 89
all 8177
imp 8178 89
* 1 8175
+ 8180 142
= 17 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 8179 8186
imp 8187 89
imp 8188 89
imp 8171 8189
imp 8190 89
imp 8191 89
imp 571 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8168 1146
all 8201
all 8202
= 1968 8175
imp 8204 89
all 8205
imp 8206 89
+ 8180 1966
= 17 8208
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 8207 8213
imp 8214 89
imp 8215 89
imp 8203 8216
imp 8217 89
imp 8218 89
imp 571 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 5349 8227
imp 8200 8228
all 8229
all 8230
ind 1996
imp 5457 1361
imp 8233 89
imp 8234 89
imp 571 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
= 1968 1304
imp 8244 89
all 8245
imp 8246 89
+ 1309 1966
= 17 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8247 8253
imp 8254 89
imp 8255 89
imp 1302 8256
imp 8257 89
imp 8258 89
imp 571 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 5376 8267
imp 8243 8268
all 8269
all 8270
* 5 0
* 17 0
= 1 8273
mul0 5
law 8275
refl 8272
law 8277
subst 8274 8272 0 8276 8278
= 1 18
= 13 5
imp 5302 5197
imp 8282 89
imp 8283 89
imp 571 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 575 1930
all 8293
all 8294
imp 8295 1268
imp 8296 89
imp 8297 89
imp 571 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 206
spec 1281 739 2668
spec 8307 5 8308
mp 8292 8309 2668
subst 515 5 0 8310 5628
spec 3 1 2668
subst 8281 0 5 8311 8312
refl 8
law 8314
subst 8280 8 1 8313 8315
subst 5376 1 8 8316 2668
intro 8317
intro 8318
gen 8319
gen 8320
subst 8271 0 8272 8279 8321
mp 8231 8232 8322
= 127 208
imp 8324 89
all 8325
spec 213 17 2668
= 0 17
spec 3256 17 3257
spec 3268 17 3273
mp 3266 8330 3275
mp 1903 2668 2668
intro 8332
intro 8333
mp 1908 2668 8334
intro 8335
dne 8336
mp 1903 8331 8337
mp 876 8329 8338
refl 17
law 8340
subst 1472 17 0 2668 8341
mp 8328 8339 8342
intro 8343
mp 1790 8327 8344
* 1916 2179
= 184 8346
imp 8347 89
all 8348
imp 8349 89
imp 8350 2090
all 8351
all 8352
* 1066 1165
s 8354
* 8355 5
s 8356
= 435 8357
imp 8358 89
all 8359
imp 8360 89
* 1 8357
+ 8362 142
= 17 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8361 8368
imp 8369 89
imp 8370 89
imp 8353 8371
imp 8372 89
imp 8373 89
imp 571 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8350 2133
all 8383
all 8384
= 1968 8357
imp 8386 89
all 8387
imp 8388 89
+ 8362 1966
= 17 8390
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 8389 8395
imp 8396 89
imp 8397 89
imp 8385 8398
imp 8399 89
imp 8400 89
imp 571 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 2314 8409
imp 8382 8410
all 8411
all 8412
imp 1286 3673
all 8414
all 8415
imp 8416 1361
imp 8417 89
imp 8418 89
imp 571 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 5052 8256
imp 8428 89
imp 8429 89
imp 571 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 5561 8438
imp 8427 8439
all 8440
all 8441
+ 163 208
* 127 6
+ 4064 6
* 1 183
= 8445 8446
refl 127
law 8448
subst 2502 127 208 2668 8449
+ 5977 6
= 8451 1
+ 1 6739
+ 51 8453
* 208 6
* 6 183
= 1 8456
= 8456 1
* 298 5921
* 5921 5923
= 8460 1
+ 1 64
+ 5921 8462
+ 5 3455
+ 5923 8464
= 8465 1
+ 5 8462
+ 51 8467
+ 17 8464
+ 51 8469
= 8470 298
= 8469 1
+ 1 6736
+ 5 5926
= 8474 8
refl 8473
law 8476
subst 8475 6736 6739 6744 8477
+ 127 8
+ 5 128
= 8479 8480
all 8481
spec 34 5 2668
spec 8482 1 8483
spec 32 64 8484
subst 8472 8473 8453 8478 8485
refl 8468
law 8487
subst 8471 8467 8453 8486 8488
+ 5923 1
+ 51 25
= 8490 8491
+ 5921 1
= 8493 7826
all 8494
spec 23 51 2668
spec 8495 5 8496
spec 8492 8462 8497
subst 8466 8468 8454 8489 8498
* 51 5921
* 1 5921
+ 8500 8501
* 51 5923
* 5 5923
+ 8503 8504
= 8505 1
+ 5921 8501
+ 5923 8504
= 8508 8490
= 8504 1
+ 52 64
* 5 51
+ 8512 3455
= 8513 6746
spec 53 1 2668
refl 8511
law 8516
subst 8514 52 1 8515 8517
* 5 298
+ 8512 59
= 8519 8520
spec 74 1 2668
spec 73 51 8522
spec 8521 5 8523
subst 8510 8511 8462 8518 8524
refl 8507
law 8526
subst 8509 8501 8462 8525 8527
+ 1 8504
= 8505 8529
= 8503 1
+ 350 557
+ 350 5108
= 8533 1
+ 51 557
+ 51 5108
= 8536 298
refl 8535
law 8538
subst 8537 557 5 6748 8539
+ 1 5108
= 8533 8541
spec 56 51 2668
refl 8532
law 8544
subst 8542 350 51 8543 8545
subst 8534 8535 5921 8540 8546
* 51 298
+ 350 55
= 8548 8549
* 51 8
+ 557 55
= 8551 8552
all 8553
spec 74 51 2668
spec 8554 51 8555
spec 8550 5 8556
subst 8531 8532 5921 8547 8557
refl 8502
law 8559
subst 8530 8500 5921 8558 8560
subst 8506 8507 8463 8528 8561
spec 5944 5921 6666
subst 8461 8502 8463 8562 8563
subst 8461 8463 8454 8499 8564
* 298 6
* 5921 183
= 8567 5942
refl 8566
law 8569
subst 8568 6 5921 5976 8570
= 8456 8446
refl 8455
law 8573
subst 8572 208 298 6691 8574
subst 8458 8566 8459 8571 8575
subst 8458 8459 8454 8565 8576
subst 8457 8455 8454 8577 8574
+ 6739 298
+ 5898 5921
= 8580 1
+ 51 13
+ 64 8582
+ 51 6148
+ 3455 8584
= 8585 1
+ 64 13
+ 51 8587
+ 3455 6148
+ 51 8589
= 8590 298
+ 3455 8
+ 3455 1
+ 5 8593
= 8592 8594
+ 1823 8
+ 5 5900
= 8596 8597
all 8598
spec 34 64 2668
spec 8599 1 8600
spec 8595 5 8601
refl 8588
law 8603
subst 8591 8587 8453 8602 8604
+ 3455 298
+ 51 8593
= 8606 8607
spec 8599 51 8600
spec 8608 13 8609
subst 8586 8588 8454 8605 8610
+ 64 7825
+ 17 5921
+ 3455 8613
= 8614 8593
= 8613 1
+ 51 18
= 8617 298
spec 5954 1 5955
refl 7826
law 8620
subst 8618 8 13 8619 8621
+ 17 298
= 8623 8491
spec 8482 51 8483
spec 8624 1 8625
subst 8616 7826 8582 8622 8626
refl 8612
law 8628
subst 8615 7825 8582 8627 8629
+ 5898 1
+ 3455 25
= 8631 8632
+ 1823 5
+ 8634 1
= 8635 8596
all 8636
spec 23 64 2668
spec 8637 5 8638
spec 8633 298 8639
subst 8581 8612 8583 8630 8640
subst 8581 8583 8454 8611 8641
+ 6739 208
+ 5898 6
= 8644 8631
refl 8643
law 8646
subst 8645 208 298 6691 8647
+ 1 6
= 8451 8649
+ 6737 208
refl 8651
law 8652
subst 8650 6737 6739 6759 8653
subst 8452 8643 8579 8648 8654
subst 8452 8579 8454 8642 8655
subst 8452 8454 8455 8578 8656
subst 8447 208 127 8450 8657
* 2076 1099
+ 8659 1379
= 184 8660
imp 8661 89
all 8662
imp 8663 89
imp 8664 3673
all 8665
all 8666
+ 1911 940
s 8668
* 8669 5
s 8670
= 435 8671
imp 8672 89
all 8673
imp 8674 89
* 1 8671
+ 8676 142
= 17 8677
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 8675 8682
imp 8683 89
imp 8684 89
imp 8667 8685
imp 8686 89
imp 8687 89
imp 571 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 8664 2771
all 8697
all 8698
= 1968 8671
imp 8700 89
all 8701
imp 8702 89
+ 8676 1966
= 17 8704
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
imp 8703 8709
imp 8710 89
imp 8711 89
imp 8699 8712
imp 8713 89
imp 8714 89
imp 571 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 5561 8723
imp 8696 8724
all 8725
all 8726
imp 1695 8727
= 184 2252
imp 8729 89
all 8730
imp 8731 89
imp 8732 2090
all 8733
all 8734
s 2261
* 8736 5
s 8737
= 435 8738
imp 8739 89
all 8740
imp 8741 89
* 1 8738
+ 8743 142
= 17 8744
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 8742 8749
imp 8750 89
imp 8751 89
imp 8735 8752
imp 8753 89
imp 8754 89
imp 571 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8732 2133
all 8764
all 8765
= 1968 8738
imp 8767 89
all 8768
imp 8769 89
+ 8743 1966
= 17 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8770 8776
imp 8777 89
imp 8778 89
imp 8766 8779
imp 8780 89
imp 8781 89
imp 571 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 5853 8790
imp 8763 8791
all 8792
all 8793
= 7 591
imp 8795 89
all 8796
imp 8797 89
* 2863 1066
+ 8799 1379
= 184 8800
imp 8801 89
all 8802
imp 8803 89
imp 8804 3768
all 8805
all 8806
* 1916 591
+ 8808 940
s 8809
* 8810 5
s 8811
= 435 8812
imp 8813 89
all 8814
imp 8815 89
* 1 8812
+ 8817 142
= 17 8818
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
imp 8816 8823
imp 8824 89
imp 8825 89
imp 8807 8826
imp 8827 89
imp 8828 89
imp 571 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 2183 2876
all 8838
all 8839
imp 8840 2303
imp 8841 89
imp 8842 89
imp 571 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8804 2876
all 8852
all 8853
= 1968 8812
imp 8855 89
all 8856
imp 8857 89
+ 8817 1966
= 17 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 8858 8864
imp 8865 89
imp 8866 89
imp 8854 8867
imp 8868 89
imp 8869 89
imp 571 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 8851 8878
imp 8837 8879
all 8880
all 8881
imp 8798 8882
all 8883
imp 6327 8884
imp 5983 8885
imp 5993 8886
imp 4084 89
= 7 901
imp 8889 89
all 8890
imp 8891 89
+ 4821 1379
= 184 8893
imp 8894 89
all 8895
imp 8896 89
* 3463 1916
= 59 8898
imp 8899 89
all 8900
imp 8901 89
imp 8902 596
all 8903
imp 8904 616
imp 8904 89
imp 8906 630
imp 8907 89
imp 8905 8908
imp 8909 89
imp 590 8910
imp 8897 8911
all 8912
all 8913
* 2076 591
+ 8915 940
s 8916
* 8917 5
s 8918
= 435 8919
imp 8920 89
all 8921
imp 8922 89
* 1 8919
+ 8924 142
= 17 8925
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 8923 8930
imp 8931 89
imp 8932 89
imp 8914 8933
imp 8934 89
imp 8935 89
imp 571 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8897 2133
all 8945
all 8946
= 1968 8919
imp 8948 89
all 8949
imp 8950 89
+ 8924 1966
= 17 8952
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 8951 8957
imp 8958 89
imp 8959 89
imp 8947 8960
imp 8961 89
imp 8962 89
imp 571 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 2314 8971
imp 8944 8972
all 8973
all 8974
imp 8892 8975
all 8976
imp 6400 8977
imp 8888 8978
imp 5994 8979
all 8980
spec 2352 127 2668
spec 8981 17 8982
spec 8887 5 8983
mp 2508 8984 2668
mp 2509 8985 2668
mp 8794 8986 2668
spec 8728 1 8987
imp 6671 201
spec 125 208 2668
spec 8989 127 8990
mp 2584 8991 8450
mp 1654 8988 8992
subst 8442 8443 8444 8658 8993
mp 8413 2668 8994
intro 8995
gen 8996
mp 8326 8345 8997
intro 8998
dne 8999
intro 9000
gen 9001
mp 8163 8323 9002
intro 9003
intro 9004
gen 9005
gen 9006
mp 2359 8093 9007
intro 9008
= 600 142
imp 9010 89
all 9011
imp 9012 89
+ 2252 5534
= 184 9014
imp 9015 89
all 9016
imp 9017 89
imp 9018 2090
all 9019
all 9020
+ 2261 1387
s 9022
* 9023 5
s 9024
= 435 9025
imp 9026 89
all 9027
imp 9028 89
* 1 9025
+ 9030 142
= 17 9031
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
imp 9029 9036
imp 9037 89
imp 9038 89
imp 9021 9039
imp 9040 89
imp 9041 89
imp 571 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9018 2133
all 9051
all 9052
= 1968 9025
imp 9054 89
all 9055
imp 9056 89
+ 9030 1966
= 17 9058
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 9057 9063
imp 9064 89
imp 9065 89
imp 9053 9066
imp 9067 89
imp 9068 89
imp 571 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 2314 9077
imp 9050 9078
all 9079
all 9080
imp 9013 9081
imp 2346 9082
all 9083
+ 1911 51
= 184 9085
imp 9086 89
all 9087
imp 9088 89
imp 9089 1930
all 9090
all 9091
+ 1934 51
s 9093
* 9094 5
s 9095
= 435 9096
imp 9097 89
all 9098
imp 9099 89
* 1 9096
+ 9101 142
= 17 9102
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 9100 9107
imp 9108 89
imp 9109 89
imp 9092 9110
imp 9111 89
imp 9112 89
imp 571 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9089 1299
all 9122
all 9123
= 1968 9096
imp 9125 89
all 9126
imp 9127 89
+ 9101 1966
= 17 9129
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
imp 9128 9134
imp 9135 89
imp 9136 89
imp 9124 9137
imp 9138 89
imp 9139 89
imp 571 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
imp 1414 9148
imp 9121 9149
all 9150
all 9151
imp 876 9152
ind 2346
imp 1286 2090
all 9155
all 9156
imp 9157 1361
imp 9158 89
imp 9159 89
imp 571 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
imp 2136 8256
imp 9169 89
imp 9170 89
imp 571 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 2314 9179
imp 9168 9180
all 9181
all 9182
+ 70 51
s 163
= 9185 1
+ 51 4064
+ 163 51
= 1 9188
= 9188 1
+ 4064 51
+ 6648 1
= 9192 6661
spec 15 4064 2668
spec 9193 51 9194
= 9188 6672
= 330 5909
spec 66 17 2668
spec 9197 1 9198
refl 9184
law 9200
subst 9196 70 4064 9199 9201
subst 9190 9191 9187 9195 9202
subst 9189 9184 9187 9203 9201
s 4064
+ 6648 51
= 1 9206
= 9206 1
+ 4064 0
s 9209
+ 6648 0
s 9211
= 9212 208
add0 4064
law 9214
refl 9210
law 9216
subst 9213 9209 4064 9215 9217
addS 4064 0
law 9219
subst 9208 9210 9205 9218 9220
refl 9191
law 9222
subst 9207 9191 9205 9221 9223
= 9185 208
refl 789
law 9226
subst 9225 70 4064 9199 9227
subst 9186 9205 9191 9224 9228
subst 9186 9191 9187 9195 9229
subst 9186 9187 9184 9204 9230
imp 3127 2090
all 9232
all 9233
= 435 3148
imp 9235 89
all 9236
imp 9237 89
+ 3153 142
= 17 9239
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
imp 9238 9244
imp 9245 89
imp 9246 89
imp 9234 9247
imp 9248 89
imp 9249 89
imp 571 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
imp 3127 2133
all 9259
all 9260
= 1968 3148
imp 9262 89
all 9263
imp 9264 89
+ 3153 1966
= 17 9266
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 9265 9271
imp 9272 89
imp 9273 89
imp 9261 9274
imp 9275 89
imp 9276 89
imp 571 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 2147 9285
imp 9258 9286
all 9287
all 9288
s 3123
= 184 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 2090
all 9295
all 9296
s 3146
* 9298 5
s 9299
= 435 9300
imp 9301 89
all 9302
imp 9303 89
* 1 9300
+ 9305 142
= 17 9306
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 9304 9311
imp 9312 89
imp 9313 89
imp 9297 9314
imp 9315 89
imp 9316 89
imp 571 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 7284 1403
imp 9326 89
imp 9327 89
imp 571 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9294 2133
all 9337
all 9338
= 1968 9300
imp 9340 89
all 9341
imp 9342 89
+ 9305 1966
= 17 9344
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 9343 9349
imp 9350 89
imp 9351 89
imp 9339 9352
imp 9353 89
imp 9354 89
imp 571 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9336 9363
imp 9325 9364
all 9365
all 9366
imp 9289 9367
imp 2509 9368
imp 2508 9369
imp 4750 89
* 2863 1099
= 59 9372
imp 9373 89
all 9374
imp 9375 89
imp 9376 596
all 9377
imp 9378 616
imp 9378 89
imp 9380 630
imp 9381 89
imp 9379 9382
imp 9383 89
imp 590 9384
imp 6264 9385
all 9386
all 9387
imp 9388 6285
imp 9389 89
imp 9390 89
imp 571 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 6264 1299
all 9400
all 9401
imp 9402 6312
imp 9403 89
imp 9404 89
imp 571 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 1329 9413
imp 9399 9414
all 9415
all 9416
s 6260
= 184 9418
imp 9419 89
all 9420
imp 9421 89
imp 9422 9385
all 9423
all 9424
s 6269
* 9426 5
s 9427
= 435 9428
imp 9429 89
all 9430
imp 9431 89
* 1 9428
+ 9433 142
= 17 9434
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
imp 9432 9439
imp 9440 89
imp 9441 89
imp 9425 9442
imp 9443 89
imp 9444 89
imp 571 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 9422 1299
all 9454
all 9455
= 1968 9428
imp 9457 89
all 9458
imp 9459 89
+ 9433 1966
= 17 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 9460 9466
imp 9467 89
imp 9468 89
imp 9456 9469
imp 9470 89
imp 9471 89
imp 571 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 1414 9480
imp 9453 9481
all 9482
all 9483
imp 9417 9484
imp 9371 9485
imp 5993 9486
all 9487
spec 2068 17 2668
spec 9488 5 9489
spec 9370 1 9490
mp 1909 9491 2668
mp 1910 9492 2668
mp 1996 9493 2668
subst 9183 789 9184 9231 9494
intro 9495
mp 9153 9154 9496
s 8443
s 208
+ 163 9499
+ 161 6
s 9501
= 9502 1
+ 51 6661
+ 51 9504
+ 161 599
= 1 9506
= 9506 1
+ 51 298
+ 6648 9509
+ 51 5921
+ 1818 9511
= 9512 1
+ 6648 298
+ 51 9514
+ 1818 5921
+ 51 9516
= 9517 298
= 9516 1
+ 51 9192
+ 1818 5
+ 51 9521
= 9522 298
+ 1818 1
+ 1 1818
= 9524 9525
spec 15 6648 2668
spec 9526 1 9527
refl 9520
law 9529
subst 9523 9192 6661 9528 9530
+ 1818 298
+ 51 9524
= 9532 9533
+ 2465 8
+ 2465 1
+ 5 9536
= 9535 9537
all 9538
spec 34 6648 2668
spec 9539 51 9540
spec 9534 1 9541
subst 9519 9520 9504 9531 9542
refl 9515
law 9544
subst 9518 9514 9504 9543 9545
spec 9534 298 9541
subst 9513 9515 9505 9546 9547
+ 6648 9499
+ 1818 599
= 9550 9524
= 599 1
+ 298 51
+ 5921 51
= 9554 1
+ 51 6672
+ 51 5953
= 9557 298
refl 9556
law 9559
subst 9558 6672 298 6674 9560
spec 8495 1 8496
spec 8494 51 9562
subst 9555 9556 9509 9561 9563
s 298
= 1 9554
+ 298 0
s 9567
+ 5921 0
s 9569
= 9570 208
add0 298
law 9572
refl 9568
law 9574
subst 9571 9567 298 9573 9575
addS 298 0
law 9577
subst 9555 9568 9565 9576 9578
refl 9553
law 9580
subst 9566 9553 9565 9579 9581
= 599 208
refl 9499
law 9584
subst 9583 208 298 6691 9585
subst 9552 9565 9553 9582 9586
subst 9552 9553 9509 9564 9587
refl 9549
law 9589
subst 9551 9499 9509 9588 9590
+ 1 599
= 9506 9592
= 1592 2995
spec 66 127 2668
spec 9594 5 9595
refl 9500
law 9597
subst 9593 163 6648 9596 9598
subst 9508 9549 9510 9591 9599
subst 9508 9510 9505 9548 9600
subst 9507 9500 9505 9601 9598
+ 9504 51
+ 5 1818
+ 51 9604
+ 9605 51
= 9606 1
+ 6661 51
+ 51 9608
+ 9604 51
+ 51 9610
= 9611 298
= 9610 1
+ 51 6648
+ 1 9614
spec 7827 6648 7829
+ 1 9206
+ 1818 51
+ 5 9618
= 9619 8
spec 9526 51 9527
refl 9617
law 9622
subst 9620 9206 9614 9621 9623
+ 9604 1
+ 5 9524
= 9625 9626
spec 22 6648 7840
spec 9627 51 9628
subst 9613 9617 9615 9624 9629
subst 9613 9615 9504 9616 9630
refl 9609
law 9632
subst 9612 9608 9504 9631 9633
+ 9605 1
+ 51 9625
= 9635 9636
spec 8495 6661 8496
spec 9637 51 9638
subst 9607 9609 9505 9634 9639
s 9504
= 1 9606
+ 9504 0
s 9643
+ 9605 0
s 9645
= 9646 208
add0 9504
law 9648
refl 9644
law 9650
subst 9647 9643 9504 9649 9651
addS 9504 0
law 9653
subst 9607 9644 9641 9652 9654
refl 9603
law 9656
subst 9642 9603 9641 9655 9657
= 9502 208
= 9501 1
+ 6648 208
+ 1818 6
= 9662 9524
refl 9661
law 9664
subst 9663 208 298 6691 9665
= 9501 8649
refl 8443
law 9668
subst 9667 163 6648 9596 9669
subst 9660 9661 9514 9666 9670
subst 9660 9514 9504 9543 9671
refl 9498
law 9673
subst 9659 8443 9504 9672 9674
subst 9503 9641 9603 9658 9675
subst 9503 9603 9505 9640 9676
subst 9503 9505 9500 9602 9677
+ 4673 183
= 59 9679
imp 9680 89
all 9681
imp 9682 89
imp 9683 259
imp 759 9684
all 9685
+ 3975 394
= 59 9687
imp 9688 89
all 9689
imp 9690 89
imp 9691 259
imp 595 9692
all 9693
+ 8659 2179
= 184 9695
imp 9696 89
all 9697
imp 9698 89
imp 9699 3673
all 9700
all 9701
+ 1911 1165
s 9703
* 9704 5
s 9705
= 435 9706
imp 9707 89
all 9708
imp 9709 89
* 1 9706
+ 9711 142
= 17 9712
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
imp 9710 9717
imp 9718 89
imp 9719 89
imp 9702 9720
imp 9721 89
imp 9722 89
imp 571 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9699 2771
all 9732
all 9733
= 1968 9706
imp 9735 89
all 9736
imp 9737 89
+ 9711 1966
= 17 9739
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 9738 9744
imp 9745 89
imp 9746 89
imp 9734 9747
imp 9748 89
imp 9749 89
imp 571 9750
imp 9751 89
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
all 9756
imp 9757 89
imp 5074 9758
imp 9731 9759
all 9760
all 9761
s 9695
= 184 9763
imp 9764 89
all 9765
imp 9766 89
imp 9767 3673
all 9768
all 9769
s 9704
* 9771 5
s 9772
= 435 9773
imp 9774 89
all 9775
imp 9776 89
* 1 9773
+ 9778 142
= 17 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9777 9784
imp 9785 89
imp 9786 89
imp 9770 9787
imp 9788 89
imp 9789 89
imp 571 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9767 2771
all 9799
all 9800
= 1968 9773
imp 9802 89
all 9803
imp 9804 89
+ 9778 1966
= 17 9806
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
imp 9805 9811
imp 9812 89
imp 9813 89
imp 9801 9814
imp 9815 89
imp 9816 89
imp 571 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 5074 9825
imp 9798 9826
all 9827
all 9828
imp 9762 9829
imp 9694 9830
imp 2075 3768
all 9832
all 9833
imp 9834 2109
imp 9835 89
imp 9836 89
imp 571 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 5576 1318
imp 9846 89
imp 9847 89
imp 571 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 2075 2876
all 9857
all 9858
imp 9859 2163
imp 9860 89
imp 9861 89
imp 571 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 9856 9870
imp 9845 9871
all 9872
all 9873
imp 2183 3768
all 9875
all 9876
imp 9877 2203
imp 9878 89
imp 9879 89
imp 571 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 8840 2230
imp 9889 89
imp 9890 89
imp 571 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9856 9899
imp 9888 9900
all 9901
all 9902
imp 9874 9903
imp 1245 9904
all 9905
imp 2075 8911
all 9907
all 9908
imp 9909 2109
imp 9910 89
imp 9911 89
imp 571 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 9920 2175
all 9921
all 9922
imp 2183 8911
all 9924
all 9925
imp 9926 2203
imp 9927 89
imp 9928 89
imp 571 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9937 2242
all 9938
all 9939
imp 9923 9940
imp 1139 9941
all 9942
all 9943
spec 2250 127 2668
spec 9944 17 9945
spec 9906 8443 9946
spec 9831 6 9947
= 1559 9679
imp 9949 89
all 9950
imp 9951 89
+ 601 1
= 9953 183
imp 9954 89
all 9955
imp 9956 89
spec 196 6 2668
= 7483 183
imp 9959 89
all 9960
imp 9961 89
= 9953 755
imp 9963 89
all 9964
imp 9965 89
= 400 591
imp 9967 89
all 9968
imp 9969 89
= 7495 5
imp 9971 89
all 9972
imp 9973 89
= 400 5
imp 9975 89
all 9976
imp 9977 89
imp 9974 9978
imp 9970 9979
+ 1173 1
= 9981 17
imp 9982 89
all 9983
imp 9984 89
= 9981 5
imp 9986 89
all 9987
imp 9988 89
imp 123 9989
imp 9985 9990
all 9991
spec 140 599 2668
spec 9992 142 9993
spec 9980 6 9994
mp 9966 9995 2668
= 6 0
imp 9997 89
= 1559 183
imp 9999 89
all 10000
imp 10001 89
= 3236 5
imp 10003 89
all 10004
imp 10005 89
imp 207 9974
imp 10006 10007
spec 312 142 2668
spec 10008 6 10009
= 1559 4673
imp 10011 89
all 10012
imp 10013 89
= 3236 3975
imp 10015 89
all 10016
imp 10017 89
+ 3975 5
= 3236 10019
imp 10020 89
all 10021
imp 10022 89
imp 10023 10006
imp 10018 10024
= 3623 18
imp 10026 89
all 10027
imp 10028 89
imp 10029 4520
imp 5822 10030
all 10031
spec 1538 142 2668
spec 10032 161 10033
spec 10025 6 10034
= 161 161
spec 10012 17 2668
refl 161
law 10038
mp 10036 10037 10039
intro 10040
mp 10014 10035 10041
mp 9952 10042 2668
mp 10002 10010 10043
nz 5
law 10045
mp 9998 10044 10046
mp 9962 9996 10047
mp 9957 9958 10048
intro 10049
mp 5990 2668 2668
intro 10051
intro 10052
mp 5992 2668 10053
intro 10054
dne 10055
spec 5989 1 10056
mp 759 10057 2668
mp 260 10058 2668
subst 9691 1 142 10059 2668
mp 9952 10050 10060
intro 10061
dne 10062
intro 10063
intro 10064
gen 10065
mp 9686 9948 10066
= 7 599
imp 10068 89
all 10069
imp 10070 89
= 184 601
imp 10072 89
all 10073
imp 10074 89
= 9953 5
imp 10076 89
all 10077
imp 10078 89
imp 10079 201
imp 10075 10080
spec 3063 9499 3064
spec 10081 127 10082
spec 190 1 2668
spec 189 208 10084
spec 117 1 2668
mp 117 10085 10086
mp 10071 10083 10087
mp 9013 10088 2668
mp 1654 2668 10089
mp 2345 10067 10090
subst 8442 9498 9500 9678 10091
intro 10092
intro 10093
gen 10094
mp 9084 9497 10095
intro 10096
intro 10097
intro 10098
gen 10099
gen 10100
gen 10101
mp 2353 9009 10102
intro 10103
imp 2723 3673
all 10105
all 10106
imp 10107 5035
imp 10108 89
imp 10109 89
imp 571 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
all 10119
imp 1059 3768
all 10121
all 10122
imp 10123 1150
imp 10124 89
imp 10125 89
imp 571 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
spec 1238 3237 2668
spec 10137 127 10138
+ 755 142
s 10140
+ 10141 1
= 10142 5536
imp 10143 89
all 10144
imp 10145 89
+ 5541 10140
= 17 10147
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
imp 10146 10152
imp 10153 89
imp 10154 89
imp 5533 10155
imp 10156 89
imp 10157 89
imp 571 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
= 6082 2729
imp 10167 89
all 10168
imp 10169 89
+ 2734 6080
= 17 10171
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
imp 10170 10176
imp 10177 89
imp 10178 89
imp 5515 10179
imp 10180 89
imp 10181 89
imp 571 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
s 1916
= 184 10191
imp 10192 89
all 10193
imp 10194 89
imp 10195 2876
all 10196
all 10197
s 2179
* 10199 5
s 10200
= 480 10201
imp 10202 89
all 10203
imp 10204 89
* 1 10201
+ 10206 127
= 17 10207
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
imp 10205 10212
imp 10213 89
imp 10214 89
imp 10198 10215
imp 10216 89
imp 10217 89
imp 571 10218
imp 10219 89
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
= 6148 42
imp 5273 5562
all 10228
imp 10229 89
= 17 208
imp 10229 10231
imp 10230 1702
imp 10233 89
imp 10232 10234
imp 5530 3673
all 10236
all 10237
= 2727 5536
imp 10239 89
all 10240
imp 10241 89
+ 5541 755
= 17 10243
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
imp 10242 10248
imp 10249 89
imp 10250 89
imp 10238 10251
imp 10252 89
imp 10253 89
imp 571 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 2758 3768
all 10263
all 10264
imp 10265 4801
imp 10266 89
imp 10267 89
imp 571 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10195 3768
all 10277
all 10278
imp 10279 10215
imp 10280 89
imp 10281 89
imp 571 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 1243 259
imp 2533 10291
all 10292
imp 10293 1415
imp 10293 89
imp 10295 261
imp 10296 89
imp 10294 10297
imp 10298 89
imp 10290 10299
imp 10276 10300
= 59 3538
imp 10302 89
all 10303
imp 10304 89
imp 10305 596
all 10306
imp 10307 616
imp 10307 89
imp 10309 630
imp 10310 89
imp 10308 10311
imp 10312 89
imp 590 10313
imp 2862 10314
all 10315
all 10316
imp 10317 2896
imp 10318 89
imp 10319 89
imp 571 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
s 2076
= 184 10329
imp 10330 89
all 10331
imp 10332 89
imp 10333 10314
all 10334
all 10335
s 2880
* 10337 5
s 10338
= 480 10339
imp 10340 89
all 10341
imp 10342 89
* 1 10339
+ 10344 127
= 17 10345
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
imp 10343 10350
imp 10351 89
imp 10352 89
imp 10336 10353
imp 10354 89
imp 10355 89
imp 571 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 1137 259
imp 1921 10365
all 10366
imp 10367 1415
imp 10367 89
imp 10369 261
imp 10370 89
imp 10368 10371
imp 10372 89
imp 10364 10373
imp 10328 10374
all 10375
* 3537 3463
= 59 10377
imp 10378 89
all 10379
imp 10380 89
imp 10381 596
all 10382
imp 10383 616
imp 10383 89
imp 10385 630
imp 10386 89
imp 10384 10387
imp 10388 89
imp 590 10389
imp 1286 10390
all 10391
all 10392
imp 10393 1361
imp 10394 89
imp 10395 89
imp 571 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 1383 10390
all 10405
all 10406
imp 10407 1403
imp 10408 89
imp 10409 89
imp 571 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 2081 1330
all 10419
imp 10420 1415
imp 10420 89
imp 10422 261
imp 10423 89
imp 10421 10424
imp 10425 89
imp 10418 10426
imp 10404 10427
all 10428
all 10429
spec 1425 2546 2668
spec 10430 142 10431
spec 10376 1 10432
spec 10301 17 10433
mp 10118 10434 2668
mp 10262 10435 2668
mp 10233 2668 2668
intro 10437
intro 10438
mp 10235 10436 10439
intro 10440
dne 10441
= 3236 3186
imp 10443 89
all 10444
imp 10445 89
= 3623 2524
imp 10447 89
all 10448
imp 10449 89
imp 2533 1427
all 10451
imp 10452 5791
imp 10450 10453
= 3651 17
imp 10455 89
all 10456
imp 10457 89
imp 1290 1427
all 10459
imp 1429 10460
imp 10458 10461
all 10462
spec 1435 755 2668
spec 10463 2546 10464
spec 10454 142 10465
= 3944 2546
spec 10444 591 2668
= 1 3186
refl 2546
law 10470
subst 10469 2546 3944 3958 10471
mp 10467 10468 10472
intro 10473
mp 10446 10466 10474
mp 10229 10475 2668
mp 5564 2668 10476
intro 10477
mp 10230 10442 10478
subst 1472 17 1 10479 8341
refl 13
law 10481
subst 10227 1 17 10480 10482
imp 2758 2876
all 10484
all 10485
= 480 2777
imp 10487 89
all 10488
imp 10489 89
+ 2782 127
= 17 10491
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
imp 10490 10496
imp 10497 89
imp 10498 89
imp 10486 10499
imp 10500 89
imp 10501 89
imp 571 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 1137 10291
all 10511
imp 10512 89
imp 10513 10226
imp 10510 10514
imp 1059 7385
all 10516
all 10517
imp 10518 1150
imp 10519 89
imp 10520 89
imp 571 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
imp 1169 7385
all 10530
all 10531
imp 10532 1189
imp 10533 89
imp 10534 89
imp 571 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 1294 10543
imp 10529 10544
all 10545
spec 1204 755 2668
spec 10546 142 10547
spec 10515 13 10548
mp 10190 10549 2668
mp 5566 10550 2668
subst 10226 13 18 10483 10551
mp 10166 2668 10552
intro 10553
s 13
s 6148
= 10556 42
mp 10232 2668 2668
intro 10558
intro 10559
mp 10235 10436 10560
intro 10561
dne 10562
imp 7363 5566
imp 10564 89
imp 10229 10565
imp 10565 10229
imp 10567 89
imp 10566 10568
imp 5791 89
imp 10460 10570
imp 10571 89
imp 10452 10572
imp 10572 10452
imp 10574 89
imp 10573 10575
imp 10576 89
* 1916 127
= 59 10578
imp 10579 89
all 10580
imp 10581 89
imp 10582 1427
all 10583
imp 2124 1427
all 10585
imp 10586 1889
imp 10587 89
imp 10584 10588
imp 10588 10584
imp 10590 89
imp 10589 10591
imp 10592 89
all 10593
spec 1898 591 2668
spec 10594 755 10595
spec 10577 142 10596
mp 10567 2668 2668
intro 10598
intro 10599
mp 10569 10597 10600
intro 10601
dne 10602
mp 7363 2668 2668
mp 5564 10604 2668
intro 10605
mp 10565 10603 10606
mp 10229 10563 10607
subst 1472 17 208 10608 8341
= 10556 1
+ 208 5
+ 6 17
= 1 10612
= 10612 1
+ 298 5
spec 8494 5 9562
= 10612 42
refl 10611
law 10618
subst 10617 208 298 6691 10619
subst 10614 10615 8582 10616 10620
subst 10613 10611 8582 10621 10619
+ 13 51
+ 6148 51
= 10624 1
+ 1 5921
spec 7827 5 7829
+ 1 5953
+ 5 5957
= 10629 8
refl 10628
law 10631
subst 10630 5953 5921 5956 10632
+ 6148 1
= 10634 31
spec 22 5 7840
spec 10635 51 10636
subst 10625 10628 10626 10633 10637
subst 10625 10626 8582 10627 10638
= 1 10624
+ 13 0
s 10641
+ 6148 0
s 10643
= 10644 208
add0 13
law 10646
refl 10642
law 10648
subst 10645 10641 13 10647 10649
addS 13 0
law 10651
subst 10625 10642 10555 10650 10652
refl 10623
law 10654
subst 10640 10623 10555 10653 10655
subst 10610 10623 8582 10639 10656
subst 10610 8582 10611 10622 10657
subst 10557 208 17 10609 10658
= 400 10201
imp 10660 89
all 10661
imp 10662 89
+ 10206 394
= 17 10664
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
imp 10663 10669
imp 10670 89
imp 10671 89
imp 10198 10672
imp 10673 89
imp 10674 89
imp 571 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10512 10683
imp 10510 10684
imp 10532 1218
imp 10686 89
imp 10687 89
imp 571 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 1292 10696
imp 10529 10697
all 10698
spec 1233 755 2668
spec 10699 142 10700
spec 10685 13 10701
mp 10190 10702 2668
mp 5564 10703 2668
subst 10226 10555 18 10659 10704
mp 10166 2668 10705
intro 10706
mp 5566 10554 10707
intro 10708
dne 10709
intro 10710
imp 7336 5035
imp 10712 89
imp 10713 89
imp 571 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
= 1968 2777
imp 10723 89
all 10724
imp 10725 89
+ 2782 1966
= 17 10727
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
imp 10726 10732
imp 10733 89
imp 10734 89
imp 10486 10735
imp 10736 89
imp 10737 89
imp 571 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10722 10746
imp 10276 10747
imp 2758 7385
all 10749
all 10750
imp 10751 10499
imp 10752 89
imp 10753 89
imp 571 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 2862 7385
all 10763
all 10764
= 1968 2882
imp 10766 89
all 10767
imp 10768 89
+ 2887 1966
= 17 10770
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 10769 10775
imp 10776 89
imp 10777 89
imp 10765 10778
imp 10779 89
imp 10780 89
imp 571 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 10762 10789
imp 10328 10790
all 10791
spec 10792 1 2668
spec 10748 5 10793
mp 10118 10794 2668
mp 7309 10795 2668
mp 10190 10711 10796
mp 10166 2668 10797
intro 10798
gen 10799
mp 10120 10139 10800
intro 10801
dne 10802
intro 10803
intro 10804
gen 10805
gen 10806
intro 10807
intro 10808
gen 10809
gen 10810
gen 10811
gen 10812
mp 2251 10104 10813
intro 10814
= 480 8738
imp 10816 89
all 10817
imp 10818 89
+ 8743 127
= 17 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10819 10825
imp 10826 89
imp 10827 89
imp 8735 10828
imp 10829 89
imp 10830 89
imp 571 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
all 10840
imp 4500 89
all 10842
imp 10843 89
spec 1238 1686 2668
spec 10844 161 10845
s 2252
= 184 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 2133
all 10852
all 10853
s 8736
* 10855 5
s 10856
= 10142 10857
imp 10858 89
all 10859
imp 10860 89
* 1 10857
+ 10862 10140
= 17 10863
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
imp 10861 10868
imp 10869 89
imp 10870 89
imp 10854 10871
imp 10872 89
imp 10873 89
imp 571 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 5515 5035
imp 10883 89
imp 10884 89
imp 571 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
all 10894
imp 7693 89
all 10896
imp 10897 89
spec 1238 142 2668
spec 10898 127 10899
s 8659
= 184 10901
imp 10902 89
all 10903
imp 10904 89
imp 10905 2771
all 10906
all 10907
+ 591 755
s 10909
+ 10910 1
s 1997
* 10912 5
s 10913
= 10911 10914
imp 10915 89
all 10916
imp 10917 89
* 1 10914
+ 10919 10909
= 17 10920
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
imp 10918 10925
imp 10926 89
imp 10927 89
imp 10908 10928
imp 10929 89
imp 10930 89
imp 571 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
= 184 8659
imp 10940 89
all 10941
imp 10942 89
imp 10943 2771
all 10944
all 10945
* 1997 5
s 10947
= 1968 10948
imp 10949 89
all 10950
imp 10951 89
* 1 10948
+ 10953 1966
= 17 10954
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
imp 10952 10959
imp 10960 89
imp 10961 89
imp 10946 10962
imp 10963 89
imp 10964 89
imp 571 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
* 2863 1916
s 10974
= 184 10975
imp 10976 89
all 10977
imp 10978 89
imp 10979 2876
all 10980
all 10981
s 10847
* 10983 5
s 10984
= 480 10985
imp 10986 89
all 10987
imp 10988 89
* 1 10985
+ 10990 127
= 17 10991
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
imp 10989 10996
imp 10997 89
imp 10998 89
imp 10982 10999
imp 11000 89
imp 11001 89
imp 571 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
all 11008
imp 11009 89
= 18 5927
= 59 2261
imp 11012 89
all 11013
imp 11014 89
imp 11015 259
imp 5273 11016
all 11017
imp 11018 89
= 127 6
imp 11018 11020
imp 11019 1701
imp 11022 89
imp 11021 11023
imp 10905 3673
all 11025
all 11026
= 2775 10914
imp 11028 89
all 11029
imp 11030 89
+ 10919 591
= 17 11032
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
imp 11031 11037
imp 11038 89
imp 11039 89
imp 11027 11040
imp 11041 89
imp 11042 89
imp 571 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
imp 10943 3673
all 11052
all 11053
= 435 10948
imp 11055 89
all 11056
imp 11057 89
+ 10953 142
= 17 11059
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 11058 11064
imp 11065 89
imp 11066 89
imp 11054 11067
imp 11068 89
imp 11069 89
imp 571 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
= 184 10974
imp 11079 89
all 11080
imp 11081 89
imp 11082 3768
all 11083
all 11084
* 10847 5
s 11086
= 2727 11087
imp 11088 89
all 11089
imp 11090 89
* 1 11087
+ 11092 755
= 17 11093
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
imp 11091 11098
imp 11099 89
imp 11100 89
imp 11085 11101
imp 11102 89
imp 11103 89
imp 571 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 10979 3768
all 11113
all 11114
imp 11115 10999
imp 11116 89
imp 11117 89
imp 571 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
= 59 1911
imp 11127 89
all 11128
imp 11129 89
imp 11130 259
imp 2533 11131
all 11132
imp 11133 5913
imp 11133 89
imp 11135 515
imp 11136 89
imp 11134 11137
imp 11138 89
imp 11126 11139
imp 11112 11140
* 3380 2076
= 184 11142
imp 11143 89
all 11144
imp 11145 89
imp 11146 10314
all 11147
all 11148
* 10901 5
s 11150
= 435 11151
imp 11152 89
all 11153
imp 11154 89
* 1 11151
+ 11156 142
= 17 11157
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
imp 11155 11162
imp 11163 89
imp 11164 89
imp 11149 11165
imp 11166 89
imp 11167 89
imp 571 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
s 11142
= 184 11177
imp 11178 89
all 11179
imp 11180 89
imp 11181 10314
all 11182
all 11183
s 10901
* 11185 5
s 11186
= 480 11187
imp 11188 89
all 11189
imp 11190 89
* 1 11187
+ 11192 127
= 17 11193
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 11191 11198
imp 11199 89
imp 11200 89
imp 11184 11201
imp 11202 89
imp 11203 89
imp 571 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
imp 3081 259
imp 1921 11213
all 11214
imp 11215 1415
imp 11215 89
imp 11217 261
imp 11218 89
imp 11216 11219
imp 11220 89
imp 11212 11221
imp 11176 11222
all 11223
spec 10430 3975 10431
spec 11224 5 11225
spec 11141 127 11226
mp 11078 11227 2668
mp 11051 11228 2668
mp 11022 2668 2668
intro 11230
intro 11231
mp 11024 11229 11232
intro 11233
dne 11234
= 3623 1934
imp 11236 89
all 11237
imp 11238 89
= 591 51
= 51 591
= 51 1
imp 11242 89
imp 254 11243
spec 204 51 2668
spec 11244 591 11245
mp 3632 2668 2668
intro 11247
intro 11248
mp 3638 2668 11249
intro 11250
dne 11251
mp 3632 11246 11252
subst 3633 591 51 2668 3913
mp 11241 11253 11254
intro 11255
= 3623 901
imp 11257 89
all 11258
imp 11259 89
imp 1137 11016
= 3623 3186
imp 11262 89
all 11263
imp 11264 89
= 3651 2524
imp 11266 89
all 11267
imp 11268 89
imp 10452 10460
imp 11269 11270
= 3746 17
imp 11272 89
all 11273
imp 11274 89
imp 1429 10586
imp 11275 11276
all 11277
spec 1435 591 2668
spec 11278 2546 11279
spec 11271 3975 11280
= 2546 2546
spec 11263 755 2668
mp 11282 11283 10471
intro 11284
mp 11265 11281 11285
mp 11018 11286 2668
spec 11261 591 11287
spec 92 591 2668
mp 11260 11288 11289
mp 11239 11290 2668
mp 11240 11256 11291
intro 11292
= 3975 3975
spec 11237 142 2668
refl 3975
law 11296
mp 11294 11295 11297
intro 11298
mp 11239 11293 11299
intro 11300
mp 11019 11235 11301
subst 2502 127 5 11302 8449
= 18 25
imp 5564 10231
imp 5566 1702
imp 11306 89
imp 11305 11307
imp 5533 10251
imp 11309 89
imp 11310 89
imp 571 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 10486 4801
imp 11320 89
imp 11321 89
imp 571 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 10512 1415
imp 10513 261
imp 11332 89
imp 11331 11333
imp 11334 89
imp 10226 11335
imp 11330 11336
imp 10765 2896
imp 11338 89
imp 11339 89
imp 571 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 10333 7385
all 11349
all 11350
imp 11351 10353
imp 11352 89
imp 11353 89
imp 571 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 1290 10365
all 11363
imp 11364 1415
imp 11364 89
imp 11366 261
imp 11367 89
imp 11365 11368
imp 11369 89
imp 11362 11370
imp 11348 11371
all 11372
= 59 3463
imp 11374 89
all 11375
imp 11376 89
imp 11377 596
all 11378
imp 11379 616
imp 11379 89
imp 11381 630
imp 11382 89
imp 11380 11383
imp 11384 89
imp 590 11385
imp 1286 11386
all 11387
all 11388
imp 11389 1361
imp 11390 89
imp 11391 89
imp 571 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 1383 11386
all 11401
all 11402
imp 11403 1403
imp 11404 89
imp 11405 89
imp 571 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
imp 2124 1330
all 11415
imp 11416 1415
imp 11416 89
imp 11418 261
imp 11419 89
imp 11417 11420
imp 11421 89
imp 11414 11422
imp 11400 11423
all 11424
all 11425
spec 1425 755 2668
spec 11426 142 11427
spec 11373 1 11428
spec 11337 17 11429
mp 10893 11430 2668
mp 11319 11431 2668
mp 11306 2668 2668
intro 11433
intro 11434
mp 11308 11432 11435
intro 11436
dne 11437
mp 5566 11438 2668
subst 1472 17 1 11439 8341
subst 11304 1 17 11440 8315
subst 11011 5 127 11303 11441
imp 1243 11016
all 11443
imp 11444 89
imp 11082 2876
all 11446
all 11447
= 480 11087
imp 11449 89
all 11450
imp 11451 89
+ 11092 127
= 17 11453
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
imp 11452 11458
imp 11459 89
imp 11460 89
imp 11448 11461
imp 11462 89
imp 11463 89
imp 571 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
imp 1137 11131
all 11473
imp 11474 89
imp 11475 11010
imp 11472 11476
spec 10546 3975 10547
spec 11477 8 11478
mp 10973 11479 2668
imp 595 10291
all 11481
imp 258 10291
all 11483
imp 5693 11484
spec 1440 142 2668
spec 11485 755 11486
imp 11015 10291
all 11488
= 1559 1934
imp 11490 89
all 11491
imp 11492 89
= 3236 2261
imp 11494 89
all 11495
imp 11496 89
imp 11130 1427
all 11498
imp 11499 5693
imp 11497 11500
spec 5825 3975 5826
spec 11501 755 11502
= 3962 3975
spec 11491 591 2668
= 1 1934
subst 11506 3975 3962 3980 11297
mp 11504 11505 11507
intro 11508
mp 11493 11503 11509
imp 258 10365
all 11511
imp 5791 11512
spec 1440 755 2668
spec 11513 3975 11514
mp 11444 11515 2668
mp 11489 11510 11516
mp 11482 11487 11517
mp 5564 2668 11518
intro 11519
mp 11445 11480 11520
subst 11010 8 2365 11442 11521
mp 10939 2668 11522
intro 11523
s 18
= 11525 5927
= 11525 25
mp 11305 2668 2668
intro 11528
intro 11529
mp 11308 11432 11530
intro 11531
dne 11532
mp 5564 11533 2668
subst 1472 17 208 11534 8341
= 11525 1
+ 5 208
+ 17 6
= 1 11538
= 11538 1
= 11538 25
refl 11537
law 11542
subst 11541 208 298 6691 11543
subst 11540 7825 8582 8627 11544
subst 11539 11537 8582 11545 11543
= 11525 208
refl 9
law 11548
subst 11547 8 13 8619 11549
subst 11536 10555 10623 10656 11550
subst 11536 10623 8582 10639 11551
subst 11536 8582 11537 11546 11552
subst 11527 208 17 11535 11553
subst 11526 5 127 11303 11554
= 400 10985
imp 11556 89
all 11557
imp 11558 89
+ 10990 394
= 17 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 11559 11565
imp 11566 89
imp 11567 89
imp 10982 11568
imp 11569 89
imp 11570 89
imp 571 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
imp 11474 11579
imp 11472 11580
spec 10699 3975 10700
spec 11581 8 11582
mp 10973 11583 2668
imp 258 11131
all 11585
imp 11499 11586
spec 1440 3975 2668
spec 11587 755 11588
imp 11482 89
imp 10512 11590
imp 11591 89
imp 11489 11592
imp 11592 11489
imp 11594 89
imp 11593 11595
imp 5693 89
imp 10460 11597
imp 11598 89
imp 11499 11599
imp 11599 11499
imp 11601 89
imp 11600 11602
imp 11603 89
spec 10594 142 10595
spec 11604 755 11605
mp 11594 2668 2668
intro 11607
intro 11608
mp 11596 11606 11609
intro 11610
dne 11611
= 3651 901
imp 11613 89
all 11614
imp 11615 89
mp 3647 2668 2668
intro 11617
intro 11618
mp 3649 2668 11619
intro 11620
dne 11621
spec 3646 1 11622
mp 1137 11623 2668
mp 260 11624 2668
subst 1137 1 901 11625 2668
mp 11616 2668 11626
intro 11627
dne 11628
intro 11629
intro 11630
gen 11631
mp 10512 2668 11632
spec 11513 142 11514
mp 5564 11634 2668
mp 11482 11633 11635
intro 11636
mp 11592 11612 11637
mp 11489 11589 11638
mp 11444 11584 11639
subst 11010 9 2365 11555 11640
mp 10939 2668 11641
intro 11642
mp 5566 11524 11643
intro 11644
dne 11645
intro 11646
= 2418 11087
imp 11648 89
all 11649
imp 11650 89
+ 11092 2416
= 17 11652
imp 11653 89
all 11654
imp 11655 89
imp 11656 89
imp 11651 11657
imp 11658 89
imp 11659 89
imp 11448 11660
imp 11661 89
imp 11662 89
imp 571 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 10510 11671
imp 11112 11672
= 480 2882
imp 11674 89
all 11675
imp 11676 89
+ 2887 127
= 17 11678
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 11677 11683
imp 11684 89
imp 11685 89
imp 10765 11686
imp 11687 89
imp 11688 89
imp 571 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 11146 7385
all 11698
all 11699
= 1968 11151
imp 11701 89
all 11702
imp 11703 89
+ 11156 1966
= 17 11705
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
imp 11704 11710
imp 11711 89
imp 11712 89
imp 11700 11713
imp 11714 89
imp 11715 89
imp 571 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11697 11724
imp 11176 11725
all 11726
spec 11727 5 2668
spec 11673 1 11728
mp 11078 11729 2668
mp 10893 11730 2668
mp 10973 11647 11731
mp 10939 2668 11732
intro 11733
gen 11734
mp 10895 10900 11735
intro 11736
dne 11737
mp 10882 2668 11738
intro 11739
gen 11740
mp 10841 10846 11741
intro 11742
dne 11743
intro 11744
intro 11745
gen 11746
gen 11747
intro 11748
intro 11749
intro 11750
gen 11751
gen 11752
gen 11753
mp 2069 10815 11754
intro 11755
= 330 739
imp 11757 89
all 11758
imp 11759 89
= 1592 1686
imp 11761 89
all 11762
imp 11763 89
= 59 3237
imp 11765 89
all 11766
imp 11767 89
imp 11768 1427
all 11769
imp 759 1427
all 11771
imp 11770 11772
imp 11764 11773
imp 1429 5689
imp 4750 11775
all 11776
spec 1435 17 2668
spec 11777 69 11778
spec 11774 1 11779
= 69 69
spec 11758 5 2668
refl 69
law 11783
mp 11781 11782 11784
intro 11785
mp 11760 11780 11786
mp 1888 11787 2668
mp 1431 2668 11788
= 70 739
imp 11790 89
all 11791
imp 11792 89
= 330 1686
imp 11794 89
all 11795
imp 11796 89
imp 11770 1431
imp 11797 11798
imp 1429 11772
imp 4071 11800
all 11801
spec 1435 5 2668
spec 11802 69 11803
spec 11799 1 11804
= 3455 69
spec 11791 17 2668
= 1 739
spec 9197 5 9198
subst 11808 69 3455 11809 11784
mp 11806 11807 11810
intro 11811
mp 11793 11805 11812
mp 1888 11813 2668
mp 1429 11789 11814
intro 11815
intro 11816
mp 1892 2668 11817
imp 1886 510
imp 510 1886
imp 11820 89
imp 11819 11821
imp 258 5502
all 11823
imp 258 5562
all 11825
imp 11768 880
imp 880 11768
imp 11828 89
imp 11827 11829
imp 11830 89
imp 11826 11831
* 591 17
= 59 11833
imp 11834 89
all 11835
imp 11836 89
imp 11837 258
imp 258 11837
imp 11839 89
imp 11838 11840
imp 11841 89
imp 11484 11842
all 11843
spec 1881 127 2668
spec 11844 17 11845
spec 11832 1 11846
imp 510 5502
all 11848
= 70 127
imp 11850 89
all 11851
imp 11852 89
imp 1431 1429
imp 11853 11854
spec 1435 1 2668
spec 1434 5 11856
spec 11855 127 11857
mp 258 11858 2668
imp 5689 11826
spec 1440 127 2668
spec 11860 5 11861
mp 2071 11862 2668
mp 11849 11859 11863
mp 11824 11847 11864
mp 11819 2668 2668
intro 11866
intro 11867
mp 11822 11865 11868
intro 11869
dne 11870
mp 1886 11871 2668
mp 510 8015 11872
mp 258 11873 2668
intro 11874
intro 11875
gen 11876
intro 11877
mp 1429 2668 2668
intro 11879
intro 11880
mp 1890 2668 11881
intro 11882
dne 11883
mp 1429 11878 11884
intro 11885
mp 1431 2668 2668
intro 11887
intro 11888
mp 1890 2668 11889
intro 11890
dne 11891
mp 1431 11886 11892
intro 11893
mp 1891 11894 2668
intro 11895
mp 1893 11818 11896
intro 11897
gen 11898
gen 11899
gen 11900
mp 1899 11756 11901
intro 11902
imp 1827 258
imp 258 1827
imp 11905 89
imp 11904 11906
= 59 2462
imp 11908 89
all 11909
imp 11910 89
imp 11911 510
imp 510 11911
imp 11913 89
imp 11912 11914
imp 11915 89
imp 11824 11916
= 59 161
imp 11918 89
all 11919
imp 11920 89
imp 11921 880
imp 880 11921
imp 11923 89
imp 11922 11924
imp 11925 89
imp 1438 11926
all 11927
spec 1870 5 2668
spec 11928 17 11929
spec 11917 1 11930
mp 1873 11931 2668
mp 11904 2668 2668
intro 11933
intro 11934
mp 11907 11932 11935
intro 11936
dne 11937
subst 291 69 3455 11809 2668
mp 1827 11938 11939
intro 11940
mp 1874 2668 11941
= 70 163
imp 11943 89
all 11944
imp 11945 89
imp 11853 11946
spec 671 1 2668
spec 670 5 11948
spec 11947 17 11949
mp 258 11950 2668
subst 291 3455 69 11810 11951
intro 11952
mp 1875 11942 11953
intro 11954
intro 11955
gen 11956
gen 11957
gen 11958
mp 1882 11903 11959
intro 11960
* 17 51
spec 53 17 2668
= 59 163
imp 11964 89
all 11965
imp 11966 89
imp 510 1846
imp 258 11968
all 11969
imp 11970 89
imp 1842 11971
imp 11972 89
imp 11973 89
imp 97 11974
imp 11975 89
= 55 127
imp 11977 89
all 11978
imp 11979 89
imp 880 1846
imp 510 11981
all 11982
imp 11983 89
imp 11980 11984
imp 11985 89
imp 11986 89
imp 1842 11987
imp 11988 89
* 142 51
= 59 11990
imp 11991 89
all 11992
imp 11993 89
imp 1886 11994
imp 11921 11995
imp 11989 11996
= 55 142
imp 11998 89
all 11999
imp 12000 89
imp 759 1846
imp 880 12002
all 12003
imp 12004 89
imp 12001 12005
imp 12006 89
imp 12007 89
imp 11980 12008
imp 12009 89
= 59 11962
imp 12011 89
all 12012
imp 12013 89
imp 1822 12014
imp 1827 12015
imp 12010 12016
all 12017
imp 595 880
imp 759 12019
all 12020
imp 12021 89
imp 1799 12022
imp 12023 89
imp 12024 89
imp 1803 12025
imp 12026 89
imp 1817 1827
imp 1822 12028
imp 12027 12029
all 12030
all 12031
spec 1834 1 2668
spec 1833 5 12033
spec 12032 51 12034
spec 12018 17 12035
spec 11997 1 12036
spec 1857 1 2668
spec 1856 5 12038
mp 1438 12039 2668
mp 11976 12037 12040
= 4064 70
spec 11965 17 2668
= 1 163
refl 70
law 12045
subst 12044 70 4064 9199 12046
mp 12042 12043 12047
intro 12048
mp 11967 12041 12049
mp 1862 12050 2668
subst 291 11962 17 11963 12051
intro 12052
mp 1863 2668 12053
= 70 1590
imp 12055 89
all 12056
imp 12057 89
imp 7997 12058
spec 670 17 11948
spec 12059 5 12060
mp 510 12061 2668
intro 12062
mp 1864 12054 12063
intro 12064
intro 12065
gen 12066
gen 12067
gen 12068
mp 1871 11961 12069
intro 12070
spec 97 5 2668
mp 1842 2668 12072
spec 97 1 2668
mp 97 2668 12074
spec 1837 1 2668
spec 1836 51 12076
mp 258 8016 2668
mp 259 12077 12078
intro 12079
intro 12080
gen 12081
mp 1849 12075 12082
intro 12083
mp 1852 12073 12084
intro 12085
intro 12086
gen 12087
gen 12088
mp 1858 12071 12089
intro 12090
subst 338 5 1 2668 5112
intro 12092
gen 12093
gen 12094
mp 1838 12091 12095
intro 12096
= 59 6422
imp 12098 89
all 12099
imp 12100 89
= 59 2465
imp 12102 89
all 12103
imp 12104 89
* 142 901
= 59 12106
imp 12107 89
all 12108
imp 12109 89
= 59 3962
imp 12111 89
all 12112
imp 12113 89
imp 12114 258
imp 12110 12115
all 12116
imp 12117 89
imp 12105 12118
imp 12119 89
imp 12120 89
imp 12101 12121
imp 12122 89
imp 12123 89
all 12124
= 59 6414
imp 12126 89
all 12127
imp 12128 89
imp 12129 1509
all 12130
imp 12131 89
imp 258 12132
imp 12133 89
imp 12134 89
imp 12110 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
* 5 142
spec 1779 12141 2668
spec 12140 6648 12142
= 70 2462
imp 12144 89
all 12145
imp 12146 89
= 330 2465
imp 12148 89
all 12149
imp 12150 89
= 330 6422
imp 12152 89
all 12153
imp 12154 89
mp 12120 2668 2668
intro 12156
intro 12157
mp 12122 2668 12158
intro 12159
dne 12160
mp 12117 2668 2668
intro 12162
intro 12163
mp 12119 12161 12164
intro 12165
dne 12166
spec 12116 17 12167
= 1813 1813
spec 12153 755 2668
refl 1813
law 12171
mp 12169 12170 12172
intro 12173
mp 12155 12168 12174
= 1818 1818
spec 12149 142 2668
refl 1818
law 12178
mp 12176 12177 12179
intro 12180
mp 12151 12175 12181
= 330 3399
imp 12183 89
all 12184
imp 12185 89
= 70 3399
imp 12187 89
all 12188
imp 12189 89
imp 338 2856
imp 1617 12191
imp 291 3300
imp 4750 12193
all 12194
spec 342 17 2668
spec 12195 5 12196
spec 12192 2462 12197
= 330 3962
imp 12199 89
all 12200
imp 12201 89
= 330 12106
imp 12203 89
all 12204
imp 12205 89
= 59 2454
imp 12207 89
all 12208
imp 12209 89
imp 12210 510
imp 12129 12211
= 70 3962
imp 12213 89
all 12214
imp 12215 89
all 12212
imp 12217 89
imp 12216 12218
= 70 12106
imp 12220 89
all 12221
imp 12222 89
imp 12219 89
imp 12224 89
imp 12223 12225
mp 12224 2668 2668
intro 12227
intro 12228
mp 12226 2668 12229
intro 12230
dne 12231
mp 12217 2668 2668
intro 12233
intro 12234
mp 12219 12232 12235
intro 12236
dne 12237
spec 12212 17 12238
mp 12206 12239 2668
mp 12202 12240 2668
mp 334 12198 12241
= 59 3944
imp 12243 89
all 12244
imp 12245 89
* 8049 1
= 12247 1557
imp 12248 89
all 12249
imp 12250 89
imp 291 12251
* 11833 1
= 12253 3967
imp 12254 89
all 12255
imp 12256 89
imp 291 12257
all 12258
spec 1788 127 2668
spec 12259 1 12260
spec 12252 142 12261
imp 1243 595
imp 1137 12263
= 1559 591
imp 12265 89
all 12266
imp 12267 89
all 12264
imp 12269 89
imp 12268 12270
= 1559 901
imp 12272 89
all 12273
imp 12274 89
imp 12271 89
imp 12276 89
imp 12275 12277
mp 12276 2668 2668
intro 12279
intro 12280
mp 12278 2668 12281
intro 12282
dne 12283
mp 12269 2668 2668
intro 12285
intro 12286
mp 12271 12284 12287
intro 12288
dne 12289
spec 12264 1 12290
* 1590 1
= 12292 12106
imp 12293 89
all 12294
imp 12295 89
imp 1739 89
= 142 0
imp 12298 89
imp 12251 291
imp 12299 12300
imp 12257 291
imp 3247 12302
all 12303
spec 1794 127 2668
spec 12304 1 12305
spec 12301 591 12306
mp 12297 12307 2668
= 1 1590
refl 330
law 12310
subst 12309 330 5 2668 12311
mp 12223 2668 2668
intro 12313
intro 12314
mp 12226 2668 12315
intro 12316
dne 12317
subst 12129 5 330 12312 12318
mp 12296 12308 12319
mp 1243 12291 12320
= 12292 3962
imp 12322 89
all 12323
imp 12324 89
spec 12301 755 12306
mp 12297 12326 2668
mp 12216 2668 2668
intro 12328
intro 12329
mp 12219 12232 12330
intro 12331
dne 12332
subst 12210 5 330 12312 12333
mp 12325 12327 12334
mp 595 12321 12335
mp 759 12262 12336
subst 12246 330 5 2668 12337
mp 12190 12242 12338
mp 12186 2668 12339
intro 12340
gen 12341
mp 337 12182 12342
intro 12343
dne 12344
mp 12147 2668 12345
intro 12346
gen 12347
mp 12125 12143 12348
intro 12349
dne 12350
mp 1827 2668 12351
intro 12352
= 1 1823
= 5909 0
subst 515 5 0 2668 5628
subst 12355 0 5 12356 5130
refl 3455
law 12358
subst 12354 3455 0 12357 12359
spec 102 1 2668
subst 291 0 3455 12360 12361
mp 1827 2668 12362
intro 12363
mp 293 12353 12364
intro 12365
dne 12366
intro 12367
intro 12368
intro 12369
gen 12370
gen 12371
gen 12372
gen 12373
gen 12374
mp 1835 12097 12375
intro 12376
spec 332 1 2668
= 142 208
imp 12379 89
all 12380
spec 213 127 2668
mp 12297 12382 2668
= 163 17
* 163 208
= 12385 235
* 161 208
* 127 208
= 12387 12388
= 161 127
imp 12389 12390
* 4673 208
= 12392 236
= 4673 5
imp 12393 12394
all 12395
spec 244 163 2668
spec 12396 17 12397
spec 12391 1 12398
* 161 1
= 12400 330
* 161 755
= 12402 1
* 1686 5
* 3237 17
= 12405 1
spec 2998 17 2999
subst 12406 161 1818 12407 2668
* 5 2462
= 1 12405
* 2462 5
* 3399 17
= 12412 1
* 127 12141
* 142 1813
= 12415 1
* 6648 142
* 1818 1
* 17 1592
= 12418 12419
* 163 1
* 127 59
= 12421 12422
all 12423
spec 86 5 2668
spec 12424 127 12425
spec 12420 142 12426
* 163 142
= 12402 2997
refl 12428
law 12430
subst 12429 163 6648 9596 12431
= 1 12402
* 142 70
= 12400 12434
spec 4669 5 4670
spec 12435 142 12436
subst 12433 12428 12414 12437 12431
subst 12416 12428 12417 12432 12438
subst 12416 12417 12409 12427 12439
* 127 1590
* 142 8049
= 12442 1592
spec 2998 5 2999
refl 12441
law 12445
subst 12443 1590 12141 12444 12446
spec 4704 5 4705
subst 12413 12441 12414 12447 12448
subst 12413 12414 12409 12440 12449
= 12405 4064
refl 12404
law 12452
subst 12451 1686 2462 4691 12453
subst 12406 12411 12409 12450 12454
subst 12410 12404 12409 12455 12453
subst 12403 12417 12409 12427 12432
subst 12403 12409 12404 12456 12457
subst 12403 12404 1818 12408 12458
subst 12401 142 208 2668 12459
mp 12386 12399 12460
mp 12384 2668 12461
intro 12462
gen 12463
mp 12381 12383 12464
intro 12465
dne 12466
mp 288 12378 12467
intro 12468
mp 334 2668 12469
intro 12470
gen 12471
mp 1784 2668 12472
intro 12473
dne 12474
intro 12475
intro 12476
gen 12477
gen 12478
gen 12479
mp 1795 12377 12480
intro 12481
* 1686 1
= 12483 161
imp 12484 89
all 12485
imp 12486 89
spec 12485 1 2668
= 12404 1
* 127 70
* 142 163
= 12491 1592
refl 12490
law 12493
subst 12492 70 5 2668 12494
* 1 1823
= 1 12491
= 12491 1
* 127 4064
* 142 6648
= 12500 1
* 1 739
* 5 1686
= 12503 59
spec 9594 17 9595
refl 12502
law 12506
subst 12504 739 1823 12505 12507
* 5909 17
* 12141 1
* 5 1592
= 12510 12511
spec 86 1 2668
spec 85 127 12513
spec 12512 17 12514
* 330 17
* 1590 127
= 12517 5909
spec 9594 1 9595
refl 12516
law 12520
subst 12518 330 5909 12519 12521
= 1 12517
* 142 59
= 12292 12524
spec 4669 1 4670
spec 12525 17 12526
subst 12523 12516 12499 12527 12521
subst 12501 12516 12509 12522 12528
subst 12501 12509 12502 12515 12529
subst 12501 12502 12496 12508 12530
subst 12492 70 4064 9199 12494
subst 12498 12499 12496 12531 12532
subst 12497 12490 12496 12533 12494
* 1823 1
= 12411 1
* 17 5909
= 12414 1
* 4064 127
* 6648 1
* 5 330
= 12540 12541
spec 85 17 12513
spec 12542 127 12543
* 70 127
= 12428 2995
refl 12545
law 12547
subst 12546 70 4064 9199 12548
= 1 12428
all 12525
spec 86 17 2668
spec 12551 1 12552
spec 12423 127 12553
subst 12550 12545 12537 12554 12548
subst 12538 12545 12539 12549 12555
subst 12538 12539 12496 12544 12556
* 17 330
= 12441 330
refl 12558
law 12560
subst 12559 330 5909 12519 12561
* 2462 1
* 127 1592
= 12563 12564
spec 12551 127 12552
spec 12565 1 12566
subst 12536 12558 12537 12562 12567
subst 12536 12537 12496 12557 12568
= 12404 64
refl 1781
law 12571
subst 12570 739 1823 12505 12572
subst 12489 12535 12496 12569 12573
subst 12489 12496 12490 12534 12574
subst 12489 12490 163 12495 12575
mp 1782 12488 12576
intro 12577
mp 12487 2668 12578
intro 12579
gen 12580
mp 290 2668 12581
intro 12582
dne 12583
intro 12584
gen 12585
gen 12586
gen 12587
mp 1789 12482 12588
intro 12589
= 25 17
imp 12591 89
all 12592
imp 12593 89
= 128 127
imp 12595 89
all 12596
imp 12597 89
imp 759 1509
all 12599
imp 12600 89
imp 258 12601
imp 12602 89
imp 12603 89
imp 880 12604
imp 12605 89
imp 12606 89
all 12607
imp 12608 89
imp 12598 12609
= 25 142
imp 12611 89
all 12612
imp 12613 89
imp 12614 1774
all 12615
spec 1777 5 2668
spec 12616 5 12617
spec 12610 1 12618
spec 107 5 2668
mp 12594 12619 12620
gen 12621
gen 12622
mp 1780 12590 12623
intro 12624
= 25 394
imp 12626 89
all 12627
imp 12628 89
imp 12629 1774
all 12630
all 12631
imp 1777 12632
all 12633
= 25 0
imp 12635 89
all 12636
imp 12637 89
imp 12638 1774
all 12639
all 12640
ind 1777
imp 510 1447
all 12643
imp 12644 89
imp 92 12645
imp 12646 89
imp 12647 89
imp 258 12648
imp 12649 89
spec 1772 1 2668
= 70 17
imp 12652 89
all 12653
imp 12654 89
imp 510 510
imp 258 12656
all 12657
imp 12658 89
imp 12655 12659
imp 12660 89
imp 12661 89
imp 291 12662
imp 12663 89
spec 1445 5 2668
mp 12638 12665 2668
subst 515 5 0 12666 5628
spec 1455 1 2668
subst 12664 0 5 12667 12668
mp 12650 12651 12669
intro 12670
intro 12671
gen 12672
gen 12673
mp 12641 12642 12674
imp 1471 261
= 1474 17
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
imp 806 12681
imp 12682 89
imp 876 12683
imp 12684 89
imp 12676 12685
imp 12686 89
imp 12687 89
all 12688
spec 1507 1 2668
spec 1506 5 12690
imp 1765 89
all 12692
imp 12693 89
imp 1643 89
all 12695
= 25 755
imp 12697 89
all 12698
imp 12699 89
imp 12700 1774
= 25 591
imp 12702 89
all 12703
imp 12704 89
imp 12705 1774
all 12706
spec 12707 1 2668
spec 12701 17 12708
= 7 434
imp 12710 89
all 12711
imp 12712 89
spec 247 1 2668
spec 246 127 12714
= 128 434
imp 12716 89
all 12717
imp 12718 89
imp 1012 201
imp 1745 12720
spec 3063 17 3064
spec 12721 394 12722
mp 12684 2668 2668
intro 12724
intro 12725
mp 12686 2668 12726
intro 12727
dne 12728
imp 8328 89
= 2 127
imp 12731 89
all 12732
imp 12733 89
imp 3255 302
imp 112 12735
spec 225 0 2668
spec 12736 17 12737
spec 112 17 2668
mp 12734 12738 12739
refl 0
law 12741
subst 206 0 17 2668 12742
mp 1471 2668 12743
intro 12744
mp 12730 12740 12745
mp 876 12729 12746
mp 806 2668 2668
intro 12748
intro 12749
mp 12682 12747 12750
intro 12751
dne 12752
mp 806 12723 12753
mp 12719 12754 2668
mp 12713 12715 12755
mp 754 12709 12756
imp 595 1627
all 12758
imp 12759 89
imp 880 12760
imp 12761 89
imp 12762 89
imp 759 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
spec 12766 1 2668
= 17 127
imp 12298 12770
= 298 755
imp 12772 89
all 12773
imp 12774 89
+ 1559 127
= 12776 142
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
imp 1685 12781
imp 12782 89
imp 12775 12783
imp 12784 89
imp 12771 12785
imp 12786 89
imp 595 258
imp 880 12788
all 12789
imp 12790 89
imp 759 12791
imp 12792 89
imp 12793 89
imp 510 12794
imp 12795 89
imp 12796 12765
imp 12787 12797
= 5 142
imp 3246 12799
+ 3236 17
= 12801 755
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
imp 1059 12806
imp 12807 89
imp 3253 12808
imp 12809 89
imp 12800 12810
imp 12811 89
imp 1243 258
imp 510 12813
all 12814
imp 12815 89
imp 595 12816
imp 12817 89
imp 12818 89
imp 258 12819
imp 12820 89
imp 1243 12788
all 12822
imp 12823 89
imp 759 12824
imp 12825 89
imp 12826 89
imp 595 12827
imp 12828 89
imp 12821 12829
imp 12812 12830
all 12831
= 591 0
imp 12833 1740
= 298 901
imp 12835 89
all 12836
imp 12837 89
+ 3623 17
= 12839 127
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
imp 1286 12844
imp 12845 89
imp 12838 12846
imp 12847 89
imp 12834 12848
imp 12849 89
imp 1137 258
imp 510 12851
all 12852
imp 12853 89
imp 1243 12854
imp 12855 89
imp 12856 89
imp 258 12857
imp 12858 89
imp 1137 1518
all 12860
imp 12861 89
imp 510 12862
imp 12863 89
imp 12864 89
imp 1243 12865
imp 12866 89
imp 12859 12867
imp 12850 12868
all 12869
all 12870
spec 1770 127 2668
spec 12871 17 12872
spec 12832 5 12873
spec 12798 1 12874
mp 1757 12875 2668
mp 1643 12876 2668
mp 1765 12769 12877
intro 12878
mp 12768 2668 12879
intro 12880
gen 12881
mp 12696 12757 12882
intro 12883
dne 12884
mp 12694 2668 12885
intro 12886
gen 12887
mp 12689 12691 12888
intro 12889
dne 12890
mp 1774 2668 12891
intro 12892
subst 12664 0 5 12356 12668
mp 12650 12651 12894
intro 12895
mp 1774 2668 12896
intro 12897
mp 293 12893 12898
intro 12899
dne 12900
intro 12901
gen 12902
gen 12903
intro 12904
gen 12905
mp 12634 12675 12906
mp 1778 12625 12907
intro 12908
imp 759 12788
all 12910
imp 12911 89
imp 759 12912
imp 12913 89
imp 12914 89
imp 880 12915
imp 12916 89
imp 12917 12765
imp 595 1509
all 12919
imp 12920 89
imp 258 12921
imp 12922 89
imp 12923 89
imp 759 12924
imp 12925 89
imp 510 12788
all 12927
imp 12928 89
imp 759 12929
imp 12930 89
imp 12931 89
imp 258 12932
imp 12933 89
imp 12926 12934
all 12935
spec 1529 17 2668
spec 12936 127 12937
spec 12918 1 12938
+ 142 1559
= 1568 12940
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
all 12945
imp 12946 89
+ 142 3967
+ 755 3236
= 12948 12949
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
all 12954
imp 12955 89
imp 12796 12917
imp 12956 12957
+ 755 4032
+ 127 3623
= 12959 12960
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 759 12813
all 12968
imp 12969 89
imp 595 12970
imp 12971 89
imp 12972 89
imp 880 12973
imp 12974 89
imp 12975 12821
imp 12967 12976
all 12977
+ 142 3988
+ 127 3651
= 12979 12980
imp 12981 89
all 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 880 12851
all 12988
imp 12989 89
imp 1243 12990
imp 12991 89
imp 12992 89
imp 510 12993
imp 12994 89
imp 12995 12859
imp 12987 12996
all 12997
all 12998
spec 1648 127 2668
spec 12999 5 13000
spec 12978 17 13001
spec 12958 1 13002
imp 12298 1472
+ 1559 5
= 13005 142
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
imp 1695 13010
imp 13011 89
imp 12775 13012
imp 13013 89
imp 13004 13014
imp 13015 89
+ 17 3967
= 13017 12949
imp 13018 89
all 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
imp 13016 13024
imp 292 2502
= 1492 755
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
imp 317 13031
imp 13032 89
imp 443 13033
imp 13034 89
imp 13026 13035
imp 13036 89
+ 591 330
= 1545 13038
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 13037 13045
all 13046
spec 1737 17 2668
spec 13047 127 13048
spec 13025 5 13049
mp 1757 13050 2668
mp 12947 13003 13051
mp 1643 13052 2668
mp 1635 12939 13053
intro 13054
intro 13055
gen 13056
gen 13057
gen 13058
gen 13059
mp 1771 12909 13060
intro 13061
imp 1471 206
+ 163 1
= 13064 142
imp 13065 89
imp 1654 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
imp 876 13071
imp 13072 89
imp 13063 13073
imp 13074 89
imp 13075 89
all 13076
= 1457 755
imp 13078 89
imp 806 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
imp 443 13084
imp 13085 89
imp 1672 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
spec 1680 17 2668
spec 13091 5 13092
+ 755 1592
= 1591 13094
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
spec 13099 1 2668
+ 5 70
+ 127 8273
= 13103 13104
spec 1729 0 2668
= 1545 1
+ 163 17
= 13108 1
* 127 0
+ 142 13110
= 1 13111
= 13111 1
add0 127
law 13114
= 13111 143
mul0 17
law 13117
refl 13104
law 13119
subst 13116 8273 0 13118 13120
subst 13113 7139 127 13115 13121
subst 13112 13104 127 13122 13120
= 5 127
imp 1471 13124
+ 330 17
= 13126 142
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
imp 1116 13131
imp 13132 89
imp 876 13133
imp 13134 89
imp 13125 13135
imp 13136 89
imp 1739 292
= 162 755
imp 13139 89
imp 1695 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
imp 750 13145
imp 13146 89
imp 13138 13147
imp 13148 89
imp 1739 2502
+ 1592 5
= 13151 755
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
imp 1654 13156
imp 13157 89
imp 750 13158
imp 13159 89
imp 13150 13160
imp 13161 89
imp 13162 13065
imp 13149 13163
imp 12298 292
+ 8049 1
= 13166 591
imp 13167 89
imp 8798 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
imp 12775 13173
imp 13174 89
imp 13165 13175
imp 13176 89
imp 12298 5912
= 13005 591
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 1695 13183
imp 13184 89
imp 12775 13185
imp 13186 89
imp 13178 13187
imp 13188 89
imp 13189 1697
imp 13177 13190
all 13191
= 1655 901
imp 13193 89
imp 1654 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 876 13199
imp 13200 89
imp 1650 13201
imp 13202 89
imp 1471 3277
= 1474 901
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
imp 806 13209
imp 13210 89
imp 876 13211
imp 13212 89
imp 13204 13213
imp 13214 89
= 1457 591
imp 13215 13216
imp 13203 13217
all 13218
all 13219
spec 1725 127 2668
spec 13220 17 13221
spec 13192 1 13222
spec 13164 5 13223
mp 13075 13224 2668
mp 13137 13225 2668
subst 13109 127 13104 13123 13226
+ 4064 5
= 1 13108
= 13108 42
refl 1492
law 13231
subst 13230 70 4064 9199 13232
subst 13229 1492 13228 13233 13232
+ 5 4064
spec 5954 4064 5955
= 1545 25
refl 13103
law 13238
subst 13237 70 4064 9199 13239
subst 13107 13235 13228 13236 13240
subst 13107 13228 1492 13234 13241
subst 13107 1492 13104 13227 13242
mp 13105 13106 13243
intro 13244
mp 1731 13102 13245
intro 13246
mp 13101 2668 13247
intro 13248
gen 13249
mp 13077 13093 13250
intro 13251
dne 13252
intro 13253
gen 13254
gen 13255
gen 13256
mp 1738 13062 13257
intro 13258
imp 1739 1471
+ 1686 1
= 13261 755
imp 13262 89
imp 1695 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 750 13268
imp 13269 89
imp 13260 13270
imp 13271 89
imp 13162 1659
imp 13272 13273
imp 750 13274
imp 13189 1700
imp 13177 13276
imp 12775 13277
all 13278
imp 13216 89
imp 806 13280
imp 13281 89
imp 13215 13282
imp 13203 13283
imp 876 13284
all 13285
all 13286
spec 1719 127 2668
spec 13287 17 13288
spec 13279 5 13289
spec 13275 1 13290
mp 876 13291 12746
mp 1666 13292 2668
mp 1485 13293 2668
mp 1458 2668 2668
intro 13295
intro 13296
mp 1460 13294 13297
intro 13298
dne 13299
mp 1458 2668 13300
intro 13301
= 828 1
mp 1473 2668 2668
intro 13304
intro 13305
mp 1484 2668 13306
intro 13307
dne 13308
mp 1471 13309 2668
= 828 13
= 739 1
= 739 4064
subst 13313 17 0 2668 11784
subst 13312 6602 0 6604 13314
refl 1457
law 13316
subst 13311 69 0 13315 13317
subst 13303 2 1 8312 13318
subst 13303 1 127 13310 13319
mp 1458 2668 13320
intro 13321
mp 1790 13302 13322
intro 13323
dne 13324
intro 13325
intro 13326
gen 13327
gen 13328
gen 13329
gen 13330
mp 1726 13259 13331
intro 13332
mp 1663 2668 2668
intro 13334
intro 13335
mp 1665 2668 13336
intro 13337
dne 13338
mp 876 13339 2668
= 828 142
imp 13341 89
imp 1745 13342
imp 13343 89
= 1746 755
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
imp 1745 13349
imp 13350 89
imp 1685 13346
imp 13352 89
+ 3237 1
= 13354 591
imp 13355 89
imp 8798 13356
imp 13357 89
= 127 1
imp 1740 89
imp 13359 13360
+ 1686 5
= 13362 755
imp 13363 89
imp 894 13364
imp 13365 89
= 480 591
imp 13367 89
all 13368
imp 13369 89
+ 3237 17
= 13371 591
imp 13372 89
imp 13370 13373
imp 13374 89
+ 1557 1
= 13376 591
imp 13377 89
imp 8798 13378
imp 13379 89
= 142 5
imp 13381 1703
imp 13382 89
imp 13380 13383
imp 13375 13384
= 435 901
imp 13386 89
all 13387
imp 13388 89
+ 2546 127
= 13390 901
imp 13391 89
imp 13389 13392
imp 13393 89
+ 3967 1
= 13395 901
imp 13396 89
imp 8892 13397
imp 13398 89
= 755 5
imp 13359 89
imp 13400 13401
imp 13402 89
imp 13399 13403
imp 13394 13404
all 13405
= 480 1066
imp 13407 89
all 13408
imp 13409 89
+ 3186 17
= 13411 1066
imp 13412 89
imp 13410 13413
imp 13414 89
= 7 1066
imp 13416 89
all 13417
imp 13418 89
+ 4032 1
= 13420 1066
imp 13421 89
imp 13419 13422
imp 13423 89
= 591 5
imp 13425 1703
imp 13426 89
imp 13424 13427
imp 13415 13428
all 13429
all 13430
= 480 1099
imp 13432 89
all 13433
imp 13434 89
+ 4316 17
= 13436 1099
imp 13437 89
imp 13435 13438
imp 13439 89
= 7 1099
imp 13441 89
all 13442
imp 13443 89
+ 3988 1
= 13445 1099
imp 13446 89
imp 13444 13447
imp 13448 89
imp 13449 1705
imp 13440 13450
all 13451
all 13452
all 13453
= 1687 1916
imp 13455 89
imp 1685 13456
imp 13457 89
= 1696 1916
imp 13459 89
imp 1695 13460
imp 13461 89
imp 13462 1705
imp 13458 13463
all 13464
all 13465
all 13466
all 13467
spec 1712 755 2668
spec 13468 142 13469
spec 13454 127 13470
spec 13431 5 13471
spec 13406 1 13472
spec 13385 17 13473
mp 13366 13474 2668
mp 13353 13475 2668
mp 1740 2668 2668
intro 13477
intro 13478
mp 13361 13476 13479
intro 13480
dne 13481
subst 13358 5 17 13482 2668
intro 13483
mp 1685 2668 2668
mp 13345 13485 2668
intro 13486
mp 13353 13484 13487
mp 1691 2668 13488
intro 13489
gen 13490
mp 13347 2668 13491
intro 13492
dne 13493
intro 13494
mp 13348 2668 2668
intro 13496
intro 13497
mp 13350 2668 13498
intro 13499
dne 13500
mp 13348 13495 13501
intro 13502
mp 1745 2668 2668
intro 13504
intro 13505
mp 13350 2668 13506
intro 13507
dne 13508
mp 1745 13503 13509
intro 13510
imp 1739 12799
imp 750 13351
imp 13513 89
imp 13512 13514
mp 13513 2668 2668
intro 13516
intro 13517
mp 13515 2668 13518
intro 13519
dne 13520
mp 750 13521 2668
mp 13351 13511 13522
intro 13523
mp 1656 2668 2668
intro 13525
intro 13526
mp 1658 2668 13527
intro 13528
dne 13529
mp 1656 13524 13530
intro 13531
mp 1654 2668 2668
intro 13533
intro 13534
mp 1658 2668 13535
intro 13536
dne 13537
mp 1654 13532 13538
intro 13539
mp 1659 13540 2668
mp 13344 2668 13541
intro 13542
gen 13543
mp 1661 13340 13544
intro 13545
dne 13546
intro 13547
intro 13548
intro 13549
gen 13550
gen 13551
gen 13552
gen 13553
mp 1720 13333 13554
intro 13555
= 755 208
imp 13557 89
all 13558
spec 729 142 2668
= 298 394
imp 13561 89
all 13562
imp 13563 89
= 298 434
imp 13565 89
all 13566
imp 13567 89
= 435 5
imp 13569 89
all 13570
imp 13571 89
imp 13572 302
imp 13568 13573
spec 3271 183 3272
spec 13574 142 13575
imp 112 655
spec 190 0 2668
spec 13577 17 13578
mp 12734 13579 12739
mp 13564 13576 13580
intro 13485
intro 13582
mp 1690 2668 13583
intro 13584
dne 13585
mp 1685 13581 13586
mp 12775 13560 13587
= 142 17
imp 1701 89
imp 13589 13590
imp 13591 89
= 435 6
imp 13593 89
all 13594
imp 13595 89
* 208 142
+ 13597 127
= 13598 591
imp 13599 89
imp 13596 13600
imp 13601 89
+ 6647 5
= 13603 591
imp 13604 89
imp 188 13605
imp 13606 89
= 128 755
imp 13608 89
all 13609
imp 13610 89
= 7483 127
imp 13612 89
all 13613
imp 13614 89
= 8 591
imp 13616 89
all 13617
imp 13618 89
= 755 1
imp 13619 13620
imp 9974 13621
spec 229 142 2668
spec 13622 17 13623
= 480 183
imp 13625 89
all 13626
imp 13627 89
+ 6652 17
= 13629 901
+ 58 142
= 13631 901
imp 13632 754
imp 13630 13633
imp 13628 13634
= 435 394
imp 13636 89
all 13637
imp 13638 89
* 183 5
+ 13640 127
= 13641 1066
* 183 1
+ 13643 755
= 13644 1066
imp 13645 219
imp 13642 13646
imp 13639 13647
all 13648
= 2727 434
imp 13650 89
all 13651
imp 13652 89
+ 2968 142
= 13654 1099
= 964 1099
imp 13656 219
imp 13655 13657
imp 13653 13658
all 13659
all 13660
= 946 1916
= 949 1916
imp 13663 219
imp 13662 13664
imp 944 13665
all 13666
all 13667
all 13668
= 946 2076
= 949 2076
imp 13671 219
imp 13670 13672
imp 944 13673
all 13674
all 13675
all 13676
all 13677
spec 958 591 2668
spec 13678 1 13679
spec 13669 5 13680
spec 13661 127 13681
spec 13649 17 13682
spec 13635 142 13683
mp 188 13684 2668
mp 13604 13685 2668
mp 13599 13686 2668
mp 13615 13624 13687
= 2727 183
imp 13689 89
all 13690
imp 13691 89
* 6 755
+ 13693 142
= 13694 901
+ 58 17
= 13696 901
imp 13697 13619
imp 13695 13698
imp 13692 13699
= 2775 394
imp 13701 89
all 13702
imp 13703 89
+ 13640 755
= 13705 1066
+ 13643 127
= 13707 1066
imp 13708 219
imp 13706 13709
imp 13704 13710
all 13711
= 4118 434
imp 13713 89
all 13714
imp 13715 89
+ 2968 591
= 13717 1099
imp 13718 13657
imp 13716 13719
all 13720
all 13721
spec 13669 127 13680
spec 13722 5 13723
spec 13712 142 13724
spec 13700 17 13725
mp 13596 13726 2668
mp 13599 13727 2668
mp 13604 13728 2668
mp 13611 13688 13729
mp 13589 2668 13730
+ 13597 5
= 13598 13732
= 7796 42
imp 13734 13589
= 7484 13
imp 13736 13400
all 13737
spec 46 127 2668
spec 13738 5 13739
spec 13735 13597 13740
= 13694 1
= 901 1
= 13629 13696
subst 5912 142 17 13730 5918
refl 13603
law 13746
subst 13744 17 142 13745 13747
= 1 13629
subst 13749 13603 591 2668 13747
subst 13743 13603 13732 13748 13750
subst 13742 591 13732 13751 2668
mp 13733 13741 13752
mp 1701 13731 13753
intro 13754
intro 13755
mp 13604 2668 2668
intro 13757
intro 13758
mp 13606 2668 13759
intro 13760
dne 13761
mp 13604 13756 13762
intro 13763
mp 188 2668 2668
intro 13765
intro 13766
mp 13606 2668 13767
intro 13768
dne 13769
mp 188 13764 13770
intro 13771
+ 5909 17
= 13773 901
imp 13774 89
imp 3060 13775
imp 13776 89
subst 13777 755 208 2668 2668
mp 13607 13772 13778
intro 13779
mp 13599 2668 2668
intro 13781
intro 13782
mp 13601 2668 13783
intro 13784
dne 13785
mp 13599 13780 13786
intro 13787
mp 13596 2668 2668
intro 13789
intro 13790
mp 13601 2668 13791
intro 13792
dne 13793
mp 13596 13788 13794
intro 13795
= 2727 5
imp 13797 89
all 13798
imp 13799 89
+ 2997 142
= 13801 901
imp 13802 89
imp 13800 13803
imp 13804 89
subst 13805 755 208 2668 2668
mp 13602 13796 13806
mp 13592 2668 13807
intro 13808
gen 13809
mp 13559 13588 13810
intro 13811
dne 13812
intro 13813
intro 13814
gen 13815
gen 13816
gen 13817
gen 13818
gen 13819
gen 13820
mp 1713 13556 13821
intro 13822
= 1457 142
imp 13824 89
imp 806 13825
imp 13826 89
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
all 13831
imp 13832 89
imp 302 13833
spec 1469 5 2668
spec 13834 1 13835
spec 12736 1 12737
mp 112 13837 3068
subst 206 0 1 2668 12742
mp 206 2668 13839
intro 13840
mp 3255 13838 13841
mp 302 13836 13842
imp 13077 89
imp 1739 206
imp 1700 89
all 13846
imp 13847 89
imp 750 13848
imp 13849 89
imp 13845 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
spec 13853 5 2668
imp 1659 13272
imp 1700 13177
all 13858
imp 13282 13203
all 13860
all 13861
spec 1670 127 2668
spec 13862 17 13863
spec 13859 5 13864
spec 13857 1 13865
mp 1461 13866 2668
mp 1666 13856 13867
intro 13868
mp 13855 2668 13869
intro 13870
gen 13871
mp 1463 2668 13872
intro 13873
dne 13874
mp 13844 2668 13875
intro 13876
gen 13877
mp 1466 13843 13878
intro 13879
dne 13880
mp 1679 2668 13881
intro 13882
= 0 0
imp 206 13884
+ 8272 1
= 13886 17
imp 13887 89
imp 317 13888
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 302 13893
imp 13894 89
imp 13885 13895
imp 13896 89
spec 1677 0 2668
intro 12742
mp 13885 2668 13899
spec 3256 1 3257
mp 302 13901 2668
mp 3254 13902 5127
intro 13903
dne 13904
intro 13905
mp 13894 13900 13906
intro 13907
mp 13897 13898 13908
intro 13909
mp 1679 2668 13910
intro 13911
mp 207 13883 13912
intro 13913
dne 13914
gen 13915
gen 13916
mp 1681 13823 13917
intro 13918
= 298 183
imp 13920 89
all 13921
imp 13922 89
imp 201 302
imp 13923 13924
spec 3271 208 3272
spec 13925 17 13926
spec 13577 1 13578
mp 112 13928 3068
mp 655 13927 13929
mp 1460 2668 12750
intro 13931
dne 13932
mp 806 13930 13933
mp 876 8329 13934
mp 8328 13935 8342
intro 13936
dne 13937
intro 13938
mp 1650 2668 13939
spec 1660 1 2668
mp 1461 13941 2668
intro 13942
intro 13943
mp 1663 13940 13944
intro 13945
intro 13946
gen 13947
gen 13948
gen 13949
gen 13950
mp 1671 13919 13951
intro 13952
+ 127 69
+ 0 70
= 13954 13955
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
spec 1555 1 2668
spec 1554 5 13963
+ 142 69
= 13965 13955
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
+ 142 70
= 13954 13973
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
+ 142 163
+ 755 330
= 13981 13982
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
+ 755 163
+ 17 330
= 13990 13991
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
= 13981 13991
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
all 14003
imp 14004 89
imp 13998 14005
imp 13989 14006
+ 755 1590
= 14008 1602
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
= 14008 1593
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
all 14020
imp 14021 89
imp 1600 14022
imp 14015 14023
all 14024
spec 1588 1 2668
spec 1587 5 14026
spec 14025 17 14027
spec 14007 0 14028
+ 127 70
= 13965 14030
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
all 14035
imp 14036 89
= 1545 13982
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
all 14042
imp 14043 89
imp 13998 14044
spec 1612 1 2668
spec 1611 17 14046
spec 14045 5 14047
= 70 755
imp 14049 89
all 14050
imp 14051 89
+ 755 3967
+ 17 3236
= 14053 14054
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
imp 14061 13998
imp 14052 14062
= 330 591
imp 14064 89
all 14065
imp 14066 89
+ 127 4032
+ 17 3623
= 14068 14069
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
all 14074
imp 14075 89
imp 14076 1600
imp 14067 14077
all 14078
spec 1622 1 2668
spec 1621 127 14080
spec 14079 17 14081
spec 14063 5 14082
mp 1632 2668 2668
intro 14084
intro 14085
mp 1634 2668 14086
intro 14087
dne 14088
mp 880 2668 2668
intro 14090
intro 14091
mp 1631 14089 14092
intro 14093
dne 14094
mp 880 14083 14095
mp 1567 14096 2668
mp 14037 14048 14097
mp 13980 14029 14098
spec 1625 1 2668
spec 1624 17 14100
mp 510 2668 2668
intro 14102
intro 14103
mp 1634 2668 14104
intro 14105
dne 14106
mp 510 14101 14107
mp 13972 14099 14108
mp 13962 13964 14109
mp 258 2668 14110
mp 880 2668 14095
imp 595 510
imp 759 14113
all 14114
imp 14115 89
imp 14052 14116
imp 14117 89
imp 14118 89
imp 7997 14119
mp 14118 2668 2668
intro 14121
intro 14122
mp 14120 2668 14123
intro 14124
dne 14125
mp 14115 2668 2668
intro 14127
intro 14128
mp 14117 14126 14129
intro 14130
dne 14131
spec 14114 1 14132
+ 755 69
= 14134 13955
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
spec 1554 127 13963
= 14134 13973
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
all 14147
imp 14148 89
+ 591 163
= 14150 13982
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
all 14155
imp 14156 89
= 14150 13991
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
imp 13998 14164
imp 14157 14165
+ 901 1590
= 14167 1602
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
= 14167 1593
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
all 14179
imp 14180 89
imp 1600 14181
imp 14174 14182
all 14183
spec 1587 127 14026
spec 14184 17 14185
spec 14166 0 14186
+ 755 70
= 13965 14188
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
spec 14045 127 14047
= 70 591
imp 14197 89
all 14198
imp 14199 89
= 12959 14069
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
imp 14207 13998
imp 14200 14208
= 330 901
imp 14210 89
all 14211
imp 14212 89
+ 127 3988
+ 17 3651
= 14214 14215
imp 14216 89
all 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
imp 14222 1600
imp 14213 14223
all 14224
spec 1621 142 14080
spec 14225 17 14226
spec 14209 127 14227
mp 759 14228 2668
+ 142 3236
= 14053 14230
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
+ 591 4032
= 14238 14069
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
+ 17 4032
+ 591 3623
= 14246 14247
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 14245 14254
+ 17 3988
= 14256 12980
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
imp 14222 14263
all 14264
spec 1612 142 2668
spec 14265 127 14266
spec 14255 17 14267
mp 14237 14268 2668
mp 12956 14229 14269
mp 14195 14196 14270
mp 14149 14187 14271
mp 510 14101 2668
mp 13972 14272 14273
mp 14141 14142 14274
mp 880 14133 14275
mp 759 14276 2668
intro 14277
intro 14278
gen 14279
mp 1637 14112 14280
intro 14281
mp 1640 14111 14282
intro 14283
intro 14284
intro 14285
gen 14286
gen 14287
gen 14288
gen 14289
mp 1649 13953 14290
intro 14291
+ 0 1592
= 1591 14293
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
all 14298
imp 14299 89
+ 17 13110
= 14301 1546
imp 14302 89
all 14303
imp 14304 89
spec 14298 0 2668
+ 5 8273
= 14307 13955
spec 14303 1 2668
= 14301 1
= 163 1
+ 0 163
= 1 14312
= 14312 1
+ 0 4064
spec 3 4064 2668
= 14312 2
refl 13955
law 14318
subst 14317 70 4064 9199 14319
subst 14314 14315 4064 14316 14320
subst 14313 13955 4064 14321 14319
subst 14311 4064 13955 14322 9199
subst 12044 70 5 2668 12046
subst 1702 70 13955 14323 14324
= 14301 25
refl 14307
law 14327
subst 14326 8273 0 13118 14328
subst 14310 5960 5 5966 14329
subst 14310 5 13955 14325 14330
mp 14308 14309 14331
intro 14332
mp 14305 14306 14333
intro 14334
mp 14300 2668 14335
intro 14336
gen 14337
mp 290 2668 14338
intro 14339
dne 14340
intro 14341
gen 14342
gen 14343
mp 1626 14292 14344
intro 14345
+ 127 3236
= 12948 14347
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
+ 142 3623
= 12959 14355
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
+ 591 3988
+ 755 3651
= 14363 14364
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
* 901 739
+ 755 14372
= 14373 14355
imp 14374 89
all 14375
imp 14376 89
spec 14369 69 2668
* 591 69
+ 142 14379
* 591 70
+ 127 14381
= 14380 14382
spec 14375 70 2668
= 14373 1
* 11833 5
+ 142 14386
* 901 127
* 14388 17
+ 755 14389
= 14390 1
+ 755 11833
= 14392 1
= 12948 1
+ 127 12253
* 14388 5
+ 142 14396
= 14397 1
* 17 591
* 1 14399
+ 14400 127
* 901 163
+ 142 14402
= 1 14403
= 14403 1
+ 127 14400
spec 7797 14400 7798
= 14403 143
= 14402 1
* 591 4064
* 901 6648
= 14411 1
* 1 11833
* 5 14388
= 14414 59
spec 3956 17 3957
refl 14413
law 14417
subst 14415 11833 14399 14416 14418
* 3978 17
* 5 901
* 14421 1
* 5 3623
= 14422 14423
spec 85 591 12513
spec 14424 17 14425
* 3236 17
* 4032 127
= 14428 5909
spec 3956 1 3957
refl 14427
law 14431
subst 14429 3236 3978 14430 14432
= 1 14428
spec 3992 1 3993
spec 4035 17 14435
subst 14434 14427 14410 14436 14432
subst 14412 14427 14420 14433 14437
subst 14412 14420 14413 14426 14438
subst 14412 14413 14400 14419 14439
= 14402 3623
refl 14381
law 14442
subst 14441 70 4064 9199 14443
subst 14409 14410 14400 14440 14444
refl 14382
law 14446
subst 14408 14381 14400 14445 14447
subst 14405 14406 14401 14407 14448
subst 14404 14382 14401 14449 14447
= 14397 143
= 14396 1
* 14399 1
* 2691 5
= 14454 1
* 17 3978
* 127 14421
= 14457 1
* 4064 591
spec 12542 591 12543
* 70 591
* 163 901
= 14462 3955
refl 14461
law 14464
subst 14463 70 4064 9199 14465
= 1 14462
spec 12423 591 12553
subst 14467 14461 14456 14468 14465
subst 14458 14461 14459 14466 14469
subst 14458 14459 14400 14460 14470
* 17 3236
* 127 4032
= 14473 330
refl 14472
law 14475
subst 14474 3236 3978 14430 14476
* 2691 1
* 127 3623
= 14478 14479
spec 12551 591 12552
spec 14480 1 14481
subst 14455 14472 14456 14477 14482
subst 14455 14456 14400 14471 14483
= 14396 64
refl 12253
law 14486
subst 14485 11833 14399 14416 14487
subst 14452 14453 14400 14484 14488
refl 14395
law 14490
subst 14451 12253 14400 14489 14491
subst 14398 14406 14401 14407 14492
subst 14398 14401 14382 14450 14493
+ 142 64
= 12948 14495
= 1 14388
refl 11833
law 14498
subst 14497 11833 755 2668 14499
refl 1560
law 14501
subst 14496 755 11833 14500 14502
subst 14394 14395 14382 14494 14503
subst 14393 1560 14382 14504 2668
+ 755 4064
= 14390 14506
refl 14387
law 14508
subst 14507 11833 755 2668 14509
subst 14391 1558 14382 14505 14510
* 5 14399
+ 14512 142
= 1 14390
+ 142 14512
spec 7485 14512 7486
= 14390 7483
= 14389 1
* 14399 5
* 2691 17
= 14520 1
* 5 591
* 17 14522
* 17 901
* 127 14524
= 14525 1
* 3455 591
= 12535 12558
spec 12424 17 12425
spec 14528 591 14529
* 69 591
* 739 901
= 14532 3955
refl 14531
law 14534
subst 14533 69 3455 11809 14535
= 1 14532
= 1781 12490
spec 12551 5 12552
spec 14538 591 14539
subst 14537 14531 14523 14540 14535
subst 14526 14531 14527 14536 14541
subst 14526 14527 14512 14530 14542
* 17 3967
* 901 17
* 127 14545
= 14546 330
spec 3956 5 3957
refl 14544
law 14549
subst 14547 3967 14522 14548 14550
spec 14480 5 14481
subst 14521 14544 14523 14551 14552
subst 14521 14523 14512 14543 14553
= 14389 4064
refl 14386
law 14556
subst 14555 11833 14399 14416 14557
subst 14518 14519 14512 14554 14558
subst 14517 14386 14512 14559 14509
subst 14391 14515 14513 14516 14560
subst 14514 14387 14513 14561 14509
= 14373 7483
= 14372 1
* 591 3455
* 901 1823
= 14566 1
* 5 11833
* 17 14388
= 14569 70
refl 14568
law 14571
subst 14570 11833 14399 14416 14572
* 14522 17
* 14524 1
* 17 3623
= 14575 14576
spec 12424 591 12425
spec 14577 17 14578
* 3967 17
* 14545 127
= 14581 5909
refl 14580
law 14583
subst 14582 3967 14522 14548 14584
= 1 14581
* 14545 1
* 901 70
= 14587 14588
spec 3992 5 3993
spec 14589 17 14590
subst 14586 14580 14565 14591 14584
subst 14567 14580 14574 14585 14592
subst 14567 14574 14568 14579 14593
subst 14567 14568 14512 14573 14594
= 14372 3623
refl 14379
law 14597
subst 14596 69 3455 11809 14598
subst 14564 14565 14512 14595 14599
refl 14380
law 14601
subst 14563 14379 14512 14600 14602
subst 14385 14515 14513 14516 14603
subst 14385 14513 14387 14562 14604
subst 14385 14387 14382 14511 14605
mp 14383 14384 14606
intro 14607
mp 14377 14378 14608
intro 14609
mp 14371 2668 14610
intro 14611
gen 14612
mp 1563 2668 14613
intro 14614
dne 14615
mp 14362 2668 14616
intro 14617
gen 14618
mp 1566 2668 14619
intro 14620
dne 14621
mp 14354 2668 14622
intro 14623
gen 14624
mp 1616 2668 14625
intro 14626
dne 14627
intro 14628
intro 14629
gen 14630
gen 14631
gen 14632
gen 14633
mp 1623 14346 14634
intro 14635
spec 12954 1 2668
= 1593 1591
spec 12942 5 2668
+ 142 8049
= 1 14640
refl 1591
law 14642
subst 14641 1591 1593 2668 14643
mp 14638 14639 14644
intro 14645
mp 12944 14637 14646
intro 14647
mp 12956 2668 14648
intro 14649
gen 14650
mp 1596 2668 14651
intro 14652
dne 14653
mp 12947 2668 14654
intro 14655
gen 14656
mp 1599 2668 14657
intro 14658
dne 14659
intro 14660
gen 14661
gen 14662
gen 14663
mp 1613 14636 14664
intro 14665
= 14053 14347
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
= 14238 14355
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
+ 901 3988
= 14681 14364
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
* 1099 5
+ 1066 14689
+ 591 3746
= 14690 14691
imp 14692 89
all 14693
imp 14694 89
imp 14695 89
all 14696
imp 14697 89
* 1066 148
+ 901 14699
= 14700 14364
imp 14701 89
all 14702
imp 14703 89
spec 14696 150 2668
* 901 150
+ 591 14706
* 901 25
+ 142 14708
= 14707 14709
spec 14702 25 2668
= 14700 1
+ 591 14388
+ 14713 4032
* 1066 142
+ 901 14715
* 1066 17
+ 14716 14717
= 14718 1
+ 755 14545
+ 14720 4032
+ 591 4316
+ 14722 14717
= 14723 1
+ 12959 14545
+ 591 14717
+ 14726 4316
= 14727 1
+ 14355 14545
+ 755 3988
+ 14730 4316
= 14731 1
+ 14524 142
+ 3955 14733
* 1066 150
+ 755 14735
= 1 14736
= 14736 1
+ 3955 14524
+ 142 14739
* 5 1066
* 127 1066
+ 14741 14742
+ 755 14743
= 14744 1
+ 142 14524
+ 3955 14746
+ 755 14742
+ 14741 14748
+ 14741 1
= 14749 14750
spec 7485 14524 7486
refl 14747
law 14753
subst 14751 14746 14733 14752 14754
+ 755 14750
+ 14741 7483
= 14756 14757
spec 7498 3955 7499
spec 14758 14524 14759
subst 14745 14747 14734 14755 14760
= 14736 7483
= 14735 1
* 901 42
* 1066 5907
= 14765 1
+ 3623 14545
+ 3988 4316
= 14768 1
+ 3955 14545
+ 14741 4316
= 14771 14750
* 1 1066
= 3651 14773
spec 66 901 2668
spec 14774 17 14775
refl 14770
law 14777
subst 14772 14545 14524 14776 14778
+ 1 4316
= 14768 14780
spec 14774 1 14775
refl 14767
law 14783
subst 14781 3623 3955 14782 14784
subst 14769 14770 14739 14779 14785
* 1066 8
+ 3988 3651
= 14787 14788
* 1099 8
+ 14689 3746
= 14790 14791
all 14792
spec 74 901 2668
spec 14793 1 14794
spec 14789 17 14795
subst 14766 14767 14739 14786 14796
= 14735 3651
spec 5928 1 5929
refl 14708
law 14800
subst 14798 25 42 14799 14801
subst 14763 14764 14739 14797 14802
refl 14709
law 14804
subst 14762 14708 14739 14803 14805
subst 14738 14740 14734 14761 14806
subst 14737 14709 14734 14807 14805
+ 3955 142
+ 14809 14524
+ 14741 755
+ 14811 14742
= 14812 1
+ 14811 1
= 14814 14757
* 17 1099
+ 14816 5
+ 14817 1
+ 14816 8
= 14818 14819
all 14820
spec 23 3955 2668
spec 14821 142 14822
spec 14815 14524 14823
subst 14813 14747 14734 14755 14824
+ 14809 14545
+ 14811 4316
= 14827 14814
refl 14826
law 14829
subst 14828 14545 14524 14776 14830
= 14731 14780
= 14730 1
+ 142 3955
spec 7485 3955 7486
= 14730 7483
refl 14355
law 14837
subst 14836 3623 3955 14782 14838
subst 14833 14834 14809 14835 14839
refl 14729
law 14841
subst 14832 14355 14809 14840 14842
subst 14732 14826 14810 14831 14843
subst 14732 14810 14734 14825 14844
subst 14732 14734 14709 14808 14845
= 14727 14780
refl 14725
law 14848
subst 14847 12959 14355 2668 14849
subst 14728 14729 14709 14846 14850
+ 14524 755
+ 14421 14852
= 1 14727
+ 14421 755
+ 14855 14524
* 17 1066
+ 14857 591
+ 14858 14742
= 14859 1
+ 755 14524
+ 14421 14861
+ 591 14742
+ 14857 14863
+ 14857 1
= 14864 14865
+ 1 591
= 7495 14867
spec 15 755 2668
spec 14868 14524 14869
refl 14862
law 14871
subst 14866 14861 14852 14870 14872
+ 14858 1
+ 14857 7495
= 14874 14875
* 127 1099
+ 14877 5
+ 14878 1
+ 14877 8
= 14879 14880
all 14881
spec 23 14421 2668
spec 14882 755 14883
spec 14876 14524 14884
subst 14860 14862 14853 14873 14885
+ 14855 14545
+ 14858 4316
= 14888 14874
refl 14887
law 14890
subst 14889 14545 14524 14776 14891
= 14726 1
+ 755 14421
spec 14868 14421 14869
= 14726 7495
spec 14774 5 14775
refl 12959
law 14898
subst 14896 4032 14421 14897 14899
subst 14893 14894 14855 14895 14900
subst 14847 12959 14855 14901 14849
subst 14728 14887 14856 14892 14902
subst 14728 14856 14853 14886 14903
subst 14854 14725 14853 14904 14849
+ 14852 14421
+ 14742 591
+ 14907 14857
= 14908 1
+ 14524 14855
+ 14742 14865
+ 14742 1
+ 14857 14912
= 14911 14913
* 142 1099
+ 14915 8
+ 14915 1
+ 5 14917
= 14916 14918
all 14919
spec 34 14524 2668
spec 14920 14421 14921
spec 14914 755 14922
+ 14524 14894
+ 591 14857
+ 14742 14925
= 14926 14912
refl 14924
law 14928
subst 14927 14894 14855 14895 14929
+ 14907 1
+ 14742 7495
= 14931 14932
+ 14915 5
+ 14934 1
= 14935 14916
all 14936
spec 23 14524 2668
spec 14937 755 14938
spec 14933 14421 14939
subst 14909 14924 14910 14930 14940
subst 14909 14910 14853 14923 14941
+ 14852 4032
+ 14907 14717
= 14944 14931
refl 14943
law 14946
subst 14945 4032 14421 14897 14947
+ 1 14717
= 14723 14949
= 14722 1
= 14722 7495
refl 14720
law 14953
subst 14952 14545 14524 14776 14954
subst 14951 14861 14852 14870 14955
refl 14721
law 14957
subst 14950 14720 14852 14956 14958
subst 14724 14943 14906 14948 14959
subst 14724 14906 14853 14942 14960
subst 14724 14853 14725 14905 14961
subst 14724 14725 14709 14851 14962
= 14718 14949
refl 14714
law 14965
subst 14964 14713 14720 2668 14966
subst 14719 14721 14709 14963 14967
+ 2691 591
+ 14421 14969
= 1 14718
+ 14969 14421
+ 2824 901
+ 14973 14857
= 14974 1
+ 14421 591
+ 2691 14976
+ 2824 14865
+ 2824 1
+ 14857 14979
= 14978 14980
+ 2669 8
+ 2669 1
+ 5 14983
= 14982 14984
all 14985
spec 34 2691 2668
spec 14986 14421 14987
spec 14981 591 14988
+ 591 14421
+ 2691 14990
+ 901 14857
+ 2824 14992
= 14993 14979
+ 901 1
+ 1 901
= 14995 14996
spec 15 591 2668
spec 14997 14421 14998
refl 14991
law 15000
subst 14994 14990 14976 14999 15001
+ 14973 1
+ 2824 14995
= 15003 15004
+ 2669 5
+ 15006 1
= 15007 14982
all 15008
spec 23 2691 2668
spec 15009 591 15010
spec 15005 14421 15011
subst 14975 14991 14977 15002 15012
subst 14975 14977 14970 14989 15013
+ 14969 4032
+ 14973 14717
= 15016 15003
refl 15015
law 15018
subst 15017 4032 14421 14897 15019
= 14716 1
+ 591 2691
spec 14997 2691 14998
= 14716 14995
spec 14774 127 14775
refl 14713
law 15026
subst 15024 14388 2691 15025 15027
subst 15021 15022 14969 15023 15028
subst 14964 14713 14969 15029 14966
subst 14719 15015 14972 15020 15030
subst 14719 14972 14970 15014 15031
subst 14971 14714 14970 15032 14966
+ 14421 2691
+ 591 15034
+ 14857 2824
+ 901 15036
= 15037 1
+ 14421 15022
+ 901 2824
+ 14857 15040
= 15041 14865
refl 15039
law 15043
subst 15042 15022 14969 15023 15044
+ 901 14865
+ 14857 14995
= 15046 15047
+ 1066 8
+ 1066 1
+ 5 15050
= 15049 15051
all 15052
spec 34 591 2668
spec 15053 14421 15054
spec 15048 2691 15055
subst 15038 15039 14970 15045 15056
= 14700 14995
= 14699 1
* 901 5907
* 1066 7471
= 15061 1
+ 4032 14388
+ 14717 14715
= 15064 1
+ 14421 14388
+ 14857 14715
= 15067 14865
refl 15066
law 15069
subst 15068 14388 2691 15025 15070
+ 1 14715
= 15064 15072
refl 15063
law 15074
subst 15073 4032 14421 14897 15075
subst 15065 15066 15034 15071 15076
* 1066 25
+ 14717 3651
= 15078 15079
spec 14793 5 14794
spec 15080 127 15081
subst 15062 15063 15034 15077 15082
= 14699 3651
spec 7797 5 7798
refl 14706
law 15086
subst 15084 150 5907 15085 15087
subst 15059 15060 15034 15083 15088
refl 14707
law 15090
subst 15058 14706 15034 15089 15091
subst 14712 15035 14970 15057 15092
subst 14712 14970 14714 15033 15093
subst 14712 14714 14709 14968 15094
mp 14710 14711 15095
intro 15096
mp 14704 14705 15097
intro 15098
mp 14698 2668 15099
intro 15100
gen 15101
mp 14358 2668 15102
intro 15103
dne 15104
mp 14688 2668 15105
intro 15106
gen 15107
mp 14361 2668 15108
intro 15109
dne 15110
mp 14680 2668 15111
intro 15112
gen 15113
mp 1563 2668 15114
intro 15115
dne 15116
mp 14673 2668 15117
intro 15118
gen 15119
mp 1566 2668 15120
intro 15121
dne 15122
intro 15123
intro 15124
gen 15125
gen 15126
gen 15127
gen 15128
mp 1589 14666 15129
intro 15130
+ 127 161
= 1592 15132
imp 15133 89
all 15134
imp 15135 89
= 1592 161
imp 15137 89
all 15138
imp 15139 89
= 1559 7554
imp 15141 89
all 15142
imp 15143 89
imp 15144 5812
imp 3300 15145
= 3236 18
imp 15147 89
all 15148
imp 15149 89
imp 15150 4084
imp 10006 15151
all 15152
spec 1543 127 2668
spec 15153 17 15154
spec 15146 163 15155
= 163 163
spec 15138 5 2668
refl 163
law 15159
mp 15157 15158 15160
intro 15161
mp 15140 15156 15162
= 330 1545
spec 15134 1 2668
= 1590 1
= 1 15132
refl 1545
law 15168
subst 15167 1545 1546 2668 15169
+ 0 1590
= 1 15171
= 15171 1
+ 0 5909
spec 3 5909 2668
= 15171 2
refl 1546
law 15177
subst 15176 330 5909 12519 15178
subst 15173 15174 5909 15175 15179
subst 15172 1546 5909 15180 15178
subst 15166 5909 1546 15181 12519
subst 15166 1546 1545 15170 15182
mp 15164 15165 15183
intro 15184
mp 15136 15163 15185
mp 1617 2668 15186
intro 15187
gen 15188
mp 1549 2668 15189
intro 15190
dne 15191
mp 334 2668 15192
intro 15193
gen 15194
mp 1552 2668 15195
intro 15196
dne 15197
intro 15198
gen 15199
gen 15200
mp 1556 15131 15201
intro 15202
= 330 6148
imp 15204 89
all 15205
imp 15206 89
= 1592 18
imp 15208 89
all 15209
imp 15210 89
imp 15211 2856
imp 4071 15212
= 1559 18
imp 15214 89
all 15215
imp 15216 89
imp 15217 3300
imp 4750 15218
all 15219
spec 1538 17 2668
spec 15220 1 15221
spec 15213 5 15222
mp 338 15223 2668
subst 2856 8 13 8619 2668
mp 15207 15224 15225
intro 15226
intro 15227
gen 15228
gen 15229
gen 15230
mp 1544 15203 15231
intro 15232
+ 1966 1
= 15234 142
imp 15235 89
all 15236
imp 15237 89
spec 102 142 2668
subst 10006 0 17 8342 15239
intro 15240
= 128 0
imp 15242 89
all 15243
imp 15244 89
spec 1445 17 2668
+ 6080 1
+ 0 142
= 15247 15248
imp 15249 89
all 15250
imp 15251 89
+ 0 5
= 7555 15253
imp 15254 89
all 15255
imp 15256 89
= 143 0
imp 15258 89
all 15259
imp 15260 89
imp 15257 15261
+ 858 1
= 15263 18
imp 15264 89
all 15265
imp 15266 89
= 7483 17
imp 15268 89
all 15269
imp 15270 89
imp 15267 15271
all 15272
spec 181 17 2668
spec 15273 0 15274
spec 15262 127 15275
= 15234 15248
imp 15277 89
all 15278
imp 15279 89
= 15247 1966
imp 15281 89
all 15282
imp 15283 89
+ 6110 1
= 15285 10140
imp 15286 89
all 15287
imp 15288 89
+ 10140 1
= 15290 5
imp 15291 89
all 15292
imp 15293 89
= 15285 5
imp 15295 89
all 15296
imp 15297 89
imp 15294 15298
imp 15289 15299
+ 0 127
+ 755 591
+ 15302 1
= 15303 17
imp 15304 89
all 15305
imp 15306 89
= 15303 5
imp 15308 89
all 15309
imp 15310 89
imp 123 15311
imp 15307 15312
all 15313
+ 17 127
spec 140 15315 2668
spec 15314 2365 15316
spec 15300 15301 15317
= 15315 2365
= 6080 1
imp 15320 15298
spec 125 15315 2668
spec 15321 2365 15322
= 1 1966
spec 7797 17 7798
refl 2365
law 15326
subst 15324 2365 15315 15325 15327
mp 15319 15323 15328
mp 15284 15318 15329
= 143 15248
imp 15331 89
all 15332
imp 15333 89
= 15290 755
imp 15335 89
all 15336
imp 15337 89
= 7483 5
imp 15339 89
all 15340
imp 15341 89
imp 15342 15294
imp 15338 15343
+ 10909 1
= 15345 17
imp 15346 89
all 15347
imp 15348 89
= 15345 5
imp 15350 89
all 15351
imp 15352 89
imp 123 15353
imp 15349 15354
all 15355
spec 140 2365 2668
spec 15356 127 15357
spec 15344 15301 15358
mp 15238 15359 2668
= 127 15301
imp 2996 15342
spec 125 127 2668
spec 15362 15301 15363
= 1 15248
spec 3 127 2668
refl 15301
law 15367
subst 15365 15301 127 15366 15368
mp 15361 15364 15369
mp 15334 15360 15370
mp 15280 15330 15371
mp 15252 15276 15372
mp 15245 15246 15373
mp 1471 15241 15374
intro 15375
= 13376 142
imp 15377 89
all 15378
imp 15379 89
= 15234 1557
imp 15381 89
all 15382
imp 15383 89
= 15290 11833
imp 15385 89
all 15386
imp 15387 89
+ 11833 1
= 15389 5
imp 15390 89
all 15391
imp 15392 89
imp 15393 15294
imp 15388 15394
spec 15356 1592 15357
spec 15395 127 15396
= 2365 1592
= 1966 1
imp 15399 15294
spec 125 2365 2668
spec 15400 1592 15401
subst 3001 1592 2365 2668 3003
mp 15398 15402 15403
mp 15384 15397 15404
= 13166 142
imp 15406 89
all 15407
imp 15408 89
= 13376 8049
imp 15410 89
all 15411
imp 15412 89
* 591 127
= 15389 15414
imp 15415 89
all 15416
imp 15417 89
+ 15414 1
= 15419 5
imp 15420 89
all 15421
imp 15422 89
imp 15423 15393
imp 15418 15424
+ 14388 1
= 15426 17
imp 15427 89
all 15428
imp 15429 89
= 15426 5
imp 15431 89
all 15432
imp 15433 89
imp 123 15434
imp 15430 15435
all 15436
spec 140 1592 2668
spec 15437 1590 15438
spec 15425 127 15439
= 7483 755
imp 15441 89
all 15442
imp 15443 89
= 7495 591
imp 15445 89
all 15446
imp 15447 89
= 15389 3967
imp 15449 89
all 15450
imp 15451 89
imp 123 15452
imp 15448 15453
= 14995 901
imp 15455 89
all 15456
imp 15457 89
+ 14545 1
= 15459 4032
imp 15460 89
all 15461
imp 15462 89
imp 123 15463
imp 15458 15464
all 15465
= 15050 127
imp 15467 89
all 15468
imp 15469 89
+ 14717 1
= 15471 163
imp 15472 89
all 15473
imp 15474 89
imp 123 15475
imp 15470 15476
all 15477
all 15478
spec 172 142 2668
spec 15479 142 15480
spec 15466 1 15481
spec 15454 5 15482
spec 107 142 2668
mp 15444 15483 15484
imp 680 676
spec 221 5 2668
spec 15486 1 15487
mp 215 15488 2668
mp 219 15485 15489
mp 15413 15440 15490
= 1590 127
= 8049 1
imp 15493 15423
spec 125 1590 2668
spec 15494 127 15495
mp 15492 15496 2668
mp 15409 15491 15497
mp 15380 15405 15498
mp 15238 15376 15499
mp 4075 2668 15500
intro 15501
= 3236 142
imp 15503 89
all 15504
imp 15505 89
spec 15504 1 2668
= 12940 1966
+ 1 3967
= 15509 7796
= 3967 142
imp 15510 15511
+ 1 14545
= 15513 13
= 14545 5
imp 15514 15515
all 15516
spec 46 1559 2668
spec 15517 127 15518
spec 15512 142 15519
= 14053 1
+ 15414 3967
= 15522 1
* 591 150
= 15524 1
= 15524 3236
refl 8062
law 15527
subst 15526 25 5 2668 15528
subst 15525 1557 1966 2668 15529
= 1 15524
* 591 128
+ 15414 3236
= 15532 15533
* 901 8
+ 4032 3623
= 15535 15536
all 15537
spec 74 755 2668
spec 15538 17 15539
spec 15534 1 15540
subst 15531 8062 8063 15541 15528
subst 15523 8062 1966 15530 15542
= 14053 15509
= 1 15414
refl 8049
law 15546
subst 15545 8049 142 2668 15547
refl 12940
law 15549
subst 15544 142 8049 15548 15550
subst 15521 8063 1966 15543 15551
mp 15508 15520 15552
mp 4072 15507 15553
intro 15554
mp 15506 2668 15555
intro 15556
gen 15557
mp 122 2668 15558
intro 15559
dne 15560
mp 4075 2668 15561
intro 15562
mp 215 15502 15563
intro 15564
dne 15565
mp 4075 2668 15566
intro 15567
gen 15568
mp 8037 2668 15569
intro 15570
dne 15571
mp 4071 2668 15572
intro 15573
gen 15574
mp 333 2668 15575
intro 15576
dne 15577
intro 15578
intro 15579
gen 15580
gen 15581
gen 15582
mp 1539 15233 15583
intro 15584
mp 1514 2668 2668
intro 15586
intro 15587
mp 1516 2668 15588
intro 15589
dne 15590
mp 1513 15591 4936
intro 15592
dne 15593
mp 258 2668 15594
mp 1516 2668 14104
intro 15596
dne 15597
mp 510 2668 15598
imp 880 510
imp 759 15600
all 15601
imp 15602 89
imp 11853 15603
imp 15604 89
imp 15605 89
imp 7997 15606
mp 15605 2668 2668
intro 15608
intro 15609
mp 15607 2668 15610
intro 15611
dne 15612
mp 15602 2668 2668
intro 15614
intro 15615
mp 15604 15613 15616
intro 15617
dne 15618
spec 15601 1 15619
mp 880 15620 2668
mp 510 15621 2668
intro 15622
intro 15623
gen 15624
mp 1520 15599 15625
intro 15626
mp 1523 15595 15627
intro 15628
intro 15629
gen 15630
gen 15631
gen 15632
mp 1530 15585 15633
intro 15634
imp 1485 89
all 15636
imp 15637 89
imp 13162 89
all 15639
imp 15640 89
spec 15639 1 2668
imp 1659 13162
imp 1700 13189
all 15644
imp 13282 13215
all 15646
all 15647
spec 1489 127 2668
spec 15648 17 15649
spec 15645 5 15650
spec 15643 1 15651
mp 1461 15652 2668
mp 1485 15642 15653
intro 15654
mp 15641 2668 15655
intro 15656
gen 15657
mp 1463 2668 15658
intro 15659
dne 15660
mp 15638 2668 15661
intro 15662
gen 15663
mp 1466 13843 15664
intro 15665
dne 15666
mp 1506 2668 15667
intro 15668
= 5 5
imp 206 15670
+ 59 17
= 15672 17
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
imp 201 15677
imp 15678 89
imp 302 15679
imp 15680 89
imp 15671 15681
imp 15682 89
spec 1504 5 2668
intro 5628
mp 15671 2668 15685
mp 15680 15686 13906
intro 15687
mp 15683 15684 15688
intro 15689
mp 1506 2668 15690
intro 15691
mp 207 15669 15692
intro 15693
dne 15694
gen 15695
gen 15696
mp 1508 15635 15697
intro 15698
mp 1473 2668 13939
mp 806 2668 13933
spec 1476 5 2668
mp 1460 2668 13297
intro 15703
dne 15704
mp 1458 15702 15705
intro 15706
mp 1478 15701 15707
intro 15708
intro 15709
mp 1482 15700 15710
intro 15711
intro 15712
gen 15713
gen 15714
gen 15715
gen 15716
mp 1490 15699 15717
intro 15718
spec 729 1 2668
mp 302 15720 2668
imp 13071 89
all 15722
imp 15723 89
imp 13084 89
all 15725
imp 15726 89
subst 515 5 208 2668 5628
+ 13643 5
= 15729 142
imp 15730 89
all 15731
imp 15732 89
imp 15733 89
imp 3032 15734
imp 15735 89
imp 15736 89
all 15737
spec 707 1 2668
spec 706 17 15739
+ 2968 1
= 15741 755
imp 15742 89
imp 12713 15743
imp 15744 89
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
= 7 940
imp 15752 89
all 15753
imp 15754 89
+ 945 1
= 15756 591
imp 15757 89
imp 15755 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
imp 15763 89
all 15764
imp 15765 89
spec 15764 1 2668
imp 963 15731
imp 15768 89
spec 15746 5 2668
mp 963 2668 2668
mp 15730 15771 2668
intro 15772
mp 15769 15770 15773
intro 15774
mp 15748 15767 15775
intro 15776
mp 15766 2668 15777
intro 15778
gen 15779
mp 15732 2668 15780
intro 15781
dne 15782
intro 15783
mp 15733 2668 2668
intro 15785
intro 15786
mp 15735 2668 15787
intro 15788
dne 15789
mp 15733 15784 15790
intro 15791
mp 3032 2668 2668
intro 15793
intro 15794
mp 15735 2668 15795
intro 15796
dne 15797
mp 3032 15792 15798
intro 15799
mp 15736 15800 2668
mp 15751 2668 15801
intro 15802
gen 15803
mp 15738 15740 15804
intro 15805
dne 15806
subst 15727 208 5 15728 15807
mp 15724 2668 15808
intro 15809
gen 15810
mp 211 15721 15811
intro 15812
dne 15813
intro 15814
gen 15815
gen 15816
mp 1470 15719 15817
intro 15818
mp 102 2668 12361
spec 92 1 2668
mp 92 2668 15821
intro 2668
intro 15823
gen 15824
mp 1449 15822 15825
intro 15826
mp 1452 15820 15827
intro 15828
gen 15829
mp 1456 15819 15830
intro 15831
spec 229 1 2668
spec 228 0 15833
mp 1444 15834 2668
mp 112 15835 3068
intro 15836
gen 15837
mp 1446 15832 15838
intro 15839
intro 12078
intro 15841
gen 15842
intro 15843
gen 15844
gen 15845
mp 1441 15840 15846
intro 15847
imp 3300 291
imp 14052 15849
spec 342 1 2668
spec 341 127 15851
spec 15850 17 15852
mp 880 15853 2668
mp 1617 15854 2668
mp 510 8015 15855
mp 258 15856 2668
intro 15857
intro 15858
gen 15859
intro 15860
intro 15861
gen 15862
gen 15863
gen 15864
mp 1436 15848 15865
intro 15866
= 9981 1389
imp 15868 89
all 15869
imp 15870 89
+ 1394 434
= 17 15872
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 15871 15877
imp 15878 89
imp 15879 89
imp 1386 15880
imp 15881 89
imp 15882 89
imp 571 15883
imp 15884 89
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
all 15889
imp 15890 89
imp 2217 2203
imp 15892 89
imp 15893 89
imp 571 15894
imp 15895 89
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
all 15900
imp 15901 89
imp 2314 119
imp 15902 15903
= 435 5536
imp 15905 89
all 15906
imp 15907 89
+ 5541 142
= 17 15909
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
imp 15908 15914
imp 15915 89
imp 15916 89
imp 5533 15917
imp 15918 89
imp 15919 89
imp 571 15920
imp 15921 89
imp 15922 89
all 15923
imp 15924 89
imp 15925 89
all 15926
imp 15927 89
imp 5561 119
imp 15928 15929
all 15930
imp 9856 119
imp 5587 15932
all 15933
all 15934
spec 1377 127 2668
spec 15935 183 15936
spec 15931 1 15937
spec 15904 6 15938
mp 1414 15939 2668
imp 2217 5736
imp 15941 89
imp 15942 89
imp 571 15943
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
all 15949
imp 15950 89
imp 5504 15951
imp 5853 15952
imp 1169 2771
all 15954
all 15955
imp 15956 1218
imp 15957 89
imp 15958 89
imp 571 15959
imp 15960 89
imp 15961 89
all 15962
imp 15963 89
imp 15964 89
all 15965
imp 15966 89
imp 1245 15967
imp 6877 15968
all 15969
spec 1233 127 2668
spec 15970 17 15971
spec 15953 5 15972
mp 1372 15973 2668
mp 1332 15974 2668
mp 15891 15940 15975
intro 15976
mp 1416 2668 15977
spec 15904 5 15938
mp 1414 15979 2668
imp 5506 2314
imp 5853 15981
imp 15956 1189
imp 15983 89
imp 15984 89
imp 571 15985
imp 15986 89
imp 15987 89
all 15988
imp 15989 89
imp 15990 89
all 15991
imp 15992 89
imp 1247 15993
imp 6877 15994
all 15995
spec 1204 127 2668
spec 15996 17 15997
spec 15982 5 15998
mp 1372 15999 2668
mp 1334 16000 2668
mp 5490 15980 16001
intro 16002
mp 1417 15978 16003
intro 16004
intro 16005
intro 16006
gen 16007
gen 16008
gen 16009
gen 16010
mp 1426 15867 16011
intro 16012
imp 1414 119
imp 5490 16014
all 16015
all 16016
imp 1376 16017
all 16018
imp 5327 5197
imp 16020 89
imp 16021 89
imp 571 16022
imp 16023 89
imp 16024 89
all 16025
imp 16026 89
imp 16027 89
all 16028
imp 16029 89
imp 5349 119
imp 16030 16031
all 16032
all 16033
ind 1376
imp 5376 206
spec 1281 17 2668
spec 16036 1 16037
mp 5349 16038 2668
subst 261 1 0 16039 4960
spec 16036 5 16037
mp 16030 16041 2668
subst 1702 0 1 16040 16042
intro 16043
intro 16044
gen 16045
gen 16046
mp 16034 16035 16047
imp 5504 10231
imp 5506 1702
imp 16050 89
imp 16049 16051
imp 16052 89
imp 16053 89
imp 5853 16054
imp 16055 89
imp 16056 89
all 16057
imp 5564 209
imp 5566 119
imp 16060 89
imp 16059 16061
imp 16062 89
imp 16063 89
imp 10893 16064
imp 16065 89
imp 16066 89
all 16067
imp 16068 89
imp 2314 16069
imp 5603 209
imp 5605 119
imp 16072 89
imp 16071 16073
imp 16074 89
imp 16075 89
imp 9856 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 15993 16081
all 16082
spec 1347 127 2668
spec 16083 17 16084
spec 16070 5 16085
mp 5490 16086 2668
imp 11308 89
imp 16088 89
imp 10893 16089
imp 16090 89
imp 16091 89
all 16092
imp 10512 209
imp 10513 119
imp 16095 89
imp 16094 16096
imp 16097 89
imp 16098 89
imp 10510 16099
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
imp 5561 16104
imp 7388 1318
imp 16106 89
imp 16107 89
imp 571 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
imp 7415 209
imp 7417 119
imp 16118 89
imp 16117 16119
imp 16120 89
imp 16121 89
imp 16116 16122
imp 16123 89
imp 16124 89
all 16125
imp 16126 89
imp 7707 16127
all 16128
spec 1347 142 2668
spec 16129 127 16130
spec 16105 5 16131
mp 15902 16132 2668
= 127 17
mp 11308 2668 11435
intro 16135
dne 16136
mp 5566 16137 2668
subst 1472 17 1 16138 8341
= 2727 2777
imp 16140 89
all 16141
imp 16142 89
+ 2782 755
= 17 16144
imp 16145 89
all 16146
imp 16147 89
imp 16148 89
imp 16143 16149
imp 16150 89
imp 16151 89
imp 10486 16152
imp 16153 89
imp 16154 89
imp 571 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
imp 10510 1702
imp 16163 16164
imp 11697 119
imp 11348 16166
all 16167
spec 16168 5 2668
spec 16165 1 16169
mp 5526 16170 2668
mp 10893 16171 2668
subst 1702 1 17 16139 16172
imp 5564 11020
imp 5566 1701
imp 16175 89
imp 16174 16176
mp 16175 2668 2668
intro 16178
intro 16179
mp 16177 2668 16180
intro 16181
dne 16182
mp 5566 16183 2668
subst 2996 5 17 16173 16184
mp 16134 2668 16185
intro 16186
mp 11308 2668 11530
intro 16188
dne 16189
mp 5564 16190 2668
subst 1472 17 208 16191 8341
= 183 208
subst 16193 5 1 16172 5915
subst 5952 208 17 16192 16194
mp 16174 2668 2668
intro 16196
intro 16197
mp 16177 2668 16198
intro 16199
dne 16200
mp 5564 16201 2668
subst 2996 6 17 16195 16202
mp 16134 2668 16203
intro 16204
mp 5566 16187 16205
intro 16206
dne 16207
intro 16208
mp 16088 2668 2668
intro 16210
intro 16211
mp 16090 2668 16212
intro 16213
dne 16214
mp 16088 16209 16215
intro 16216
mp 10893 2668 2668
intro 16218
intro 16219
mp 16090 2668 16220
intro 16221
dne 16222
mp 10893 16217 16223
intro 16224
mp 16091 16225 2668
mp 16134 2668 16226
intro 16227
gen 16228
mp 16093 16133 16229
intro 16230
dne 16231
intro 16232
mp 16053 2668 2668
intro 16234
intro 16235
mp 16055 2668 16236
intro 16237
dne 16238
mp 16053 16233 16239
intro 16240
mp 5853 2668 2668
intro 16242
intro 16243
mp 16055 2668 16244
intro 16245
dne 16246
mp 5853 16241 16247
intro 16248
mp 16056 16249 2668
mp 37 2668 16250
intro 16251
gen 16252
mp 16058 16087 16253
intro 16254
dne 16255
intro 16256
intro 16257
gen 16258
gen 16259
intro 16260
gen 16261
mp 16019 16048 16262
gen 16263
mp 1378 16013 16264
intro 16265
imp 16058 89
imp 5564 8324
imp 5566 13359
imp 16269 89
imp 16268 16270
imp 16271 89
imp 16272 89
imp 10893 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
* 940 17
s 16279
= 7 16280
imp 16281 89
all 16282
imp 16283 89
* 1 16280
+ 16285 5
= 127 16286
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
imp 16284 16291
imp 16292 89
imp 16293 89
all 16294
= 755 583
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
imp 581 16300
imp 16301 89
imp 16302 89
all 16303
imp 16304 89
all 16305
spec 727 5 2668
spec 16306 1 16307
spec 725 127 16308
imp 10512 12379
imp 10513 2996
imp 16311 89
imp 16310 16312
imp 16313 89
imp 16314 89
imp 10510 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
spec 16318 1 2668
= 142 564
imp 16322 89
all 16323
imp 16324 89
imp 16325 89
imp 562 16326
imp 16327 89
= 591 583
imp 16329 89
all 16330
imp 16331 89
imp 16332 89
imp 581 16333
imp 16334 89
= 591 609
imp 16336 89
all 16337
imp 16338 89
imp 16339 89
imp 607 16340
imp 16341 89
imp 2126 16342
= 591 623
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
imp 622 16348
imp 16349 89
imp 2128 16350
imp 16351 89
imp 16343 16352
imp 16353 89
imp 16335 16354
imp 2075 16355
all 16356
all 16357
= 184 2095
imp 16359 89
all 16360
imp 16361 89
+ 2100 17
= 142 16363
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
imp 16362 16368
imp 16369 89
imp 16370 89
imp 16358 16371
imp 16372 89
imp 16373 89
imp 16328 16374
imp 16375 89
imp 16376 89
all 16377
imp 16378 89
spec 10891 17 2668
s 5108
= 298 16381
imp 16382 89
all 16383
imp 16384 89
* 1 16381
+ 16386 0
= 127 16387
imp 16388 89
all 16389
imp 16390 89
imp 16391 89
imp 16385 16392
imp 16393 89
* 601 142
s 16395
= 600 16396
imp 16397 89
all 16398
imp 16399 89
* 1 16396
+ 16401 6
= 755 16402
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
imp 16400 16407
imp 16408 89
imp 1292 16409
= 7 16396
imp 16411 89
all 16412
imp 16413 89
+ 16401 5
= 755 16415
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 16414 16420
imp 16421 89
imp 1294 16422
imp 16423 89
imp 16410 16424
imp 16425 89
imp 1123 16426
imp 1286 16427
all 16428
all 16429
imp 16430 16294
imp 16431 89
imp 16432 89
imp 16394 16433
imp 16434 89
spec 16377 5 2668
mp 16394 2668 2668
= 480 2179
imp 16438 89
all 16439
imp 16440 89
= 7 771
imp 16442 89
all 16443
imp 16444 89
* 1 771
+ 16446 5
= 591 16447
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
imp 16445 16452
imp 16453 89
* 399 755
s 16455
= 600 16456
imp 16457 89
all 16458
imp 16459 89
* 1 16456
+ 16461 6
= 591 16462
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
imp 16460 16467
imp 16468 89
imp 11416 16469
= 7 16456
imp 16471 89
all 16472
imp 16473 89
+ 16461 5
= 591 16475
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
imp 16474 16480
imp 16481 89
imp 11418 16482
imp 16483 89
imp 16470 16484
imp 16485 89
imp 16454 16486
imp 16441 16487
* 601 591
s 16489
= 600 16490
imp 16491 89
all 16492
imp 16493 89
* 1 16490
+ 16495 6
= 901 16496
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
imp 16494 16501
imp 16502 89
imp 2764 16503
= 7 16490
imp 16505 89
all 16506
imp 16507 89
+ 16495 5
= 901 16509
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
imp 16508 16514
imp 16515 89
imp 2766 16516
imp 16517 89
imp 16504 16518
imp 16519 89
imp 910 16520
imp 5530 16521
all 16522
spec 16523 5 2668
spec 16488 1 16524
= 14995 1379
imp 16526 89
all 16527
imp 16528 89
= 15050 5
imp 16530 89
all 16531
imp 16532 89
imp 16533 3060
imp 13410 16534
= 435 17
imp 16536 89
all 16537
imp 16538 89
imp 123 13572
imp 16539 16540
all 16541
spec 140 6 2668
spec 16542 591 16543
spec 16535 1165 16544
mp 1286 16545 2668
spec 117 591 2668
mp 16529 16546 16547
mp 1383 16525 16548
mp 1123 16549 2668
intro 16550
intro 16551
gen 16552
gen 16553
mp 16430 2668 16554
mp 16293 16555 2668
intro 16556
mp 16432 16437 16557
intro 16558
mp 16435 16436 16559
intro 16560
mp 16379 16380 16561
intro 16562
mp 10893 2668 16563
* 1387 17
s 16565
= 600 16566
imp 16567 89
all 16568
imp 16569 89
* 1 16566
+ 16571 6
= 127 16572
imp 16573 89
all 16574
imp 16575 89
imp 16576 89
imp 16570 16577
imp 16578 89
= 435 16566
imp 16580 89
all 16581
imp 16582 89
+ 16571 142
= 127 16584
imp 16585 89
all 16586
imp 16587 89
imp 16588 89
imp 16583 16589
imp 16590 89
* 2187 127
s 16592
= 2727 16593
imp 16594 89
all 16595
imp 16596 89
* 1 16593
+ 16598 755
= 142 16599
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
imp 16597 16604
imp 16605 89
= 7 16593
imp 16607 89
all 16608
imp 16609 89
+ 16598 5
= 142 16611
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
imp 16610 16616
imp 16617 89
imp 16618 2996
imp 16606 16619
* 5534 142
s 16621
= 184 16622
imp 16623 89
all 16624
imp 16625 89
* 1 16622
+ 16627 17
= 755 16628
imp 16629 89
all 16630
imp 16631 89
imp 16632 89
imp 16626 16633
imp 16634 89
= 7 16622
imp 16636 89
all 16637
imp 16638 89
+ 16627 5
= 755 16640
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
imp 16639 16645
imp 16646 89
imp 16647 119
imp 16635 16648
all 16649
= 184 771
imp 16651 89
all 16652
imp 16653 89
+ 16446 17
= 591 16655
imp 16656 89
all 16657
imp 16658 89
imp 16659 89
imp 16654 16660
imp 16661 89
imp 16454 119
imp 16662 16663
all 16664
all 16665
= 901 845
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
imp 843 16671
imp 16672 89
= 901 994
imp 16674 89
all 16675
imp 16676 89
imp 16677 89
imp 993 16678
imp 16679 89
imp 16680 119
imp 16673 16681
all 16682
all 16683
all 16684
spec 1007 17 2668
spec 16685 5 16686
spec 16666 434 16687
spec 16650 127 16688
spec 16620 208 16689
mp 16591 16690 2668
imp 5564 16579
= 7 16566
imp 16693 89
all 16694
imp 16695 89
+ 16571 5
= 127 16697
imp 16698 89
all 16699
imp 16700 89
imp 16701 89
imp 16696 16702
imp 16703 89
imp 5566 16704
imp 16705 89
imp 16692 16706
= 2727 940
imp 16708 89
all 16709
imp 16710 89
= 2775 1165
imp 16712 89
all 16713
imp 16714 89
* 1165 127
s 16716
= 7 16717
imp 16718 89
all 16719
imp 16720 89
* 1 16717
+ 16722 5
= 142 16723
imp 16724 89
all 16725
imp 16726 89
imp 16727 89
imp 16721 16728
imp 16729 89
= 600 16593
imp 16731 89
all 16732
imp 16733 89
+ 16598 6
= 142 16735
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
imp 16734 16740
imp 16741 89
imp 10512 16742
imp 10513 16618
imp 16744 89
imp 16743 16745
imp 16746 89
imp 16730 16747
imp 16715 16748
imp 1383 16427
all 16750
spec 16751 142 2668
spec 16749 1 16752
spec 107 434 2668
mp 16711 16753 16754
mp 16293 16755 2668
mp 16692 2668 2668
intro 16757
intro 16758
mp 16707 16756 16759
intro 16760
dne 16761
mp 5564 16762 2668
mp 16579 16691 16763
intro 16764
mp 16268 2668 16765
spec 16620 1 16689
mp 16591 16767 2668
mp 16705 2668 2668
intro 16769
intro 16770
mp 16707 16756 16771
intro 16772
dne 16773
mp 5566 16774 2668
mp 16704 16768 16775
intro 16776
mp 16269 16766 16777
intro 16778
mp 16272 16564 16779
intro 16780
mp 16275 16321 16781
intro 16782
mp 16320 2668 16783
intro 16784
gen 16785
mp 16295 16309 16786
intro 16787
dne 16788
intro 16789
mp 1188 2668 2668
intro 16791
intro 16792
mp 1190 2668 16793
intro 16794
dne 16795
mp 1188 16790 16796
intro 16797
mp 1172 2668 2668
intro 16799
intro 16800
mp 1190 2668 16801
intro 16802
dne 16803
mp 1172 16798 16804
intro 16805
mp 1191 2668 2668
intro 16807
intro 16808
mp 1193 2668 16809
intro 16810
dne 16811
mp 1191 16806 16812
intro 16813
mp 571 2668 2668
intro 16815
intro 16816
mp 1193 2668 16817
intro 16818
dne 16819
mp 571 16814 16820
intro 16821
mp 1194 16822 2668
mp 16278 2668 16823
intro 16824
gen 16825
mp 1196 2668 16826
intro 16827
dne 16828
mp 16267 2668 16829
intro 16830
gen 16831
mp 1199 2668 16832
intro 16833
dne 16834
intro 16835
gen 16836
gen 16837
gen 16838
mp 1348 16266 16839
intro 16840
= 435 16381
imp 16842 89
all 16843
imp 16844 89
+ 16386 142
= 127 16846
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
imp 16845 16851
imp 16852 89
= 7 16381
imp 16854 89
all 16855
imp 16856 89
+ 16386 5
= 127 16858
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
imp 16857 16863
imp 16864 89
imp 16865 13359
imp 16853 16866
s 5932
= 184 16868
imp 16869 89
all 16870
imp 16871 89
* 1 16868
+ 16873 17
= 142 16874
imp 16875 89
all 16876
imp 16877 89
imp 16878 89
imp 16872 16879
imp 16880 89
= 7 16868
imp 16882 89
all 16883
imp 16884 89
+ 16873 5
= 142 16886
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
imp 16885 16891
imp 16892 89
imp 16893 119
imp 16881 16894
all 16895
= 591 845
imp 16897 89
all 16898
imp 16899 89
imp 16900 89
imp 843 16901
imp 16902 89
= 591 994
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
imp 993 16908
imp 16909 89
imp 16910 119
imp 16903 16911
all 16912
all 16913
all 16914
spec 1007 5 2668
spec 16915 1 16916
spec 1005 0 16917
spec 16896 17 16918
spec 16867 0 16919
mp 1267 16920 2668
mp 571 16921 2668
intro 16922
mp 1267 2668 2668
intro 16924
intro 16925
mp 1269 2668 16926
intro 16927
dne 16928
mp 1267 16923 16929
intro 16930
mp 1255 2668 2668
intro 16932
intro 16933
mp 1269 2668 16934
intro 16935
dne 16936
mp 1255 16931 16937
intro 16938
mp 1270 2668 2668
intro 16940
intro 16941
mp 1272 2668 16942
intro 16943
dne 16944
mp 1270 16939 16945
intro 16946
mp 1272 2668 16817
intro 16948
dne 16949
mp 571 16947 16950
intro 16951
mp 1273 16952 2668
mp 1471 2668 16953
intro 16954
gen 16955
mp 1275 2668 16956
intro 16957
dne 16958
mp 292 2668 16959
intro 16960
gen 16961
mp 1278 2668 16962
intro 16963
dne 16964
intro 16965
gen 16966
gen 16967
mp 1282 16841 16968
intro 16969
imp 1200 89
all 16971
imp 16972 89
imp 1237 16973
all 16974
imp 1279 89
all 16976
imp 16977 89
ind 1237
spec 16976 0 2668
spec 650 1 2668
mp 650 16980 16981
intro 16982
mp 16978 16979 16983
imp 1414 89
all 16985
imp 16986 89
spec 16985 1 2668
imp 1334 1414
imp 1329 16989
imp 1169 2133
all 16991
all 16992
imp 16993 1189
imp 16994 89
imp 16995 89
imp 571 16996
imp 16997 89
imp 16998 89
all 16999
imp 17000 89
imp 17001 89
all 17002
imp 17003 89
imp 618 17004
imp 5422 17005
all 17006
spec 1204 17 2668
spec 17007 5 17008
spec 16990 1 17009
mp 1161 17010 2668
mp 1164 17011 2668
mp 1200 16988 17012
intro 17013
mp 16987 2668 17014
intro 17015
spec 16985 208 2668
= 400 1389
imp 17018 89
all 17019
imp 17020 89
+ 1394 394
= 17 17022
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
imp 17021 17027
imp 17028 89
imp 17029 89
imp 1386 17030
imp 17031 89
imp 17032 89
imp 571 17033
imp 17034 89
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
imp 1332 17041
imp 1329 17042
imp 16993 1218
imp 17044 89
imp 17045 89
imp 571 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
all 17052
imp 17053 89
imp 598 17054
imp 5422 17055
all 17056
spec 1233 17 2668
spec 17057 5 17058
spec 17043 1 17059
mp 1161 17060 2668
mp 1163 17061 2668
mp 1229 17017 17062
intro 17063
mp 16987 2668 17064
intro 17065
mp 1164 17016 17066
intro 17067
dne 17068
mp 16987 2668 17069
intro 17070
gen 17071
mp 1236 2668 17072
intro 17073
dne 17074
intro 17075
gen 17076
mp 16975 16984 17077
gen 17078
mp 1239 16970 17079
intro 17080
+ 1387 1
= 17082 2189
imp 17083 89
all 17084
imp 17085 89
+ 2194 940
= 17 17087
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
imp 17086 17092
imp 17093 89
imp 17094 89
imp 2217 17095
imp 17096 89
imp 17097 89
imp 571 17098
imp 17099 89
imp 17100 89
all 17101
imp 17102 89
imp 17103 89
all 17104
imp 17105 89
= 7 768
imp 17107 89
all 17108
imp 17109 89
* 1 768
+ 17111 5
= 591 17112
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
imp 17110 17117
imp 17118 89
imp 17119 590
imp 2183 17120
all 17121
all 17122
imp 17123 89
imp 17094 17124
imp 17125 89
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
all 17130
imp 910 590
imp 5530 17132
all 17133
all 17134
imp 17135 89
imp 5549 17136
imp 17137 89
imp 17138 89
all 17139
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
= 1099 1068
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
imp 1065 17149
imp 17150 89
imp 17151 590
imp 1059 17152
all 17153
all 17154
imp 17155 89
imp 1055 17156
imp 17157 89
imp 17158 89
all 17159
imp 17160 89
imp 17161 89
all 17162
imp 17163 89
all 17164
all 17165
spec 1091 5 2668
spec 17166 1 17167
spec 1089 394 17168
spec 17144 183 17169
+ 2187 1
= 17171 5536
imp 17172 89
all 17173
imp 17174 89
+ 5541 1165
= 17 17176
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
imp 17175 17181
imp 17182 89
imp 17183 89
imp 5533 17184
imp 17185 89
imp 17186 89
imp 571 17187
imp 17188 89
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
+ 5534 1
= 17196 10201
imp 17197 89
all 17198
imp 17199 89
+ 10206 1379
= 17 17201
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
imp 17200 17206
imp 17207 89
imp 17208 89
imp 10198 17209
imp 17210 89
imp 17211 89
imp 571 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
imp 10512 17094
= 2727 2189
imp 17222 89
all 17223
imp 17224 89
+ 2194 755
= 17 17226
imp 17227 89
all 17228
imp 17229 89
imp 17230 89
imp 17225 17231
imp 17232 89
imp 10513 17233
imp 17234 89
imp 17221 17235
imp 17236 89
= 127 564
imp 17238 89
all 17239
imp 17240 89
imp 17241 89
imp 562 17242
imp 17243 89
= 755 609
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
imp 607 17249
imp 17250 89
imp 2764 17251
= 755 623
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
imp 622 17257
imp 17258 89
imp 2766 17259
imp 17260 89
imp 17252 17261
imp 17262 89
imp 16302 17263
imp 5530 17264
all 17265
all 17266
= 127 17176
imp 17268 89
all 17269
imp 17270 89
imp 17271 89
imp 17175 17272
imp 17273 89
imp 17274 89
imp 17267 17275
imp 17276 89
imp 17277 89
imp 17244 17278
imp 17279 89
imp 17280 89
all 17281
imp 17282 89
spec 17218 5 2668
spec 17281 1 2668
= 298 16868
imp 17286 89
all 17287
imp 17288 89
+ 16873 0
= 142 17290
imp 17291 89
all 17292
imp 17293 89
imp 17294 89
imp 17289 17295
imp 17296 89
= 298 1165
imp 17298 89
all 17299
imp 17300 89
= 298 1379
imp 17302 89
all 17303
imp 17304 89
* 51 142
s 17306
= 7 17307
imp 17308 89
all 17309
imp 17310 89
* 1 17307
+ 17312 5
= 755 17313
imp 17314 89
all 17315
imp 17316 89
imp 17317 89
imp 17311 17318
imp 17319 89
imp 17320 16865
imp 17305 17321
spec 17122 0 2668
spec 17322 0 17323
spec 655 755 2668
mp 17301 17324 17325
mp 17297 17326 2668
mp 571 2668 17327
= 5 901
imp 17329 89
* 601 755
s 17331
= 600 17332
imp 17333 89
all 17334
imp 17335 89
* 1 17332
+ 17337 6
= 591 17338
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
imp 17336 17343
imp 17344 89
= 9953 2179
imp 17346 89
all 17347
imp 17348 89
= 400 2880
imp 17350 89
all 17351
imp 17352 89
* 399 591
s 17354
= 7 17355
imp 17356 89
all 17357
imp 17358 89
* 1 17355
+ 17360 5
= 901 17361
imp 17362 89
all 17363
imp 17364 89
imp 17365 89
imp 17359 17366
imp 17367 89
* 399 142
s 17369
= 7 17370
imp 17371 89
all 17372
imp 17373 89
* 1 17370
+ 17375 5
= 755 17376
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
imp 17374 17381
imp 17382 89
imp 17368 17383
imp 17353 17384
imp 1075 17119
imp 10195 17386
all 17387
spec 17388 6 2668
spec 17385 208 17389
= 400 6
imp 17391 89
all 17392
imp 17393 89
imp 3060 17394
spec 190 6 2668
spec 17395 901 17396
mp 2075 17397 2668
mp 17349 17390 17398
imp 2126 17345
= 7 17332
imp 17401 89
all 17402
imp 17403 89
+ 17337 5
= 591 17405
imp 17406 89
all 17407
imp 17408 89
imp 17409 89
imp 17404 17410
imp 17411 89
imp 2128 17412
imp 17413 89
imp 17400 17414
* 394 591
s 17416
= 7 17417
imp 17418 89
all 17419
imp 17420 89
* 1 17417
+ 17422 5
= 901 17423
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
imp 17421 17428
imp 17429 89
imp 2762 1330
all 17431
= 600 17355
imp 17433 89
all 17434
imp 17435 89
+ 17360 6
= 901 17437
imp 17438 89
all 17439
imp 17440 89
imp 17441 89
imp 17436 17442
imp 17443 89
imp 17432 17444
imp 17432 89
imp 17446 17368
imp 17447 89
imp 17445 17448
imp 17449 89
imp 17430 17450
imp 13435 17451
* 601 901
s 17453
= 600 17454
imp 17455 89
all 17456
imp 17457 89
* 1 17454
+ 17459 6
= 1066 17460
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
imp 17458 17465
imp 17466 89
imp 2869 17467
= 7 17454
imp 17469 89
all 17470
imp 17471 89
+ 17459 5
= 1066 17473
imp 17474 89
all 17475
imp 17476 89
imp 17477 89
imp 17472 17478
imp 17479 89
imp 2871 17480
imp 17481 89
imp 17468 17482
imp 17483 89
imp 1075 17484
imp 2758 17485
all 17486
spec 17487 5 2668
spec 17452 1 17488
mp 2075 17489 2668
all 17388
imp 10333 1109
all 17492
all 17493
= 480 2880
imp 17495 89
all 17496
imp 17497 89
imp 1001 17430
imp 17498 17499
imp 17494 17500
s 2863
= 184 17502
imp 17503 89
all 17504
imp 17505 89
* 183 1099
s 17507
= 7 17508
imp 17509 89
all 17510
imp 17511 89
* 1 17508
+ 17513 5
= 1916 17514
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
imp 17512 17519
imp 17520 89
imp 17521 1075
imp 17506 17522
all 17523
all 17524
imp 17119 1075
imp 10195 17526
imp 17525 17527
all 17528
* 183 1916
s 17530
= 7 17531
imp 17532 89
all 17533
imp 17534 89
* 1 17531
+ 17536 5
= 2076 17537
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
imp 17535 17542
imp 17543 89
imp 17544 1108
imp 894 17545
all 17546
all 17547
imp 910 1108
imp 1116 17549
imp 17548 17550
all 17551
all 17552
* 183 2076
s 17554
= 7 17555
imp 17556 89
all 17557
imp 17558 89
* 1 17555
+ 17560 5
= 2863 17561
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
imp 17559 17566
imp 17567 89
= 1916 903
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
imp 900 17573
imp 17574 89
imp 17568 17575
imp 894 17576
all 17577
all 17578
= 1066 1020
imp 17580 89
all 17581
imp 17582 89
imp 17583 89
imp 1018 17584
imp 17585 89
imp 17586 17521
imp 1116 17587
imp 17579 17588
all 17589
all 17590
all 17591
* 183 2863
s 17593
= 7 17594
imp 17595 89
all 17596
imp 17597 89
* 1 17594
+ 17599 5
= 3380 17600
imp 17601 89
all 17602
imp 17603 89
imp 17604 89
imp 17598 17605
imp 17606 89
imp 17607 910
imp 894 17608
all 17609
all 17610
imp 1123 17544
imp 1116 17612
imp 17611 17613
all 17614
all 17615
all 17616
all 17617
= 3463 1101
imp 17619 89
all 17620
imp 17621 89
imp 17622 89
imp 1098 17623
imp 17624 89
imp 17625 910
imp 894 17626
all 17627
all 17628
= 2863 903
imp 17630 89
all 17631
imp 17632 89
imp 17633 89
imp 900 17634
imp 17635 89
imp 1123 17636
imp 1116 17637
imp 17629 17638
all 17639
all 17640
all 17641
all 17642
all 17643
spec 1132 755 2668
spec 17644 142 17645
spec 17618 127 17646
spec 17592 17 17647
spec 17553 1379 17648
spec 17529 5 17649
spec 17501 1 17650
mp 17491 17651 2668
mp 2183 17652 2668
mp 590 17653 2668
mp 17119 17490 17654
mp 17400 2668 2668
intro 17656
intro 17657
mp 17415 17655 17658
intro 17659
dne 17660
mp 2126 17661 2668
mp 17345 17399 17662
intro 17663
mp 2127 2668 17664
spec 17385 1 17389
mp 17349 17666 17398
mp 17413 2668 2668
intro 17668
intro 17669
mp 17415 17655 17670
intro 17671
dne 17672
mp 2128 17673 2668
mp 17412 17667 17674
intro 17675
mp 2129 17665 17676
intro 17677
intro 17678
= 25 1066
imp 17680 89
all 17681
imp 17682 89
imp 1703 3060
imp 136 17684
spec 225 5 2668
spec 17685 901 17686
spec 5157 901 5158
mp 2183 17688 2668
mp 17683 17687 17689
mp 17330 17690 2668
mp 2075 17679 17691
mp 2132 2668 17692
intro 17693
imp 2762 1427
all 17695
* 599 142
s 17697
= 9953 17698
imp 17699 89
all 17700
imp 17701 89
* 1 17698
+ 17703 183
= 755 17704
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
imp 17702 17709
imp 17710 89
imp 17696 17711
imp 17696 89
= 184 17698
imp 17714 89
all 17715
imp 17716 89
+ 17703 17
= 755 17718
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
imp 17717 17723
imp 17724 89
imp 17713 17725
imp 17726 89
imp 17712 17727
imp 17728 89
subst 515 5 901 2668 5628
imp 2124 259
imp 2762 17731
all 17732
* 10337 142
s 17734
= 600 17735
imp 17736 89
all 17737
imp 17738 89
* 1 17735
+ 17740 6
= 755 17741
imp 17742 89
all 17743
imp 17744 89
imp 17745 89
imp 17739 17746
imp 17747 89
imp 17733 17748
imp 17733 89
= 7 17735
imp 17751 89
all 17752
imp 17753 89
+ 17740 5
= 755 17755
imp 17756 89
all 17757
imp 17758 89
imp 17759 89
imp 17754 17760
imp 17761 89
imp 17750 17762
imp 17763 89
imp 17749 17764
imp 17765 89
* 2179 127
s 17767
= 7 17768
imp 17769 89
all 17770
imp 17771 89
* 1 17768
+ 17773 5
= 142 17774
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
imp 17772 17779
imp 17780 89
= 4118 17768
imp 17782 89
all 17783
imp 17784 89
+ 17773 901
= 142 17786
imp 17787 89
all 17788
imp 17789 89
imp 17790 89
imp 17785 17791
imp 17792 89
+ 2179 1
* 2880 142
s 17795
= 17794 17796
imp 17797 89
all 17798
imp 17799 89
* 1 17796
+ 17801 1066
= 755 17802
imp 17803 89
all 17804
imp 17805 89
imp 17806 89
imp 17800 17807
imp 17808 89
= 7 17796
imp 17810 89
all 17811
imp 17812 89
+ 17801 5
= 755 17814
imp 17815 89
all 17816
imp 17817 89
imp 17818 89
imp 17813 17819
imp 17820 89
imp 17821 13743
imp 17809 17822
* 10191 755
s 17824
= 184 17825
imp 17826 89
all 17827
imp 17828 89
* 1 17825
+ 17830 17
= 591 17831
imp 17832 89
all 17833
imp 17834 89
imp 17835 89
imp 17829 17836
imp 17837 89
= 7 17825
imp 17839 89
all 17840
imp 17841 89
+ 17830 5
= 591 17843
imp 17844 89
all 17845
imp 17846 89
imp 17847 89
imp 17842 17848
imp 17849 89
imp 17850 119
imp 17838 17851
all 17852
= 184 17417
imp 17854 89
all 17855
imp 17856 89
+ 17422 17
= 901 17858
imp 17859 89
all 17860
imp 17861 89
imp 17862 89
imp 17857 17863
imp 17864 89
imp 17430 119
imp 17865 17866
all 17867
all 17868
= 1066 845
imp 17870 89
all 17871
imp 17872 89
imp 17873 89
imp 843 17874
imp 17875 89
= 1066 994
imp 17877 89
all 17878
imp 17879 89
imp 17880 89
imp 993 17881
imp 17882 89
imp 17883 119
imp 17876 17884
all 17885
all 17886
all 17887
spec 1007 127 2668
spec 17888 17 17889
spec 17869 901 17890
spec 17853 591 17891
spec 17823 1 17892
* 2179 755
s 17894
= 4118 17895
imp 17896 89
all 17897
imp 17898 89
* 1 17895
+ 17900 901
= 591 17901
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
imp 17899 17906
imp 17907 89
= 17794 2179
imp 17909 89
all 17910
imp 17911 89
+ 2880 1
= 17913 2880
imp 17914 89
all 17915
imp 17916 89
* 2880 591
s 17918
= 7 17919
imp 17920 89
all 17921
imp 17922 89
* 1 17919
+ 17924 5
= 901 17925
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
imp 17923 17930
imp 17931 89
imp 17932 17821
imp 17917 17933
spec 17388 901 2668
spec 17934 591 17935
spec 107 1379 2668
mp 17912 17936 17937
mp 17908 17938 2668
mp 17793 17893 17939
= 184 808
imp 17941 89
all 17942
imp 17943 89
* 1 808
+ 17945 17
= 755 17946
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
imp 17944 17951
imp 17952 89
subst 17953 5 901 2668 2668
mp 17781 17940 17954
subst 17766 591 1 17955 2668
subst 17729 901 5 17730 17956
mp 2132 2668 17957
intro 17958
mp 17330 17694 17959
intro 17960
dne 17961
intro 17962
intro 17963
gen 17964
gen 17965
mp 2217 2668 17966
mp 17094 17967 2668
intro 17968
mp 17097 17328 17969
intro 17970
mp 17100 17285 17971
intro 17972
mp 17283 17284 17973
intro 17974
intro 17975
mp 17221 2668 15823
mp 10512 2668 2668
intro 17978
dne 17979
intro 17980
mp 17234 17977 17981
intro 17982
mp 17237 17976 17983
intro 17984
mp 17123 2668 2668
intro 17986
intro 17987
mp 17125 2668 17988
intro 17989
dne 17990
mp 17123 17985 17991
intro 17992
mp 17094 2668 2668
intro 17994
intro 17995
mp 17125 2668 17996
intro 17997
dne 17998
mp 17094 17993 17999
intro 18000
mp 17126 18001 2668
mp 17220 2668 18002
intro 18003
gen 18004
mp 17128 2668 18005
intro 18006
dne 18007
mp 17195 2668 18008
intro 18009
gen 18010
mp 17131 17170 18011
intro 18012
dne 18013
intro 18014
mp 1055 2668 2668
intro 18016
intro 18017
mp 1151 2668 18018
intro 18019
dne 18020
mp 1055 18015 18021
intro 18022
mp 1149 2668 2668
intro 18024
intro 18025
mp 1151 2668 18026
intro 18027
dne 18028
mp 1149 18023 18029
intro 18030
mp 1152 2668 2668
intro 18032
intro 18033
mp 1154 2668 18034
intro 18035
dne 18036
mp 1152 18031 18037
intro 18038
mp 1154 2668 16817
intro 18040
dne 18041
mp 571 18039 18042
intro 18043
mp 1155 18044 2668
mp 17106 2668 18045
intro 18046
gen 18047
mp 1157 2668 18048
intro 18049
dne 18050
mp 15891 2668 18051
intro 18052
gen 18053
mp 1160 2668 18054
intro 18055
dne 18056
intro 18057
intro 18058
gen 18059
gen 18060
gen 18061
mp 1234 17081 18062
intro 18063
imp 17233 89
imp 2217 18065
imp 18066 89
imp 18067 89
imp 571 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
imp 18073 89
all 18074
imp 18075 89
imp 17233 17124
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
all 18082
spec 17144 17 17169
= 2775 5536
imp 18085 89
all 18086
imp 18087 89
+ 5541 591
= 17 18089
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
imp 18088 18094
imp 18095 89
imp 18096 89
imp 5533 18097
imp 18098 89
imp 18099 89
imp 571 18100
imp 18101 89
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
all 18106
imp 18107 89
= 4118 10201
imp 18109 89
all 18110
imp 18111 89
+ 10206 901
= 17 18113
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
imp 18112 18118
imp 18119 89
imp 18120 89
imp 10198 18121
imp 18122 89
imp 18123 89
imp 571 18124
imp 18125 89
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
all 18130
imp 18131 89
= 127 18089
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
imp 18088 18137
imp 18138 89
imp 18139 89
imp 17267 18140
imp 18141 89
imp 18142 89
imp 17244 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
spec 18130 5 2668
spec 18146 1 2668
mp 17233 17967 2668
intro 18151
mp 18067 17328 18152
intro 18153
mp 18070 18150 18154
intro 18155
mp 18148 18149 18156
intro 18157
intro 18158
mp 17221 2668 17981
mp 17234 18160 15823
intro 18161
mp 17237 18159 18162
intro 18163
mp 18077 2668 17988
intro 18165
dne 18166
mp 17123 18164 18167
intro 18168
mp 17233 2668 2668
intro 18170
intro 18171
mp 18077 2668 18172
intro 18173
dne 18174
mp 17233 18169 18175
intro 18176
mp 18078 18177 2668
mp 18132 2668 18178
intro 18179
gen 18180
mp 18080 2668 18181
intro 18182
dne 18183
mp 18108 2668 18184
intro 18185
gen 18186
mp 18083 18084 18187
intro 18188
dne 18189
intro 18190
mp 1055 18191 18021
intro 18192
mp 1149 18193 18029
intro 18194
mp 1152 18195 18037
intro 18196
mp 571 18197 18042
intro 18198
mp 1155 18199 2668
mp 18076 2668 18200
intro 18201
gen 18202
mp 1157 2668 18203
intro 18204
dne 18205
mp 5490 2668 18206
intro 18207
gen 18208
mp 1160 2668 18209
intro 18210
dne 18211
intro 18212
intro 18213
gen 18214
gen 18215
gen 18216
mp 1205 18064 18217
intro 18218
* 394 901
s 18220
= 7 18221
imp 18222 89
all 18223
imp 18224 89
* 1 18221
+ 18226 5
= 1066 18227
imp 18228 89
all 18229
imp 18230 89
imp 18231 89
imp 18225 18232
imp 18233 89
imp 18234 89
all 18235
imp 1108 89
all 18237
imp 18238 89
= 1916 583
imp 18240 89
all 18241
imp 18242 89
imp 18243 89
imp 581 18244
imp 18245 89
imp 18246 89
all 18247
imp 18248 89
all 18249
spec 727 591 2668
spec 18250 755 18251
spec 18239 5 18252
= 184 18221
imp 18254 89
all 18255
imp 18256 89
+ 18226 17
= 1066 18258
imp 18259 89
all 18260
imp 18261 89
imp 18262 89
imp 18257 18263
imp 18264 89
* 434 1066
s 18266
= 7 18267
imp 18268 89
all 18269
imp 18270 89
* 1 18267
+ 18272 5
= 1099 18273
imp 18274 89
all 18275
imp 18276 89
imp 18277 89
imp 18271 18278
imp 18279 89
* 434 591
s 18281
= 184 18282
imp 18283 89
all 18284
imp 18285 89
* 1 18282
+ 18287 17
= 901 18288
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
imp 18286 18293
imp 18294 89
= 7 18282
imp 18296 89
all 18297
imp 18298 89
+ 18287 5
= 901 18300
imp 18301 89
all 18302
imp 18303 89
imp 18304 89
imp 18299 18305
imp 18306 89
imp 18307 119
imp 18295 18308
s 6495
= 184 18310
imp 18311 89
all 18312
imp 18313 89
* 1 18310
+ 18315 17
= 1066 18316
imp 18317 89
all 18318
imp 18319 89
imp 18320 89
imp 18314 18321
imp 18322 89
= 7 18310
imp 18324 89
all 18325
imp 18326 89
+ 18315 5
= 1066 18328
imp 18329 89
all 18330
imp 18331 89
imp 18332 89
imp 18327 18333
imp 18334 89
imp 18335 119
imp 18323 18336
all 18337
* 394 1066
s 18339
= 184 18340
imp 18341 89
all 18342
imp 18343 89
* 1 18340
+ 18345 17
= 1099 18346
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
imp 18344 18351
imp 18352 89
= 7 18340
imp 18354 89
all 18355
imp 18356 89
+ 18345 5
= 1099 18358
imp 18359 89
all 18360
imp 18361 89
imp 18362 89
imp 18357 18363
imp 18364 89
imp 18365 119
imp 18353 18366
all 18367
all 18368
= 1916 845
imp 18370 89
all 18371
imp 18372 89
imp 18373 89
imp 843 18374
imp 18375 89
= 1916 994
imp 18377 89
all 18378
imp 18379 89
imp 18380 89
imp 993 18381
imp 18382 89
imp 18383 119
imp 18376 18384
all 18385
all 18386
all 18387
spec 1007 755 2668
spec 18388 142 18389
spec 18369 17 18390
spec 18338 1 18391
spec 18309 5 18392
= 480 142
imp 18394 89
all 18395
imp 18396 89
= 435 755
imp 18398 89
all 18399
imp 18400 89
imp 18280 18307
imp 18401 18402
imp 1059 17522
all 18404
spec 18405 17 2668
spec 18403 1 18406
mp 18397 18407 2668
mp 18234 18408 2668
mp 16454 18393 18409
mp 16662 18410 2668
subst 18280 1 5 18411 2668
mp 18265 2668 18412
intro 18413
gen 18414
mp 18236 18253 18415
intro 18416
dne 18417
intro 18418
intro 18419
intro 18420
gen 18421
gen 18422
gen 18423
gen 18424
gen 18425
gen 18426
gen 18427
mp 1133 18219 18428
intro 18429
imp 754 258
imp 302 18431
all 18432
+ 755 17
+ 18434 1
= 18435 5
imp 18436 89
all 18437
imp 18438 89
imp 18439 89
imp 18433 18440
imp 18441 89
imp 18442 89
imp 302 18443
imp 18444 89
imp 18445 89
all 18446
+ 6830 1
= 18448 5
imp 18449 89
all 18450
imp 18451 89
imp 18452 89
imp 679 18453
imp 18454 89
imp 18455 89
imp 302 18456
imp 18457 89
imp 18458 89
all 18459
imp 18460 89
spec 689 128 2668
spec 18461 5 18462
imp 1108 590
imp 1286 18464
all 18465
all 18466
imp 18467 89
imp 1360 18468
imp 18469 89
imp 18470 89
all 18471
imp 18472 89
imp 18473 89
all 18474
imp 18475 89
imp 1075 1027
imp 1059 18477
all 18478
all 18479
imp 18480 89
all 18481
= 8 755
imp 18483 89
all 18484
imp 18485 89
imp 18486 258
imp 302 18487
all 18488
imp 1108 1027
imp 1286 18490
all 18491
all 18492
imp 18493 89
all 18494
imp 18495 89
imp 9974 18496
imp 18489 18497
imp 302 18498
= 14995 5
imp 18500 89
all 18501
imp 18502 89
imp 17521 1027
imp 894 18504
all 18505
all 18506
imp 18507 89
all 18508
imp 18509 89
imp 18503 18510
imp 679 18511
imp 302 18512
all 18513
= 2076 903
imp 18515 89
all 18516
imp 18517 89
imp 18518 89
imp 900 18519
imp 18520 89
imp 18521 1027
imp 894 18522
all 18523
all 18524
imp 18525 89
all 18526
imp 18527 89
imp 16533 18528
imp 679 18529
imp 302 18530
all 18531
all 18532
spec 1040 142 2668
spec 18533 127 18534
spec 18514 17 18535
spec 18499 1 18536
mp 302 18537 2668
mp 18433 18538 2668
= 7483 18434
imp 18540 89
all 18541
imp 18542 89
= 7495 6830
imp 18544 89
all 18545
imp 18546 89
imp 18452 9974
imp 18547 18548
= 14995 17
imp 18550 89
all 18551
imp 18552 89
imp 123 18503
imp 18553 18554
all 18555
spec 140 142 2668
spec 18556 7554 18557
spec 18549 1 18558
= 7554 7554
spec 18541 5 2668
refl 7554
law 18562
mp 18560 18561 18563
intro 18564
mp 18543 18559 18565
mp 18439 18566 2668
mp 15342 18539 18567
imp 17521 590
imp 2075 18569
all 18570
all 18571
imp 18572 89
imp 4774 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
* 940 127
s 18582
= 435 18583
imp 18584 89
all 18585
imp 18586 89
* 1 18583
+ 18588 142
= 5 18589
imp 18590 89
all 18591
imp 18592 89
imp 18593 89
imp 18587 18594
imp 18595 89
= 142 17112
imp 18597 89
all 18598
imp 18599 89
imp 18600 89
imp 17110 18601
imp 18602 89
= 127 17112
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
imp 17110 18608
imp 18609 89
imp 18603 18610
imp 1286 18611
all 18612
all 18613
imp 18614 89
imp 18596 18615
imp 18616 89
imp 18617 89
all 18618
imp 18486 510
imp 302 18620
all 18621
imp 13619 880
imp 302 18623
all 18624
* 1165 142
s 18626
= 184 18627
imp 18628 89
all 18629
imp 18630 89
* 1 18627
+ 18632 17
= 5 18633
imp 18634 89
all 18635
imp 18636 89
imp 18637 89
imp 18631 18638
imp 18639 89
= 755 903
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
imp 900 18645
imp 18646 89
imp 18647 917
imp 2075 18648
all 18649
all 18650
imp 18651 89
imp 18640 18652
imp 18653 89
imp 18654 89
all 18655
imp 18656 89
imp 676 18657
imp 18625 18658
imp 876 18659
imp 676 759
imp 302 18661
all 18662
= 5 16655
imp 18664 89
all 18665
imp 18666 89
imp 18667 89
imp 16654 18668
imp 18669 89
= 591 1068
imp 18671 89
all 18672
imp 18673 89
imp 18674 89
imp 1065 18675
imp 18676 89
= 127 1068
imp 18678 89
all 18679
imp 18680 89
imp 18681 89
imp 1065 18682
imp 18683 89
imp 18677 18684
imp 894 18685
all 18686
all 18687
imp 18688 89
imp 18670 18689
imp 18690 89
imp 18691 89
all 18692
imp 18693 89
imp 754 18694
imp 18663 18695
imp 750 18696
all 18697
spec 933 1 2668
spec 932 5 18699
spec 18698 127 18700
spec 18660 17 18701
mp 443 18702 2668
mp 18622 18703 2668
= 18448 17
imp 18705 89
all 18706
imp 18707 89
= 128 6830
imp 18709 89
all 18710
imp 18711 89
= 143 6833
imp 18713 89
all 18714
imp 18715 89
+ 6833 1
= 18717 5
imp 18718 89
all 18719
imp 18720 89
imp 18721 1012
imp 18716 18722
imp 123 15342
imp 15271 18724
all 18725
spec 140 17 2668
spec 18726 18434 18727
spec 18723 5 18728
+ 17 755
= 18730 18434
spec 18710 755 2668
spec 5928 755 5929
mp 18731 18732 18733
intro 18734
mp 18712 18729 18735
mp 18708 18736 2668
mp 132 18704 18737
imp 17544 590
imp 2723 18739
all 18740
all 18741
imp 18742 89
imp 4105 18743
imp 18744 89
imp 18745 89
all 18746
imp 18747 89
imp 18748 89
all 18749
imp 18750 89
spec 18749 1 2668
imp 1108 18610
imp 1286 18753
all 18754
all 18755
imp 18756 89
imp 18596 18757
imp 18758 89
spec 18576 17 2668
mp 18596 2668 2668
= 755 17423
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
imp 17421 18766
imp 18767 89
= 142 17423
imp 18769 89
all 18770
imp 18771 89
imp 18772 89
imp 17421 18773
imp 18774 89
imp 18768 18775
imp 13410 18776
= 755 1068
imp 18778 89
all 18779
imp 18780 89
imp 18781 89
imp 1065 18782
imp 18783 89
imp 18677 18784
imp 2723 18785
all 18786
spec 18787 5 2668
spec 18777 1 18788
mp 1286 18789 2668
* 394 1099
s 18791
= 7 18792
imp 18793 89
all 18794
imp 18795 89
* 1 18792
+ 18797 5
= 1916 18798
imp 18799 89
all 18800
imp 18801 89
imp 18802 89
imp 18796 18803
imp 18804 89
imp 18805 18768
imp 13410 18806
imp 17544 18677
imp 2723 18808
all 18809
spec 18810 5 2668
spec 18807 1 18811
mp 1286 18812 2668
mp 1108 18813 2668
mp 18603 18790 18814
intro 18815
intro 18816
gen 18817
gen 18818
mp 18756 18761 18819
intro 18820
mp 18759 18760 18821
intro 18822
mp 18578 18752 18823
intro 18824
intro 18825
mp 18614 2668 2668
intro 18827
intro 18828
mp 18616 2668 18829
intro 18830
dne 18831
mp 18614 18826 18832
intro 18833
intro 18761
intro 18835
mp 18616 2668 18836
intro 18837
dne 18838
mp 18596 18834 18839
intro 18840
mp 18617 18841 2668
mp 18751 2668 18842
intro 18843
gen 18844
mp 18619 18738 18845
intro 18846
dne 18847
mp 18581 2668 18848
intro 18849
gen 18850
mp 18482 18568 18851
intro 18852
dne 18853
intro 18854
mp 18439 2668 2668
intro 18856
intro 18857
mp 18441 2668 18858
intro 18859
dne 18860
mp 18439 18855 18861
intro 18862
mp 18433 2668 2668
intro 18864
intro 18865
mp 18441 2668 18866
intro 18867
dne 18868
mp 18433 18863 18869
intro 18870
mp 18442 2668 2668
intro 18872
intro 18873
mp 18444 2668 18874
intro 18875
dne 18876
mp 18442 18871 18877
intro 18878
mp 302 2668 2668
intro 18880
intro 18881
mp 18444 2668 18882
intro 18883
dne 18884
mp 302 18879 18885
intro 18886
mp 18445 18887 2668
mp 18476 2668 18888
intro 18889
gen 18890
mp 18447 18463 18891
intro 18892
dne 18893
gen 18894
gen 18895
gen 18896
gen 18897
mp 1092 18430 18898
intro 18899
imp 1075 18610
imp 1745 18901
all 18902
all 18903
imp 18904 89
all 18905
imp 18906 89
imp 676 18907
all 18908
spec 18908 5 2668
mp 12594 18910 12620
intro 18911
= 184 434
imp 18913 89
all 18914
imp 18915 89
imp 18916 18901
all 18917
all 18918
imp 18919 89
all 18920
imp 18921 89
imp 806 18922
imp 18908 18923
all 18924
= 2 17
imp 18926 89
all 18927
imp 18928 89
imp 575 1028
all 18930
all 18931
imp 18932 89
all 18933
imp 18934 89
imp 18929 18935
ind 18908
= 0 583
imp 18938 89
all 18939
imp 18940 89
imp 18941 89
imp 581 18942
imp 18943 89
imp 17119 18944
imp 575 18945
all 18946
all 18947
spec 18933 0 2668
= 184 17
imp 18950 89
all 18951
imp 18952 89
spec 196 5 2668
= 480 0
imp 18955 89
all 18956
imp 18957 89
imp 112 3060
imp 18958 18959
spec 16542 0 16543
spec 18960 5 18961
mp 575 18962 2668
spec 112 5 2668
mp 18929 18963 18964
mp 18953 18954 18965
intro 18966
dne 18967
intro 18968
intro 18969
gen 18970
gen 18971
mp 18948 18949 18972
intro 18973
intro 18974
mp 18936 18937 18975
mp 676 2668 2668
= 184 940
imp 18978 89
all 18979
imp 18980 89
imp 1108 917
imp 18981 18982
all 18983
all 18984
imp 18985 89
all 18986
imp 18987 89
imp 17430 89
all 18989
imp 1075 89
all 18991
imp 18992 89
= 1099 583
imp 18994 89
all 18995
imp 18996 89
imp 18997 89
imp 581 18998
imp 18999 89
imp 19000 89
all 19001
imp 19002 89
all 19003
spec 727 755 2668
spec 19004 142 19005
spec 18993 5 19006
imp 17521 18684
imp 1169 19008
all 19009
all 19010
imp 19011 89
all 19012
imp 19013 89
= 184 6620
imp 19015 89
all 19016
imp 19017 89
* 1 6620
+ 19019 17
= 5 19020
imp 19021 89
all 19022
imp 19023 89
imp 19024 89
imp 19018 19025
imp 19026 89
imp 18784 18684
imp 1059 19028
all 19029
all 19030
imp 19031 89
imp 19027 19032
imp 19033 89
imp 19034 89
all 19035
imp 18486 595
imp 302 19037
all 19038
* 940 591
s 19040
= 184 19041
imp 19042 89
all 19043
imp 19044 89
* 1 19041
+ 19046 17
= 5 19047
imp 19048 89
all 19049
imp 19050 89
imp 19051 89
imp 19045 19052
imp 19053 89
= 591 1101
imp 19055 89
all 19056
imp 19057 89
imp 19058 89
imp 1098 19059
imp 19060 89
= 127 1101
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
imp 1098 19066
imp 19067 89
imp 19061 19068
imp 1286 19069
all 19070
all 19071
imp 19072 89
imp 19054 19073
imp 19074 89
imp 19075 89
all 19076
imp 19077 89
imp 18486 19078
imp 19039 19079
imp 12775 19080
imp 676 1243
imp 302 19082
all 19083
= 5 18258
imp 19085 89
all 19086
imp 19087 89
imp 19088 89
imp 18257 19089
imp 19090 89
= 901 17514
imp 19092 89
all 19093
imp 19094 89
imp 19095 89
imp 17512 19096
imp 19097 89
= 127 17514
imp 19099 89
all 19100
imp 19101 89
imp 19102 89
imp 17512 19103
imp 19104 89
imp 19098 19105
imp 894 19106
all 19107
all 19108
imp 19109 89
imp 19091 19110
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
imp 13619 19115
imp 19084 19116
imp 3253 19117
all 19118
= 1066 903
imp 19120 89
all 19121
imp 19122 89
imp 19123 89
imp 900 19124
imp 19125 89
imp 19126 917
imp 894 19127
all 19128
all 19129
imp 19130 89
imp 890 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
imp 676 19136
imp 883 19137
imp 876 19138
all 19139
all 19140
spec 933 5 2668
spec 19141 127 19142
spec 19119 17 19143
spec 19081 1 19144
mp 750 19145 2668
= 8 901
imp 19147 89
all 19148
imp 19149 89
imp 19150 595
imp 302 19151
spec 19152 1 2668
mp 302 19153 2668
= 143 591
imp 19155 89
all 19156
imp 19157 89
imp 15342 123
imp 12700 19159
spec 140 1 2668
spec 139 127 19161
spec 19160 755 19162
mp 754 19163 2668
mp 19158 19164 2668
mp 13619 19154 19165
intro 19166
intro 19167
gen 19168
mp 762 19146 19169
= 14995 142
imp 19171 89
all 19172
imp 19173 89
imp 16533 123
imp 17683 19175
spec 139 591 19161
spec 19176 127 19177
* 434 901
s 19179
= 7 19180
imp 19181 89
all 19182
imp 19183 89
* 1 19180
+ 19185 5
= 1066 19186
imp 19187 89
all 19188
imp 19189 89
imp 19190 89
imp 19184 19191
imp 19192 89
= 8 1066
imp 19194 89
all 19195
imp 19196 89
imp 19193 19197
= 8 1099
imp 19199 89
all 19200
imp 19201 89
imp 1108 19202
all 19203
= 8 1916
imp 19205 89
all 19206
imp 19207 89
imp 18246 19208
all 19209
all 19210
spec 938 591 2668
spec 19211 755 19212
spec 19204 17 19213
spec 19198 1 19214
mp 17430 19215 2668
mp 19150 19178 19216
mp 19174 19217 2668
mp 754 19170 19218
imp 17544 19068
imp 1383 19220
all 19221
all 19222
imp 19223 89
all 19224
imp 19225 89
spec 19224 1 2668
= 5 755
imp 19228 89
= 480 901
imp 19230 89
all 19231
imp 19232 89
= 591 18358
imp 19234 89
all 19235
imp 19236 89
imp 19237 89
imp 18357 19238
imp 19239 89
= 142 18358
imp 19241 89
all 19242
imp 19243 89
imp 19244 89
imp 18357 19245
imp 19246 89
imp 19240 19247
imp 19233 19248
= 755 17514
imp 19250 89
all 19251
imp 19252 89
imp 19253 89
imp 17512 19254
imp 19255 89
imp 19098 19256
imp 2075 19257
all 19258
spec 19259 5 2668
spec 19249 1 19260
mp 1059 19261 2668
* 394 1916
s 19263
= 7 19264
imp 19265 89
all 19266
imp 19267 89
* 1 19264
+ 19269 5
= 2076 19270
imp 19271 89
all 19272
imp 19273 89
imp 19274 89
imp 19268 19275
imp 19276 89
imp 19277 19240
imp 19233 19278
imp 17568 19098
imp 2075 19280
all 19281
spec 19282 5 2668
spec 19279 1 19283
mp 1059 19284 2668
mp 17521 19285 2668
mp 18784 19262 19286
intro 19287
spec 17685 755 17686
spec 5157 755 5158
mp 1169 19290 2668
mp 12705 19289 19291
mp 19229 19292 2668
mp 1059 19288 19293
mp 18684 2668 19294
intro 19295
* 6 1066
s 19297
= 184 19298
imp 19299 89
all 19300
imp 19301 89
* 1 19298
+ 19303 17
= 142 19304
imp 19305 89
all 19306
imp 19307 89
imp 19308 89
imp 19302 19309
imp 19310 89
subst 515 5 755 2668 5628
* 1165 1099
s 19313
= 7 19314
imp 19315 89
all 19316
imp 19317 89
* 1 19314
+ 19319 5
= 1916 19320
imp 19321 89
all 19322
imp 19323 89
imp 19324 89
imp 19318 19325
imp 19326 89
* 1379 1066
s 19328
= 7 19329
imp 19330 89
all 19331
imp 19332 89
* 1 19329
+ 19334 5
= 142 19335
imp 19336 89
all 19337
imp 19338 89
imp 19339 89
imp 19333 19340
imp 19341 89
= 435 19314
imp 19343 89
all 19344
imp 19345 89
+ 19319 142
= 1916 19347
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
imp 19346 19352
imp 19353 89
* 1379 1916
s 19355
= 2727 19356
imp 19357 89
all 19358
imp 19359 89
* 1 19356
+ 19361 755
= 2076 19362
imp 19363 89
all 19364
imp 19365 89
imp 19366 89
imp 19360 19367
imp 19368 89
= 7 19356
imp 19370 89
all 19371
imp 19372 89
+ 19361 5
= 2076 19374
imp 19375 89
all 19376
imp 19377 89
imp 19378 89
imp 19373 19379
imp 19380 89
imp 19381 2996
imp 19369 19382
* 2179 2076
s 19384
= 184 19385
imp 19386 89
all 19387
imp 19388 89
* 1 19385
+ 19390 17
= 2863 19391
imp 19392 89
all 19393
imp 19394 89
imp 19395 89
imp 19389 19396
imp 19397 89
= 7 19385
imp 19399 89
all 19400
imp 19401 89
+ 19390 5
= 2863 19403
imp 19404 89
all 19405
imp 19406 89
imp 19407 89
imp 19402 19408
imp 19409 89
imp 19410 119
imp 19398 19411
all 19412
* 394 2863
s 19414
= 184 19415
imp 19416 89
all 19417
imp 19418 89
* 1 19415
+ 19420 17
= 3380 19421
imp 19422 89
all 19423
imp 19424 89
imp 19425 89
imp 19419 19426
imp 19427 89
= 7 19415
imp 19429 89
all 19430
imp 19431 89
+ 19420 5
= 3380 19433
imp 19434 89
all 19435
imp 19436 89
imp 19437 89
imp 19432 19438
imp 19439 89
imp 19440 119
imp 19428 19441
all 19442
all 19443
= 3463 845
imp 19445 89
all 19446
imp 19447 89
imp 19448 89
imp 843 19449
imp 19450 89
= 3463 994
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
imp 993 19456
imp 19457 89
imp 19458 119
imp 19451 19459
all 19460
all 19461
all 19462
spec 1007 1099 2668
spec 19463 1066 19464
spec 19444 755 19465
spec 19413 127 19466
spec 19383 1 19467
mp 19354 19468 2668
mp 19327 19469 2668
subst 19342 127 1 19470 2668
intro 19471
* 6 1916
s 19473
= 184 19474
imp 19475 89
all 19476
imp 19477 89
* 1 19474
+ 19479 17
= 2076 19480
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
imp 19478 19485
imp 19486 89
subst 3277 755 5 19312 3292
subst 19487 5 755 19488 2668
mp 19327 19472 19489
subst 19311 755 5 19312 19490
mp 18684 2668 19491
intro 19492
mp 19229 19296 19493
intro 19494
dne 19495
intro 19496
intro 19497
gen 19498
gen 19499
mp 19011 19227 19500
intro 19501
intro 19502
mp 19031 2668 2668
intro 19504
intro 19505
mp 19033 2668 19506
intro 19507
dne 19508
mp 19031 19503 19509
intro 19510
mp 19027 2668 2668
intro 19512
intro 19513
mp 19033 2668 19514
intro 19515
dne 19516
mp 19027 19511 19517
intro 19518
mp 19034 19519 2668
mp 19226 2668 19520
intro 19521
gen 19522
mp 19036 19219 19523
intro 19524
dne 19525
mp 19014 2668 19526
intro 19527
gen 19528
mp 18990 19007 19529
intro 19530
dne 19531
mp 18988 2668 19532
intro 19533
gen 19534
mp 18906 18977 19535
intro 19536
dne 19537
intro 19538
= 25 183
imp 19540 89
all 19541
imp 19542 89
imp 201 123
imp 19543 19544
spec 139 208 19161
spec 19545 17 19546
mp 117 19547 10086
mp 806 19548 2668
mp 676 19539 19549
intro 19550
intro 19551
gen 19552
mp 18925 18976 19553
mp 18909 18912 19554
intro 19555
intro 19556
intro 19557
gen 19558
gen 19559
gen 19560
gen 19561
mp 1041 18900 19562
intro 19563
+ 853 5
= 19565 755
imp 19566 89
all 19567
imp 19568 89
imp 19569 89
imp 993 19570
imp 19571 89
+ 853 17
= 19573 755
imp 19574 89
all 19575
imp 19576 89
imp 19577 89
imp 843 19578
imp 19579 89
= 480 6620
imp 19581 89
all 19582
imp 19583 89
* 6620 1
+ 19585 127
= 19586 591
imp 19587 89
all 19588
imp 19589 89
imp 19590 89
imp 19584 19591
imp 19592 89
= 7 6620
imp 19594 89
all 19595
imp 19596 89
+ 19585 5
= 19598 591
imp 19599 89
all 19600
imp 19601 89
imp 19602 89
imp 19597 19603
imp 19604 89
imp 19605 1702
imp 19593 19606
* 19041 1
+ 19608 17
= 19609 901
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
imp 19045 19614
imp 19615 89
= 7 19041
imp 19617 89
all 19618
imp 19619 89
+ 19608 5
= 19621 901
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
imp 19620 19626
imp 19627 89
imp 19628 119
imp 19616 19629
all 19630
= 964 1066
imp 19632 89
all 19633
imp 19634 89
imp 19635 89
imp 963 19636
imp 19637 89
= 696 1066
imp 19639 89
all 19640
imp 19641 89
imp 19642 89
imp 694 19643
imp 19644 89
imp 19645 119
imp 19638 19646
all 19647
all 19648
spec 983 142 2668
spec 19649 576 19650
spec 19631 5 19651
spec 19607 1 19652
+ 19019 5
= 591 19654
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
imp 19597 19659
imp 19660 89
imp 19661 19605
* 896 1
+ 19663 5
= 19664 901
imp 19665 89
all 19666
imp 19667 89
imp 19668 89
imp 900 19669
imp 19670 89
imp 910 19671
all 19672
= 1066 583
imp 19674 89
all 19675
imp 19676 89
imp 19677 89
imp 581 19678
imp 19679 89
= 710 1066
imp 19681 89
all 19682
imp 19683 89
imp 19684 89
imp 581 19685
imp 19686 89
imp 19680 19687
all 19688
all 19689
spec 988 142 2668
spec 19690 127 19691
spec 19673 17 19692
spec 19662 5 19693
mp 852 19694 2668
mp 19580 19653 19695
spec 19662 1 19693
mp 1001 19697 2668
mp 19572 19696 19698
intro 19699
intro 19700
gen 19701
gen 19702
gen 19703
gen 19704
gen 19705
mp 1008 19564 19706
intro 19707
mp 581 2668 2668
intro 19709
intro 19710
mp 589 2668 19711
intro 19712
dne 19713
mp 581 2668 19714
mp 587 2668 2668
intro 19716
intro 19717
mp 589 2668 19718
intro 19719
dne 19720
spec 19575 1 2668
* 811 5
+ 19723 17
= 19724 1
subst 5912 142 583 2668 5918
= 19724 42
= 853 844
spec 66 577 2668
spec 19728 1 19729
refl 710
law 19731
subst 19727 709 582 19730 19732
subst 19725 583 142 19726 19733
mp 711 19722 19734
intro 19735
mp 19577 2668 19736
intro 19737
gen 19738
mp 586 19721 19739
intro 19740
dne 19741
mp 714 19715 19742
intro 19743
intro 19744
gen 19745
gen 19746
gen 19747
gen 19748
mp 989 19708 19749
intro 19750
imp 950 89
all 19752
+ 945 17
= 946 19754
= 7796 5927
= 142 127
imp 19756 19757
spec 13738 17 13739
spec 19758 945 19759
+ 16279 142
= 19761 1
= 591 1
* 940 1
+ 19764 127
+ 16279 127
= 19765 19766
imp 676 1702
imp 136 19768
spec 229 5 2668
spec 19769 1 19770
= 480 940
imp 19772 89
all 19773
imp 19774 89
= 435 1165
imp 19776 89
all 19777
imp 19778 89
+ 1303 127
= 19780 591
+ 19764 142
= 19782 591
imp 19783 219
imp 19781 19784
imp 19779 19785
= 2727 1379
imp 19787 89
all 19788
imp 19789 89
+ 2094 142
= 19791 901
* 1165 1
+ 19793 755
= 19794 901
imp 19795 219
imp 19792 19796
imp 19790 19797
all 19798
= 2775 2179
imp 19800 89
all 19801
imp 19802 89
+ 2728 755
= 19804 1066
* 1379 1
+ 19806 17
= 19807 1066
imp 19808 219
imp 19805 19809
imp 19803 19810
all 19811
all 19812
= 435 2880
imp 19814 89
all 19815
imp 19816 89
+ 2776 127
= 19818 1099
* 2179 1
+ 19820 17
= 19821 1099
imp 19822 219
imp 19819 19823
imp 19817 19824
all 19825
all 19826
all 19827
all 13669
spec 958 755 2668
spec 19829 142 19830
spec 19828 17 19831
spec 19813 127 19832
spec 19799 1 19833
spec 19786 5 19834
mp 19775 19835 2668
mp 950 19836 2668
mp 947 19837 2668
mp 123 19771 19838
= 2727 1165
imp 19840 89
all 19841
imp 19842 89
= 19761 591
= 19765 591
imp 19845 676
imp 19844 19846
imp 19843 19847
= 2775 1379
imp 19849 89
all 19850
imp 19851 89
+ 2094 755
= 19853 901
+ 19793 142
= 19855 901
imp 19856 219
imp 19854 19857
imp 19852 19858
all 19859
= 4118 2179
imp 19861 89
all 19862
imp 19863 89
+ 2728 591
= 19865 1066
imp 19866 19809
imp 19864 19867
all 19868
all 19869
spec 19828 127 19831
spec 19870 17 19871
spec 19860 5 19872
spec 19848 1 19873
mp 944 19874 2668
mp 947 19875 2668
mp 950 19876 2668
mp 219 19839 19877
subst 515 5 1 19878 5628
subst 261 1 5 19879 4960
refl 19754
law 19881
subst 19767 5 1 19880 19882
= 1 19780
refl 949
law 19885
subst 19884 949 755 2668 19886
subst 19763 949 19754 19883 19887
subst 19762 755 19754 19888 2668
mp 19755 19760 19889
mp 16134 2668 19890
intro 19891
gen 19892
mp 19753 2668 19893
intro 19894
dne 19895
mp 37 2668 19896
intro 19897
gen 19898
mp 967 2668 19899
intro 19900
dne 19901
intro 19902
mp 975 2668 2668
intro 19904
intro 19905
mp 977 2668 19906
intro 19907
dne 19908
mp 975 19903 19909
intro 19910
mp 694 2668 2668
intro 19912
intro 19913
mp 977 2668 19914
intro 19915
dne 19916
mp 694 19911 19917
intro 19918
mp 978 19919 2668
intro 19920
mp 968 2668 2668
intro 19922
intro 19923
mp 970 2668 19924
intro 19925
dne 19926
mp 968 19921 19927
intro 19928
intro 15771
intro 19930
mp 970 2668 19931
intro 19932
dne 19933
mp 963 19929 19934
intro 19935
mp 971 19936 2668
intro 19937
intro 19938
gen 19939
gen 19940
gen 19941
gen 19942
mp 984 19751 19943
intro 19944
s 19761
+ 19946 1
= 19947 19761
imp 19948 89
all 19949
imp 19950 89
spec 196 946 2668
+ 19780 1
= 19953 19761
imp 19954 89
all 19955
imp 19956 89
= 19947 19780
imp 19958 89
all 19959
imp 19960 89
+ 16716 755
s 19962
+ 19963 1
* 1165 17
+ 19965 142
= 19964 19966
imp 19967 89
all 19968
imp 19969 89
+ 19966 1
= 19971 5
imp 19972 89
all 19973
imp 19974 89
= 19964 5
imp 19976 89
all 19977
imp 19978 89
imp 19975 19979
imp 19970 19980
* 1379 142
+ 19982 591
s 19983
+ 19984 1
= 19985 17
imp 19986 89
all 19987
imp 19988 89
= 19985 5
imp 19990 89
all 19991
imp 19992 89
imp 123 19993
imp 19989 19994
all 19995
s 946
spec 140 19997 2668
spec 19996 949 19998
spec 19981 946 19999
+ 16279 940
+ 20001 1
= 20002 19780
imp 20003 89
all 20004
imp 20005 89
= 19947 20001
imp 20007 89
all 20008
imp 20009 89
+ 16716 1165
= 19964 20011
imp 20012 89
all 20013
imp 20014 89
+ 20011 1
= 20016 5
imp 20017 89
all 20018
imp 20019 89
imp 20020 19979
imp 20015 20021
+ 945 434
spec 19996 20023 19998
spec 20022 949 20024
+ 16279 434
+ 20026 1
= 20027 20001
imp 20028 89
all 20029
imp 20030 89
= 19947 20026
imp 20032 89
all 20033
imp 20034 89
+ 16716 940
= 19964 20036
imp 20037 89
all 20038
imp 20039 89
+ 20036 1
= 20041 5
imp 20042 89
all 20043
imp 20044 89
imp 20045 19979
imp 20040 20046
+ 945 394
spec 19996 20048 19998
spec 20047 20023 20049
= 19997 20048
= 19946 1
imp 20052 19979
spec 125 19997 2668
spec 20053 20048 20054
= 1 20026
addS 945 127
law 20057
refl 20048
law 20059
subst 20056 20048 19997 20058 20060
mp 20051 20055 20061
mp 20035 20050 20062
+ 16279 1
= 20064 16279
imp 20065 89
all 20066
imp 20067 89
+ 16716 1
= 20069 16716
imp 20070 89
all 20071
imp 20072 89
+ 16716 5
= 20041 20074
imp 20075 89
all 20076
imp 20077 89
imp 13800 20078
imp 20073 20079
+ 19982 1
= 20081 19982
imp 20082 89
all 20083
imp 20084 89
+ 19982 17
+ 20086 1
+ 19982 5
= 20087 20088
imp 20089 89
all 20090
imp 20091 89
imp 123 20092
imp 20085 20093
all 20094
+ 17894 1
= 20096 127
imp 20097 89
all 20098
imp 20099 89
+ 17894 17
+ 20101 1
= 20102 150
imp 20103 89
all 20104
imp 20105 89
imp 123 20106
imp 20100 20107
all 20108
all 20109
spec 159 945 2668
spec 20110 945 20111
spec 20095 394 20112
spec 20080 434 20113
spec 107 945 2668
mp 20068 20114 20115
mp 944 20116 2668
mp 20031 20063 20117
mp 20010 20025 20118
+ 1303 1
= 20120 19780
imp 20121 89
all 20122
imp 20123 89
= 20002 1303
imp 20125 89
all 20126
imp 20127 89
= 20016 19965
imp 20129 89
all 20130
imp 20131 89
+ 19965 1
= 20133 5
imp 20134 89
all 20135
imp 20136 89
imp 20137 20020
imp 20132 20138
+ 19982 1379
+ 20140 1
= 20141 17
imp 20142 89
all 20143
imp 20144 89
= 20141 5
imp 20146 89
all 20147
imp 20148 89
imp 123 20149
imp 20145 20150
all 20151
spec 140 20023 2668
spec 20152 948 20153
spec 20139 949 20154
* 940 183
+ 20156 1
= 20157 1303
imp 20158 89
all 20159
imp 20160 89
= 20002 20156
imp 20162 89
all 20163
imp 20164 89
* 1165 394
= 20016 20166
imp 20167 89
all 20168
imp 20169 89
+ 20166 1
= 20171 5
imp 20172 89
all 20173
imp 20174 89
imp 20175 20020
imp 20170 20176
* 434 6
spec 20152 20178 20153
spec 20177 948 20179
= 20023 20178
= 20001 1
imp 20182 20020
spec 125 20023 2668
spec 20183 20178 20184
= 1 20156
mulS 434 5
law 20187
refl 20178
law 20189
subst 20186 20178 20023 20188 20190
mp 20181 20185 20191
mp 20165 20180 20192
= 20171 2094
imp 20194 89
all 20195
imp 20196 89
imp 3060 20197
imp 16715 20198
= 4118 1379
imp 20200 89
all 20201
imp 20202 89
* 1379 17
+ 20204 1
= 20205 2728
imp 20206 89
all 20207
imp 20208 89
imp 123 20209
imp 20203 20210
all 20211
= 17794 127
imp 20213 89
all 20214
imp 20215 89
* 2179 17
+ 20217 1
= 20218 163
imp 20219 89
all 20220
imp 20221 89
imp 123 20222
imp 20216 20223
all 20224
all 20225
spec 172 434 2668
spec 20226 434 20227
spec 20212 6 20228
spec 20199 1 20229
mp 16711 20230 16754
mp 201 20231 2668
mp 20161 20193 20232
mp 20128 20155 20233
= 949 949
spec 20122 17 2668
mp 20235 20236 19886
intro 20237
mp 20124 20234 20238
mp 20006 20119 20239
mp 19961 20000 20240
= 949 946
= 19780 1
imp 20243 19975
spec 125 949 2668
spec 20244 946 20245
= 1 19761
refl 946
law 20248
subst 20247 946 755 2668 20249
subst 20243 755 946 20250 2668
mp 20242 20246 20251
mp 19957 20241 20252
mp 19951 19952 20253
intro 20254
imp 219 89
spec 359 1 2668
spec 358 5 20257
mp 20256 20258 2668
mp 201 20255 20259
intro 20260
dne 20261
intro 20262
intro 20263
intro 20264
gen 20265
gen 20266
gen 20267
gen 20268
gen 20269
gen 20270
mp 959 19945 20271
intro 20272
+ 5 582
= 20274 142
spec 12698 582 2668
* 5 811
+ 17 20277
= 20278 1
spec 5954 582 5955
subst 20279 583 142 19726 20280
mp 20275 20276 20281
intro 20282
mp 12700 2668 20283
intro 20284
gen 20285
mp 586 19721 20286
intro 20287
dne 20288
intro 20289
gen 20290
gen 20291
gen 20292
gen 20293
mp 939 20273 20294
intro 20295
s 13693
* 20297 1
* 6620 17
s 20299
= 20298 20300
imp 20301 89
all 20302
imp 20303 89
imp 1654 20304
all 20305
imp 20306 89
all 20307
imp 219 759
imp 302 20309
all 20310
* 6 591
s 20312
* 20313 1
* 17417 17
s 20315
= 20314 20316
imp 20317 89
all 20318
imp 20319 89
imp 806 20320
all 20321
imp 20322 89
all 20323
imp 20324 89
imp 20311 20325
imp 750 20326
spec 825 17 2668
spec 20327 5 20328
mp 876 20329 2668
mp 883 20330 2668
+ 19019 127
= 5 20332
imp 20333 89
all 20334
imp 20335 89
imp 20336 89
imp 19584 20337
imp 20338 89
imp 1075 18684
imp 1059 20340
all 20341
all 20342
imp 20343 89
imp 20339 20344
imp 20345 89
imp 20346 89
all 20347
imp 20348 89
s 19723
* 810 755
+ 20351 17
* 20350 20352
+ 755 20353
= 20354 845
imp 20355 89
all 20356
imp 20357 89
imp 20358 89
imp 843 20359
imp 20360 89
* 19041 127
s 20362
* 19040 901
+ 20364 142
* 20363 20365
+ 901 20366
= 20367 903
imp 20368 89
all 20369
imp 20370 89
imp 20371 89
imp 900 20372
imp 20373 89
imp 910 20374
imp 894 20375
all 20376
all 20377
imp 20378 89
imp 20361 20379
imp 20380 89
s 709
* 576 142
+ 20383 5
* 20382 20384
+ 142 20385
spec 20347 20386 2668
= 25 810
imp 20388 89
all 20389
imp 20390 89
imp 136 5156
spec 190 5 2668
spec 20392 576 20393
= 143 810
imp 20395 89
all 20396
imp 20397 89
imp 15342 136
imp 13611 20399
= 143 17
imp 20401 89
all 20402
imp 20403 89
imp 123 1012
imp 20404 20405
all 20406
spec 140 5 2668
spec 20407 127 20408
spec 20400 576 20409
mp 12614 20410 2668
+ 17306 1
= 20412 810
imp 20413 89
all 20414
imp 20415 89
= 143 17306
imp 20417 89
all 20418
imp 20419 89
* 51 755
= 7483 20421
imp 20422 89
all 20423
imp 20424 89
+ 20421 1
= 20426 5
imp 20427 89
all 20428
imp 20429 89
imp 20430 15342
imp 20425 20431
= 7495 17
imp 20433 89
all 20434
imp 20435 89
imp 123 9974
imp 20436 20437
all 20438
spec 140 127 2668
spec 20439 5932 20440
spec 20432 576 20441
= 127 5932
spec 15362 5932 15363
= 1 17306
spec 56 127 2668
refl 5932
law 20447
subst 20445 5932 127 20446 20448
mp 20443 20444 20449
mp 20420 20442 20450
= 143 142
imp 20452 89
all 20453
imp 20454 89
= 20426 945
imp 20456 89
all 20457
imp 20458 89
imp 15342 20459
imp 13568 20460
= 298 940
imp 20462 89
all 20463
imp 20464 89
+ 5108 1
= 20466 1303
imp 20467 89
all 20468
imp 20469 89
imp 123 20470
imp 20465 20471
all 20472
= 20466 163
imp 20474 89
all 20475
imp 20476 89
imp 123 20477
imp 876 20478
all 20479
all 20480
spec 172 51 2668
spec 20481 183 20482
spec 20473 127 20483
spec 20461 127 20484
spec 655 17 2668
mp 13564 20485 20486
spec 107 127 2668
mp 20455 20487 20488
mp 20416 20451 20489
mp 20398 20411 20490
mp 20391 20394 20491
mp 843 2668 20492
* 1 20384
+ 20494 142
* 20495 577
+ 20496 5
= 20386 20497
spec 20356 20495 2668
s 853
* 20500 20352
+ 755 20501
* 1 20352
+ 20503 755
* 20504 811
+ 20505 17
= 20502 20506
s 19585
* 6619 591
+ 20509 5
* 20508 20510
+ 591 20511
* 1 20510
+ 20513 591
* 20514 6620
+ 20515 5
= 20512 20516
all 20517
s 19608
* 19040 17
+ 20520 5
* 20519 20521
+ 17 20522
* 1 20521
+ 20524 17
* 20525 19041
+ 20526 5
= 20523 20527
all 20528
all 20529
spec 838 576 2668
spec 20530 142 20531
spec 20518 5 20532
spec 20507 1 20533
mp 20498 20499 20534
intro 20535
mp 20358 20493 20536
intro 20537
mp 20361 2668 20538
= 19663 20366
imp 20540 89
all 20541
imp 20542 89
* 18221 1
= 20544 5
imp 20545 89
all 20546
imp 20547 89
+ 1066 5
= 20549 18258
imp 20550 89
all 20551
imp 20552 89
imp 20553 89
imp 18257 20554
imp 20555 89
imp 20548 20556
imp 18265 20557
+ 20509 127
* 20300 20559
= 184 18267
imp 20561 89
all 20562
imp 20563 89
+ 18272 17
= 1099 20565
imp 20566 89
all 20567
imp 20568 89
imp 20569 89
imp 20564 20570
imp 20571 89
* 18267 1
= 20573 5
imp 20574 89
all 20575
imp 20576 89
+ 1099 5
= 20578 20565
imp 20579 89
all 20580
imp 20581 89
imp 20582 89
imp 20564 20583
imp 20584 89
imp 20577 20585
imp 20572 20586
all 20587
= 184 18792
imp 20589 89
all 20590
imp 20591 89
+ 18797 17
= 1916 20593
imp 20594 89
all 20595
imp 20596 89
imp 20597 89
imp 20592 20598
imp 20599 89
* 18792 1
= 20601 5
imp 20602 89
all 20603
imp 20604 89
+ 1916 5
= 20606 20593
imp 20607 89
all 20608
imp 20609 89
imp 20610 89
imp 20592 20611
imp 20612 89
imp 20605 20613
imp 20600 20614
all 20615
all 20616
= 2076 845
imp 20618 89
all 20619
imp 20620 89
imp 20621 89
imp 843 20622
imp 20623 89
+ 2076 5
= 20625 845
imp 20626 89
all 20627
imp 20628 89
imp 20629 89
imp 843 20630
imp 20631 89
imp 857 20632
imp 20624 20633
all 20634
all 20635
all 20636
spec 871 591 2668
spec 20637 755 20638
spec 20617 5 20639
spec 20588 1 20640
spec 20558 20560 20641
mp 910 20642 2668
= 19663 20363
imp 20644 89
all 20645
imp 20646 89
* 1165 901
s 20648
* 20649 142
s 20650
= 20544 20651
imp 20652 89
all 20653
imp 20654 89
* 20651 5
= 20544 20656
imp 20657 89
all 20658
imp 20659 89
imp 20655 20660
= 20573 17
imp 20662 89
all 20663
imp 20664 89
= 20573 69
imp 20666 89
all 20667
imp 20668 89
imp 20665 20669
all 20670
spec 671 20297 2668
spec 20671 20300 20672
spec 20661 20559 20673
* 6 901
s 20675
* 20676 1
= 20677 20651
imp 20678 89
all 20679
imp 20680 89
imp 8798 20681
spec 20682 5 2668
mp 894 20683 2668
mp 20647 20674 20684
mp 20543 20643 20685
intro 20686
intro 20687
gen 20688
gen 20689
mp 20378 20539 20690
intro 20691
mp 20381 20387 20692
intro 20693
mp 20349 2668 20694
intro 20695
gen 20696
mp 20308 20331 20697
intro 20698
dne 20699
intro 20700
intro 20701
intro 20702
gen 20703
gen 20704
gen 20705
gen 20706
mp 934 20296 20707
intro 20708
mp 843 2668 2668
intro 20710
intro 20711
mp 851 2668 20712
intro 20713
dne 20714
mp 843 2668 20715
mp 849 2668 2668
intro 20717
intro 20718
mp 851 2668 20719
intro 20720
dne 20721
+ 591 17
= 20723 20332
imp 20724 89
all 20725
imp 20726 89
= 19585 17
imp 20728 89
all 20729
+ 19046 142
= 7247 20731
imp 20732 89
all 20733
imp 20734 89
* 8 6620
+ 20736 127
= 20723 20737
spec 20733 8 2668
* 18 19041
+ 20740 142
= 5927 20741
* 5 6620
+ 20743 127
subst 3633 591 20744 2668 3913
* 17 19041
+ 20746 142
+ 20747 1
= 20748 20741
* 19041 5
= 1 20750
refl 19585
law 20752
subst 20751 19585 17 2668 20753
subst 1472 17 19585 20754 8341
+ 20747 20750
= 20756 1
* 1 3399
* 5 3399
* 5 755
+ 20760 127
+ 20759 20761
+ 5 20762
+ 2997 20763
+ 20758 20764
+ 1 20765
= 1 20741
= 20741 1
+ 20759 20760
+ 5 20769
+ 2997 20770
+ 20758 20771
+ 1 20772
+ 20773 127
* 5 3944
* 17 3944
+ 20776 14399
+ 17 20777
+ 14522 20778
+ 20775 20779
+ 5 20780
+ 20781 142
= 20782 1
+ 20772 127
+ 1 20784
+ 20780 142
+ 5 20786
= 20787 8
= 20786 1
+ 20771 127
+ 20758 20790
+ 20779 142
+ 20775 20792
+ 20775 1
= 20793 20794
= 20792 1
+ 20770 127
+ 2997 20797
+ 20778 142
+ 14522 20799
+ 14522 1
= 20800 20801
= 20799 1
+ 20769 127
+ 5 20804
+ 20777 142
+ 17 20806
= 20807 25
+ 20777 1
+ 14399 1
+ 20776 20810
= 20809 20811
* 127 4010
+ 20813 5
+ 20814 1
+ 20813 8
= 20815 20816
all 20817
spec 23 20759 2668
spec 20818 20760 20819
spec 20812 127 20820
refl 20805
law 20822
subst 20808 20804 20762 20821 20823
+ 20778 1
+ 17 20809
= 20825 20826
= 174 8479
all 20828
spec 23 5 2668
spec 20829 20769 20830
spec 20827 127 20831
subst 20803 20805 20763 20824 20832
refl 20798
law 20834
subst 20802 20797 20763 20833 20835
+ 20779 1
+ 14522 20825
= 20837 20838
+ 14524 5
+ 20840 1
+ 14524 8
= 20841 20842
all 20843
spec 23 2997 2668
spec 20844 20770 20845
spec 20839 127 20846
subst 20796 20798 20764 20836 20847
refl 20791
law 20849
subst 20795 20790 20764 20848 20850
+ 20780 1
+ 20775 20837
= 20852 20853
* 17 4010
+ 20855 5
+ 20856 1
+ 20855 8
= 20857 20858
all 20859
spec 23 20758 2668
spec 20860 20771 20861
spec 20854 127 20862
subst 20789 20791 20765 20851 20863
refl 20785
law 20865
subst 20788 20784 20765 20864 20866
+ 20781 1
+ 5 20852
= 20868 20869
spec 22 20772 7840
spec 20870 127 20871
subst 20783 20785 20766 20867 20872
= 20741 7796
= 20740 1
+ 3399 755
+ 51 20876
* 13 20877
+ 3944 591
+ 51 20879
* 6148 20880
= 20881 1
+ 20758 2997
+ 1 20883
+ 20884 20770
+ 20775 14522
+ 5 20886
+ 20887 20778
= 20888 1
+ 20883 20770
+ 1 20890
+ 20886 20778
+ 5 20892
= 20893 8
+ 20886 1
+ 20775 20801
= 20895 20896
spec 20860 2997 20861
spec 20897 20770 20898
refl 20891
law 20900
subst 20894 20890 20772 20899 20901
+ 20887 1
+ 5 20895
= 20903 20904
spec 22 20883 7840
spec 20905 20770 20906
subst 20889 20891 20773 20902 20907
* 1 20877
* 5 20877
+ 20909 20910
* 5 20880
* 17 20880
+ 20912 20913
= 20914 1
+ 20884 20910
+ 20887 20913
= 20917 20903
= 20913 1
* 5 20876
+ 8512 20920
* 17 20879
+ 11962 20922
= 20923 1
+ 5 20920
+ 17 20922
= 20926 25
+ 3944 1
* 17 20928
+ 20776 70
= 20929 20930
* 127 8
+ 163 330
= 20932 20933
all 20934
spec 74 5 2668
spec 20935 3399 20936
spec 20931 755 20937
refl 20925
law 20939
subst 20927 20920 20769 20938 20940
+ 1 20922
= 20923 20942
spec 53 5 2668
refl 20921
law 20945
subst 20943 8512 5 20944 20946
subst 20924 20925 20770 20941 20947
* 17 298
+ 11962 70
= 20949 20950
spec 20935 51 20936
spec 20951 20876 20952
subst 20919 20921 20770 20948 20953
refl 20916
law 20955
subst 20918 20910 20770 20954 20956
+ 1 20913
= 20914 20958
= 20912 1
* 1 20876
+ 52 20961
* 5 20879
+ 8512 20963
= 20964 1
+ 1 20961
+ 5 20963
= 20967 8
* 5 20928
+ 20775 59
= 20969 20970
spec 73 3399 8522
spec 20971 755 20972
refl 20966
law 20974
subst 20968 20961 20883 20973 20975
+ 1 20963
= 20964 20977
refl 20962
law 20979
subst 20978 52 1 8515 20980
subst 20965 20966 20884 20976 20981
spec 8521 20876 8523
subst 20960 20962 20884 20982 20983
refl 20911
law 20985
subst 20959 20909 20884 20984 20986
subst 20915 20916 20885 20957 20987
* 6148 1
+ 59 70
= 20989 20990
spec 80 1 2668
spec 79 5 20992
spec 20991 20877 20993
subst 20882 20911 20885 20988 20994
subst 20882 20885 20773 20908 20995
* 13 6620
* 6148 19041
= 20998 20989
= 19041 1
+ 20876 51
+ 20879 51
= 21002 1
+ 51 755
+ 3399 21004
+ 3944 298
+ 51 20928
= 21006 21007
+ 4010 8
+ 4010 1
+ 5 21010
= 21009 21011
all 21012
spec 34 3399 2668
spec 21013 51 21014
spec 21008 755 21015
+ 3399 7544
+ 591 51
+ 3944 21018
= 21019 20928
spec 14868 51 14869
refl 21017
law 21022
subst 21020 7544 21004 21021 21023
+ 20879 1
+ 3944 7495
= 21025 21026
+ 4010 5
+ 21028 1
= 21029 21009
all 21030
spec 23 3399 2668
spec 21031 755 21032
spec 21027 51 21033
subst 21003 21017 21005 21024 21034
subst 21003 21005 20877 21016 21035
s 20876
= 1 21002
+ 20876 0
s 21039
+ 20879 0
s 21041
= 21042 208
add0 20876
law 21044
refl 21040
law 21046
subst 21043 21039 20876 21045 21047
addS 20876 0
law 21049
subst 21003 21040 21037 21048 21050
refl 21001
law 21052
subst 21038 21001 21037 21051 21053
= 19041 208
= 19040 1
* 7530 755
* 21004 591
= 21058 1
+ 755 3399
spec 14868 3399 14869
+ 20421 3399
* 51 591
+ 21063 3944
+ 1 3944
= 21064 21065
spec 56 755 2668
refl 21062
law 21068
subst 21066 20421 755 21067 21069
* 21004 1
+ 55 1559
= 21071 21072
spec 5945 142 5946
spec 21073 755 21074
subst 21059 21062 21060 21070 21075
subst 21059 21060 20876 21061 21076
= 19040 3978
= 940 1
= 1 7544
= 7544 1
+ 142 0
s 21082
= 6999 208
add0 142
law 21085
refl 21083
law 21087
subst 21084 21082 142 21086 21088
addS 142 0
law 21090
subst 21081 21083 434 21089 21091
refl 7542
law 21093
subst 21080 7542 434 21092 21094
subst 21079 7542 7530 7547 21095
refl 6619
law 21097
subst 21078 434 7530 21096 21098
subst 21056 21057 20876 21077 21099
refl 6620
law 21101
subst 21055 6619 20876 21100 21102
subst 21000 21037 21001 21054 21103
subst 21000 21001 20877 21036 21104
refl 20997
law 21106
subst 20999 6620 20877 21105 21107
= 20740 19046
refl 20736
law 21110
subst 21109 8 13 8619 21111
subst 20875 20997 20878 21108 21112
subst 20875 20878 20773 20996 21113
refl 20737
law 21115
subst 20874 20736 20773 21114 21116
subst 20768 20774 20766 20873 21117
subst 20767 20737 20766 21118 21116
+ 20763 20884
+ 14399 142
+ 20776 21121
+ 17 21122
+ 21123 20887
= 21124 1
+ 2997 20762
+ 20758 21126
+ 1 21127
+ 5 21128
+ 14522 21122
+ 20775 21130
+ 5 21131
+ 17 21132
= 21133 1
+ 5 21127
+ 1 21135
+ 17 21131
+ 5 21137
= 21138 8
= 21137 1
+ 5 21126
+ 20758 21141
+ 17 21130
+ 20775 21143
= 21144 20794
+ 17 20801
+ 14522 25
= 21146 21147
spec 8482 2997 8483
spec 21148 20762 21149
refl 21142
law 21151
subst 21145 21141 20764 21150 21152
+ 17 20794
+ 20775 25
= 21154 21155
spec 8482 20758 8483
spec 21156 21126 21157
subst 21140 21142 20765 21153 21158
refl 21136
law 21160
subst 21139 21135 20765 21159 21161
spec 32 21127 8484
subst 21134 21136 20766 21162 21163
+ 20762 20884
+ 5 21165
+ 21122 20887
+ 17 21167
= 21168 25
= 21167 1
+ 2997 20761
+ 20758 21171
+ 1 21172
+ 20759 21173
+ 14522 21121
+ 20775 21175
+ 5 21176
+ 20776 21177
= 21178 1
+ 20759 21172
+ 1 21180
+ 20776 21176
+ 5 21182
= 21183 8
= 21182 1
+ 20759 21171
+ 20758 21186
+ 20776 21175
+ 20775 21188
= 21189 20794
+ 20776 20801
+ 20776 1
+ 14522 21192
= 21191 21193
+ 20813 1
+ 5 21195
= 20816 21196
all 21197
spec 34 20759 2668
spec 21198 2997 21199
spec 21194 20761 21200
refl 21187
law 21202
subst 21190 21186 21126 21201 21203
+ 20776 20794
+ 20775 21192
= 21205 21206
spec 21198 20758 21199
spec 21207 21171 21208
subst 21185 21187 21127 21204 21209
refl 21181
law 21211
subst 21184 21180 21127 21210 21212
+ 20776 8
+ 5 21192
= 21214 21215
spec 21198 1 21199
spec 21216 21172 21217
subst 21179 21181 21128 21213 21218
+ 20761 20884
+ 20759 21220
+ 21121 20887
+ 20776 21222
= 21223 21192
= 21222 1
+ 2997 127
+ 20758 21226
+ 1 21227
+ 20760 21228
+ 14522 142
+ 20775 21230
+ 5 21231
+ 14399 21232
= 21233 1
+ 20760 21227
+ 1 21235
+ 14399 21231
+ 5 21237
= 21238 8
= 21237 1
+ 20760 21226
+ 20758 21241
+ 14399 21230
+ 20775 21243
= 21244 20794
+ 14399 20801
+ 14522 20810
= 21246 21247
+ 2691 8
+ 2691 1
+ 5 21250
= 21249 21251
all 21252
spec 34 20760 2668
spec 21253 2997 21254
spec 21248 127 21255
refl 21242
law 21257
subst 21245 21241 21171 21256 21258
+ 14399 20794
+ 20775 20810
= 21260 21261
spec 21253 20758 21254
spec 21262 21226 21263
subst 21240 21242 21172 21259 21264
refl 21236
law 21266
subst 21239 21235 21172 21265 21267
+ 14399 8
+ 5 20810
= 21269 21270
spec 21253 1 21254
spec 21271 21227 21272
subst 21234 21236 21173 21268 21273
+ 127 20884
+ 20760 21275
+ 142 20887
+ 14399 21277
= 21278 20810
= 21277 1
+ 127 20883
+ 1 21281
+ 142 20886
+ 5 21283
= 21284 8
= 21283 1
+ 127 2997
+ 20758 21287
+ 142 14522
+ 20775 21289
= 21290 20794
spec 7797 2997 7798
refl 21288
law 21293
subst 21291 21287 21226 21292 21294
+ 142 20794
+ 20775 143
= 21296 21297
spec 7809 20758 7810
spec 21298 2997 21299
subst 21286 21288 21227 21295 21300
refl 21282
law 21302
subst 21285 21281 21227 21301 21303
spec 7809 1 7810
spec 7537 20883 21305
subst 21280 21282 21228 21304 21306
refl 21276
law 21308
subst 21279 21275 21228 21307 21309
+ 21121 1
+ 14399 143
= 21311 21312
+ 2691 5
+ 21314 1
= 21315 21249
all 21316
spec 23 20760 2668
spec 21317 127 21318
spec 21313 20884 21319
subst 21225 21276 21229 21310 21320
subst 21225 21229 21173 21274 21321
refl 21221
law 21323
subst 21224 21220 21173 21322 21324
+ 21122 1
+ 20776 21311
= 21326 21327
spec 20818 20761 20819
spec 21328 20884 21329
subst 21170 21221 21174 21325 21330
subst 21170 21174 21128 21219 21331
refl 21166
law 21333
subst 21169 21165 21128 21332 21334
+ 21123 1
+ 17 21326
= 21336 21337
spec 20829 20762 20830
spec 21338 20884 21339
subst 21125 21166 21129 21335 21340
subst 21125 21129 20766 21164 21341
+ 20763 19585
+ 21123 20750
= 21344 21336
= 20750 1
* 20877 1
* 20880 5
= 21348 1
* 20876 1
+ 55 21350
* 20879 5
+ 557 21352
= 21353 1
+ 1 21350
+ 5 21352
= 21356 8
= 21352 1
+ 4702 1559
* 3944 5
+ 21360 3967
= 21361 1
+ 20758 1559
+ 20775 3967
= 21364 20794
refl 21363
law 21366
subst 21365 1559 2997 4738 21367
= 21361 15509
= 21360 1
* 142 2997
* 755 14522
= 21372 1
* 2995 755
* 20760 1
* 5 1559
= 21375 21376
spec 85 142 12513
spec 21377 755 21378
* 1592 755
* 1557 591
= 21381 3978
refl 21380
law 21383
subst 21382 1592 2995 3000 21384
= 1 21381
spec 3971 1 3972
spec 4668 755 21387
subst 21386 21380 21371 21388 21384
subst 21373 21380 21374 21385 21389
subst 21373 21374 20758 21379 21390
* 755 3967
= 21392 1559
refl 4703
law 21394
subst 21393 1559 2997 4738 21395
spec 4019 1 4020
subst 21370 4703 21371 21396 21397
subst 21370 21371 20758 21391 21398
refl 21359
law 21400
subst 21369 4702 20758 21399 21401
subst 21362 21363 20883 21368 21402
* 20879 1
+ 4017 3236
= 21404 21405
* 21028 1
+ 4049 59
= 21407 21408
all 21409
spec 80 3399 2668
spec 21410 755 21411
spec 21406 1 21412
subst 21358 21359 20883 21403 21413
refl 21355
law 21415
subst 21357 21350 20883 21414 21416
+ 1 21352
= 21353 21418
spec 56 1 2668
refl 21351
law 21421
subst 21419 55 1 21420 21422
subst 21354 21355 20884 21417 21423
* 20880 1
+ 55 21404
= 21425 21426
spec 5945 20876 5946
spec 21427 1 21428
subst 21349 21351 20884 21424 21429
= 20750 64
subst 21431 6620 20877 21105 20753
subst 21346 21347 20884 21430 21432
refl 21343
law 21434
subst 21345 19585 20884 21433 21435
+ 1 20750
= 20756 21437
= 20747 1
= 20747 7796
= 20746 1
= 20746 70
refl 20743
law 21443
subst 21442 6620 20877 21105 21444
subst 21441 20910 20770 20954 21445
refl 20744
law 21447
subst 21440 20743 20770 21446 21448
subst 21439 20797 20763 20833 21449
+ 20744 19585
refl 21451
law 21452
subst 21438 20744 20763 21450 21453
subst 20757 21343 21120 21436 21454
subst 20757 21120 20766 21342 21455
subst 20757 20766 20737 21119 21456
subst 20749 19585 17 20755 21457
subst 20742 20744 591 20745 21458
mp 20738 20739 21459
intro 21460
mp 20735 2668 21461
intro 21462
gen 21463
mp 20730 2668 21464
intro 21465
dne 21466
mp 20727 2668 21467
intro 21468
gen 21469
mp 848 20722 21470
intro 21471
dne 21472
mp 862 20716 21473
intro 21474
intro 21475
intro 21476
gen 21477
gen 21478
gen 21479
gen 21480
gen 21481
mp 872 20709 21482
intro 21483
* 1042 1687
+ 127 21485
= 21486 1
* 1 6648
* 127 127
* 17 21489
* 1 21490
+ 17 1823
+ 5 21492
+ 21491 21493
+ 12496 21494
+ 21488 21495
+ 64 21496
* 5 1687
+ 21498 127
* 21499 434
+ 21500 17
= 1 21501
= 21501 1
+ 21491 21492
+ 12496 21504
+ 21488 21505
+ 64 21506
+ 21507 5
* 5 1818
* 142 142
* 127 21510
* 5 21511
+ 127 2462
+ 21512 21513
+ 12409 21514
+ 21509 21515
+ 3455 21516
+ 21517 17
= 21518 1
+ 21506 5
+ 64 21520
+ 21516 17
+ 3455 21522
= 21523 8593
= 21522 1
+ 21505 5
+ 21488 21526
+ 21515 17
+ 21509 21528
+ 21509 1
= 21529 21530
= 21528 1
+ 21504 5
+ 12496 21533
+ 21514 17
+ 12409 21535
+ 12409 1
= 21536 21537
= 21535 1
+ 21492 5
+ 21491 21540
+ 21513 17
+ 21512 21542
+ 21512 1
= 21543 21544
= 21542 1
+ 5 1823
+ 17 21547
+ 127 25
+ 17 128
= 21549 21550
spec 7538 5 7539
spec 21551 1823 21552
+ 17 8634
+ 2462 17
+ 127 21555
= 21556 128
+ 2462 1
+ 1 2462
= 21558 21559
spec 15 1823 2668
spec 21560 5 21561
refl 21554
law 21563
subst 21557 8634 21547 21562 21564
+ 21513 1
+ 127 21558
= 21566 21567
spec 7557 1823 7558
spec 21568 5 21569
subst 21546 21554 21548 21565 21570
subst 21546 21548 21493 21553 21571
refl 21541
law 21573
subst 21545 21540 21493 21572 21574
+ 21514 1
+ 21512 21566
= 21576 21577
* 755 755
* 142 21579
* 17 21580
+ 21581 5
+ 21582 1
+ 21581 8
= 21583 21584
all 21585
spec 23 21491 2668
spec 21586 21492 21587
spec 21578 5 21588
subst 21539 21541 21494 21575 21589
refl 21534
law 21591
subst 21538 21533 21494 21590 21592
+ 21515 1
+ 12409 21576
= 21594 21595
* 17 3399
+ 21597 5
+ 21598 1
+ 21597 8
= 21599 21600
all 21601
spec 23 12496 2668
spec 21602 21504 21603
spec 21596 5 21604
subst 21532 21534 21495 21593 21605
refl 21527
law 21607
subst 21531 21526 21495 21606 21608
+ 21516 1
+ 21509 21594
= 21610 21611
* 17 2465
+ 21613 5
+ 21614 1
+ 21613 8
= 21615 21616
all 21617
spec 23 21488 2668
spec 21618 21505 21619
spec 21612 5 21620
subst 21525 21527 21496 21609 21621
refl 21521
law 21623
subst 21524 21520 21496 21622 21624
+ 21517 1
+ 3455 21610
= 21626 21627
spec 8637 21506 8638
spec 21628 5 21629
subst 21519 21521 21497 21625 21630
= 21501 42
= 21500 1
+ 12496 17
+ 64 21634
* 21635 7477
+ 12409 127
+ 3455 21637
* 21638 7530
= 21639 1
+ 64 21488
+ 21641 21505
+ 3455 21509
+ 21643 1
+ 3455 21530
= 21644 21645
spec 8637 21488 8638
spec 21646 21505 21647
* 64 7477
* 21634 7477
+ 21649 21650
* 3455 7530
* 21637 7530
+ 21652 21653
= 21654 1
+ 21641 21650
+ 21643 21653
= 21657 21644
= 21653 1
+ 12496 21491
+ 21660 21492
+ 12409 21512
+ 21662 1
+ 12409 21544
= 21663 21664
spec 21602 21491 21603
spec 21665 21492 21666
* 12496 7477
* 17 7477
+ 21668 21669
* 12409 7530
* 127 7530
+ 21671 21672
= 21673 1
+ 21660 21669
+ 21662 21672
= 21676 21663
= 21672 1
+ 11962 1823
* 127 51
+ 21680 2462
= 21681 21559
refl 21679
law 21683
subst 21682 11962 17 11963 21684
* 127 298
+ 21680 330
= 21686 21687
= 8043 8048
all 21689
spec 74 17 2668
spec 21690 51 21691
spec 21688 127 21692
subst 21678 21679 21492 21685 21693
refl 21675
law 21695
subst 21677 21669 21492 21694 21696
+ 1 21672
= 21673 21698
= 21671 1
* 12496 51
* 12496 127
+ 21701 21702
* 12409 51
* 12409 142
+ 21704 21705
= 21706 1
+ 12496 21702
+ 12409 21705
= 21709 21537
= 21705 1
* 1823 127
* 1 21712
* 2462 142
* 5 21714
= 21715 59
spec 12565 127 12566
refl 21713
law 21718
subst 21716 21712 21490 21717 21719
* 12409 1
* 5 12563
= 21721 21722
spec 85 1823 12513
spec 21723 127 21724
subst 21711 21713 21491 21720 21725
refl 21708
law 21727
subst 21710 21702 21491 21726 21728
+ 1 21705
= 21706 21730
spec 53 12496 2668
refl 21703
law 21733
subst 21731 21701 12496 21732 21734
subst 21707 21708 21660 21729 21735
* 12409 298
+ 21704 21721
= 21737 21738
* 21597 8
* 21597 5
* 21597 1
+ 21741 21742
= 21740 21743
all 21744
spec 74 12496 2668
spec 21745 51 21746
spec 21739 127 21747
subst 21700 21703 21660 21736 21748
refl 21670
law 21750
subst 21699 21668 21660 21749 21751
subst 21674 21675 21661 21697 21752
* 21637 1
+ 21721 330
= 21754 21755
* 21598 1
+ 21742 59
= 21757 21758
all 21759
spec 80 12496 2668
spec 21760 17 21761
spec 21756 7477 21762
subst 21659 21670 21661 21753 21763
subst 21659 21661 21505 21667 21764
refl 21656
law 21766
subst 21658 21650 21505 21765 21767
+ 1 21653
= 21654 21769
= 21652 1
* 64 51
* 64 127
+ 21772 21773
* 3455 51
* 3455 142
+ 21775 21776
= 21777 1
+ 64 21773
+ 3455 21776
= 21780 8593
* 3455 1
* 5 70
= 21782 21783
spec 85 5 12513
spec 21784 127 21785
refl 21779
law 21787
subst 21781 21773 21488 21786 21788
+ 1 21776
= 21777 21790
spec 53 64 2668
refl 21774
law 21793
subst 21791 21772 64 21792 21794
subst 21778 21779 21641 21789 21795
* 3455 298
+ 21775 21782
= 21797 21798
* 1823 8
* 1823 5
+ 21801 12535
= 21800 21802
all 21803
spec 74 64 2668
spec 21804 51 21805
spec 21799 127 21806
subst 21771 21774 21641 21796 21807
refl 21651
law 21809
subst 21770 21649 21641 21808 21810
subst 21655 21656 21642 21768 21811
* 21638 1
+ 21782 21754
= 21813 21814
* 8634 1
+ 12535 59
= 21816 21817
all 21818
spec 80 64 2668
spec 21819 21634 21820
spec 21815 7477 21821
subst 21640 21651 21642 21812 21822
subst 21640 21642 21507 21648 21823
* 21635 394
* 21638 434
= 21826 21813
= 434 1
= 1 7542
= 7542 1
= 21083 208
refl 7509
law 21832
subst 21831 7139 127 13115 21833
addS 127 0
law 21835
subst 21830 7509 394 21834 21836
refl 7506
law 21838
subst 21829 7506 394 21837 21839
subst 21828 7506 7477 7834 21840
refl 21825
law 21842
subst 21827 394 7477 21841 21843
* 1 434
= 21500 21845
= 21499 1
+ 64 12496
+ 21848 17
+ 3455 12409
+ 21850 1
+ 3455 21537
= 21851 21852
spec 8637 12496 8638
spec 21853 17 21854
= 21499 5927
= 21498 1
* 1 21547
* 5 25
+ 3455 59
= 21859 21860
spec 73 5 8522
spec 21861 1823 21862
= 21498 59
= 1687 1
= 1687 42
refl 828
law 21867
subst 21866 739 1823 12505 21868
subst 21865 8634 21547 21562 21869
refl 831
law 21871
subst 21864 828 21547 21870 21872
subst 21857 21858 21848 21863 21873
refl 832
law 21875
subst 21856 831 21848 21874 21876
subst 21847 21849 21635 21855 21877
refl 833
law 21879
subst 21846 832 21635 21878 21880
subst 21633 21825 21636 21844 21881
subst 21633 21636 21507 21824 21882
refl 834
law 21884
subst 21632 833 21507 21883 21885
subst 21503 21508 21497 21631 21886
subst 21502 834 21497 21887 21885
+ 21491 21547
+ 12496 21889
+ 21488 21890
+ 64 21891
+ 17 21892
+ 17 2462
+ 21512 21894
+ 12409 21895
+ 21509 21896
+ 3455 21897
+ 127 21898
= 21899 1
+ 17 21891
+ 64 21901
+ 127 21897
+ 3455 21903
= 21904 8593
= 21903 1
+ 17 21890
+ 21488 21907
+ 127 21896
+ 21509 21909
= 21910 21530
= 21909 1
+ 17 21889
+ 12496 21913
+ 127 21895
+ 12409 21915
= 21916 21537
= 21915 1
+ 21491 21548
+ 127 21894
+ 21512 21920
= 21921 21544
refl 21919
law 21923
subst 21922 21548 21493 21553 21924
+ 127 21544
+ 21512 128
= 21926 21927
spec 7538 21491 7539
spec 21928 21547 21929
subst 21918 21919 21494 21925 21930
refl 21914
law 21932
subst 21917 21913 21494 21931 21933
+ 127 21537
+ 12409 128
= 21935 21936
spec 7538 12496 7539
spec 21937 21889 21938
subst 21912 21914 21495 21934 21939
refl 21908
law 21941
subst 21911 21907 21495 21940 21942
+ 127 21530
+ 21509 128
= 21944 21945
spec 7538 21488 7539
spec 21946 21890 21947
subst 21906 21908 21496 21943 21948
refl 21902
law 21950
subst 21905 21901 21496 21949 21951
+ 127 8593
+ 3455 128
= 21953 21954
spec 7538 64 7539
spec 21955 21891 21956
subst 21900 21902 21497 21952 21957
= 21486 128
= 21485 1
+ 1 5909
+ 51 21961
* 21962 21547
+ 5 12141
+ 51 21964
* 21965 21894
= 21966 1
+ 21488 21660
+ 64 21968
+ 21547 21969
+ 21509 21662
+ 3455 21971
+ 21894 21972
= 21973 1
+ 21491 1823
+ 12496 21975
+ 21488 21976
+ 64 21977
+ 5 21978
+ 21512 2462
+ 12409 21980
+ 21509 21981
+ 3455 21982
+ 17 21983
= 21984 1
+ 5 21977
+ 64 21986
+ 17 21982
+ 3455 21988
= 21989 8593
= 21988 1
+ 5 21976
+ 21488 21992
+ 17 21981
+ 21509 21994
= 21995 21530
= 21994 1
+ 5 21975
+ 12496 21998
+ 17 21980
+ 12409 22000
= 22001 21537
+ 17 21544
+ 21512 25
= 22003 22004
spec 8482 21491 8483
spec 22005 1823 22006
refl 21999
law 22008
subst 22002 21998 21889 22007 22009
+ 17 21537
+ 12409 25
= 22011 22012
spec 8482 12496 8483
spec 22013 21975 22014
subst 21997 21999 21890 22010 22015
refl 21993
law 22017
subst 21996 21992 21890 22016 22018
+ 17 21530
+ 21509 25
= 22020 22021
spec 8482 21488 8483
spec 22022 21976 22023
subst 21991 21993 21891 22019 22024
refl 21987
law 22026
subst 21990 21986 21891 22025 22027
+ 17 8593
= 22029 8632
spec 8482 64 8483
spec 22030 21977 22031
subst 21985 21987 21892 22028 22032
+ 1823 21969
+ 5 22034
+ 2462 21972
+ 17 22036
= 22037 25
= 22036 1
+ 1823 21968
+ 64 22040
+ 2462 21971
+ 3455 22042
= 22043 8593
= 22042 1
+ 1823 21660
+ 21488 22046
+ 2462 21662
+ 21509 22048
= 22049 21530
= 22048 1
+ 1823 21491
+ 12496 22052
+ 2462 21512
+ 12409 22054
= 22055 21537
spec 21560 21491 21561
refl 22053
law 22058
subst 22056 22052 21975 22057 22059
+ 2462 21537
+ 12409 21558
= 22061 22062
+ 3399 8
+ 3399 1
+ 5 22065
= 22064 22066
all 22067
spec 34 1823 2668
spec 22068 12496 22069
spec 22063 21491 22070
subst 22051 22053 21976 22060 22071
refl 22047
law 22073
subst 22050 22046 21976 22072 22074
+ 2462 21530
+ 21509 21558
= 22076 22077
spec 22068 21488 22069
spec 22078 21660 22079
subst 22045 22047 21977 22075 22080
refl 22041
law 22082
subst 22044 22040 21977 22081 22083
+ 2462 8593
+ 3455 21558
= 22085 22086
spec 22068 64 22069
spec 22087 21968 22088
subst 22039 22041 21978 22084 22089
refl 22035
law 22091
subst 22038 22034 21978 22090 22092
+ 21894 1
+ 17 21558
= 22094 22095
spec 20829 1823 20830
spec 22096 21969 22097
subst 21974 22035 21979 22093 22098
subst 21974 21979 21892 22033 22099
* 51 21547
* 21961 21547
+ 22101 22102
* 51 21894
* 21964 21894
+ 22104 22105
= 22106 1
+ 21547 22102
+ 21894 22105
= 22109 22094
= 22105 1
+ 21488 21491
+ 21848 22112
+ 21509 21512
+ 21850 22114
= 22115 1
+ 12496 22112
+ 64 22117
+ 12409 22114
+ 3455 22119
= 22120 8593
+ 12409 21530
+ 21509 21537
= 22122 22123
+ 21597 1
+ 5 22125
= 21600 22126
all 22127
spec 34 12496 2668
spec 22128 21488 22129
spec 22124 21491 22130
refl 22118
law 22132
subst 22121 22117 21968 22131 22133
spec 21853 22112 21854
subst 22116 22118 21969 22134 22135
* 5909 21547
+ 21858 22137
* 5 21894
* 12141 21894
+ 22139 22140
= 22141 1
+ 21848 22137
+ 21850 22140
= 22144 21851
= 22140 1
* 5909 5
* 5909 1823
+ 22147 22148
* 12141 17
* 12141 2462
+ 22150 22151
= 22152 1
+ 21488 22148
+ 21509 22151
= 22155 21530
= 22151 1
* 127 1823
* 1 22158
* 142 2462
* 5 22160
= 22161 59
= 22160 1
* 739 127
* 1686 142
= 22165 2995
refl 22164
law 22167
subst 22166 739 1823 12505 22168
= 1 22165
* 142 330
= 12483 22171
spec 4669 17 4670
spec 22172 127 22173
subst 22170 22164 22158 22174 22168
subst 22163 22164 21712 22169 22175
subst 22163 21712 21490 21717 22176
refl 22159
law 22178
subst 22162 22158 21490 22177 22179
spec 12512 1823 12514
subst 22157 22159 21491 22180 22181
refl 22154
law 22183
subst 22156 22148 21491 22182 22184
+ 1 22151
= 22152 22186
= 22150 1
* 1 163
* 5 161
= 22190 59
refl 22189
law 22192
subst 22191 163 6648 9596 22193
spec 12512 5 12514
subst 22188 22189 21488 22194 22195
refl 22149
law 22197
subst 22187 22147 21488 22196 22198
subst 22153 22154 22112 22185 22199
* 12141 25
+ 22150 12510
= 22201 22202
* 1813 8
* 1813 5
* 1813 1
+ 22205 22206
= 22204 22207
all 22208
spec 74 5909 2668
spec 22209 5 22210
spec 22203 1823 22211
subst 22146 22149 22112 22200 22212
refl 22143
law 22214
subst 22145 22137 22112 22213 22215
+ 1 22140
= 22141 22217
refl 22138
law 22219
subst 22218 21858 21848 21863 22220
subst 22142 22143 22113 22216 22221
* 21964 1
+ 59 12510
= 22223 22224
spec 79 5909 20992
spec 22225 21547 22226
subst 22111 22138 22113 22222 22227
subst 22111 22113 21969 22136 22228
refl 22108
law 22230
subst 22110 22102 21969 22229 22231
+ 1 22105
= 22106 22233
= 22104 1
* 51 1823
+ 557 22236
* 51 2462
+ 5108 22238
= 22239 1
+ 5 22236
+ 17 22238
= 22242 25
spec 56 1823 2668
refl 22241
law 22245
subst 22243 22236 1823 22244 22246
+ 1 22238
= 22239 22248
refl 22237
law 22250
subst 22249 557 5 6748 22251
subst 22240 22241 21547 22247 22252
* 51 25
+ 5108 55
= 22254 22255
spec 8554 5 8555
spec 22256 1823 22257
subst 22235 22237 21547 22253 22258
refl 22103
law 22260
subst 22234 22101 21547 22259 22261
subst 22107 22108 21970 22232 22262
* 21965 1
+ 55 22223
= 22264 22265
spec 5945 21961 5946
spec 22266 21547 22267
subst 21967 22103 21970 22263 22268
subst 21967 21970 21892 22100 22269
* 21962 828
* 21965 1687
= 22272 22264
refl 22271
law 22274
subst 22273 828 21547 21870 22275
* 1 1687
= 21485 22277
= 1042 1
+ 21961 51
+ 21964 51
= 22281 1
+ 51 5909
+ 1 22283
spec 7827 5909 7829
+ 5909 51
+ 1 22286
+ 12141 51
+ 5 22288
= 22289 8
+ 12141 1
+ 1 12141
= 22291 22292
spec 15 5909 2668
spec 22293 51 22294
refl 22287
law 22296
subst 22290 22286 22283 22295 22297
+ 21964 1
+ 5 22291
= 22299 22300
spec 22 5909 7840
spec 22301 51 22302
subst 22282 22287 22284 22298 22303
subst 22282 22284 21962 22285 22304
s 21961
= 1 22281
+ 21961 0
s 22308
+ 21964 0
s 22310
= 22311 208
add0 21961
law 22313
refl 22309
law 22315
subst 22312 22308 21961 22314 22316
addS 21961 0
law 22318
subst 22282 22309 22306 22317 22319
refl 22280
law 22321
subst 22307 22280 22306 22320 22322
= 1042 208
= 945 1
* 7477 1
* 7530 5
= 22327 1
+ 55 330
+ 557 1590
= 22330 1
+ 1 330
+ 5 1590
= 22333 8
refl 22332
law 22335
subst 22334 330 5909 12519 22336
+ 1 1590
= 22330 22338
refl 22329
law 22340
subst 22339 55 1 21420 22341
subst 22331 22332 21961 22337 22342
* 7530 1
+ 55 1592
= 22344 22345
spec 5945 127 5946
spec 22346 1 22347
subst 22328 22329 21961 22343 22348
= 945 64
refl 695
law 22351
subst 22350 394 7477 21841 22352
subst 22325 22326 21961 22349 22353
refl 827
law 22355
subst 22324 695 21961 22354 22356
subst 22279 22306 22280 22323 22357
subst 22279 22280 21962 22305 22358
refl 829
law 22360
subst 22278 827 21962 22359 22361
subst 21960 22271 21963 22276 22362
subst 21960 21963 21892 22270 22363
refl 830
law 22365
subst 21959 829 21892 22364 22366
subst 21487 21893 21497 21958 22367
subst 21487 21497 834 21888 22368
gen 22369
gen 22370
gen 22371
gen 22372
mp 839 21484 22373
intro 22374
imp 806 20304
all 22376
imp 22377 89
all 22378
imp 22379 89
imp 219 22380
all 22381
spec 22381 1 2668
spec 107 1 2668
mp 107 22383 22384
intro 22385
imp 694 20304
all 22387
imp 22388 89
all 22389
imp 22390 89
imp 317 22391
imp 22381 22392
all 22393
imp 3046 817
all 22395
imp 22396 89
all 22397
imp 22398 89
imp 112 22399
ind 22381
s 6652
* 22402 1
* 577 0
s 22404
= 22403 22405
imp 22406 89
all 22407
imp 22408 89
imp 3046 22409
all 22410
spec 22397 0 2668
mp 22411 22412 3074
intro 22413
intro 22414
mp 22400 22401 22415
spec 19545 5 19546
mp 117 22417 10086
mp 317 22418 2668
mp 219 2668 22419
* 19041 17
s 22421
= 20314 22422
imp 22423 89
all 22424
imp 22425 89
imp 12713 22426
all 22427
imp 22428 89
all 22429
imp 22430 89
= 6504 20508
imp 22432 89
all 22433
imp 22434 89
imp 22435 89
all 22436
* 896 5
= 22438 20519
imp 22439 89
all 22440
imp 22441 89
imp 22442 89
all 22443
imp 22444 89
imp 1654 22445
imp 20455 22446
imp 19039 22447
imp 12775 22448
imp 13619 1243
imp 302 22450
all 22451
* 1061 5
s 20544
= 22453 22454
imp 22455 89
all 22456
imp 22457 89
imp 22458 89
all 22459
imp 22460 89
imp 317 22461
imp 12700 22462
imp 22452 22463
imp 3253 22464
all 22465
imp 754 1137
imp 302 22467
all 22468
* 1094 5
* 18340 1
s 22471
= 22470 22472
imp 22473 89
all 22474
imp 22475 89
imp 22476 89
all 22477
imp 22478 89
imp 317 22479
imp 766 22480
imp 22469 22481
imp 12838 22482
all 22483
all 22484
spec 787 127 2668
spec 22485 17 22486
spec 22466 17 22487
spec 22449 5 22488
mp 750 22489 2668
mp 762 22490 2668
spec 107 17 2668
mp 12598 22491 22492
mp 1116 22493 2668
* 20649 17
s 22495
= 20677 22496
imp 22497 89
all 22498
imp 22499 89
imp 15755 22500
all 22501
imp 22502 89
all 22503
imp 22504 89
= 7 1165
imp 22506 89
all 22507
imp 22508 89
* 19298 1
* 19329 17
s 22511
= 22510 22512
imp 22513 89
all 22514
imp 22515 89
imp 22509 22516
all 22517
imp 22518 89
all 22519
imp 22520 89
* 142 22496
+ 22522 17
* 20649 22523
s 22524
= 20677 22525
imp 22526 89
all 22527
imp 22528 89
imp 15755 22529
all 22530
* 17 20508
+ 22532 1
spec 22519 22533 2668
* 1094 1
= 22535 5
imp 22536 89
all 22537
imp 22538 89
s 20750
* 20363 22540
* 127 22540
+ 22542 5
* 19041 22543
s 22544
= 1 22525
* 20649 1
s 22547
* 142 22548
+ 22549 1
* 20649 22550
s 22551
* 20651 22548
= 22552 22553
* 19329 1
s 22555
* 5 22556
+ 22557 1
* 19329 22558
s 22559
* 19329 5
s 22561
* 22562 22556
= 22560 22563
all 22564
spec 798 19041 2668
spec 22565 127 22566
spec 22554 5 22567
refl 22545
law 22569
subst 22546 22545 22541 22568 22570
imp 2502 89
* 20651 22496
= 20677 22573
imp 22574 89
all 22575
imp 22576 89
* 19329 755
s 22578
= 22535 22579
imp 22580 89
all 22581
imp 22582 89
* 22579 5
= 22535 22584
imp 22585 89
all 22586
imp 22587 89
imp 22583 22588
= 20601 17
imp 22590 89
all 22591
imp 22592 89
= 20601 69
imp 22594 89
all 22595
imp 22596 89
imp 22593 22597
all 22598
* 208 591
s 22600
spec 671 22601 2668
spec 22599 20363 22602
spec 22589 22540 22603
= 22510 22579
imp 22605 89
all 22606
imp 22607 89
imp 8798 22608
spec 22609 1 2668
spec 225 1 2668
spec 224 142 22611
spec 246 142 12714
mp 15755 22613 2668
mp 18486 22612 22614
mp 22572 22615 2668
mp 1695 22610 22616
mp 20681 22604 22617
mp 22577 2668 22618
intro 22619
* 19329 127
s 22621
* 22579 22622
= 22510 22623
imp 22624 89
all 22625
imp 22626 89
subst 261 1 142 2668 4960
* 1165 1066
s 22629
* 22630 1
= 22631 5
imp 22632 89
all 22633
imp 22634 89
* 22540 20363
= 1 22573
* 20651 1
* 1 20651
= 22638 22639
spec 66 20363 2668
spec 22640 22540 22641
refl 22541
law 22643
subst 22637 22541 22636 22642 22644
* 18310 1
= 22646 22496
imp 22647 89
all 22648
imp 22649 89
= 22631 22622
imp 22651 89
all 22652
imp 22653 89
* 22622 5
= 22631 22655
imp 22656 89
all 22657
imp 22658 89
imp 22654 22659
* 1379 1099
s 22661
* 22662 1
= 22663 17
imp 22664 89
all 22665
imp 22666 89
= 22663 69
imp 22668 89
all 22669
imp 22670 89
imp 22667 22671
all 22672
spec 671 18282 2668
spec 22673 22540 22674
spec 22660 20363 22675
* 18282 17
= 22677 22540
spec 22648 17 2668
mp 22678 22679 2668
intro 22680
mp 22650 22676 22681
subst 22635 22636 22541 22645 22682
subst 22627 142 1 22628 22683
mp 22577 2668 22684
intro 22685
mp 22572 22620 22686
intro 22687
dne 22688
subst 22539 22541 22545 22571 22689
intro 22690
gen 22691
mp 22531 22534 22692
intro 22693
mp 22521 2668 22694
intro 22695
gen 22696
mp 22434 2668 22697
intro 22698
dne 22699
mp 22505 2668 22700
intro 22701
gen 22702
mp 22437 22494 22703
intro 22704
dne 22705
mp 22431 2668 22706
intro 22707
gen 22708
mp 22379 22420 22709
intro 22710
dne 22711
intro 22712
intro 22713
gen 22714
mp 22394 22416 22715
mp 22382 22386 22716
intro 22717
intro 22718
gen 22719
gen 22720
mp 826 22375 22721
intro 22722
* 17 9185
+ 22724 5
* 127 22725
s 22726
= 22727 1
* 5 470
* 1 22729
+ 4064 3455
+ 22730 22731
+ 51 22732
s 739
* 22734 9185
= 1 22735
= 22735 1
+ 51 3455
* 22738 9187
+ 51 1823
* 22740 9614
= 22741 1
+ 22730 3455
+ 9187 22743
* 5 21490
+ 22745 1823
+ 9614 22746
= 22747 1
+ 4064 22743
+ 51 22749
+ 6648 22746
+ 51 22751
= 22752 298
+ 22745 1
+ 6648 22754
+ 22745 9192
= 22755 22756
+ 1818 8
= 22758 9626
all 22759
spec 34 4064 2668
spec 22760 22730 22761
spec 22757 3455 22762
refl 22750
law 22764
subst 22753 22749 22732 22763 22765
+ 9614 1
= 22767 9520
spec 8495 4064 8496
spec 22768 22743 22769
subst 22748 22750 22733 22766 22770
* 51 9187
* 3455 9187
+ 22772 22773
* 51 9614
* 1823 9614
+ 22775 22776
= 22777 1
+ 9187 22773
+ 9614 22776
= 22780 22767
= 22776 1
+ 3455 22730
= 5900 5934
spec 15 3455 2668
spec 22784 22730 22785
* 3455 4064
+ 21775 22787
* 1823 51
* 1823 6648
+ 22789 22790
= 22791 1
+ 3455 22787
+ 1823 22790
= 22794 5900
= 22790 1
* 1 470
* 5 22797
* 5 21489
* 17 22799
= 22800 1
* 64 470
spec 21784 470 21785
* 59 470
* 69 21489
* 1 21489
= 22805 22806
refl 22804
law 22808
subst 22807 59 64 4067 22809
= 1 22805
spec 12424 1 12425
spec 84 470 22812
subst 22811 22804 22798 22813 22809
subst 22801 22804 22802 22810 22814
subst 22801 22802 22730 22803 22815
* 17 4064
* 5 22817
* 127 6648
* 17 22819
= 22820 70
= 22819 1
* 4064 17
spec 12542 17 12543
* 70 17
* 163 127
= 22826 5909
refl 22825
law 22828
subst 22827 70 4064 9199 22829
= 1 22826
spec 12423 17 12553
subst 22831 22825 22817 22832 22829
subst 22822 22825 22823 22830 22833
subst 22822 22823 22797 22824 22834
refl 22818
law 22836
subst 22821 22817 22797 22835 22837
spec 14528 4064 14529
subst 22796 22818 22798 22838 22839
subst 22796 22798 22730 22816 22840
refl 22793
law 22842
subst 22795 22787 22730 22841 22843
+ 1 22790
= 22791 22845
spec 53 3455 2668
refl 22788
law 22848
subst 22846 21775 3455 22847 22849
subst 22792 22793 22783 22844 22850
* 1823 298
+ 22789 12535
= 22852 22853
* 2462 8
+ 12411 12563
= 22855 22856
all 22857
spec 74 3455 2668
spec 22858 51 22859
spec 22854 4064 22860
subst 22782 22788 22783 22851 22861
subst 22782 22783 22743 22786 22862
refl 22779
law 22864
subst 22781 22773 22743 22863 22865
+ 1 22776
= 22777 22867
= 22775 1
* 51 4064
+ 350 22870
* 51 6648
+ 350 22872
= 22873 1
+ 51 22870
+ 51 22872
= 22876 298
spec 56 4064 2668
refl 22875
law 22879
subst 22877 22870 4064 22878 22880
+ 1 22872
= 22873 22882
refl 22871
law 22884
subst 22883 350 51 8543 22885
subst 22874 22875 9187 22881 22886
spec 8550 4064 8556
subst 22869 22871 9187 22887 22888
refl 22774
law 22890
subst 22868 22772 9187 22889 22891
subst 22778 22779 22744 22866 22892
* 22740 1
+ 55 12535
= 22894 22895
spec 5945 3455 5946
spec 22896 9187 22897
subst 22742 22774 22744 22893 22898
subst 22742 22744 22733 22771 22899
* 22738 789
* 22740 9185
= 22902 22894
refl 22901
law 22904
subst 22903 789 9187 9230 22905
* 1 9185
= 22735 22907
= 22734 1
+ 3455 51
spec 22784 51 22785
s 3455
+ 1823 51
= 1 22913
= 22913 1
+ 3455 0
s 22916
+ 1823 0
s 22918
= 22919 208
add0 3455
law 22921
refl 22917
law 22923
subst 22920 22916 3455 22922 22924
addS 3455 0
law 22926
subst 22915 22917 22912 22925 22927
refl 22910
law 22929
subst 22914 22910 22912 22928 22930
= 22734 208
refl 794
law 22933
subst 22932 69 3455 11809 22934
subst 22909 22912 22910 22931 22935
subst 22909 22910 22738 22911 22936
refl 795
law 22938
subst 22908 794 22738 22937 22939
subst 22737 22901 22739 22906 22940
subst 22737 22739 22733 22900 22941
subst 22736 795 22733 22942 22939
+ 22732 51
+ 6648 1823
+ 22745 22945
+ 22946 51
= 22947 1
+ 51 22731
+ 22730 22949
+ 22745 298
+ 51 22754
= 22951 22952
* 17 21511
+ 22954 8
+ 22954 1
+ 5 22956
= 22955 22957
all 22958
spec 34 22730 2668
spec 22959 51 22960
spec 22953 22731 22961
+ 22731 51
+ 22730 22963
+ 22945 51
+ 22745 22965
= 22966 22754
= 22965 1
+ 4064 22738
= 9514 9520
spec 22760 51 22761
spec 22970 3455 22971
+ 4064 22910
+ 6648 22913
= 22974 9192
refl 22973
law 22976
subst 22975 22910 22738 22911 22977
+ 22945 1
+ 6648 5900
= 22979 22980
+ 9521 1
= 22982 22758
all 22983
spec 23 4064 2668
spec 22984 3455 22985
spec 22981 51 22986
subst 22968 22973 22969 22978 22987
subst 22968 22969 22949 22972 22988
refl 22964
law 22990
subst 22967 22963 22949 22989 22991
+ 22946 1
+ 22745 22979
= 22993 22994
+ 22954 5
+ 22996 1
= 22997 22955
all 22998
spec 23 22730 2668
spec 22999 22731 23000
spec 22995 51 23001
subst 22948 22964 22950 22992 23002
subst 22948 22950 22733 22962 23003
s 22732
= 1 22947
+ 22732 0
s 23007
+ 22946 0
s 23009
= 23010 208
add0 22732
law 23012
refl 23008
law 23014
subst 23011 23007 22732 23013 23015
addS 22732 0
law 23017
subst 22948 23008 23005 23016 23018
refl 22944
law 23020
subst 23006 22944 23005 23019 23021
= 22727 208
= 22726 1
* 1 3455
+ 23025 5
+ 1 23026
* 17 23027
* 5 1823
+ 23029 17
+ 5 23030
* 127 23031
= 23032 1
* 17 23026
+ 70 23034
* 127 23030
+ 163 23036
= 23037 1
+ 4064 23034
+ 6648 23036
= 23040 9192
= 23036 1
* 17 23025
+ 23043 69
* 127 23029
+ 23045 739
= 23046 1
+ 22730 69
+ 22745 739
= 23049 22754
refl 23048
law 23051
subst 23050 69 3455 11809 23052
+ 1 739
= 23046 23054
= 23045 1
* 17 3455
* 1 23057
* 5 22158
= 23059 59
= 22158 1
* 3455 17
spec 14528 17 14529
* 69 17
= 22164 5909
refl 23064
law 23066
subst 23065 69 3455 11809 23067
= 1 22164
spec 14538 17 14539
subst 23069 23064 23057 23070 23067
subst 23061 23064 23062 23068 23071
subst 23061 23062 22729 23063 23072
refl 23058
law 23074
subst 23060 23057 22729 23073 23075
* 4064 3455
spec 12542 3455 12543
* 70 3455
* 163 1823
= 23080 12496
refl 23079
law 23082
subst 23081 70 4064 9199 23083
= 1 23080
spec 12423 3455 12553
subst 23085 23079 23043 23086 23083
subst 23056 23079 23077 23084 23087
subst 23056 23077 23058 23078 23088
subst 23056 23058 22730 23076 23089
refl 23044
law 23091
subst 23055 23043 22730 23090 23092
subst 23047 23048 22743 23053 23093
+ 23029 1
* 127 23095
+ 23045 330
= 23096 23097
spec 21690 23025 21691
spec 23098 5 23099
subst 23042 23044 22743 23094 23100
refl 23039
law 23102
subst 23041 23034 22743 23101 23103
+ 1 23036
= 23037 23105
refl 23035
law 23107
subst 23106 70 4064 9199 23108
subst 23038 23039 22749 23104 23109
spec 21690 1 21691
spec 20934 23026 23111
subst 23033 23035 22749 23110 23112
subst 23033 22749 22732 22763 23113
= 22726 330
= 22725 1
+ 23026 1
+ 23030 5
= 23118 1
+ 23025 13
+ 23029 8
+ 5 23095
= 23121 23122
* 17 2462
+ 23124 8
+ 23124 1
+ 5 23126
= 23125 23127
all 23128
spec 34 23025 2668
spec 23129 1 23130
spec 23123 5 23131
+ 23025 8
+ 23029 18
= 23134 23095
refl 23133
law 23136
subst 23135 8 13 8619 23137
+ 23030 1
+ 23029 25
= 23139 23140
+ 23124 5
+ 23142 1
= 23143 23125
all 23144
spec 23 23025 2668
spec 23145 5 23146
spec 23141 1 23147
subst 23119 23133 23120 23138 23148
subst 23119 23120 23027 23132 23149
= 22725 13
= 22724 1
* 5 9187
* 17 9614
= 23154 1
+ 5 23025
spec 5954 23025 5955
* 5 4064
+ 8512 23158
* 17 6648
+ 11962 23160
= 23161 1
+ 5 23158
+ 17 23160
= 23164 25
= 23160 1
* 64 17
spec 21784 17 21785
* 59 17
* 69 127
= 23170 5909
refl 23169
law 23172
subst 23171 59 64 4067 23173
= 1 23170
spec 84 17 22812
subst 23175 23169 23158 23176 23173
subst 23166 23169 23167 23174 23177
subst 23166 23167 23025 23168 23178
refl 23163
law 23180
subst 23165 23158 23025 23179 23181
+ 1 23160
= 23161 23183
refl 23159
law 23185
subst 23184 8512 5 20944 23186
subst 23162 23163 23156 23182 23187
spec 20951 4064 20952
subst 23155 23159 23156 23188 23189
subst 23155 23156 23026 23157 23190
= 22724 70
refl 790
law 23193
subst 23192 789 9187 9230 23194
subst 23152 23153 23026 23191 23195
refl 791
law 23197
subst 23151 790 23026 23196 23198
subst 23116 23117 23027 23150 23199
refl 792
law 23201
subst 23115 791 23027 23200 23202
subst 23024 23028 22732 23114 23203
refl 793
law 23205
subst 23023 792 22732 23204 23206
subst 22728 23005 22944 23022 23207
subst 22728 22944 22733 23004 23208
subst 22728 22733 795 22943 23209
gen 23210
gen 23211
gen 23212
mp 799 22723 23213
intro 23214
* 17417 5
* 18282 1
s 23217
= 23216 23218
imp 23219 89
all 23220
imp 23221 89
imp 23222 89
all 23223
imp 23224 89
= 58 755
imp 23226 89
all 23227
spec 19038 208 2668
spec 655 1 2668
mp 655 23229 23230
= 128 142
imp 23232 89
all 23233
imp 23234 89
spec 12721 127 12722
= 10611 17
spec 804 5 2668
+ 183 5
= 1 23239
= 23239 1
+ 5923 5
= 23242 1
spec 8492 1 8497
subst 23243 7826 8582 8622 23244
= 23239 13
refl 7
law 23247
subst 23246 6 5921 5976 23248
subst 23241 8493 8582 23245 23249
subst 23240 7 8582 23250 23248
subst 10614 8582 7 23251 10621
subst 10614 7 17 2668 23252
mp 23237 23238 23253
intro 23254
mp 806 23236 23255
mp 23235 23256 2668
mp 1654 23231 23257
* 19180 5
s 22646
= 23259 23260
imp 23261 89
all 23262
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
* 17417 1
* 17416 17416
* 17416 23269
s 23270
= 23268 23271
imp 23272 89
all 23273
= 298 17416
imp 23275 89
all 23276
imp 23277 89
spec 737 767 2668
= 298 945
imp 23280 89
all 23281
imp 23282 89
imp 302 23283
imp 13568 23284
spec 663 183 2668
spec 23285 755 23286
mp 13564 23287 20486
mp 3253 23288 2668
mp 23278 23279 23289
* 940 1066
s 23291
* 23292 5
s 22631
= 23293 23294
imp 23295 89
all 23296
imp 23297 89
imp 23298 89
all 23299
imp 23300 89
* 434 17
* 434 19179
* 23302 23303
+ 23304 5
* 19180 23305
= 23306 23260
imp 23307 89
all 23308
imp 23309 89
* 394 17416
* 2968 23311
+ 23312 1
spec 23299 23313 2668
* 17417 23313
* 18282 23312
s 23316
= 23315 23317
spec 23308 23312 2668
= 23306 1
* 17417 23312
+ 23321 23268
* 19180 23304
+ 23323 23259
= 23324 1
+ 23321 23271
* 19179 19179
* 19179 23327
s 23328
+ 23323 23329
= 23330 1
* 895 23312
s 23332
+ 23321 23333
* 18220 23304
s 23335
+ 23323 23336
= 23337 1
+ 17417 895
* 23339 23312
s 23340
+ 19180 18220
* 23342 23304
s 23343
* 1 23304
s 23345
= 23344 23346
= 1 18310
= 18310 1
+ 394 183
* 23350 591
s 23351
+ 434 394
* 23353 901
s 23354
= 23355 1
+ 17416 895
s 23357
= 1 23342
+ 19180 1
+ 19179 1
s 23361
= 23360 23362
spec 11 17416 2668
spec 23363 895 23364
refl 23339
law 23366
subst 23359 23339 23358 23365 23367
= 23355 208
* 23353 1
+ 948 695
= 23370 23371
+ 940 5
* 23373 1
+ 19764 59
= 23374 23375
all 23376
spec 80 394 2668
spec 23377 183 23378
spec 23372 591 23379
refl 23352
law 23381
subst 23369 23351 23357 23380 23382
subst 23356 23358 23339 23368 23383
s 3955
= 18310 23385
+ 394 17
s 23387
= 1 23353
addS 394 17
law 23390
refl 23350
law 23392
subst 23389 23350 23388 23391 23393
= 940 208
+ 434 127
= 1 23396
refl 23387
law 23398
subst 23397 23387 142 2668 23399
refl 434
law 23401
subst 23395 142 23387 23400 23402
subst 21079 23388 23350 23394 23403
refl 18282
law 23405
subst 23386 434 23350 23404 23406
subst 23349 23352 23339 23384 23407
subst 23348 18282 23339 23408 23406
refl 23341
law 23410
subst 23347 23339 18282 23409 23411
+ 23321 23332
s 23413
+ 23323 23335
s 23415
= 23416 208
= 1 23343
* 23342 1
* 19180 1
* 18220 1
+ 23420 23421
= 23419 23422
+ 23292 5
* 23424 1
* 23292 1
+ 23426 59
= 23425 23427
all 23428
spec 80 17417 2668
spec 23429 895 23430
spec 23423 23312 23431
refl 23340
law 23433
subst 23418 23340 23413 23432 23434
refl 23414
law 23436
subst 23417 23413 23340 23435 23437
addS 23321 23332
law 23439
subst 23338 23414 23341 23438 23440
subst 23338 23341 23317 23412 23441
+ 23323 208
= 23330 23443
= 1 23335
= 23335 1
* 183 2968
* 591 23311
* 23447 23448
* 901 23303
* 1 23450
= 23451 23328
* 394 23302
= 1 23453
= 23453 1
* 394 13640
* 394 17
* 434 23457
= 23458 948
refl 23456
law 23460
subst 23459 13640 591 2668 23461
+ 23029 6648
+ 3455 23463
+ 5 23464
= 1 23458
= 23458 1
* 7477 8464
* 7530 21492
= 23469 1
+ 8464 23463
+ 21492 1
+ 17 5900
= 23472 23473
spec 20829 3455 20830
spec 23474 23463 23475
* 51 8464
* 127 8464
+ 23477 23478
* 51 21492
* 142 21492
+ 23480 23481
= 23482 1
+ 8464 23478
+ 21492 23481
= 23485 23472
= 23481 1
+ 6648 23029
spec 9526 23029 9527
* 127 3455
+ 163 23490
* 142 1823
+ 161 23492
= 23493 1
+ 6648 23490
+ 1818 23492
= 23496 9524
= 23492 1
* 5 739
* 17 1686
= 23500 70
refl 23499
law 23502
subst 23501 739 1823 12505 23503
* 6648 17
spec 12420 17 12426
* 163 17
* 161 127
= 23508 5909
refl 23507
law 23510
subst 23509 163 6648 9596 23511
= 1 23508
spec 12435 17 12436
subst 23513 23507 23490 23514 23511
subst 23498 23507 23505 23512 23515
subst 23498 23505 23499 23506 23516
subst 23498 23499 23029 23504 23517
refl 23495
law 23519
subst 23497 23490 23029 23518 23520
+ 1 23492
= 23493 23522
refl 23491
law 23524
subst 23523 163 6648 9596 23525
subst 23494 23495 23488 23521 23526
* 142 25
+ 161 1592
= 23528 23529
* 755 8
+ 1557 1559
= 23531 23532
all 23533
spec 74 127 2668
spec 23534 5 23535
spec 23530 3455 23536
subst 23487 23491 23488 23527 23537
subst 23487 23488 23463 23489 23538
refl 23484
law 23540
subst 23486 23478 23463 23539 23541
+ 1 23481
= 23482 23543
= 23480 1
* 51 3455
+ 557 23546
+ 5108 22236
= 23548 1
+ 5 23546
+ 17 22236
= 23551 25
spec 56 3455 2668
refl 23550
law 23554
subst 23552 23546 3455 23553 23555
+ 1 22236
= 23548 23557
refl 23547
law 23559
subst 23558 557 5 6748 23560
subst 23549 23550 8464 23556 23561
spec 22256 3455 22257
subst 23545 23547 8464 23562 23563
refl 23479
law 23565
subst 23544 23477 8464 23564 23566
subst 23483 23484 23471 23542 23567
spec 22346 8464 22347
subst 23470 23479 23471 23568 23569
subst 23470 23471 23465 23476 23570
* 7477 13640
* 7530 23457
= 23573 22344
= 23457 1
* 5923 5
* 7477 17
= 23577 1
+ 557 69
+ 5108 739
= 23580 1
+ 5 69
+ 17 739
= 23583 25
refl 23582
law 23585
subst 23584 69 3455 11809 23586
= 23580 23054
refl 23579
law 23589
subst 23588 557 5 6748 23590
subst 23581 23582 8464 23587 23591
= 22326 22329
spec 5945 17 5946
spec 23593 5 23594
subst 23578 23579 8464 23592 23595
= 23457 4064
refl 13640
law 23598
subst 23597 183 5923 7520 23599
subst 23575 23576 8464 23596 23600
refl 23572
law 23602
subst 23574 13640 8464 23601 23603
* 1 23457
= 23458 23605
subst 23606 394 7477 21841 23461
subst 23467 23572 23468 23604 23607
subst 23467 23468 23465 23571 23608
subst 23466 23456 23465 23609 23461
+ 5 6648
* 5923 23611
+ 17 1818
* 7477 23613
= 23614 1
+ 3455 23029
+ 23611 23616
+ 1823 23124
+ 23613 23618
= 23619 1
+ 6648 23616
+ 5 23621
+ 1818 23618
+ 17 23623
= 23624 25
= 23623 1
+ 3455 23488
+ 1818 23124
+ 1823 23628
= 23629 5900
refl 23627
law 23631
subst 23630 23488 23463 23489 23632
+ 1818 5900
+ 1823 9524
= 23634 23635
spec 9539 3455 9540
spec 23636 23029 23637
subst 23626 23627 23464 23633 23638
refl 23622
law 23640
subst 23625 23621 23464 23639 23641
+ 23613 1
+ 17 9524
= 23643 23644
spec 20829 6648 20830
spec 23645 23616 23646
subst 23620 23622 23465 23642 23647
* 51 23611
* 17 23611
+ 23649 23650
* 51 23613
* 127 23613
+ 23652 23653
= 23654 1
+ 23611 23650
+ 23613 23653
= 23657 23643
= 23653 1
+ 69 23160
* 127 1818
+ 739 23661
= 23662 1
+ 3455 23160
+ 1823 23661
= 23665 5900
= 23661 1
* 3455 127
spec 14528 127 14529
* 739 142
= 23670 2995
refl 23170
law 23672
subst 23671 69 3455 11809 23673
= 1 23670
spec 14538 127 14539
subst 23675 23170 23160 23676 23673
subst 23667 23170 23668 23674 23677
subst 23667 23668 23029 23669 23678
refl 23664
law 23680
subst 23666 23160 23029 23679 23681
+ 1 23661
= 23662 23683
refl 23660
law 23685
subst 23684 69 3455 11809 23686
subst 23663 23664 23616 23682 23687
* 127 25
+ 739 330
= 23689 23690
spec 21690 5 21691
spec 23691 6648 23692
subst 23659 23660 23616 23688 23693
refl 23656
law 23695
subst 23658 23650 23616 23694 23696
+ 1 23653
= 23654 23698
= 23652 1
+ 557 22872
* 51 1818
+ 5108 23702
= 23703 1
+ 5 22872
+ 17 23702
= 23706 25
spec 56 6648 2668
refl 23705
law 23709
subst 23707 22872 6648 23708 23710
+ 1 23702
= 23703 23712
refl 23701
law 23714
subst 23713 557 5 6748 23715
subst 23704 23705 23611 23711 23716
spec 22256 6648 22257
subst 23700 23701 23611 23717 23718
refl 23651
law 23720
subst 23699 23649 23611 23719 23721
subst 23655 23656 23617 23697 23722
spec 23593 23611 23594
subst 23615 23651 23617 23723 23724
subst 23615 23617 23465 23648 23725
* 5923 2968
* 7477 23302
= 23728 22326
= 23302 1
* 7477 5
* 7530 17
= 23732 1
+ 557 163
+ 5108 161
= 23735 1
+ 5 163
+ 17 161
= 23738 25
refl 23737
law 23740
subst 23739 163 6648 9596 23741
+ 1 161
= 23735 23743
refl 23734
law 23745
subst 23744 557 5 6748 23746
subst 23736 23737 23611 23742 23747
spec 22346 5 22347
subst 23733 23734 23611 23748 23749
= 23302 4064
refl 2968
law 23752
subst 23751 394 7477 21841 23753
subst 23730 23731 23611 23750 23754
refl 23727
law 23756
subst 23729 2968 23611 23755 23757
* 1 23302
= 23453 23759
refl 23447
law 23761
subst 23760 183 5923 7520 23762
subst 23455 23727 23612 23758 23763
subst 23455 23612 23465 23726 23764
subst 23455 23465 23456 23610 23765
subst 23455 23456 17416 23462 23766
subst 23454 23447 17416 23767 23762
* 19179 1
= 23769 23328
= 1 23450
= 23450 1
* 591 394
* 23773 17416
* 901 434
* 23775 19179
* 1 19179
= 23776 23777
spec 3956 394 3957
refl 23774
law 23780
subst 23778 23773 17416 23779 23781
= 1 23776
* 23775 1
* 901 948
= 23784 23785
spec 3992 394 3993
spec 23786 17416 23787
subst 23783 23774 23448 23788 23781
subst 23772 23774 23269 23782 23789
refl 23448
law 23791
subst 23771 23448 23269 23790 23792
refl 23270
law 23794
subst 23770 23269 23448 23793 23795
subst 23452 17416 23447 23768 23796
* 23302 1
* 18220 23798
* 23453 3623
= 23799 23800
* 18266 59
* 945 3651
= 23802 23803
all 23804
* 16279 59
* 1303 70
= 23806 23807
all 23808
all 23809
spec 745 183 2668
spec 23810 591 23811
spec 23805 2968 23812
spec 23801 23311 23813
subst 23446 23449 23270 23797 23814
refl 23332
law 23816
subst 23445 23332 23270 23815 23817
refl 23326
law 23819
subst 23444 23270 23332 23818 23820
subst 23331 23334 23317 23442 23821
+ 23323 1
= 23324 23823
refl 23322
law 23825
subst 23824 23268 23271 2668 23826
subst 23325 23326 23317 23822 23827
+ 23304 1
* 19180 23829
+ 23323 23420
= 23830 23831
* 23292 8
+ 23293 23426
= 23833 23834
all 23835
spec 74 17417 2668
spec 23836 23312 23837
spec 23832 1 23838
subst 23320 23322 23317 23828 23839
mp 23318 23319 23840
intro 23841
mp 23310 23314 23842
intro 23843
mp 23301 2668 23844
intro 23845
gen 23846
mp 23274 23290 23847
intro 23848
dne 23849
mp 23267 2668 23850
intro 23851
gen 23852
mp 23228 23258 23853
intro 23854
dne 23855
mp 23225 2668 23856
intro 23857
gen 23858
mp 316 2668 23859
intro 23860
dne 23861
intro 23862
intro 23863
intro 23864
intro 23865
gen 23866
gen 23867
gen 23868
gen 23869
mp 788 23215 23870
intro 23871
* 1686 69
= 23873 1
* 127 83
* 127 69
* 142 23876
= 23877 1
* 127 21783
* 161 163
= 1 23880
spec 12435 70 12436
refl 741
law 23883
subst 23881 741 23879 23882 23884
= 23877 1592
= 23876 1
* 17 163
= 1 23888
= 23888 1
= 23888 70
refl 21783
law 23892
subst 23891 70 4064 9199 23893
subst 23890 23158 23025 23179 23894
subst 23889 21783 23025 23895 23893
* 17 64
= 23490 1
* 1 69
= 23499 59
refl 23899
law 23901
subst 23900 69 3455 11809 23902
* 4064 5
spec 12542 5 12543
* 70 5
= 23507 4064
refl 23906
law 23908
subst 23907 70 4064 9199 23909
= 1 23507
spec 12423 5 12553
subst 23911 23906 23897 23912 23909
subst 23898 23906 23904 23910 23913
subst 23898 23904 23899 23905 23914
subst 23898 23899 23025 23903 23915
= 23876 330
refl 83
law 23918
subst 23917 59 64 4067 23919
subst 23887 23897 23025 23916 23920
subst 23887 23025 21783 23896 23921
refl 23875
law 23923
subst 23886 83 21783 23922 23924
subst 23878 23879 741 23885 23925
spec 22172 59 22173
subst 23874 23875 741 23926 23927
gen 23928
gen 23929
gen 23930
gen 23931
mp 746 23872 23932
intro 23933
* 17 470
s 23935
= 13643 23936
imp 23937 89
all 23938
imp 23939 89
s 59
* 6 23941
= 23942 732
spec 23938 23941 2668
s 64
* 208 23945
* 1 1
* 1 23947
s 23948
= 23946 23949
* 6 5
s 23951
* 599 23952
= 23953 1
+ 23947 23948
+ 23947 23955
+ 23947 23956
+ 1 23957
+ 1 23958
+ 1 23959
+ 51 23960
+ 51 23961
* 208 208
* 208 23963
s 23964
* 6 368
s 23966
= 1 23967
= 23967 1
+ 23961 51
+ 365 731
+ 365 23971
+ 365 23972
+ 5 23973
+ 5 23974
+ 5 23975
+ 51 23976
+ 23977 51
= 23978 1
+ 23960 51
+ 51 23980
+ 23976 51
+ 51 23982
= 23983 298
= 23982 1
+ 51 23959
+ 1 23986
spec 7827 23959 7829
+ 23959 51
+ 1 23989
+ 23975 51
+ 5 23991
= 23992 8
= 23991 1
+ 51 23958
+ 1 23995
spec 7827 23958 7829
+ 23958 51
+ 1 23998
+ 23974 51
+ 5 24000
= 24001 8
= 24000 1
+ 51 23957
+ 1 24004
spec 7827 23957 7829
+ 23957 51
+ 1 24007
+ 23973 51
+ 5 24009
= 24010 8
= 24009 1
+ 51 23956
+ 23947 24013
+ 365 298
+ 51 374
= 24015 24016
+ 470 8
+ 5 471
= 24018 24019
all 24020
spec 34 23947 2668
spec 24021 51 24022
spec 24017 23956 24023
+ 23956 51
+ 23947 24025
+ 23972 51
+ 365 24027
= 24028 374
= 24027 1
+ 51 23955
+ 23947 24031
spec 24017 23955 24023
+ 23955 51
+ 23947 24034
+ 23971 51
+ 365 24036
= 24037 374
= 24036 1
+ 51 23948
+ 23947 24040
spec 24017 23948 24023
+ 23948 51
+ 23947 24043
+ 731 51
+ 365 24045
= 24046 374
+ 731 1
+ 1 731
= 24048 24049
spec 15 23948 2668
spec 24050 51 24051
refl 24044
law 24053
subst 24047 24043 24040 24052 24054
+ 23971 1
+ 365 24048
= 24056 24057
+ 470 5
+ 24059 1
= 24060 24018
all 24061
spec 23 23947 2668
spec 24062 23948 24063
spec 24058 51 24064
subst 24039 24044 24041 24055 24065
subst 24039 24041 24031 24042 24066
refl 24035
law 24068
subst 24038 24034 24031 24067 24069
+ 23972 1
+ 365 24056
= 24071 24072
spec 24062 23955 24063
spec 24073 51 24074
subst 24030 24035 24032 24070 24075
subst 24030 24032 24013 24033 24076
refl 24026
law 24078
subst 24029 24025 24013 24077 24079
+ 23973 1
+ 365 24071
= 24081 24082
spec 24062 23956 24063
spec 24083 51 24084
subst 24012 24026 24014 24080 24085
subst 24012 24014 24004 24024 24086
refl 24008
law 24088
subst 24011 24007 24004 24087 24089
+ 23974 1
+ 5 24081
= 24091 24092
spec 22 23957 7840
spec 24093 51 24094
subst 24003 24008 24005 24090 24095
subst 24003 24005 23995 24006 24096
refl 23999
law 24098
subst 24002 23998 23995 24097 24099
+ 23975 1
+ 5 24091
= 24101 24102
spec 22 23958 7840
spec 24103 51 24104
subst 23994 23999 23996 24100 24105
subst 23994 23996 23986 23997 24106
refl 23990
law 24108
subst 23993 23989 23986 24107 24109
+ 23976 1
+ 5 24101
= 24111 24112
spec 22 23959 7840
spec 24113 51 24114
subst 23985 23990 23987 24110 24115
subst 23985 23987 23961 23988 24116
refl 23981
law 24118
subst 23984 23980 23961 24117 24119
+ 23977 1
+ 51 24111
= 24121 24122
spec 8495 23960 8496
spec 24123 51 24124
subst 23979 23981 23962 24120 24125
s 23961
= 1 23978
+ 23961 0
s 24129
+ 23977 0
s 24131
= 24132 208
add0 23961
law 24134
refl 24130
law 24136
subst 24133 24129 23961 24135 24137
addS 23961 0
law 24139
subst 23979 24130 24127 24138 24140
refl 23970
law 24142
subst 24128 23970 24127 24141 24143
= 23967 208
= 23966 1
+ 1 23947
+ 1 24147
+ 51 24148
* 298 24149
+ 5 365
+ 5 24151
+ 51 24152
* 5921 24153
= 24154 1
+ 1 23956
+ 24149 24156
+ 5 23972
+ 24153 24158
= 24159 1
+ 24148 24156
+ 51 24161
+ 24152 24158
+ 51 24163
= 24164 298
= 24163 1
+ 24147 24156
+ 1 24167
+ 24151 24158
+ 5 24169
= 24170 8
= 24169 1
+ 23947 24156
+ 1 24173
+ 365 24158
+ 5 24175
= 24176 8
+ 365 8
+ 5 374
= 24178 24179
spec 24021 1 24022
spec 24180 23956 24181
refl 24174
law 24183
subst 24177 24173 23958 24182 24184
+ 24151 1
= 24186 24179
spec 22 23947 7840
spec 24187 24156 24188
subst 24172 24174 23959 24185 24189
refl 24168
law 24191
subst 24171 24167 23959 24190 24192
+ 24152 1
+ 5 24186
= 24194 24195
spec 22 24147 7840
spec 24196 24156 24197
subst 24166 24168 23960 24193 24198
refl 24162
law 24200
subst 24165 24161 23960 24199 24201
+ 24153 1
+ 51 24194
= 24203 24204
spec 8495 24148 8496
spec 24205 24156 24206
subst 24160 24162 23961 24202 24207
* 51 24149
* 1 24149
+ 24209 24210
* 51 24153
* 5 24153
+ 24212 24213
= 24214 1
+ 24149 24210
+ 24153 24213
= 24217 24203
= 24213 1
* 1 24148
+ 52 24220
* 5 24152
+ 8512 24222
= 24223 1
+ 1 24220
+ 5 24222
= 24226 8
= 24222 1
* 1 24147
+ 23947 24229
* 5 24151
+ 365 24231
= 24232 374
* 5 8
+ 365 59
= 24234 24235
spec 73 1 8522
spec 24236 23947 24237
refl 24230
law 24239
subst 24233 24229 23955 24238 24240
spec 24236 24147 24237
subst 24228 24230 23956 24241 24242
refl 24225
law 24244
subst 24227 24220 23956 24243 24245
+ 1 24222
= 24223 24247
refl 24221
law 24249
subst 24248 52 1 8515 24250
subst 24224 24225 24156 24246 24251
spec 8521 24148 8523
subst 24219 24221 24156 24252 24253
refl 24216
law 24255
subst 24218 24210 24156 24254 24256
+ 1 24213
= 24214 24258
= 24212 1
* 51 24148
+ 350 24261
* 51 24152
+ 350 24263
= 24264 1
+ 51 24261
+ 51 24263
= 24267 298
= 24263 1
* 51 24147
+ 55 24270
* 51 24151
+ 557 24272
= 24273 1
+ 1 24270
+ 5 24272
= 24276 8
= 24272 1
* 51 23947
+ 55 24279
* 51 365
+ 557 24281
= 24282 1
+ 1 24279
+ 5 24281
= 24285 8
spec 56 23947 2668
refl 24284
law 24288
subst 24286 24279 23947 24287 24289
+ 1 24281
= 24282 24291
refl 24280
law 24293
subst 24292 55 1 21420 24294
subst 24283 24284 24147 24290 24295
spec 8554 1 8555
spec 8553 23947 24297
subst 24278 24280 24147 24296 24298
refl 24275
law 24300
subst 24277 24270 24147 24299 24301
+ 1 24272
= 24273 24303
refl 24271
law 24305
subst 24304 55 1 21420 24306
subst 24274 24275 24148 24302 24307
spec 8553 24147 24297
subst 24269 24271 24148 24308 24309
refl 24266
law 24311
subst 24268 24261 24148 24310 24312
+ 1 24263
= 24264 24314
refl 24262
law 24316
subst 24315 350 51 8543 24317
subst 24265 24266 24149 24313 24318
spec 8550 24148 8556
subst 24260 24262 24149 24319 24320
refl 24211
law 24322
subst 24259 24209 24149 24321 24323
subst 24215 24216 24157 24257 24324
spec 5944 24149 6666
subst 24155 24211 24157 24325 24326
subst 24155 24157 23961 24208 24327
* 298 23963
* 5921 368
= 24330 5942
= 368 1
* 298 298
* 5921 5921
= 24334 1
+ 298 24147
spec 8494 24147 9562
* 1 298
+ 8548 24338
* 5 5921
+ 8500 24340
= 24341 1
+ 298 24338
+ 5921 24340
= 24344 8493
= 24340 1
+ 52 23947
+ 8512 365
+ 1 365
= 24348 24349
refl 24347
law 24351
subst 24350 52 1 8515 24352
spec 8521 1 8523
subst 24346 24347 24147 24353 24354
refl 24343
law 24356
subst 24345 24338 24147 24355 24357
+ 1 24340
= 24341 24359
= 8500 1
= 8532 1
+ 51 55
= 8535 298
refl 24363
law 24365
subst 24364 55 1 21420 24366
+ 1 557
= 8532 24368
refl 8549
law 24370
subst 24369 350 51 8543 24371
subst 24362 24363 298 24367 24372
spec 8550 1 8556
subst 24361 8549 298 24373 24374
refl 24339
law 24376
subst 24360 8548 298 24375 24377
subst 24342 24343 24336 24358 24378
spec 5944 298 6666
subst 24335 24339 24336 24379 24380
subst 24335 24336 24149 24337 24381
* 298 208
* 5921 6
= 24384 5942
refl 24383
law 24386
subst 24385 208 298 6691 24387
* 1 6
= 368 24389
refl 23963
law 24391
subst 24390 208 298 6691 24392
subst 24332 24383 24333 24388 24393
subst 24332 24333 24149 24382 24394
refl 24329
law 24396
subst 24331 23963 24149 24395 24397
* 1 368
= 23966 24399
refl 23964
law 24401
subst 24400 208 298 6691 24402
subst 24146 24329 24150 24398 24403
subst 24146 24150 23961 24328 24404
refl 23965
law 24406
subst 24145 23964 23961 24405 24407
subst 23969 24127 23970 24144 24408
subst 23969 23970 23962 24126 24409
subst 23968 23965 23962 24410 24407
+ 51 24147
* 9509 24412
+ 51 24151
* 9511 24414
= 24415 1
+ 1 24156
+ 51 24417
+ 24412 24418
+ 5 24158
+ 51 24420
+ 24414 24421
= 24422 1
+ 24147 24418
+ 51 24424
+ 24151 24421
+ 51 24426
= 24427 298
= 24426 1
+ 23947 24418
+ 1 24430
+ 365 24421
+ 5 24432
= 24433 8
= 24432 1
+ 23947 24417
+ 51 24436
+ 365 24420
+ 51 24438
= 24439 298
= 24438 1
spec 24180 24156 24181
subst 24441 24174 23959 24185 24442
refl 24437
law 24444
subst 24440 24436 23959 24443 24445
spec 24017 24417 24023
subst 24435 24437 23986 24446 24447
refl 24431
law 24449
subst 24434 24430 23986 24448 24450
spec 24187 24418 24188
subst 24429 24431 23987 24451 24452
subst 24429 23987 23961 23988 24453
refl 24425
law 24455
subst 24428 24424 23961 24454 24456
+ 24414 1
+ 51 24186
= 24458 24459
spec 8495 24147 8496
spec 24460 24418 24461
subst 24423 24425 23962 24457 24462
* 51 24412
* 298 24412
+ 24464 24465
* 51 24414
* 5921 24414
+ 24467 24468
= 24469 1
+ 24412 24465
+ 24414 24468
= 24472 24458
= 24468 1
+ 1 23955
+ 24412 24475
+ 5 23971
+ 24414 24477
= 24478 1
+ 24147 24475
+ 51 24480
+ 24151 24477
+ 51 24482
= 24483 298
= 24482 1
+ 23947 24475
+ 1 24486
+ 365 24477
+ 5 24488
= 24489 8
spec 24180 23955 24181
refl 24487
law 24492
subst 24490 24486 24156 24491 24493
spec 24187 24475 24188
subst 24485 24487 24417 24494 24495
refl 24481
law 24497
subst 24484 24480 24417 24496 24498
spec 24460 24475 24461
subst 24479 24481 24418 24499 24500
* 1 24412
+ 24464 24502
* 5 24414
+ 24467 24504
= 24505 1
+ 24412 24502
+ 24414 24504
= 24508 24458
= 24504 1
+ 52 24229
+ 8512 24231
= 24512 1
+ 1 24229
+ 5 24231
= 24515 8
refl 24514
law 24517
subst 24516 24229 23955 24238 24518
+ 1 24231
= 24512 24520
refl 24511
law 24522
subst 24521 52 1 8515 24523
subst 24513 24514 24475 24519 24524
spec 8521 24147 8523
subst 24510 24511 24475 24525 24526
refl 24507
law 24528
subst 24509 24502 24475 24527 24529
+ 1 24504
= 24505 24531
= 24467 1
+ 350 24270
+ 350 24272
= 24535 1
+ 51 24270
+ 51 24272
= 24538 298
refl 24537
law 24540
subst 24539 24270 24147 24299 24541
= 24535 24303
refl 24534
law 24544
subst 24543 350 51 8543 24545
subst 24536 24537 24412 24542 24546
spec 8550 24147 8556
subst 24533 24534 24412 24547 24548
refl 24503
law 24550
subst 24532 24464 24412 24549 24551
subst 24506 24507 24476 24530 24552
spec 5944 24412 6666
subst 24474 24503 24476 24553 24554
subst 24474 24476 24418 24501 24555
refl 24471
law 24557
subst 24473 24465 24418 24556 24558
+ 1 24468
= 24469 24560
refl 24466
law 24562
subst 24561 24464 24412 24549 24563
subst 24470 24471 24419 24559 24564
* 9511 1
+ 55 5942
= 24566 24567
spec 5945 298 5946
spec 24568 24412 24569
subst 24416 24466 24419 24565 24570
subst 24416 24419 23962 24463 24571
* 208 1
s 24573
* 9509 24574
* 9511 23952
= 24576 24566
= 23952 1
+ 24147 51
+ 24151 51
= 24580 1
+ 51 23947
+ 1 24582
spec 7827 23947 7829
+ 23947 51
+ 1 24585
+ 365 51
+ 5 24587
= 24588 8
= 374 24349
spec 15 23947 2668
spec 24590 51 24591
refl 24586
law 24593
subst 24589 24585 24582 24592 24594
spec 24187 51 24188
subst 24581 24586 24583 24595 24596
subst 24581 24583 24412 24584 24597
s 24147
= 1 24580
+ 24147 0
s 24601
+ 24151 0
s 24603
= 24604 208
add0 24147
law 24606
refl 24602
law 24608
subst 24605 24601 24147 24607 24609
addS 24147 0
law 24611
subst 24581 24602 24599 24610 24612
refl 24579
law 24614
subst 24600 24579 24599 24613 24615
= 23952 208
= 23951 1
* 298 1
* 5921 5
= 24620 1
+ 55 23947
+ 557 365
= 24623 24349
refl 24622
law 24625
subst 24624 55 1 21420 24626
spec 5944 1 6666
subst 24621 24622 24147 24627 24628
= 23951 64
refl 24573
law 24631
subst 24630 208 298 6691 24632
subst 24618 24619 24147 24629 24633
refl 24574
law 24635
subst 24617 24573 24147 24634 24636
subst 24578 24599 24579 24616 24637
subst 24578 24579 24412 24598 24638
refl 24575
law 24640
subst 24577 24574 24412 24639 24641
* 1 23952
= 23953 24643
* 9499 24574
refl 24645
law 24646
subst 24644 9499 9509 9588 24647
subst 23954 24575 24413 24642 24648
subst 23954 24413 23962 24572 24649
subst 23954 23962 23965 24411 24650
subst 23950 208 5 15728 24651
mp 23943 23944 24652
intro 24653
mp 23940 2668 24654
intro 24655
gen 24656
mp 211 15721 24657
intro 24658
dne 24659
intro 24660
gen 24661
mp 738 23934 24662
intro 24663
spec 213 1 2668
mp 207 24665 13904
intro 24666
gen 24667
mp 730 24664 24668
intro 24669
imp 717 89
all 24671
= 19565 17
imp 24673 89
all 24674
imp 24675 89
imp 24676 89
imp 993 24677
imp 24678 89
imp 24679 89
all 24680
imp 24681 89
spec 707 6737 2668
spec 24682 17 24683
imp 1001 89
all 24685
imp 24686 89
spec 24685 1 2668
imp 19572 1001
* 768 1
+ 24690 5
= 24691 591
imp 24692 89
all 24693
imp 24694 89
imp 24695 89
imp 17110 24696
imp 24697 89
imp 24698 17119
all 24699
= 710 901
imp 24701 89
all 24702
imp 24703 89
imp 24704 89
imp 581 24705
imp 24706 89
= 901 583
imp 24708 89
all 24709
imp 24710 89
imp 24711 89
imp 581 24712
imp 24713 89
imp 24707 24714
all 24715
all 24716
spec 721 127 2668
spec 24717 17 24718
spec 24700 5 24719
spec 24689 1 24720
mp 717 24721 2668
mp 590 24688 24722
intro 24723
mp 24687 2668 24724
intro 24725
gen 24726
mp 24672 24684 24727
intro 24728
dne 24729
gen 24730
gen 24731
gen 24732
mp 728 24670 24733
intro 24734
mp 716 2668 19711
intro 24736
dne 24737
mp 581 2668 24738
mp 714 2668 2668
intro 24740
intro 24741
mp 716 2668 24742
intro 24743
dne 24744
spec 847 1 2668
= 1 19724
subst 24747 710 142 2668 19732
subst 13620 710 583 19733 24748
mp 584 24746 24749
intro 24750
mp 849 2668 24751
intro 24752
gen 24753
mp 713 24745 24754
intro 24755
dne 24756
mp 587 24739 24757
intro 24758
intro 24759
gen 24760
gen 24761
gen 24762
gen 24763
mp 722 24735 24764
intro 24765
= 696 183
imp 24767 89
all 24768
imp 24769 89
imp 24770 89
imp 694 24771
imp 24772 89
imp 24773 89
all 24774
imp 24775 89
imp 706 24776
all 24777
= 15729 0
imp 24779 89
all 24780
imp 24781 89
imp 24782 89
imp 3032 24783
imp 24784 89
imp 24785 89
all 24786
imp 24787 89
ind 706
+ 58 0
= 24790 0
imp 24791 89
all 24792
imp 24793 89
imp 24794 89
imp 655 24795
imp 24796 89
spec 24786 0 2668
mp 655 2668 23230
* 208 0
+ 24800 0
= 24801 0
spec 24792 0 2668
* 6 0
+ 24804 0
= 24805 1
mul0 208
law 24807
add0 24800
law 24809
subst 24806 24800 0 24808 24810
mp 24802 24803 24811
intro 24812
mp 24794 24799 24813
intro 24814
mp 24797 24798 24815
intro 24816
mp 24788 24789 24817
+ 948 5
= 24819 394
imp 24820 89
all 24821
imp 24822 89
imp 24823 89
imp 12713 24824
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
mp 700 2668 2668
intro 24830
intro 24831
mp 702 2668 24832
intro 24833
dne 24834
+ 19764 5
= 24836 434
imp 24837 89
all 24838
imp 24839 89
imp 24840 89
imp 15755 24841
imp 24842 89
imp 24843 89
all 24844
imp 24845 89
= 6 394
imp 24847 89
= 9953 434
imp 24849 89
all 24850
imp 24851 89
+ 948 183
= 24853 394
imp 24854 89
all 24855
imp 24856 89
imp 24857 89
imp 24852 24858
imp 24859 89
spec 24844 6 2668
imp 5952 89
imp 24862 9978
imp 3060 24863
spec 225 6 2668
spec 24864 394 24865
mp 18916 24866 2668
mp 24848 24867 2668
mp 24852 2668 24868
+ 695 6
= 24870 183
spec 24855 1 2668
+ 945 183
= 24873 1
s 696
s 19754
= 24876 208
refl 24875
law 24878
subst 24877 696 17 2668 24879
addS 695 5
law 24881
subst 24874 24875 183 24880 24882
mp 24871 24872 24883
intro 24884
mp 24857 24869 24885
intro 24886
mp 24860 24861 24887
intro 24888
mp 24846 2668 24889
intro 24890
+ 948 0
= 24892 394
imp 24893 89
all 24894
imp 24895 89
imp 24896 89
imp 13568 24897
imp 24898 89
spec 24844 0 2668
spec 655 127 2668
mp 13568 2668 24901
* 394 208
+ 24903 0
= 24904 183
spec 24894 208 2668
+ 20178 0
= 24907 1
+ 695 394
= 20023 1
+ 64 1
+ 64 183
= 24911 24912
= 1 434
subst 5913 6 394 2668 5915
refl 394
law 24916
subst 24914 394 6 24915 24917
+ 58 6
refl 24919
law 24920
subst 24913 6 394 24918 24921
subst 24910 24870 183 24883 24922
mulS 394 1
law 24924
add0 24903
law 24926
subst 24908 24903 24909 24925 24927
subst 24908 24909 183 24923 24928
mp 24905 24906 24929
intro 24930
mp 24896 24902 24931
intro 24932
mp 24899 24900 24933
intro 24934
mp 24846 2668 24935
intro 24936
mp 24848 24891 24937
intro 24938
dne 24939
mp 24846 2668 24940
intro 24941
gen 24942
mp 699 24835 24943
intro 24944
dne 24945
intro 24946
mp 702 2668 19914
intro 24948
dne 24949
mp 694 24947 24950
mp 24829 2668 24951
intro 24952
gen 24953
mp 705 2668 24954
intro 24955
dne 24956
intro 24957
gen 24958
mp 24778 24818 24959
gen 24960
mp 708 24766 24961
intro 24962
= 8 394
imp 24964 89
all 24965
imp 24966 89
imp 24967 258
imp 302 24968
all 24969
imp 24970 680
imp 24971 89
imp 24972 89
imp 302 24973
imp 24974 89
imp 24975 89
all 24976
imp 24977 89
imp 688 24978
all 24979
imp 1444 258
imp 302 24981
all 24982
imp 24983 215
imp 24984 89
imp 24985 89
imp 302 24986
imp 24987 89
imp 24988 89
all 24989
imp 24990 89
ind 688
= 59 183
imp 24993 89
all 24994
imp 24995 89
imp 1444 24996
imp 302 24997
all 24998
imp 117 89
imp 24999 25000
imp 25001 89
imp 25002 89
imp 655 25003
imp 25004 89
spec 24989 208 2668
= 298 0
imp 25007 89
all 25008
imp 25009 89
spec 196 0 2668
spec 3271 1 3272
spec 3270 0 25012
mp 302 25013 2668
mp 1444 25014 2668
mp 25010 25011 25015
intro 25016
dne 25017
intro 25018
intro 25019
gen 25020
mp 24999 2668 25021
mp 117 25022 10086
intro 25023
mp 25002 24799 25024
intro 25025
mp 25005 25006 25026
intro 25027
mp 24991 24992 25028
= 8 434
imp 25030 89
all 25031
imp 25032 89
imp 25033 258
imp 302 25034
all 25035
imp 1012 89
imp 25036 25037
imp 25038 89
imp 25039 89
imp 302 25040
imp 25041 89
imp 25042 89
all 25043
imp 25044 89
* 5 183
= 298 25046
imp 25047 89
all 25048
imp 25049 89
* 17 394
= 59 25051
imp 25052 89
all 25053
imp 25054 89
imp 24967 25055
imp 302 25056
all 25057
= 128 25046
imp 25059 89
all 25060
imp 25061 89
imp 25062 89
imp 25058 25063
imp 25064 89
imp 25065 89
imp 25050 25066
imp 25067 89
spec 25043 24389 2668
spec 663 1 2668
spec 662 6 25070
mp 302 25071 2668
spec 655 5 2668
mp 13923 25072 25073
mp 25050 2668 25074
imp 5913 89
spec 11947 183 11949
imp 754 510
imp 302 25078
spec 25079 1 2668
mp 302 25080 2668
spec 246 17 12714
spec 224 183 22611
mp 24967 25083 2668
mp 25076 25084 2668
mp 694 25082 25085
mp 676 25081 25086
mp 258 25077 25087
mp 25055 2668 25088
intro 25089
= 64 25046
spec 25053 5 2668
= 4064 25051
subst 261 1 183 2668 4960
* 1 394
= 695 25095
spec 66 183 2668
spec 25096 5 25097
subst 25093 183 1 25094 25098
mp 25091 25092 25099
intro 25100
mp 25055 2668 25101
intro 25102
mp 25076 25090 25103
intro 25104
dne 25105
intro 25106
intro 25107
gen 25108
mp 25058 2668 25109
= 8 25046
imp 25111 89
all 25112
imp 25113 89
spec 18726 1 18727
spec 20406 24389 25115
mp 136 25116 2668
spec 308 1 2668
spec 307 6 25118
mp 13923 25119 25073
mp 25114 25117 25120
mp 25062 25110 25121
intro 25122
mp 25065 25075 25123
intro 25124
mp 25068 25069 25125
intro 25126
intro 25127
mp 136 2668 2668
intro 25129
intro 25130
mp 681 2668 25131
intro 25132
dne 25133
mp 136 25128 25134
intro 25135
mp 679 2668 2668
intro 25137
intro 25138
mp 681 2668 25139
intro 25140
dne 25141
mp 679 25136 25142
intro 25143
mp 682 2668 2668
intro 25145
intro 25146
mp 684 2668 25147
intro 25148
dne 25149
mp 682 25144 25150
intro 25151
mp 684 2668 18882
intro 25153
dne 25154
mp 302 25152 25155
intro 25156
mp 685 25157 2668
mp 25045 2668 25158
intro 25159
gen 25160
mp 687 2668 25161
intro 25162
dne 25163
intro 25164
gen 25165
mp 24980 25029 25166
gen 25167
mp 690 24963 25168
intro 25169
= 1592 739
imp 25171 89
all 25172
imp 25173 89
* 127 64
= 25175 69
spec 25172 64 2668
* 142 3455
= 25178 1
* 330 5
* 1590 17
= 25181 4064
refl 25180
law 25183
subst 25182 330 17 2668 25184
= 1 25181
spec 12525 5 12526
subst 25186 25180 25175 25187 25184
subst 25179 25180 69 25185 25188
mp 25176 25177 25189
intro 25190
mp 25174 2668 25191
intro 25192
gen 25193
mp 333 2668 25194
intro 25195
dne 25196
intro 25197
gen 25198
gen 25199
gen 25200
mp 672 25170 25201
intro 25202
+ 350 1
= 25204 69
imp 25205 89
all 25206
imp 25207 89
= 25204 5
imp 25209 89
all 25210
imp 25211 89
imp 25212 302
imp 354 25213
spec 3271 350 3272
spec 25214 59 25215
= 51 350
imp 11242 302
spec 125 51 2668
spec 25218 350 25219
= 1 350
refl 350
law 25222
subst 25221 350 51 8543 25223
mp 25217 25220 25224
mp 354 25216 25225
= 25204 163
imp 25227 89
all 25228
imp 25229 89
imp 302 25230
imp 876 25231
= 20466 1590
imp 25233 89
all 25234
imp 25235 89
imp 123 25236
imp 750 25237
all 25238
spec 20481 5 20482
spec 25239 51 25240
spec 25232 1 25241
mp 443 25242 2668
mp 302 25243 2668
mp 25208 25226 25244
intro 25245
intro 25246
gen 25247
gen 25248
mp 664 25203 25249
intro 25250
gen 13929
mp 656 25251 25252
intro 25253
= 0 564
imp 25255 89
all 25256
imp 25257 89
imp 25258 89
imp 562 25259
imp 25260 89
= 0 609
imp 25262 89
all 25263
imp 25264 89
imp 25265 89
imp 607 25266
imp 25267 89
imp 2071 25268
imp 2071 89
= 0 623
imp 25271 89
all 25272
imp 25273 89
imp 25274 89
imp 622 25275
imp 25276 89
imp 25270 25277
imp 25278 89
imp 25269 25279
imp 25280 89
imp 18944 25281
imp 575 25282
all 25283
all 25284
imp 25261 89
imp 25285 25286
imp 25287 89
imp 25288 89
imp 25261 25289
imp 25290 89
imp 25291 89
all 25292
imp 25293 89
spec 648 0 2668
* 51 0
s 25296
= 298 25297
imp 25298 89
all 25299
imp 25300 89
* 1 25297
+ 25302 0
= 0 25303
imp 25304 89
all 25305
imp 25306 89
imp 25307 89
imp 25301 25308
imp 25309 89
* 183 0
s 25311
= 7 25312
imp 25313 89
all 25314
imp 25315 89
* 1 25312
+ 25317 5
= 0 25318
imp 25319 89
all 25320
imp 25321 89
imp 25322 89
imp 25316 25323
imp 25324 89
* 601 0
s 25326
= 600 25327
imp 25328 89
all 25329
imp 25330 89
* 1 25327
+ 25332 6
= 0 25333
imp 25334 89
all 25335
imp 25336 89
imp 25337 89
imp 25331 25338
imp 25339 89
imp 1163 25340
= 7 25327
imp 25342 89
all 25343
imp 25344 89
+ 25332 5
= 0 25346
imp 25347 89
all 25348
imp 25349 89
imp 25350 89
imp 25345 25351
imp 25352 89
imp 1164 25353
imp 25354 89
imp 25341 25355
imp 25356 89
imp 25325 25357
imp 575 25358
all 25359
all 25360
imp 25310 89
imp 25361 25362
imp 25363 89
imp 25364 89
imp 25310 25365
imp 25366 89
spec 25292 0 2668
+ 51 0
= 25369 25297
spec 25299 0 2668
= 25369 1
= 1 25297
= 25297 208
mul0 51
law 25375
refl 25297
law 25377
subst 25374 25296 0 25376 25378
subst 25373 25297 51 25379 25378
add0 51
law 25381
subst 25372 51 25297 25380 25382
mp 25370 25371 25383
intro 25384
mp 25301 2668 25385
* 0 25297
+ 25387 0
= 0 25388
spec 25305 0 2668
= 1 25388
= 25388 1
+ 0 0
add0 0
law 25394
= 25388 6677
= 25387 1
* 0 51
spec 49 51 2668
= 25387 48
refl 25387
law 25401
subst 25400 25297 51 25379 25402
subst 25397 25398 0 25399 25403
refl 25388
law 25405
subst 25396 25387 0 25404 25406
subst 25392 25393 0 25395 25407
subst 25391 25388 0 25408 25406
mp 25389 25390 25409
intro 25410
mp 25307 25386 25411
intro 25412
mp 25310 2668 25413
mp 25361 2668 18972
mp 25310 25415 25413
intro 25416
mp 25364 25414 25417
intro 25418
mp 25367 25368 25419
intro 25420
mp 25294 25295 25421
intro 25422
gen 25423
mp 651 25254 25424
intro 25425
+ 558 1
= 25427 69
imp 25428 89
all 25429
imp 25430 89
= 7 558
imp 25432 89
all 25433
imp 25434 89
= 184 16381
imp 25436 89
all 25437
imp 25438 89
+ 16381 1
= 25440 5
imp 25441 89
all 25442
imp 25443 89
imp 25444 201
imp 25439 25445
s 55
spec 3063 25447 3064
spec 25446 59 25448
= 208 25447
spec 8989 25447 8990
= 1 558
= 558 1
= 558 208
refl 25447
law 25455
subst 25454 55 1 21420 25456
subst 25453 208 6672 6690 25457
subst 25453 6672 298 6674 25458
subst 25452 25447 298 25459 25456
subst 6671 298 25447 25460 6691
mp 25450 25451 25461
mp 25435 25449 25462
= 1457 69
imp 25464 89
all 25465
imp 25466 89
= 25440 739
imp 25468 89
all 25469
imp 25470 89
= 1655 5
imp 25472 89
all 25473
imp 25474 89
imp 25475 25444
imp 25471 25476
+ 16868 1
= 25478 17
imp 25479 89
all 25480
imp 25481 89
= 25478 5
imp 25483 89
all 25484
imp 25485 89
imp 123 25486
imp 25482 25487
all 25488
spec 140 25447 2668
spec 25489 59 25490
spec 25477 59 25491
= 25440 163
imp 25493 89
all 25494
imp 25495 89
imp 123 25496
imp 443 25497
imp 1903 25498
= 25440 1590
imp 25500 89
all 25501
imp 25502 89
imp 123 25503
imp 443 25504
imp 2501 25505
all 25506
all 25499
all 25508
spec 455 51 2668
spec 25509 5 25510
spec 25507 1 25511
spec 25499 1 25512
mp 428 2668 2668
intro 25514
intro 25515
mp 520 2668 25516
intro 25517
dne 25518
mp 428 25513 25519
mp 302 25520 13842
mp 107 25521 22384
mp 25431 25492 25522
= 59 59
= 69 1
imp 25525 25475
spec 125 59 2668
spec 25526 59 25527
mp 25524 25528 4919
mp 25467 25523 25529
mp 25431 25463 25530
intro 25531
intro 25532
gen 25533
gen 25534
mp 556 25426 25535
intro 25536
imp 317 547
all 25538
all 25539
imp 3032 547
spec 25539 208 2668
spec 25541 1 25542
mp 3028 25543 3036
gen 25544
intro 25545
all 25541
imp 25539 25547
all 25548
imp 3046 547
all 25550
ind 25539
mp 25551 25552 3074
spec 328 1 2668
imp 11243 254
imp 302 25555
spec 225 51 2668
spec 25556 1 25557
mp 302 25558 13842
refl 51
law 25560
subst 259 51 1 2668 25561
mp 259 2668 25562
intro 25563
mp 11243 25559 25564
mp 254 25554 25565
mp 268 25566 2668
imp 267 511
imp 25568 89
imp 25569 89
all 25570
imp 25571 89
imp 806 547
spec 25573 1 2668
mp 317 25574 2668
spec 11244 1 11245
mp 254 25576 2668
mp 11242 25577 4961
intro 25578
mp 260 25575 25579
imp 880 89
imp 267 25581
imp 25582 89
imp 25583 89
all 25584
imp 25585 89
spec 25584 1 2668
imp 338 291
imp 11853 25588
spec 341 5 15851
spec 25589 17 25590
mp 258 25591 2668
mp 11853 25592 2668
mp 510 4942 25593
intro 25594
mp 25569 25587 25595
intro 25596
intro 25597
mp 258 25598 4939
intro 25599
mp 267 25600 4947
intro 25601
mp 543 25602 2668
mp 25586 2668 25603
intro 25604
gen 25605
mp 545 25580 25606
intro 25607
dne 25608
intro 25609
mp 317 2668 2668
intro 25611
intro 25612
mp 319 2668 25613
intro 25614
dne 25615
mp 317 25610 25616
intro 25617
mp 254 2668 2668
intro 25619
intro 25620
mp 319 2668 25621
intro 25622
dne 25623
mp 254 25618 25624
intro 25625
mp 320 2668 2668
intro 25627
intro 25628
mp 322 2668 25629
intro 25630
dne 25631
mp 320 25626 25632
intro 25633
mp 322 2668 4936
intro 25635
dne 25636
mp 258 25634 25637
intro 25638
mp 323 25639 2668
mp 25572 2668 25640
intro 25641
gen 25642
mp 325 25567 25643
intro 25644
dne 25645
mp 546 2668 25646
intro 25647
imp 92 89
imp 267 25649
imp 25650 89
spec 544 1 2668
mp 92 4942 15821
intro 25653
mp 25651 25652 25654
intro 25655
mp 546 2668 25656
intro 25657
mp 268 25648 25658
intro 25659
dne 25660
mp 546 2668 25661
intro 25662
* 249 1
= 25664 5
imp 25665 89
all 25666
imp 25667 89
imp 25668 89
imp 541 25669
imp 25670 89
spec 544 249 2668
mp 541 2668 2668
spec 102 249 2668
subst 25668 0 1 5127 25674
mp 25668 25673 25675
intro 25676
mp 25671 25672 25677
intro 25678
mp 546 2668 25679
intro 25680
mp 207 25663 25681
intro 25682
dne 25683
intro 25684
intro 25685
imp 1654 547
spec 25687 1 2668
mp 806 25688 5161
intro 25689
gen 25690
mp 25539 25686 25691
intro 25692
gen 25693
intro 25694
gen 25695
mp 25549 25553 25696
mp 25540 25546 25697
mp 548 25537 25698
intro 25699
= 8 51
imp 25701 89
all 25702
imp 25703 89
imp 534 89
imp 25704 25705
imp 254 25706
all 25707
s 249
+ 25709 1
* 249 249
= 25710 25711
imp 25712 89
all 25713
imp 25714 89
= 25710 368
imp 25716 89
all 25717
imp 25718 89
imp 219 25705
imp 254 25720
all 25721
imp 25722 541
imp 25719 25723
imp 530 25724
spec 525 249 2668
spec 25725 51 25726
+ 249 0
= 25728 249
spec 528 0 2668
= 25728 1
+ 51 51
= 1 25732
= 25732 1
s 25369
= 25735 208
refl 25735
law 25737
subst 25736 25369 51 25382 25738
addS 51 0
law 25740
subst 25734 25735 249 25739 25741
refl 25732
law 25743
subst 25733 25732 249 25742 25744
refl 249
law 25746
subst 535 249 25732 25745 25747
+ 25732 0
add0 25732
law 25750
= 25728 6677
refl 25728
law 25753
subst 25752 249 25732 25745 25754
subst 25731 25749 25732 25751 25755
subst 25731 25732 249 25748 25756
mp 25729 25730 25757
intro 25758
mp 530 25727 25759
+ 25709 51
= 25761 25711
spec 25713 51 2668
= 25761 1
+ 51 25732
+ 51 25765
= 1 25711
= 25711 1
* 25732 25732
= 25769 1
+ 25732 25732
+ 25732 1
= 25772 9509
spec 8495 51 8496
spec 25773 25732 25774
* 51 25732
+ 25776 25776
= 25777 1
+ 25732 25776
= 25779 25772
= 25776 1
+ 350 350
= 25782 1
+ 51 350
= 25784 298
refl 25784
law 25786
subst 25785 350 51 8543 25787
+ 1 350
= 25782 25789
refl 25782
law 25791
subst 25790 350 51 8543 25792
subst 25783 25784 25732 25788 25793
spec 8550 51 8556
subst 25781 25782 25732 25794 25795
refl 25779
law 25797
subst 25780 25776 25732 25796 25798
+ 1 25776
= 25777 25800
refl 25777
law 25802
subst 25801 25776 25732 25796 25803
subst 25778 25779 25771 25799 25804
* 25732 1
+ 55 55
= 25806 25807
spec 5945 51 5946
spec 25808 25732 25809
subst 25770 25777 25771 25805 25810
subst 25770 25771 25766 25775 25811
* 25732 249
= 25813 25806
refl 25813
law 25815
subst 25814 249 25732 25745 25816
* 1 249
= 25711 25818
refl 25711
law 25820
subst 25819 249 25732 25745 25821
subst 25768 25813 25769 25817 25822
subst 25768 25769 25766 25812 25823
subst 25767 25711 25766 25824 25821
+ 25765 51
= 25826 1
+ 25732 51
+ 51 25828
= 25829 298
spec 25773 51 25774
refl 25829
law 25832
subst 25830 25828 25765 25831 25833
+ 25765 1
+ 51 25772
= 25835 25836
spec 8495 25732 8496
spec 25837 51 25838
subst 25827 25829 25766 25834 25839
= 25761 6672
= 25709 1
s 25732
= 1 25828
= 25828 1
s 25749
= 25846 208
refl 25846
law 25848
subst 25847 25749 25732 25751 25849
addS 25732 0
law 25851
subst 25845 25846 25843 25850 25852
refl 25828
law 25854
subst 25844 25828 25843 25853 25855
= 25709 208
refl 25709
law 25858
subst 25857 249 25732 25745 25859
subst 25842 25843 25828 25856 25860
subst 25842 25828 25765 25831 25861
refl 25761
law 25863
subst 25841 25709 25765 25862 25864
subst 25764 25826 25766 25840 25865
subst 25764 25766 25711 25825 25866
mp 25762 25763 25867
intro 25868
mp 25715 25760 25869
= 250 51
imp 25871 89
all 25872
imp 25873 89
spec 196 51 2668
imp 123 254
imp 428 25876
all 25877
spec 140 249 2668
spec 25878 1 25879
spec 25877 51 25880
mp 254 25881 2668
mp 25704 25882 2668
mp 25874 25875 25883
intro 25884
intro 25885
intro 25886
gen 25887
mp 25708 25870 25888
mp 541 25700 25889
intro 25890
= 374 142
imp 25892 89
all 25893
imp 25894 89
= 435 368
imp 25896 89
all 25897
imp 25898 89
imp 25899 89
imp 25895 25900
imp 25901 89
imp 25902 123
all 25903
imp 25904 511
imp 254 25905
all 25906
imp 25907 89
imp 428 25908
imp 25909 89
imp 521 25910
imp 25910 521
imp 25912 89
imp 25911 25913
spec 505 5 2668
mp 25912 2668 2668
intro 25916
intro 25917
mp 25914 25915 25918
intro 25919
dne 25920
imp 676 25581
imp 254 25922
spec 25923 1 2668
mp 254 25924 2668
imp 3060 89
imp 25926 676
spec 363 5 2668
spec 25927 1 25928
imp 25902 89
all 25930
spec 416 17 2668
= 435 142
imp 25933 89
all 25934
imp 25935 89
spec 196 127 2668
* 394 394
+ 25938 1
= 25939 142
imp 25940 89
all 25941
imp 25942 89
= 435 25938
imp 25944 89
all 25945
imp 25946 89
* 434 434
= 2727 25948
imp 25949 89
all 25950
imp 25951 89
+ 25948 1
= 25953 5
imp 25954 89
all 25955
imp 25956 89
imp 25957 13800
imp 25952 25958
= 2775 17
imp 25960 89
all 25961
imp 25962 89
= 2775 5
imp 25964 89
all 25965
imp 25966 89
imp 123 25967
imp 25963 25968
all 25969
* 183 183
spec 140 394 2668
spec 25970 25971 25972
spec 25959 127 25973
mp 25947 25974 2668
= 25939 365
imp 25976 89
all 25977
imp 25978 89
= 25953 470
imp 25980 89
all 25981
imp 25982 89
= 471 5
imp 25984 89
all 25985
imp 25986 89
imp 25987 25957
imp 25983 25988
* 940 940
+ 25990 1
= 25991 17
imp 25992 89
all 25993
imp 25994 89
= 25991 5
imp 25996 89
all 25997
imp 25998 89
imp 123 25999
imp 25995 26000
all 26001
spec 140 25971 2668
spec 26002 23947 26003
spec 25989 127 26004
= 25953 69
imp 26006 89
all 26007
imp 26008 89
imp 13572 26009
imp 16539 26010
= 2727 127
imp 26012 89
all 26013
imp 26014 89
= 20064 163
imp 26016 89
all 26017
imp 26018 89
imp 123 26019
imp 26015 26020
all 26021
= 2775 127
imp 26023 89
all 26024
imp 26025 89
= 20133 163
imp 26027 89
all 26028
imp 26029 89
imp 123 26030
imp 26026 26031
all 26032
all 26033
spec 172 183 2668
spec 26034 1 26035
spec 26022 183 26036
spec 26011 1 26037
imp 136 13572
imp 439 26039
= 2727 17
imp 26041 89
all 26042
imp 26043 89
imp 123 13800
imp 26044 26045
all 26046
spec 140 183 2668
spec 26047 5 26048
spec 26040 1 26049
mp 3056 26050 2668
= 374 755
imp 26052 89
all 26053
imp 26054 89
= 2727 368
imp 26056 89
all 26057
imp 26058 89
imp 26059 89
imp 26055 26060
imp 26061 89
imp 26062 136
spec 26063 1 2668
mp 25902 26064 2668
mp 123 26051 26065
mp 3060 26038 26066
mp 3060 26067 26066
mp 25979 26005 26068
mp 25895 2668 2668
intro 26070
intro 26071
mp 25901 2668 26072
intro 26073
dne 26074
mp 25895 26069 26075
mp 25943 25975 26076
mp 25936 25937 26077
mp 89 2668 26078
intro 26079
gen 26080
mp 25931 25932 26081
intro 26082
dne 26083
intro 26084
mp 361 25929 26085
mp 219 25925 26086
mp 510 26087 2668
intro 26088
intro 26089
intro 26090
gen 26091
mp 25907 25514 26092
intro 26093
mp 25910 25921 26094
intro 26095
intro 26096
intro 26097
gen 26098
gen 26099
mp 526 25891 26100
intro 26101
mp 266 2668 25621
intro 26103
dne 26104
mp 254 2668 26105
imp 487 89
all 26107
spec 416 5 2668
imp 3060 268
imp 1903 26110
imp 338 26111
spec 432 5 2668
spec 26112 17 26113
mp 11853 26114 2668
mp 428 26115 2668
imp 201 3060
imp 13628 26117
spec 16542 208 16543
spec 26118 17 26119
spec 20392 1 20393
imp 25902 136
spec 26122 1 2668
mp 487 26123 2668
mp 123 26121 26124
mp 188 26120 26125
imp 25902 1654
spec 468 17 2668
mp 1903 26128 8337
spec 26127 1 26129
mp 487 26130 2668
mp 806 26126 26131
mp 1116 26116 26132
mp 1909 26133 2668
mp 89 2668 26134
intro 26135
gen 26136
mp 26108 26109 26137
intro 26138
dne 26139
intro 26140
intro 26141
intro 26142
gen 26143
mp 497 26106 26144
intro 26145
intro 26146
mp 501 2668 26147
mp 254 25554 2668
mp 268 26149 2668
imp 26062 123
all 26151
imp 26152 25581
imp 254 26153
spec 26154 1 2668
mp 1903 8331 2668
mp 876 8329 26156
mp 8328 26157 8342
intro 26158
mp 1790 4924 26159
mp 206 26160 13839
intro 26161
mp 3255 13838 26162
mp 302 25558 26163
imp 3060 1703
spec 204 5 2668
spec 26165 17 26166
mp 1116 26167 2668
subst 12652 51 1 4961 20944
subst 4917 59 5 26169 4919
subst 1702 59 17 2668 26170
mp 1740 26168 26171
intro 26172
mp 259 26173 25562
intro 26174
mp 11243 26164 26175
mp 254 26155 26176
= 471 142
imp 26178 89
all 26179
imp 26180 89
+ 21489 1
= 26182 755
imp 26183 89
all 26184
imp 26185 89
imp 26186 26063
= 471 591
imp 26188 89
all 26189
imp 26190 89
= 374 591
imp 26192 89
all 26193
imp 26194 89
= 2775 368
imp 26196 89
all 26197
imp 26198 89
imp 26199 89
imp 26195 26200
imp 26201 89
imp 26202 123
imp 26191 26203
all 26204
spec 491 127 2668
spec 26205 5 26206
spec 26187 1 26207
all 1657
imp 26209 89
= 471 739
imp 26211 89
all 26212
imp 26213 89
= 26182 1686
imp 26215 89
all 26216
imp 26217 89
= 13261 5
imp 26219 89
all 26220
imp 26221 89
= 26182 5
imp 26223 89
all 26224
imp 26225 89
imp 26222 26226
imp 26218 26227
+ 21510 1
= 26229 17
imp 26230 89
all 26231
imp 26232 89
= 26229 5
imp 26234 89
all 26235
imp 26236 89
imp 123 26237
imp 26233 26238
all 26239
spec 140 365 2668
spec 26240 69 26241
spec 26228 127 26242
= 26182 1590
imp 26244 89
all 26245
imp 26246 89
imp 136 26247
imp 23235 26248
= 143 755
imp 26250 89
all 26251
imp 26252 89
= 162 1557
imp 26254 89
all 26255
imp 26256 89
imp 123 26257
imp 26253 26258
all 26259
= 13166 163
imp 26261 89
all 26262
imp 26263 89
imp 123 26264
imp 13615 26265
all 26266
all 26267
spec 172 5 2668
spec 26268 17 26269
spec 26260 5 26270
spec 26249 5 26271
imp 132 89
imp 25037 754
spec 221 17 2668
spec 26274 5 26275
mp 26273 26276 2668
mp 766 26272 26277
mp 12594 26278 12620
mp 26214 26243 26279
= 69 127
imp 13312 26222
spec 125 69 2668
spec 26282 127 26283
mp 26281 26284 2668
mp 26210 26280 26285
mp 26181 26208 26286
mp 25902 26287 2668
intro 26288
gen 26289
mp 25904 26177 26290
mp 510 26291 4923
mp 89 2668 26292
intro 26293
all 26122
spec 26154 5 2668
mp 428 26296 2668
= 26182 142
imp 26298 89
all 26299
imp 26300 89
= 26229 755
imp 26302 89
all 26303
imp 26304 89
imp 26062 1012
imp 26305 26306
spec 26205 17 26206
spec 26307 1 26308
= 26182 739
imp 26310 89
all 26311
imp 26312 89
= 26229 1686
imp 26314 89
all 26315
imp 26316 89
imp 26222 26237
imp 26317 26318
+ 21579 1
= 26320 17
imp 26321 89
all 26322
imp 26323 89
= 26320 5
imp 26325 89
all 26326
imp 26327 89
imp 123 26328
imp 26324 26329
all 26330
spec 140 470 2668
spec 26331 69 26332
spec 26319 127 26333
= 26229 1590
imp 26335 89
all 26336
imp 26337 89
imp 1012 26338
imp 20455 26339
= 13166 1557
imp 26341 89
all 26342
imp 26343 89
imp 123 26344
imp 15444 26345
all 26346
= 7495 127
imp 26348 89
all 26349
imp 26350 89
= 15389 163
imp 26352 89
all 26353
imp 26354 89
imp 123 26355
imp 26351 26356
all 26357
all 26358
spec 172 17 2668
spec 26359 17 26360
spec 26347 17 26361
spec 26340 5 26362
mp 12598 26363 22492
mp 132 26364 2668
mp 26313 26334 26365
mp 26210 26366 26285
mp 26301 26309 26367
mp 25902 26368 2668
intro 26369
gen 26370
mp 26295 26297 26371
mp 11853 26372 2668
mp 89 2668 26373
intro 26374
mp 215 26294 26375
intro 26376
dne 26377
mp 89 2668 26378
intro 26379
gen 26380
mp 257 2668 26381
intro 26382
dne 26383
intro 26384
mp 317 26385 25616
intro 26386
mp 254 26387 25624
intro 26388
mp 320 26389 25632
intro 26390
mp 258 26391 25637
intro 26392
mp 323 26393 2668
mp 89 2668 26394
intro 26395
gen 26396
mp 325 26150 26397
intro 26398
dne 26399
intro 26400
dne 26401
intro 26402
mp 497 2668 2668
intro 26404
intro 26405
mp 499 2668 26406
intro 26407
dne 26408
mp 497 26403 26409
intro 26410
mp 499 2668 25621
intro 26412
dne 26413
mp 254 26411 26414
intro 26415
mp 500 26416 2668
intro 26417
mp 502 26148 26418
intro 26419
gen 26420
mp 506 26102 26421
intro 26422
spec 363 1 2668
spec 362 5 26424
= 480 127
imp 26426 89
all 26427
imp 26428 89
spec 196 17 2668
+ 368 1
= 26431 127
imp 26432 89
all 26433
imp 26434 89
= 435 25971
imp 26436 89
all 26437
imp 26438 89
+ 25971 1
= 26440 5
imp 26441 89
all 26442
imp 26443 89
imp 26444 13572
imp 26439 26445
spec 26047 23963 26048
spec 26446 17 26447
mp 484 2668 2668
intro 26449
intro 26450
mp 486 2668 26451
intro 26452
dne 26453
mp 484 26448 26454
= 26431 470
imp 26456 89
all 26457
imp 26458 89
= 26440 21489
imp 26460 89
all 26461
imp 26462 89
imp 26226 26444
imp 26463 26464
= 25939 17
imp 26466 89
all 26467
imp 26468 89
= 25939 5
imp 26470 89
all 26471
imp 26472 89
imp 123 26473
imp 26469 26474
all 26475
spec 140 23963 2668
spec 26476 365 26477
spec 26465 17 26478
= 26440 163
imp 26480 89
all 26481
imp 26482 89
imp 201 26483
imp 1116 26484
+ 23457 1
= 26486 1590
imp 26487 89
all 26488
imp 26489 89
imp 123 26490
imp 18397 26491
all 26492
+ 23302 1
= 26494 163
imp 26495 89
all 26496
imp 26497 89
imp 123 26498
imp 439 26499
all 26500
all 26501
spec 172 208 2668
spec 26502 5 26503
spec 26493 208 26504
spec 26485 5 26505
mp 317 26506 2668
mp 317 26507 2668
mp 26459 26479 26508
mp 475 26509 2668
mp 26435 26455 26510
mp 26429 26430 26511
intro 26512
mp 318 26425 26513
intro 26514
intro 26515
gen 26516
gen 26517
gen 26518
mp 492 26423 26519
intro 26520
imp 487 806
imp 1903 26522
spec 465 5 2668
spec 26523 1 26524
mp 428 26525 2668
mp 393 26526 2668
intro 26527
gen 26528
intro 26529
gen 26530
mp 469 26521 26531
intro 26532
imp 680 806
spec 359 5 2668
spec 26534 1 26535
= 471 17
imp 26537 89
all 26538
imp 26539 89
= 184 470
imp 26541 89
all 26542
imp 26543 89
= 480 21489
imp 26545 89
all 26546
imp 26547 89
imp 26226 3060
imp 26548 26549
spec 16542 365 16543
spec 26550 5 26551
spec 461 5 2668
mp 428 26553 2668
mp 26544 26552 26554
= 471 365
imp 26556 89
all 26557
imp 26558 89
= 26182 470
imp 26560 89
all 26561
imp 26562 89
imp 25987 26226
imp 26563 26564
spec 26240 23947 26241
spec 26565 5 26566
= 26182 69
imp 26568 89
all 26569
imp 26570 89
imp 136 26571
imp 132 26572
spec 26268 1 26269
spec 170 5 26574
spec 26573 1 26575
mp 123 26576 2668
mp 123 26577 2668
mp 26559 26567 26578
mp 386 2668 2668
intro 26580
intro 26581
mp 392 2668 26582
intro 26583
dne 26584
mp 386 26579 26585
mp 26540 26555 26586
mp 18953 18954 26587
intro 26588
mp 215 26536 26589
intro 26590
intro 26591
gen 26592
gen 26593
mp 466 26533 26594
intro 26595
= 25427 365
imp 26597 89
all 26598
imp 26599 89
spec 25446 23947 25448
mp 25435 26601 25462
= 25440 470
imp 26603 89
all 26604
imp 26605 89
imp 25987 25444
imp 26606 26607
spec 25489 23947 25490
spec 26608 23947 26609
= 25440 69
imp 26611 89
all 26612
imp 26613 89
imp 123 26614
imp 443 26615
imp 428 26616
spec 25509 1 25510
spec 25508 1 26618
spec 26617 1 26619
mp 254 26620 2668
spec 3268 1 3273
mp 3266 26622 3275
mp 254 26623 2668
mp 302 26621 26624
mp 107 26625 22384
mp 26600 26610 26626
= 23947 23947
= 365 1
imp 26629 25987
spec 125 23947 2668
spec 26630 23947 26631
refl 23947
law 26633
mp 26628 26632 26634
mp 378 26627 26635
mp 26600 26602 26636
intro 26637
gen 26638
mp 462 26596 26639
intro 26640
= 445 23302
imp 26642 89
all 26643
imp 26644 89
s 4673
+ 26646 1
= 26647 18582
imp 26648 89
all 26649
imp 26650 89
+ 18582 1
= 26652 5
imp 26653 89
all 26654
imp 26655 89
= 26647 5
imp 26657 89
all 26658
imp 26659 89
imp 26656 26660
imp 26651 26661
= 6055 17
imp 26663 89
all 26664
imp 26665 89
= 6055 5
imp 26667 89
all 26668
imp 26669 89
imp 123 26670
imp 26666 26671
all 26672
spec 140 9185 2668
spec 26673 2968 26674
spec 26662 70 26675
+ 161 51
+ 26677 1
= 26678 23302
imp 26679 89
all 26680
imp 26681 89
= 445 26677
imp 26683 89
all 26684
imp 26685 89
+ 4673 51
= 26647 26687
imp 26688 89
all 26689
imp 26690 89
+ 26687 1
= 26692 5
imp 26693 89
all 26694
imp 26695 89
imp 26696 26660
imp 26691 26697
spec 26673 9188 26674
spec 26698 2968 26699
= 9185 9188
= 444 1
imp 26702 26660
spec 125 9185 2668
spec 26703 9188 26704
= 1 26677
= 26677 1
= 26677 6672
refl 9188
law 26709
subst 26708 163 6648 9596 26710
subst 26707 9206 9614 9621 26711
subst 26706 9188 9614 26712 26710
s 6648
= 1 9618
= 9618 1
+ 1818 0
s 26717
= 26718 208
add0 6648
law 26720
refl 9212
law 26722
subst 26719 9211 6648 26721 26723
addS 6648 0
law 26725
subst 26716 9212 26714 26724 26726
refl 9206
law 26728
subst 26715 9206 26714 26727 26729
= 444 208
refl 9185
law 26732
subst 26731 163 6648 9596 26733
subst 26702 26714 9206 26730 26734
subst 26702 9206 9614 9621 26735
subst 26702 9614 9188 26713 26736
mp 26701 26705 26737
mp 26686 26700 26738
+ 161 17
+ 26740 1
= 26741 23302
imp 26742 89
all 26743
imp 26744 89
= 26678 26740
imp 26746 89
all 26747
imp 26748 89
+ 4673 127
= 26692 26750
imp 26751 89
all 26752
imp 26753 89
+ 26750 1
= 26755 5
imp 26756 89
all 26757
imp 26758 89
imp 26759 26696
imp 26754 26760
+ 3975 51
+ 26762 1
= 26763 17
imp 26764 89
all 26765
imp 26766 89
= 26763 5
imp 26768 89
all 26769
imp 26770 89
imp 123 26771
imp 26767 26772
all 26773
+ 163 5
spec 140 9188 2668
spec 26774 26775 26776
spec 26761 2968 26777
= 162 161
imp 26779 89
all 26780
imp 26781 89
+ 4673 1
= 26783 4673
imp 26784 89
all 26785
imp 26786 89
+ 4673 5
= 26692 26788
imp 26789 89
all 26790
imp 26791 89
imp 302 26792
imp 26787 26793
+ 3975 1
= 26795 3975
imp 26796 89
all 26797
imp 26798 89
+ 3975 17
+ 26800 1
= 26801 10019
imp 26802 89
all 26803
imp 26804 89
imp 123 26805
imp 26799 26806
all 26807
+ 1934 1
= 26809 127
imp 26810 89
all 26811
imp 26812 89
+ 1934 17
+ 26814 1
= 26815 150
imp 26816 89
all 26817
imp 26818 89
imp 123 26819
imp 26813 26820
all 26821
all 26822
spec 159 163 2668
spec 26823 163 26824
spec 26808 51 26825
spec 26794 5 26826
spec 107 163 2668
mp 26782 26827 26828
mp 443 26829 2668
mp 26749 26778 26830
= 26775 2968
= 26740 1
imp 26833 26759
spec 125 26775 2668
spec 26834 2968 26835
= 1 23302
subst 26837 2968 23611 23755 23753
+ 6648 5
spec 9526 5 9527
= 26740 42
refl 26775
law 26842
subst 26841 163 6648 9596 26843
subst 26833 26839 23611 26840 26844
subst 26833 23611 2968 26838 26845
mp 26832 26836 26846
mp 26745 26831 26847
mp 26682 26739 26848
mp 26645 26676 26849
= 2727 142
imp 26851 89
all 26852
imp 26853 89
= 26652 1590
imp 26855 89
all 26856
imp 26857 89
imp 136 26858
imp 26854 26859
= 2775 755
imp 26861 89
all 26862
imp 26863 89
= 20133 1557
imp 26865 89
all 26866
imp 26867 89
imp 123 26868
imp 26864 26869
all 26870
= 4118 127
imp 26872 89
all 26873
imp 26874 89
= 20205 163
imp 26876 89
all 26877
imp 26878 89
imp 123 26879
imp 26875 26880
all 26881
all 26882
spec 172 394 2668
spec 26883 17 26884
spec 26871 5 26885
spec 26860 1 26886
mp 439 26887 2668
mp 123 26888 2668
mp 26498 26850 26889
intro 26890
intro 26891
intro 26892
gen 26893
gen 26894
gen 26895
gen 26896
mp 456 26641 26897
intro 26898
= 17 51
imp 26900 89
imp 1703 268
imp 26901 26902
imp 338 26903
spec 423 5 2668
spec 26904 1 26905
mp 291 26906 2668
= 51 5
spec 11244 5 11245
mp 428 26909 2668
subst 515 5 51 2668 5628
mp 26908 26910 26911
intro 26912
mp 419 26907 26913
spec 26165 1 26166
mp 201 26915 2668
mp 202 26914 26916
intro 26917
intro 26918
intro 26919
gen 26920
gen 26921
mp 433 26899 26922
intro 26923
mp 264 2668 2668
intro 26925
intro 26926
mp 266 2668 26927
intro 26928
dne 26929
spec 263 5 26930
mp 291 26931 2668
mp 419 26932 2668
mp 119 2668 26933
intro 26934
intro 26935
intro 26936
intro 26937
gen 26938
gen 26939
mp 424 26924 26940
intro 26941
= 374 183
imp 26943 89
all 26944
imp 26945 89
= 9953 368
imp 26947 89
all 26948
imp 26949 89
imp 26950 89
imp 26946 26951
imp 26952 89
imp 26953 89
all 26954
imp 26955 89
imp 416 26956
all 26957
= 374 0
imp 26959 89
all 26960
imp 26961 89
= 298 368
imp 26963 89
all 26964
imp 26965 89
imp 26966 89
imp 26962 26967
imp 26968 89
imp 26969 89
all 26970
imp 26971 89
ind 416
spec 26970 0 2668
mp 357 26974 2668
intro 26975
mp 26972 26973 26976
= 374 434
imp 26978 89
all 26979
imp 26980 89
= 9981 368
imp 26982 89
all 26983
imp 26984 89
imp 26985 89
imp 26981 26986
imp 26987 89
imp 26988 89
all 26989
imp 26990 89
imp 487 26991
spec 412 5 2668
spec 26992 1 26993
mp 393 26994 2668
mp 410 2668 26995
intro 26996
gen 26997
mp 415 2668 26998
intro 26999
dne 27000
intro 27001
gen 27002
mp 26958 26977 27003
mp 417 26942 27004
intro 27005
= 26431 183
imp 27007 89
all 27008
imp 27009 89
* 599 599
= 9953 27011
imp 27012 89
all 27013
imp 27014 89
imp 27015 89
imp 27010 27016
imp 27017 89
spec 408 208 2668
* 601 601
= 7 27020
imp 27021 89
all 27022
imp 27023 89
imp 27024 89
imp 26444 27025
imp 27026 89
= 8 25971
imp 27028 89
all 27029
imp 27030 89
imp 27031 24332
imp 26444 27032
spec 229 23963 2668
spec 27033 6 27034
imp 9978 89
imp 27036 24967
spec 363 6 2668
spec 27037 23963 27038
mp 26951 27039 2668
mp 27010 27035 27040
mp 390 2668 2668
intro 27042
intro 27043
mp 392 2668 27044
intro 27045
dne 27046
mp 390 27041 27047
spec 381 208 2668
subst 27027 23963 6 27048 27049
mp 27018 27019 27050
intro 27051
mp 410 2668 27052
intro 27053
spec 408 1 2668
imp 136 25987
imp 475 27056
= 26182 17
imp 27058 89
all 27059
imp 27060 89
imp 123 26226
imp 27061 27062
all 27063
spec 140 23947 2668
spec 27064 5 27065
spec 27057 6 27066
mp 386 27067 26585
spec 117 5 2668
mp 19543 27068 27069
mp 26946 2668 27070
mp 26950 27071 2668
intro 27072
mp 26953 27055 27073
intro 27074
mp 410 2668 27075
intro 27076
mp 26951 27054 27077
intro 27078
dne 27079
intro 27080
gen 27081
gen 27082
mp 413 27006 27083
intro 27084
spec 107 23947 2668
mp 378 2668 27086
spec 372 1 2668
mp 372 27087 27088
intro 27089
gen 27090
mp 382 27085 27091
intro 27092
s 23947
+ 1 1
+ 27094 27095
= 27096 23963
spec 370 27095 2668
+ 5 5
+ 366 27099
= 27100 1
= 1 368
subst 27102 23963 24149 24395 24392
+ 24582 27095
+ 51 365
+ 27105 27099
= 27106 1
+ 23947 27095
+ 51 27108
+ 365 27099
+ 51 27110
= 27111 298
= 27110 1
+ 23947 1
+ 1 27114
+ 365 5
+ 5 27116
= 27117 8
spec 24590 1 24591
refl 27115
law 27120
subst 27118 27114 24147 27119 27121
spec 24180 1 24181
subst 27113 27115 24148 27122 27123
refl 27109
law 27125
subst 27112 27108 24148 27124 27126
+ 27105 1
= 27128 24016
spec 8495 23947 8496
spec 27129 27095 27130
subst 27107 27109 24149 27127 27131
+ 1 27099
= 27100 27133
= 366 1
= 1 24587
= 24587 1
+ 23947 0
s 27138
+ 365 0
s 27140
= 27141 208
add0 23947
law 27143
refl 27139
law 27145
subst 27142 27138 23947 27144 27146
addS 23947 0
law 27148
subst 27137 27139 27094 27147 27149
refl 24585
law 27151
subst 27136 24585 27094 27150 27152
subst 27135 24585 24582 24592 27153
refl 27096
law 27155
subst 27134 27094 24582 27154 27156
subst 27101 27104 24149 27132 27157
subst 27101 24149 23963 27103 27158
mp 27097 27098 27159
intro 27160
gen 27161
mp 373 27093 27162
intro 27163
mp 201 2668 20259
intro 27165
dne 27166
intro 27167
gen 27168
gen 27169
mp 364 27164 27170
intro 27171
spec 224 5 22611
mp 219 27173 15489
imp 1702 136
spec 125 5 2668
spec 27175 1 27176
subst 261 1 5 2668 4960
mp 119 27177 27178
mp 123 2668 27179
intro 27180
mp 269 27174 27181
intro 27182
gen 27183
gen 27184
mp 360 27172 27185
intro 27186
+ 344 0
= 27188 0
spec 347 0 2668
= 27188 1
= 27188 6677
mul0 0
law 27193
refl 27188
law 27195
subst 27192 344 0 27194 27196
subst 27191 25393 0 25395 27197
mp 27189 27190 27198
intro 27199
mp 349 2668 27200
= 25369 350
spec 352 0 2668
subst 25372 51 350 25224 25382
mp 27202 27203 27204
intro 27205
mp 354 27201 27206
intro 27207
mp 357 27187 27208
intro 27209
= 12524 17
spec 4073 59 2668
* 755 69
= 27213 1
* 8049 5
= 27215 1
= 27215 64
refl 12292
law 27218
subst 27217 1590 127 2668 27219
subst 27216 330 17 2668 27220
= 1 27215
* 755 70
= 12247 27223
spec 3971 5 3972
spec 27224 1 27225
subst 27222 12292 12524 27226 27219
subst 27214 12292 17 27221 27227
mp 27211 27212 27228
intro 27229
mp 4075 2668 27230
intro 27231
gen 27232
mp 333 2668 27233
intro 27234
dne 27235
mp 4071 2668 27236
intro 27237
gen 27238
mp 333 2668 27239
intro 27240
dne 27241
intro 27242
intro 27243
gen 27244
gen 27245
gen 27246
mp 343 27210 27247
intro 27248
spec 280 1 2668
mp 254 27250 2668
mp 268 27251 2668
imp 806 89
imp 254 27253
imp 27254 89
imp 27255 89
imp 510 27256
imp 27257 89
imp 27258 89
all 27259
imp 27260 89
spec 27259 1 2668
spec 295 5 4913
mp 258 27263 2668
= 0 5
spec 3256 5 3257
spec 3268 5 3273
mp 3266 27267 3275
mp 428 27268 2668
mp 443 27266 27269
mp 27265 27270 12356
intro 27271
mp 293 27264 27272
mp 206 27273 13839
intro 27274
mp 3255 13838 27275
mp 302 25558 27276
mp 11243 27277 25564
mp 254 2668 27278
spec 312 1 2668
spec 311 5 27280
mp 258 27281 2668
mp 293 27282 27272
mp 219 27173 27283
mp 269 27284 2668
mp 317 27279 27285
intro 27286
mp 320 4934 27287
intro 27288
mp 323 27262 27289
intro 27290
intro 27291
mp 269 2668 2668
intro 27293
intro 27294
mp 271 2668 27295
intro 27296
dne 27297
mp 269 27292 27298
intro 27299
mp 260 2668 2668
intro 27301
intro 27302
mp 271 2668 27303
intro 27304
dne 27305
mp 260 27300 27306
intro 27307
mp 272 2668 2668
intro 27309
intro 27310
mp 274 2668 27311
intro 27312
dne 27313
mp 272 27308 27314
intro 27315
mp 274 2668 4936
intro 27317
dne 27318
mp 258 27316 27319
intro 27320
mp 275 27321 2668
mp 27261 2668 27322
intro 27323
gen 27324
mp 277 27252 27325
intro 27326
dne 27327
intro 27328
intro 27329
gen 27330
mp 329 27249 27331
intro 27332
= 13064 17
imp 27334 89
all 27335
imp 27336 89
= 128 163
imp 27338 89
all 27339
imp 27340 89
= 143 161
imp 27342 89
all 27343
imp 27344 89
= 162 5
imp 27346 89
all 27347
imp 27348 89
imp 27349 1012
imp 27345 27350
spec 18726 70 18727
spec 27351 5 27352
= 143 1590
imp 27354 89
all 27355
imp 27356 89
imp 302 27357
spec 308 17 2668
spec 27358 1 27359
mp 302 27360 13842
mp 27341 27353 27361
imp 14311 27349
spec 125 70 2668
spec 27363 5 27364
mp 288 27365 2668
mp 27337 27362 27366
intro 27367
= 163 330
subst 27369 1 0 2668 12046
subst 14311 8273 0 13118 27370
subst 1702 70 0 27371 14324
mp 292 2668 27372
intro 27373
mp 207 27368 27374
mp 132 2668 27375
intro 27376
gen 27377
mp 290 2668 27378
intro 27379
dne 27380
intro 27381
intro 27382
gen 27383
gen 27384
mp 313 27333 27385
intro 27386
+ 11962 1
= 27388 69
imp 27389 89
all 27390
imp 27391 89
= 25 11962
imp 27393 89
all 27394
imp 27395 89
= 128 21680
imp 27397 89
all 27398
imp 27399 89
+ 21680 1
= 27401 5
imp 27402 89
all 27403
imp 27404 89
imp 27405 136
imp 27400 27406
spec 20407 8512 20408
spec 27407 59 27408
= 5 8512
spec 27175 8512 27176
= 1 11962
refl 8512
law 27413
subst 27412 8512 5 20944 27414
mp 27410 27411 27415
mp 27396 27409 27416
= 27401 163
imp 27418 89
all 27419
imp 27420 89
imp 302 27421
imp 12598 27422
= 162 1590
imp 27424 89
all 27425
imp 27426 89
imp 123 27427
imp 20455 27428
all 27429
spec 26268 5 26269
spec 27430 51 27431
spec 27423 1 27432
mp 12594 27433 12620
mp 302 27434 2668
mp 27392 27417 27435
intro 27436
gen 27437
gen 27438
mp 309 27387 27439
intro 27440
spec 286 1 2668
subst 258 5 0 2668 2668
mp 285 27442 27443
mp 206 2668 27444
intro 27445
intro 27446
intro 27447
gen 27448
gen 27449
mp 297 27441 27450
intro 27451
subst 6608 48 5 2668 6611
subst 1702 48 0 6609 27453
mp 292 2668 27454
intro 27455
gen 27456
mp 284 2668 27457
intro 27458
dne 27459
intro 27460
gen 27461
mp 287 27452 27462
intro 27463
imp 515 89
imp 27465 89
imp 260 27466
imp 27467 89
imp 27468 89
imp 510 27469
imp 27470 89
imp 27471 89
all 27472
imp 27473 89
spec 27472 1 2668
mp 269 27301 2668
intro 27476
mp 272 4934 27477
intro 27478
mp 275 27475 27479
intro 27480
mp 27474 2668 27481
intro 27482
dne 27483
intro 27484
intro 27485
gen 27486
mp 264 25619 27487
intro 27488
mp 267 2668 27489
intro 27490
dne 27491
intro 27492
intro 27493
gen 27494
mp 281 27464 27495
intro 27496
+ 5957 1
= 27498 5953
imp 27499 89
all 27500
imp 27501 89
= 7555 18
imp 27503 89
all 27504
imp 27505 89
imp 27506 20404
all 27507
spec 181 5 2668
spec 27508 1 27509
spec 179 51 27510
= 184 5953
imp 27512 89
all 27513
imp 27514 89
= 27498 183
imp 27516 89
all 27517
imp 27518 89
+ 7506 1
= 27520 394
imp 27521 89
all 27522
imp 27523 89
= 27520 5
imp 27525 89
all 27526
imp 27527 89
imp 3060 27528
imp 27524 27529
+ 7542 1
= 27531 17
imp 27532 89
all 27533
imp 27534 89
= 27531 5
imp 27536 89
all 27537
imp 27538 89
imp 123 27539
imp 27535 27540
all 27541
spec 140 5953 2668
spec 27542 6 27543
spec 27530 6672 27544
= 5953 6
imp 5959 27528
spec 125 5953 2668
spec 27547 6 27548
subst 5913 6 5921 5976 5915
subst 5959 5921 6 27550 5956
mp 27546 27549 27551
mp 27519 27545 27552
= 7 5953
imp 27554 89
all 27555
imp 27556 89
spec 26118 6672 26119
mp 188 27558 2668
= 208 6672
spec 8989 6672 8990
subst 6675 6672 298 6674 6689
subst 6671 298 6672 27562 6691
mp 27560 27561 27563
mp 27557 27559 27564
mp 27515 27553 27565
mp 27502 27511 27566
intro 27567
gen 27568
gen 27569
mp 248 27497 27570
intro 27571
= 236 235
= 235 12388
imp 27574 12770
imp 23235 27575
= 12388 236
imp 27577 1701
imp 20404 27578
all 27579
spec 241 5 2668
spec 27580 17 27581
spec 27576 1 27582
mp 766 27583 26277
= 1 8444
refl 235
law 27586
subst 27585 235 236 2668 27587
mp 27573 27584 27588
subst 515 5 17 27589 5628
mp 37 2668 27590
intro 27591
= 12388 235
imp 27593 16134
imp 147 27594
* 142 208
= 27596 236
imp 27597 13381
imp 15271 27598
all 27599
spec 241 17 2668
spec 27600 5 27601
spec 27595 1 27602
mp 132 27603 2668
mp 237 27604 2668
mp 37 2668 27605
intro 27606
mp 26273 27592 27607
intro 27608
dne 27609
intro 27610
gen 27611
gen 27612
gen 27613
mp 245 27572 27614
intro 27615
= 24389 0
= 142 143
= 1 21082
refl 7139
law 27620
subst 27619 7139 127 13115 27621
subst 27618 0 1 5127 27622
subst 2996 128 17 2668 27623
intro 27624
= 24911 0
= 8593 0
imp 27627 206
spec 233 64 2668
spec 27628 1 27629
+ 3455 5
= 27631 1
= 1 25046
mulS 1 5
law 27634
refl 24389
law 27636
subst 27633 24389 24911 27635 27637
subst 27632 24389 0 2668 27638
mp 27626 27630 27639
mp 206 27625 27640
intro 27641
+ 8444 24389
+ 8444 0
= 27643 27644
+ 1 25046
= 27646 6677
= 25046 0
imp 27647 27648
+ 1 25051
= 27650 13
= 25051 5
imp 27651 27652
all 27653
spec 46 24389 2668
spec 27654 0 27655
spec 27649 8444 27656
* 142 183
+ 27658 25046
= 27659 1
* 128 6
* 7554 183
= 27662 1
* 17 6
* 127 183
= 27665 1
+ 27658 0
= 1 27667
add0 8444
law 27669
refl 27644
law 27671
subst 27668 27644 8444 27670 27672
= 1 27658
refl 8444
law 27675
subst 27674 8444 27664 2668 27676
subst 27666 8444 27644 27673 27677
= 27662 8446
refl 27661
law 27680
subst 27679 128 17 2668 27681
subst 27663 27664 27644 27678 27682
+ 6648 127
+ 64 27684
+ 1 27685
= 1 27662
* 5927 5921
* 7821 5923
= 27689 1
+ 8462 27684
+ 8464 1
= 27692 8594
spec 22 64 7840
spec 27693 27684 27694
* 127 5921
+ 8501 27696
* 142 5923
+ 8504 27698
= 27699 1
+ 8462 27696
+ 8464 27698
= 27702 27692
= 27698 1
spec 7797 6648 7798
+ 21680 163
+ 11990 161
= 27707 1
+ 127 163
+ 142 161
= 27710 143
refl 27709
law 27712
subst 27711 163 6648 9596 27713
= 27707 23743
spec 53 127 2668
refl 27706
law 27717
subst 27715 21680 127 27716 27718
subst 27708 27709 6649 27714 27719
* 142 298
+ 11990 1592
= 27721 27722
spec 23534 51 23535
spec 27723 5 27724
subst 27704 27706 6649 27720 27725
subst 27704 6649 27684 27705 27726
refl 27701
law 27728
subst 27703 27696 27684 27727 27729
+ 1 27698
= 27699 27731
refl 27697
law 27733
subst 27732 8501 8462 8525 27734
subst 27700 27701 27691 27730 27735
* 7821 1
+ 59 1592
= 27737 27738
spec 79 127 20992
spec 27739 5921 27740
subst 27690 27697 27691 27736 27741
subst 27690 27691 27686 27695 27742
* 5927 6
* 7821 183
= 27745 27737
refl 27744
law 27747
subst 27746 6 5921 5976 27748
subst 27679 128 5927 7799 27681
subst 27663 27744 27688 27749 27750
subst 27663 27688 27686 27743 27751
subst 27687 27661 27686 27752 27681
+ 27684 8462
+ 1818 142
+ 27755 8464
= 27756 1
+ 64 127
+ 1 27758
+ 6648 27759
+ 3455 142
+ 5 27761
+ 1818 27762
= 27763 1
+ 6648 27758
+ 1 27765
+ 1818 27761
+ 5 27767
= 27768 8
+ 1818 8593
+ 3455 9524
= 27770 27771
spec 9539 64 9540
spec 27772 127 27773
refl 27766
law 27775
subst 27769 27765 27685 27774 27776
spec 9539 1 9540
spec 22759 27758 27778
subst 27764 27766 27686 27777 27779
+ 127 8462
+ 6648 27781
+ 142 8464
+ 1818 27783
= 27784 9524
= 27783 1
+ 127 64
+ 1 27787
+ 142 3455
+ 5 27789
= 27790 8
spec 7797 64 7798
refl 27788
law 27793
subst 27791 27787 27758 27792 27794
spec 7537 64 21305
subst 27786 27788 27759 27795 27796
refl 27782
law 27798
subst 27785 27781 27759 27797 27799
+ 27755 1
+ 1818 143
= 27801 27802
+ 2465 5
+ 27804 1
= 27805 9535
all 27806
spec 23 6648 2668
spec 27807 127 27808
spec 27803 8462 27809
subst 27757 27782 27760 27800 27810
subst 27757 27760 27686 27780 27811
+ 27684 24389
+ 27755 25046
= 27814 27801
= 25046 1
= 25046 59
subst 27817 6 5921 5976 27637
subst 27816 8501 8462 8525 27818
refl 27813
law 27820
subst 27815 24389 8462 27819 27821
= 27659 27646
= 27658 1
= 27658 1592
subst 27825 6 5921 5976 27676
subst 27824 27696 27684 27727 27826
refl 27643
law 27828
subst 27823 8444 27684 27827 27829
subst 27660 27813 27754 27822 27830
subst 27660 27754 27686 27812 27831
subst 27660 27686 27661 27753 27832
subst 27660 27661 27644 27683 27833
mp 27645 27657 27834
mp 27617 27642 27835
mp 16134 2668 27836
intro 27837
gen 27838
mp 131 2668 27839
intro 27840
dne 27841
intro 27842
intro 27843
gen 27844
gen 27845
gen 27846
mp 242 27616 27847
intro 27848
= 11537 0
= 208 0
imp 27850 27851
imp 232 27852
all 27853
= 6677 0
imp 27855 13884
ind 232
mp 27856 27857 13899
= 9 0
nz 8
law 27860
addS 5 1
law 27862
subst 11539 11537 9 27863 11543
subst 11536 11537 0 2668 27864
mp 27859 27861 27865
intro 27866
dne 27867
intro 27868
intro 27869
gen 27870
mp 27854 27858 27871
gen 27872
mp 234 27849 27873
intro 27874
spec 16542 1 16543
spec 3062 5 27876
spec 17685 1 17686
mp 123 27878 2668
mp 202 27879 2668
mp 201 27877 27880
mp 219 27881 2668
mp 18953 18954 27882
intro 27883
dne 27884
intro 27885
intro 27886
gen 27887
gen 27888
mp 230 27875 27889
intro 27890
mp 207 24665 2668
spec 437 1 2668
+ 434 5
= 27894 1
= 1 148
refl 150
law 27897
subst 27896 150 17 2668 27898
subst 1472 17 150 27899 8341
= 27894 143
+ 7477 1
+ 7530 5
= 27903 1
+ 7530 1
= 27905 7804
spec 8495 127 8496
spec 27906 1 27907
subst 27904 7533 7788 7802 27908
= 27894 13
refl 480
law 27911
subst 27910 394 7477 21841 27912
subst 27895 27902 7788 27909 27913
subst 27895 7788 7785 7819 27914
subst 27901 208 5 15728 27915
subst 27895 150 17 27900 27916
mp 3053 27893 27917
intro 27918
mp 439 2668 27919
intro 27920
gen 27921
mp 211 27892 27922
intro 27923
dne 27924
mp 3056 2668 27925
intro 27926
= 127 128
subst 27928 0 1 5127 7145
subst 13359 25 5 2668 27929
mp 37 2668 27930
intro 27931
dne 27932
mp 3056 2668 27933
intro 27934
mp 207 27927 27935
intro 27936
dne 27937
mp 3056 2668 27938
intro 27939
gen 27940
mp 122 2668 27941
intro 27942
dne 27943
intro 27944
intro 27945
gen 27946
gen 27947
mp 226 27891 27948
intro 27949
= 8 183
imp 27951 89
all 27952
imp 27953 89
imp 361 27954
all 27955
imp 221 27956
all 27957
imp 112 89
imp 27959 1444
all 27960
ind 221
mp 112 2668 3068
intro 27963
dne 27964
intro 27965
gen 27966
mp 27961 27962 27967
spec 189 17 10084
spec 26274 1 2668
imp 1012 13596
spec 190 17 2668
spec 27971 1 27972
mp 136 27973 2668
subst 13572 208 5 15728 27974
mp 3056 2668 27975
intro 27976
mp 680 27970 27977
mp 676 27969 27978
subst 25033 208 5 15728 27979
mp 12629 2668 27980
intro 27981
gen 27982
mp 211 27892 27983
intro 27984
dne 27985
mp 27954 2668 27986
intro 27987
spec 112 6 2668
subst 24967 0 1 5127 27989
mp 27954 2668 27990
intro 27991
mp 207 27988 27992
intro 27993
dne 27994
intro 27995
gen 27996
intro 27997
gen 27998
mp 27958 27968 27999
mp 222 27950 28000
intro 28001
imp 27851 89
= 6 208
imp 28004 89
all 28005
imp 28006 89
imp 28003 28007
imp 213 28008
all 28009
imp 13884 89
= 0 208
imp 28012 89
all 28013
imp 28014 89
imp 28011 28015
ind 213
mp 13884 2668 12742
intro 28018
dne 28019
intro 28020
mp 28016 28017 28021
= 208 208
spec 28005 1 2668
refl 208
law 28025
mp 28023 28024 28026
intro 28027
intro 28028
intro 28029
gen 28030
mp 28010 28022 28031
mp 214 28002 28032
intro 28033
mp 201 27877 2668
spec 125 1 2668
spec 124 5 28036
subst 515 5 1 2668 5628
mp 261 28037 28038
mp 219 28035 28039
mp 18953 18954 28040
intro 28041
intro 28042
gen 28043
gen 28044
mp 205 28034 28045
intro 28046
nz 1
law 28048
= 11537 5960
= 8649 6677
imp 28051 9997
+ 1 183
= 28053 13
= 183 5
imp 28054 28055
all 28056
spec 46 208 2668
spec 28057 0 28058
spec 28052 5 28059
subst 23241 5 5960 7149 2668
subst 11540 8582 7 23251 11545
subst 11540 7 5960 28061 28062
mp 28050 28060 28063
mp 27851 28049 28064
mp 89 2668 28065
intro 28066
gen 28067
mp 194 2668 28068
intro 28069
dne 28070
intro 28071
gen 28072
mp 197 28047 28073
intro 28074
spec 13626 1 2668
+ 394 5
= 28077 208
= 1 150
refl 25
law 28080
subst 28079 25 5 2668 28081
subst 515 5 25 28082 5628
= 28077 1
+ 51 42
s 25
s 150
= 1 28087
= 28087 1
+ 42 51
+ 5907 51
= 28091 1
+ 1 5923
spec 7827 17 7829
+ 1 5957
+ 5 7506
= 28096 8
refl 28095
law 28098
subst 28097 5957 5923 7505 28099
+ 5907 1
= 28101 8480
spec 22 17 7840
spec 28102 51 28103
subst 28092 28095 28093 28100 28104
subst 28092 28093 28085 28094 28105
s 42
= 1 28091
+ 42 0
s 28109
+ 5907 0
s 28111
= 28112 208
add0 42
law 28114
refl 28110
law 28116
subst 28113 28109 42 28115 28117
addS 42 0
law 28119
subst 28092 28110 28107 28118 28120
refl 28090
law 28122
subst 28108 28090 28107 28121 28123
= 28087 208
refl 28086
law 28126
subst 28125 25 42 14799 28127
subst 28089 28107 28090 28124 28128
subst 28089 28090 28085 28106 28129
subst 28088 28086 28085 28130 28127
+ 7477 5
= 28132 1
+ 51 150
= 28134 298
refl 8491
law 28136
subst 28135 25 42 14799 28137
= 27902 7533
spec 8495 17 8496
spec 28139 1 28140
subst 28133 8491 28085 28138 28141
= 28077 13
refl 184
law 28144
subst 28143 183 5923 7520 28145
subst 28084 8490 28085 28142 28146
subst 28084 28085 28086 28131 28147
subst 28078 25 5 28083 28148
mp 185 28076 28149
intro 28150
mp 13628 2668 28151
intro 28152
gen 28153
mp 122 2668 28154
intro 28155
dne 28156
intro 28157
gen 28158
gen 28159
mp 191 28075 28160
intro 28161
spec 145 1 2668
+ 128 5
= 28164 18
= 7555 128
= 7554 127
imp 28166 28167
= 18435 8
= 18434 5
imp 28169 28170
all 28171
spec 40 128 2668
spec 28172 17 28173
spec 28168 5 28174
+ 7554 17
= 28176 1
+ 1 5907
+ 148 5
= 1 28179
= 28179 1
+ 7471 5
= 28182 1
+ 5 5927
spec 32 127 8484
+ 17 7554
= 28186 25
refl 8480
law 28188
subst 28187 128 5927 7799 28189
+ 7471 1
+ 17 143
= 28191 28192
spec 20829 127 20830
spec 28193 1 28194
subst 28183 8480 28184 28190 28195
subst 28183 28184 28178 28185 28196
= 28179 13
refl 174
law 28199
subst 28198 150 5907 15085 28200
subst 28181 28101 28178 28197 28201
subst 28180 174 28178 28202 28200
+ 5927 5
+ 7821 17
= 28205 1
+ 1 150
+ 5 148
= 28208 8
refl 28207
law 28210
subst 28209 150 5907 15085 28211
spec 7839 5 7841
subst 28206 28207 28178 28212 28213
= 28176 42
refl 28164
law 28216
subst 28215 128 5927 7799 28217
subst 28177 28204 28178 28214 28218
subst 28177 28178 174 28203 28219
subst 28177 174 18 2668 28220
mp 28165 28175 28221
mp 129 28163 28222
intro 28223
mp 147 2668 28224
intro 28225
gen 28226
mp 177 2668 28227
intro 28228
dne 28229
intro 28230
gen 28231
gen 28232
gen 28233
mp 182 28162 28234
intro 28235
= 26783 161
imp 28237 89
all 28238
imp 28239 89
= 26795 4673
imp 28241 89
all 28242
imp 28243 89
+ 6648 1592
+ 4673 28245
= 28246 161
spec 28242 28245 2668
+ 1818 64
+ 3975 28249
= 28250 5909
= 1 20723
refl 858
law 28253
subst 28252 858 142 2668 28254
subst 5912 142 858 28255 5918
* 20723 5
+ 1818 28257
+ 3975 28258
* 20723 1
= 28259 28260
= 1 7554
subst 28262 128 17 2668 7627
subst 1472 17 128 28263 8341
= 28259 1
+ 6648 2465
+ 2997 28266
+ 64 28267
* 858 128
* 20723 7554
= 1 28270
= 28270 1
+ 5 755
* 28273 5927
+ 17 591
* 28275 7821
= 28276 1
+ 64 6648
+ 2997 2465
+ 28278 28279
+ 3455 1818
+ 14522 3962
+ 28281 28282
= 28283 1
+ 6648 28279
+ 64 28285
+ 1818 28282
+ 3455 28287
= 28288 8593
+ 1818 20801
+ 14522 9524
= 28290 28291
spec 9539 2997 9540
spec 28292 2465 28293
refl 28286
law 28295
subst 28289 28285 28267 28294 28296
+ 28281 1
= 28298 27771
spec 8637 6648 8638
spec 28299 28279 28300
subst 28284 28286 28268 28297 28301
* 5 5927
* 755 5927
+ 28303 28304
* 17 7821
* 591 7821
+ 28306 28307
= 28308 1
+ 28278 28304
+ 28281 28307
= 28311 28298
= 28307 1
+ 1559 4673
+ 3967 3975
= 28315 1
+ 2997 4673
+ 14522 3975
= 28318 20801
refl 28317
law 28320
subst 28319 4673 2465 4676 28321
+ 1 3975
= 28315 28323
refl 28314
law 28325
subst 28324 1559 2997 4738 28326
subst 28316 28317 28279 28322 28327
spec 15538 1 15539
spec 8067 127 28329
subst 28313 28314 28279 28328 28330
refl 28310
law 28332
subst 28312 28304 28279 28331 28333
+ 1 28307
= 28308 28335
= 28306 1
+ 59 6648
+ 69 1818
= 28339 9525
refl 28338
law 28341
subst 28340 59 64 4067 28342
spec 20935 1 20936
spec 72 127 28344
subst 28337 28338 28278 28343 28345
refl 28305
law 28347
subst 28336 28303 28278 28346 28348
subst 28309 28310 28280 28334 28349
* 28275 1
+ 70 3236
= 28351 28352
* 150 1
+ 330 59
= 28354 28355
all 28356
spec 80 5 2668
spec 28357 755 28358
spec 28353 5927 28359
subst 28277 28305 28280 28350 28360
subst 28277 28280 28268 28302 28361
* 28273 128
* 28275 7554
= 28364 28351
refl 28363
law 28366
subst 28365 128 5927 7799 28367
* 1 7554
= 28270 28369
spec 14868 5 14869
refl 28269
law 28372
subst 28370 858 28273 28371 28373
subst 28272 28363 28274 28368 28374
subst 28272 28274 28268 28362 28375
subst 28271 28269 28268 28376 28373
+ 2997 6648
+ 64 28378
+ 2465 28379
+ 14522 1818
+ 3455 28381
+ 3962 28382
= 28383 1
+ 2465 28378
+ 64 28385
+ 3962 28381
+ 3455 28387
= 28388 8593
= 28387 1
+ 2465 6648
+ 2997 28391
+ 3962 1818
+ 14522 28393
= 28394 20801
+ 3962 1
+ 1 3962
= 28396 28397
spec 15 2465 2668
spec 28398 6648 28399
refl 28392
law 28401
subst 28395 28391 28266 28400 28402
+ 3962 20801
+ 14522 28396
= 28404 28405
+ 2454 8
+ 2454 1
+ 5 28408
= 28407 28409
all 28410
spec 34 2465 2668
spec 28411 2997 28412
spec 28406 6648 28413
subst 28390 28392 28267 28403 28414
refl 28386
law 28416
subst 28389 28385 28267 28415 28417
+ 3962 8593
+ 3455 28396
= 28419 28420
spec 28411 64 28412
spec 28421 28378 28422
subst 28384 28386 28268 28418 28423
* 858 1
+ 6648 28425
+ 2465 28426
+ 3962 28258
= 28428 28396
= 28258 1
+ 64 2997
+ 6648 28431
+ 3455 14522
+ 1818 28433
= 28434 1
+ 6648 2997
+ 64 28436
+ 1818 14522
+ 3455 28438
= 28439 8593
spec 9526 2997 9527
refl 28437
law 28442
subst 28440 28436 28378 28441 28443
spec 27772 2997 27773
subst 28435 28437 28379 28444 28445
= 28258 9524
= 28257 1
* 28273 1
* 28275 5
= 28450 1
+ 59 1559
+ 69 3967
= 28453 1
+ 64 1559
+ 3455 3967
= 28456 8593
refl 28455
law 28458
subst 28457 1559 2997 4738 28459
= 28453 15509
refl 28452
law 28462
subst 28461 59 64 4067 28463
subst 28454 28455 28431 28460 28464
spec 28353 1 28359
subst 28451 28452 28431 28465 28466
= 28257 64
refl 28425
law 28469
subst 28468 858 28273 28371 28470
subst 28448 28449 28431 28467 28471
refl 28426
law 28473
subst 28447 28425 28431 28472 28474
subst 28430 28432 28379 28446 28475
refl 28427
law 28477
subst 28429 28426 28379 28476 28478
+ 1 28258
= 28259 28480
+ 4673 28426
refl 28482
law 28483
subst 28481 4673 2465 4676 28484
subst 28265 28427 28380 28479 28485
subst 28265 28380 28268 28424 28486
subst 28265 28268 28269 28377 28487
subst 28261 128 17 28264 28488
subst 28251 858 142 28256 28489
mp 28247 28248 28490
intro 28491
mp 28244 2668 28492
intro 28493
gen 28494
mp 131 2668 28495
intro 28496
dne 28497
mp 28240 2668 28498
intro 28499
gen 28500
mp 146 2668 28501
intro 28502
dne 28503
intro 28504
intro 28505
gen 28506
gen 28507
gen 28508
gen 28509
mp 173 28236 28510
intro 28511
+ 2416 1
= 28513 148
imp 28514 89
all 28515
imp 28516 89
+ 2419 1
= 28518 2416
imp 28519 89
all 28520
imp 28521 89
+ 2416 8
= 28523 148
spec 28520 8 2668
+ 2419 18
= 28526 5927
+ 20723 1
= 28526 28528
= 28526 1
+ 5 7527
+ 1 28531
+ 858 128
+ 20723 7554
= 1 28534
= 28534 1
+ 28273 5927
+ 28275 7821
= 28538 1
+ 1 7527
+ 5 28540
spec 32 7527 8484
+ 755 5927
+ 5 28543
+ 591 7821
+ 17 28545
= 28546 25
= 28545 1
+ 1 2416
+ 5 2419
= 28550 8
spec 14868 127 14869
refl 28549
law 28553
subst 28551 2416 7527 28552 28554
+ 901 8
+ 5 14995
= 28556 28557
all 28558
spec 34 755 2668
spec 28559 1 28560
spec 7497 127 28561
subst 28548 28549 28540 28555 28562
refl 28544
law 28564
subst 28547 28543 28540 28563 28565
+ 28275 1
+ 17 7495
= 28567 28568
spec 20829 755 20830
spec 28569 5927 28570
subst 28539 28544 28541 28566 28571
subst 28539 28541 28532 28542 28572
+ 28273 128
+ 28275 7554
= 28575 28567
refl 28574
law 28577
subst 28576 128 5927 7799 28578
+ 1 7554
= 28534 28580
refl 28533
law 28582
subst 28581 858 28273 28371 28583
subst 28536 28574 28537 28579 28584
subst 28536 28537 28532 28573 28585
subst 28535 28533 28532 28586 28583
+ 7527 13
+ 142 591
+ 28589 6148
= 28590 1
+ 1 28273
+ 127 28592
+ 5 28275
+ 142 28594
= 28595 1
+ 127 28273
+ 1 28597
+ 142 28275
+ 5 28599
= 28600 8
+ 142 25
= 28602 28192
spec 7809 5 7810
spec 28603 755 28604
refl 28598
law 28606
subst 28601 28597 28531 28605 28607
spec 7537 28273 21305
subst 28596 28598 28532 28608 28609
+ 755 13
+ 127 28611
+ 591 6148
+ 142 28613
= 28614 143
= 28613 1
+ 1 858
+ 5 20723
= 28618 8
refl 28617
law 28620
subst 28619 858 28273 28371 28621
spec 7497 5 28561
subst 28616 28617 28592 28622 28623
refl 28612
law 28625
subst 28615 28611 28592 28624 28626
+ 28589 1
+ 142 7495
= 28628 28629
= 15263 7806
all 28631
spec 23 127 2668
spec 28632 755 28633
spec 28630 13 28634
subst 28591 28612 28593 28627 28635
subst 28591 28593 28532 28610 28636
+ 7527 8
+ 28589 18
= 28639 28628
refl 28638
law 28641
subst 28640 8 13 8619 28642
+ 1 18
= 28526 28644
refl 28523
law 28646
subst 28645 2416 7527 28552 28647
subst 28530 28638 28588 28643 28648
subst 28530 28588 28532 28637 28649
subst 28530 28532 28533 28587 28650
subst 28529 128 17 28264 28651
subst 28527 858 142 28256 28652
mp 28524 28525 28653
intro 28654
mp 28522 2668 28655
intro 28656
gen 28657
mp 131 2668 28658
intro 28659
dne 28660
mp 28517 2668 28661
intro 28662
gen 28663
mp 146 2668 28664
intro 28665
dne 28666
intro 28667
intro 28668
gen 28669
gen 28670
gen 28671
gen 28672
mp 160 28512 28673
intro 28674
= 7535 17
spec 13613 8 2668
+ 755 18
= 28678 1
= 28678 13
= 1 18434
subst 28681 7554 127 2668 18563
subst 2502 127 7554 28682 8449
+ 1 7821
+ 18434 5
= 1 28685
= 28685 1
+ 18730 5
= 28688 1
+ 5 7796
spec 32 142 8484
+ 17 858
= 28692 25
spec 7485 1 7486
refl 7536
law 28695
subst 28693 143 7796 28694 28696
+ 18730 1
+ 17 7483
= 28698 28699
spec 20829 142 20830
spec 28700 1 28701
subst 28689 7536 28690 28697 28702
subst 28689 28690 28684 28691 28703
= 28685 13
spec 7485 5 7486
refl 7555
law 28707
subst 28705 7554 7821 28706 28708
subst 28687 7838 28684 28704 28709
subst 28686 7555 28684 28710 28708
+ 142 13
+ 755 6148
= 28713 1
+ 5 18434
= 28715 8
refl 28580
law 28717
subst 28716 7554 7821 28706 28718
spec 7498 1 7499
spec 7808 5 28720
subst 28714 28580 28684 28719 28721
= 28678 7483
refl 7535
law 28724
subst 28723 8 13 8619 28725
subst 28679 28712 28684 28722 28726
subst 28679 28684 7555 28711 28727
subst 28680 7554 127 28683 28728
subst 28679 128 17 28264 28729
mp 28676 28677 28730
intro 28731
mp 13615 2668 28732
intro 28733
gen 28734
mp 131 2668 28735
intro 28736
dne 28737
mp 20404 2668 28738
intro 28739
gen 28740
mp 131 2668 28741
intro 28742
dne 28743
intro 28744
intro 28745
gen 28746
gen 28747
gen 28748
mp 141 28675 28749
intro 28750
= 5960 1
spec 121 0 2668
= 5962 1
subst 28754 5 1 2668 5966
mp 28752 28753 28755
intro 28756
intro 28757
gen 28758
gen 28759
mp 126 28751 28760
intro 28761
= 6672 208
spec 115 51 2668
subst 1415 208 298 6691 28026
subst 6676 298 208 28765 6674
mp 28763 28764 28766
intro 28767
gen 28768
mp 118 28762 28769
intro 28770
spec 110 1 2668
mp 3 28772 8312
intro 28773
gen 28774
mp 113 28771 28775
intro 28776
= 6677 1
spec 105 0 2668
mp 28778 28779 6681
intro 28780
gen 28781
mp 108 28777 28782
intro 28783
* 1 0
= 28785 0
spec 100 0 2668
mul0 1
law 28788
mp 28786 28787 28789
intro 28790
gen 28791
mp 103 28784 28792
intro 28793
spec 95 1 2668
mp 56 28795 21420
intro 28796
gen 28797
mp 98 28794 28798
intro 28799
spec 90 51 2668
mp 53 28801 8515
intro 28802
gen 28803
mp 93 28800 28804
intro 28805
* 69 208
* 17 236
= 28807 28808
imp 84 28809
all 28810
* 59 0
* 5 28785
= 28812 28813
ind 84
* 69 0
= 28816 1
= 8273 70
= 1 8272
refl 28785
law 28820
subst 28819 28785 0 28789 28821
subst 28818 0 28785 28822 8278
subst 3254 8272 28813 28823 8279
mul0 59
law 28825
subst 28817 0 28813 28824 28826
mp 28814 28815 28827
* 739 6
= 28829 1
+ 82 69
* 739 5
+ 28832 739
= 28833 1
+ 83 69
+ 23876 739
= 28836 1
+ 59 5
* 17 28838
+ 69 17
* 127 28840
= 28841 330
= 1 27664
mulS 5 1
law 28844
refl 236
law 28846
subst 28843 236 28838 28845 28847
refl 28839
law 28849
subst 28842 28838 236 28848 28850
= 1 28841
* 127 1457
+ 23876 330
= 28853 28854
spec 21690 59 21691
spec 28855 5 28856
subst 28852 28839 28835 28857 28850
subst 28837 28839 28808 28851 28858
= 28833 23054
refl 28831
law 28861
subst 28860 82 83 2668 28862
subst 28834 28835 28808 28859 28863
mulS 69 1
law 28865
subst 28830 28831 28808 28864 28866
intro 28867
gen 28868
mp 28811 28828 28869
gen 28870
gen 28871
mp 87 28806 28872
intro 28873
* 2365 5
= 28875 1
* 1 18
* 5 2365
= 28878 1
+ 4064 64
+ 6648 3455
= 28881 1
+ 70 64
+ 163 3455
= 28884 13064
spec 66 1 2668
spec 65 5 28886
refl 28883
law 28888
subst 28885 64 59 28887 28889
= 28881 6746
spec 65 17 28886
refl 28880
law 28893
subst 28891 4064 70 28892 28894
subst 28882 28883 77 28890 28895
* 5 128
+ 6648 59
= 28897 28898
spec 73 17 8522
spec 28899 5 28900
subst 28879 28880 77 28896 28901
* 2365 1
* 1 2365
= 28903 28904
spec 66 18 2668
spec 28905 1 28906
subst 28876 28877 77 28902 28907
gen 28908
gen 28909
gen 28910
mp 81 28874 28911
intro 28912
* 17 11537
+ 69 235
= 28914 28915
imp 72 28916
all 28917
* 5 6677
+ 59 8272
= 28919 28920
ind 72
* 17 5960
= 28923 1
+ 59 0
+ 69 0
= 28926 1457
refl 28925
law 28928
subst 28927 0 8272 8279 28929
= 1 28926
add0 59
law 28932
subst 28931 28925 59 28933 28929
subst 25525 28925 28920 28930 28934
= 28923 70
refl 28919
law 28937
subst 28936 6677 1 6681 28938
subst 28924 59 28920 28935 28939
mp 28921 28922 28940
* 127 11538
= 28942 1
* 17 9
* 127 11525
= 28945 1
+ 68 17
* 127 18
+ 28948 127
= 28949 1
+ 71 17
+ 739 163
+ 28952 127
= 28953 1
+ 70 17
+ 69 28955
+ 163 127
+ 739 28957
= 28958 1655
mulS 17 1
law 28960
subst 27585 235 28955 28961 27587
refl 28956
law 28963
subst 28959 28955 235 28962 28964
+ 28952 1
+ 739 13064
= 28966 28967
+ 13362 1
+ 1686 8
= 28969 28970
all 28971
spec 23 69 2668
spec 28972 70 28973
spec 28968 17 28974
subst 28954 28956 28915 28965 28975
= 28949 5927
refl 28947
law 28978
subst 28977 68 71 2668 28979
subst 28950 28951 28915 28976 28980
mulS 17 8
law 28982
subst 28946 28947 28915 28981 28983
= 28942 330
refl 28914
law 28986
subst 28985 11537 9 27863 28987
subst 28943 28944 28915 28984 28988
intro 28989
gen 28990
mp 28918 28941 28991
gen 28992
gen 28993
mp 75 28913 28994
intro 28995
= 236 6737
imp 65 28997
all 28998
= 28785 48
ind 65
= 8272 1
subst 29002 0 48 6612 28789
mp 29000 29001 29003
= 27664 1
= 28840 1
spec 62 1 2668
spec 61 5 29007
subst 6740 6737 6739 29008 6757
= 28840 42
refl 28838
law 29011
subst 29010 59 64 2668 29012
subst 29006 6739 6737 29009 29013
subst 29005 28838 6737 29014 28845
intro 29015
gen 29016
mp 28999 29004 29017
gen 29018
mp 67 28996 29019
intro 29020
* 6 208
+ 236 208
= 29022 29023
imp 61 29024
all 29025
+ 28785 0
= 24800 29027
ind 61
= 24804 1
+ 8272 0
= 1 29031
add0 28785
law 29033
refl 29027
law 29035
subst 29032 29027 28785 29034 29036
subst 3254 28785 29027 29037 28822
subst 29030 0 29027 29038 24808
mp 29028 29029 29039
* 183 6
= 29041 1
+ 13640 183
= 29043 1
+ 60 6
+ 69 5
+ 29046 183
= 29047 1
+ 60 5
s 29049
+ 29046 17
s 29051
= 29052 1
+ 28838 1
s 29054
+ 28840 5
s 29056
= 29057 1
+ 28838 208
+ 28840 6
= 29060 8649
refl 29059
law 29062
subst 29061 28838 236 28848 29063
= 1 29060
addS 28838 1
law 29066
subst 29065 29059 29055 29067 29063
subst 29058 29059 29023 29064 29068
= 29052 208
+ 29046 1
+ 1457 5
= 29071 29072
+ 828 1
+ 1655 5
= 29074 29075
all 29076
spec 29 59 2668
spec 29077 1 29078
spec 29073 5 29079
refl 29050
law 29081
subst 29070 29049 29054 29080 29082
subst 29053 29055 29023 29069 29083
addS 60 5
law 29085
subst 29048 29050 29023 29084 29086
= 29043 28053
subst 29088 58 60 2668 24921
subst 29044 29045 29023 29087 29089
mulS 6 1
law 29091
subst 29042 24919 29023 29090 29092
intro 29093
gen 29094
mp 29026 29040 29095
gen 29096
mp 63 29021 29097
intro 29098
* 51 208
= 29100 208
imp 56 29101
all 29102
= 25296 0
ind 56
mp 29104 29105 25376
* 51 6
= 29107 1
+ 55 51
+ 557 51
= 29110 1
+ 55 0
s 29112
+ 557 0
s 29114
= 29115 1
subst 25454 55 1 2668 25456
= 29115 208
add0 55
law 29119
refl 29113
law 29121
subst 29118 29112 55 29120 29122
subst 29116 25447 208 29117 29123
addS 55 0
law 29125
subst 29111 29113 208 29124 29126
mulS 51 1
law 29128
subst 29108 29109 208 29127 29129
intro 29130
gen 29131
mp 29103 29106 29132
mp 57 29099 29133
intro 29134
= 8512 1
+ 28785 1
+ 8272 5
= 29138 1
= 29138 13
refl 29137
law 29141
subst 29140 28785 0 28789 29142
subst 29139 2 1 8312 29143
mulS 1 0
law 29145
subst 29136 29137 1 29144 29146
gen 29147
mp 54 29135 29148
intro 29149
* 0 208
= 29151 0
imp 49 29152
all 29153
= 344 0
ind 49
mp 29155 29156 27194
* 0 6
= 29158 1
+ 48 0
+ 6602 0
= 29161 1
add0 48
law 29163
subst 29162 48 0 2668 29164
mulS 0 1
law 29166
subst 29159 29160 0 29165 29167
intro 29168
gen 29169
mp 29154 29157 29170
mp 50 29150 29171
intro 29172
= 128 25
imp 29174 16134
= 143 8
imp 29176 13381
all 29177
spec 40 17 2668
spec 29178 5 29179
spec 29175 1 29180
= 150 1
spec 14 5 6673
subst 5908 13 8 29183 2668
subst 29182 42 8 29184 14799
mp 36 29181 29185
intro 29186
gen 29187
gen 29188
gen 29189
mp 47 29173 29190
intro 29191
+ 17 208
= 29193 11537
imp 29194 37
imp 38 29195
all 29196
= 5960 6677
imp 29198 119
ind 38
subst 28754 6677 1 6681 2668
subst 1702 5960 1 29201 7149
intro 29202
mp 29199 29200 29203
= 28086 9
inj 25 8
law 29206
+ 127 6
= 29208 1
subst 29209 11537 9 27863 2668
= 1 29208
addS 17 1
law 29212
refl 29193
law 29214
subst 29211 29193 28086 29213 29215
subst 28089 29193 9 29210 29216
mp 29205 29207 29217
mp 36 2668 29218
intro 29219
intro 29220
gen 29221
mp 29197 29204 29222
gen 29223
gen 29224
mp 41 29192 29225
intro 29226
+ 127 18
= 29228 1
+ 2365 5
= 29230 1
+ 15315 1
= 29232 21550
spec 20829 17 20830
spec 29233 1 29234
= 29230 13
spec 5928 5 5929
refl 19
law 29238
subst 29236 18 6148 29237 29239
subst 29231 10634 31 29235 29240
= 1 29230
+ 2365 1
= 29243 21549
spec 7557 5 7558
spec 29244 1 29245
subst 29242 19 20 29246 29239
subst 29229 19 31 29241 29247
gen 29248
gen 29249
gen 29250
mp 35 29227 29251
intro 29252
+ 17 13
+ 150 17
= 1 29255
spec 7557 1 7558
spec 20828 5 29257
refl 26
law 29259
subst 29256 26 29254 29258 29260
= 29228 128
refl 20
law 29263
subst 29262 8 13 8619 29264
subst 29229 29254 26 29261 29265
subst 29231 20 26 29266 29246
gen 29267
gen 29268
gen 29269
mp 30 29253 29270
intro 29271
+ 18 208
+ 17 11537
= 29273 29274
imp 21 29275
all 29276
+ 8 0
+ 5 6677
= 29278 29279
ind 21
+ 18 0
= 29282 1
= 1 5960
refl 6677
law 29285
subst 29284 6677 1 6681 29286
subst 11304 1 6677 29287 8315
add0 8
law 29289
subst 29283 8 29279 29288 29290
mp 29280 29281 29291
+ 2365 6
= 29293 1
s 19
s 29230
= 29296 1
s 20
s 29228
= 29299 1
+ 17 9
+ 127 11525
= 29302 128
refl 29301
law 29304
subst 29303 9 11537 27864 29305
= 1 29302
addS 17 8
law 29308
subst 29307 29301 29298 29309 29305
subst 29300 29301 29274 29306 29310
= 29296 208
refl 29295
law 29313
subst 29312 19 20 2668 29314
subst 29297 29298 29274 29311 29315
addS 18 1
law 29317
subst 29294 29295 29274 29316 29318
intro 29319
gen 29320
mp 29277 29292 29321
gen 29322
gen 29323
mp 24 29272 29324
intro 29325
= 11537 10611
imp 14 29327
all 29328
= 6677 2
ind 14
= 1 15253
refl 2
law 29333
subst 29332 2 1 8312 29334
subst 28752 1 2 29335 6681
mp 29330 29331 29336
spec 11 1 2668
spec 10 5 29338
subst 10613 10611 10555 29339 10619
subst 11547 8 13 2668 11549
subst 11536 10555 10611 29340 29341
subst 11540 9 10611 29342 27863
intro 29343
gen 29344
mp 29329 29337 29345
gen 29346
mp 16 29326 29347
intro 29348
+ 6 208
s 11537
= 29350 29351
imp 10 29352
all 29353
+ 208 0
= 29355 6678
ind 10
+ 6 0
= 29358 1
subst 28004 1 6677 29287 28026
add0 208
law 29361
subst 29359 208 6678 29360 29362
mp 29356 29357 29363
+ 183 6
= 29365 1
s 7
s 23239
= 29368 1
s 9
s 11525
= 29371 208
refl 29370
law 29373
subst 29372 9 11537 27864 29374
= 29368 208
refl 29367
law 29377
subst 29376 7 9 2668 29378
subst 29369 29370 29351 29375 29379
addS 6 1
law 29381
subst 29366 29367 29351 29380 29382
intro 29383
gen 29384
mp 29354 29364 29385
gen 29386
mp 12 29349 29387
intro 29388
+ 0 208
= 29390 208
imp 3 29391
all 29392
= 25393 0
ind 3
mp 29394 29395 25395
+ 0 6
= 29397 1
s 2
s 15253
= 29400 208
refl 29399
law 29402
subst 29401 2 1 2668 29403
addS 0 1
law 29405
subst 29398 29399 208 29404 29406
intro 29407
gen 29408
mp 29393 29396 29409
mp 4 29389 29410"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 8
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 8
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 10
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 6
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 1
theorem result19 : part19.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part19.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 8 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 8 result14
    (link Peanis.Theory.pa target part14.rest 10 result15
    (link Peanis.Theory.pa target part15.rest 2 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 6 result18
    (link Peanis.Theory.pa target part18.rest 1 result19 bodyOk))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 * n4) = n3))))))))) :=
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
