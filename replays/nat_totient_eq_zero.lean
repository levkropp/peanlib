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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n6
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
* 4 2
v n7
= 48 49
imp 50 8
all 51
imp 52 8
= 48 31
imp 54 8
all 55
imp 56 8
= 2 1
imp 57 58
imp 53 59
all 60
s 29
+ 62 2
s 22
* 64 31
s 65
= 63 66
imp 67 8
all 68
imp 69 8
* 2 66
+ 71 29
= 38 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 70 77
imp 78 8
imp 61 79
imp 61 8
= 30 66
imp 82 8
all 83
imp 84 8
+ 71 4
= 38 86
imp 87 8
all 88
imp 89 8
imp 90 8
imp 85 91
imp 92 8
imp 81 93
imp 94 8
imp 80 95
imp 96 8
imp 47 97
imp 28 98
all 99
all 100
s 31
+ 102 2
s 38
* 104 4
s 105
= 103 106
imp 107 8
all 108
imp 109 8
* 2 106
+ 111 31
= 12 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 110 117
imp 118 8
imp 119 8
imp 101 120
imp 121 8
imp 122 8
imp 21 123
imp 124 8
imp 125 8
all 126
imp 127 8
imp 128 8
all 129
imp 130 8
= 2 0
imp 131 132
all 133
imp 134 132
imp 132 134
imp 136 8
imp 135 137
imp 138 8
all 139"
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
+ 51 1
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 0
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
= 184 0
imp 247 89
all 248
imp 249 89
* 183 127
s 251
= 7 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 5
= 142 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
v n6
= 59 266
imp 267 89
all 268
imp 269 89
= 59 127
imp 271 89
all 272
imp 273 89
= 1 51
imp 274 275
imp 270 276
all 277
s 6
+ 279 1
s 183
* 281 127
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 6
= 142 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 278 296
imp 278 89
= 7 283
imp 299 89
all 300
imp 301 89
+ 288 5
= 142 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 302 308
imp 309 89
imp 298 310
imp 311 89
imp 297 312
imp 313 89
imp 265 314
imp 250 315
all 316
all 317
imp 246 89
imp 318 319
imp 320 89
imp 321 89
imp 246 322
imp 323 89
imp 324 89
all 325
imp 326 89
imp 327 89
all 328
imp 329 89
all 330
= 231 6
imp 332 89
all 333
imp 334 89
all 335
= 231 17
imp 337 89
all 338
imp 339 89
= 231 5
imp 341 89
all 342
imp 343 89
= 231 69
imp 345 89
all 346
imp 347 89
imp 344 348
imp 340 349
all 350
all 351
* 127 1
= 353 17
imp 354 89
all 355
imp 356 89
= 353 69
imp 358 89
all 359
imp 360 89
imp 357 361
all 362
all 363
all 364
imp 188 123
all 366
all 367
= 25 69
imp 369 89
all 370
imp 371 89
imp 344 372
all 373
all 374
= 8 127
imp 376 89
all 377
imp 378 89
= 59 17
imp 380 89
all 381
imp 382 89
imp 379 383
imp 344 384
all 385
imp 136 89
imp 386 387
imp 388 89
imp 389 89
imp 344 390
imp 391 89
imp 392 89
all 393
imp 394 89
all 395
all 396
s 127
= 7 398
imp 399 89
all 400
imp 401 89
* 398 1
+ 403 5
= 404 17
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
imp 411 89
all 412
imp 413 89
all 414
all 415
* 252 1
+ 417 5
= 418 142
imp 419 89
all 420
imp 421 89
imp 422 89
imp 256 423
imp 424 89
imp 425 265
all 426
all 427
all 428
all 429
imp 265 89
all 431
imp 432 89
all 433
all 434
all 435
imp 344 212
all 437
* 5 5
* 5 439
s 440
= 58 441
imp 442 89
all 443
imp 444 89
imp 344 445
all 446
* 127 17
* 448 59
* 163 70
= 449 450
all 451
all 452
all 453
all 454
= 231 142
imp 456 89
all 457
imp 458 89
= 8 142
imp 460 89
all 461
imp 462 89
v n5
= 59 464
imp 465 89
all 466
imp 467 89
imp 463 468
imp 344 469
all 470
= 25 127
imp 472 89
all 473
imp 474 89
= 7 17
imp 476 89
all 477
imp 478 89
* 183 464
s 480
* 481 5
* 398 464
s 483
* 484 1
s 485
= 482 486
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 479 493
imp 475 494
imp 471 495
imp 459 496
all 497
all 498
all 499
all 500
s 70
* 5 502
+ 503 1
* 17 504
s 505
s 69
* 507 502
= 506 508
all 509
all 510
all 511
imp 219 274
imp 344 513
all 514
= 7 127
imp 516 89
all 517
imp 518 89
* 6 142
s 520
* 521 1
* 398 142
s 523
* 524 17
s 525
= 522 526
imp 527 89
all 528
imp 529 89
imp 519 530
all 531
imp 532 89
all 533
imp 534 89
imp 515 535
imp 340 536
all 537
all 538
s 403
+ 448 5
* 540 541
+ 17 542
* 1 541
+ 544 17
* 545 398
+ 546 5
= 543 547
all 548
all 549
all 550
all 551
= 184 524
imp 553 89
all 554
imp 555 89
* 1 524
+ 557 17
= 464 558
imp 559 89
all 560
imp 561 89
imp 562 89
imp 556 563
imp 564 89
* 524 1
= 566 5
imp 567 89
all 568
imp 569 89
+ 464 5
= 571 558
imp 572 89
all 573
imp 574 89
imp 575 89
imp 556 576
imp 577 89
imp 570 578
imp 565 579
all 580
all 581
all 582
all 583
all 584
= 231 127
imp 586 89
all 587
imp 588 89
= 59 142
imp 590 89
all 591
imp 592 89
imp 379 593
imp 344 594
all 595
= 5 558
imp 597 89
all 598
imp 599 89
imp 600 89
imp 556 601
imp 602 89
= 184 464
imp 604 89
all 605
imp 606 89
* 183 266
s 608
= 7 609
imp 610 89
all 611
imp 612 89
v n7
* 1 609
+ 615 5
= 614 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 613 621
imp 622 89
= 127 616
imp 624 89
all 625
imp 626 89
imp 627 89
imp 613 628
imp 629 89
imp 623 630
imp 607 631
all 632
all 633
imp 634 89
imp 603 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 379 640
imp 596 641
imp 589 642
all 643
all 644
all 645
all 646
imp 265 463
all 648
all 649
all 650
all 651
imp 215 479
all 653
all 654
s 142
+ 656 1
s 464
= 657 658
imp 659 89
all 660
imp 661 89
* 656 5
+ 663 127
= 664 464
* 656 1
+ 666 17
= 667 464
imp 668 219
imp 665 669
imp 662 670
all 671
all 672
all 673
all 674
all 675
all 676
= 184 398
imp 678 89
all 679
imp 680 89
+ 403 17
= 682 142
imp 683 89
all 684
imp 685 89
imp 686 89
imp 681 687
imp 688 89
= 404 142
imp 690 89
all 691
imp 692 89
imp 693 89
imp 402 694
imp 695 89
imp 696 119
imp 689 697
all 698
all 699
all 700
all 701
imp 265 425
all 703
all 704
all 705
all 706
= 7 524
imp 708 89
all 709
imp 710 89
+ 557 5
= 464 712
imp 713 89
all 714
imp 715 89
imp 716 89
imp 711 717
imp 718 89
imp 719 119
imp 565 720
all 721
all 722
all 723
all 724
all 725
= 143 5
imp 727 89
all 728
imp 729 89
* 183 142
s 731
= 7 732
imp 733 89
all 734
imp 735 89
* 1 732
+ 737 5
= 127 738
imp 739 89
all 740
imp 741 89
imp 742 89
imp 736 743
imp 744 89
imp 623 745
imp 607 746
all 747
all 748
imp 749 89
all 750
imp 751 89
imp 730 752
imp 386 753
imp 344 754
all 755
all 756
all 757
all 758
+ 398 1
s 663
= 760 761
imp 762 89
all 763
imp 764 89
* 1 761
+ 766 127
= 17 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 765 772
imp 773 89
= 184 266
imp 775 89
all 776
imp 777 89
* 183 614
s 779
= 7 780
imp 781 89
all 782
imp 783 89
v n8
* 1 780
+ 786 5
= 785 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 784 792
imp 793 89
imp 794 265
imp 778 795
all 796
all 797
imp 798 89
imp 774 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 804 89
all 805
imp 806 89
all 807
all 808
all 809
all 810
* 183 785
s 812
= 7 813
imp 814 89
all 815
imp 816 89
v n9
* 1 813
+ 819 5
= 818 820
imp 821 89
all 822
imp 823 89
imp 824 89
imp 817 825
imp 826 89
imp 827 623
imp 607 828
all 829
all 830
= 184 127
imp 832 89
all 833
imp 834 89
= 464 738
imp 836 89
all 837
imp 838 89
imp 839 89
imp 736 840
imp 841 89
imp 842 623
imp 835 843
imp 831 844
all 845
all 846
all 847
all 848
all 849
all 850
all 851
= 59 785
imp 853 89
all 854
imp 855 89
imp 856 276
all 857
imp 858 296
imp 858 89
imp 860 310
imp 861 89
imp 859 862
imp 863 89
imp 265 864
imp 778 865
all 866
all 867
imp 774 89
imp 868 869
imp 870 89
imp 871 89
imp 246 872
imp 873 89
imp 874 89
all 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 593 276
all 881
imp 882 89
s 266
= 184 884
imp 885 89
all 886
imp 887 89
imp 888 865
all 889
all 890
s 656
* 892 5
s 893
= 760 894
imp 895 89
all 896
imp 897 89
* 1 894
+ 899 127
= 17 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 898 905
imp 906 89
imp 907 89
imp 891 908
imp 909 89
imp 910 89
imp 246 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 883 919
imp 880 920
all 921
all 922
all 923
s 398
+ 925 1
= 926 894
imp 927 89
all 928
imp 929 89
+ 899 398
= 17 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 930 936
imp 937 89
imp 938 89
imp 891 939
imp 940 89
imp 941 89
imp 246 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 882 950
imp 880 951
all 952
all 953
all 954
imp 880 89
all 956
imp 957 89
all 958
all 959
= 59 614
imp 961 89
all 962
imp 963 89
imp 964 276
all 965
imp 966 296
imp 966 89
imp 968 310
imp 969 89
imp 967 970
imp 971 89
imp 265 972
imp 250 973
all 974
all 975
= 760 233
imp 977 89
all 978
imp 979 89
+ 238 127
= 17 981
imp 982 89
all 983
imp 984 89
imp 985 89
imp 980 986
imp 987 89
imp 988 89
imp 976 989
imp 990 89
imp 991 89
imp 246 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 1000 206
all 1001
all 1002
= 184 614
imp 1004 89
all 1005
imp 1006 89
= 59 818
imp 1008 89
all 1009
imp 1010 89
imp 1011 276
all 1012
imp 1013 296
imp 1013 89
imp 1015 310
imp 1016 89
imp 1014 1017
imp 1018 89
imp 265 1019
imp 1007 1020
all 1021
all 1022
* 658 5
s 1024
= 760 1025
imp 1026 89
all 1027
imp 1028 89
* 1 1025
+ 1030 127
= 17 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1029 1036
imp 1037 89
imp 1038 89
imp 1023 1039
imp 1040 89
imp 1041 89
imp 246 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 593 275
imp 468 1051
all 1052
imp 1053 209
imp 1053 89
imp 1055 119
imp 1056 89
imp 1054 1057
imp 1058 89
imp 1059 89
imp 1050 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 919 1065
all 1066
all 1067
all 1068
= 657 1025
imp 1070 89
all 1071
imp 1072 89
+ 1030 142
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 1081 89
imp 1023 1082
imp 1083 89
imp 1084 89
imp 246 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1050 119
imp 1093 1094
all 1095
all 1096
all 1097
all 1098
s 614
= 184 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 1020
all 1105
all 1106
s 658
* 1108 5
s 1109
= 760 1110
imp 1111 89
all 1112
imp 1113 89
* 1 1110
+ 1115 127
= 17 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1114 1121
imp 1122 89
imp 1123 89
imp 1107 1124
imp 1125 89
imp 1126 89
imp 246 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
= 1 6
imp 1053 1136
= 1 5
imp 1055 1138
imp 1139 89
imp 1137 1140
imp 1141 89
imp 1135 1142
imp 1093 1143
all 1144
all 1145
all 1146
all 1147
+ 785 266
= 184 1149
imp 1150 89
all 1151
imp 1152 89
v n10
= 59 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 276
all 1159
imp 1160 296
imp 1160 89
imp 1162 310
imp 1163 89
imp 1161 1164
imp 1165 89
imp 265 1166
imp 1153 1167
all 1168
all 1169
+ 266 142
s 1171
* 1172 5
s 1173
= 760 1174
imp 1175 89
all 1176
imp 1177 89
* 1 1174
+ 1179 127
= 17 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1178 1185
imp 1186 89
imp 1187 89
imp 1170 1188
imp 1189 89
imp 1190 89
imp 246 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
+ 127 17
= 8 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
imp 136 1205
imp 1206 89
imp 1199 1207
all 1208
all 1209
imp 880 1210
all 1211
all 1212
all 1213
= 184 785
imp 1215 89
all 1216
imp 1217 89
imp 1218 1167
all 1219
all 1220
* 884 5
s 1222
= 657 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 142
= 17 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
imp 1236 89
imp 1221 1237
imp 1238 89
imp 1239 89
imp 246 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1007 1167
all 1249
all 1250
imp 1251 1039
imp 1252 89
imp 1253 89
imp 246 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 123
imp 1248 1263
imp 147 1264
all 1265
all 1266
all 1267
all 1268
all 1269
= 70 5
imp 1271 89
all 1272
imp 1273 89
imp 207 123
imp 1274 1275
all 1276
all 1277
= 48 5
imp 1279 89
all 1280
imp 1281 89
imp 1282 206
all 1283
imp 383 119
imp 1274 1285
all 1286
all 1287
= 59 51
imp 1289 89
all 1290
imp 1291 89
imp 1292 275
all 1293
imp 383 1293
all 1295
imp 89 89
imp 1296 1297
imp 1297 1296
imp 1299 89
imp 1298 1300
imp 1301 89
all 1302
imp 383 275
imp 1292 1304
all 1305
imp 1306 1297
imp 1297 1306
imp 1308 89
imp 1307 1309
imp 1310 89
all 1311
= 184 51
imp 1313 89
all 1314
imp 1315 89
imp 1292 276
all 1317
imp 1318 296
imp 1318 89
imp 1320 310
imp 1321 89
imp 1319 1322
imp 1323 89
imp 265 1324
imp 1316 1325
all 1326
all 1327
s 51
* 1329 5
s 1330
= 760 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 127
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
imp 1344 89
imp 1328 1345
imp 1346 89
imp 1347 89
imp 246 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 275
all 1357
imp 778 973
all 1359
all 1360
imp 1361 869
imp 1362 89
imp 1363 89
imp 246 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 344
imp 340 1373
all 1374
all 1375
imp 102 276
all 1377
imp 1378 296
imp 1378 89
imp 1380 310
imp 1381 89
imp 1379 1382
imp 1383 89
imp 265 1384
imp 250 1385
all 1386
all 1387
imp 1388 989
imp 1389 89
imp 1390 89
imp 246 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 206
all 1400
imp 1372 206
all 1402
imp 206 1403
imp 1403 206
hyp
imp 1372 89
all 1407
spec 959 1 1406
spec 958 1 1409
= 0 1
imp 1411 89
imp 344 1412
spec 204 0 1406
spec 1413 1 1414
imp 1007 865
all 1416
all 1417
imp 1418 1039
imp 1419 89
imp 1420 89
imp 246 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 344
imp 589 1430
spec 1375 5 1406
spec 1431 1 1432
= 0 5
imp 1434 89
= 2 17
imp 1436 89
all 1437
imp 1438 89
imp 1412 344
imp 112 1440
spec 225 0 1406
spec 1441 5 1442
spec 112 5 1406
mp 1439 1443 1444
= 5 0
refl 0
law 1447
subst 206 0 5 1406 1448
mp 1446 1406 1449
intro 1450
mp 1435 1445 1451
mp 340 1433 1452
mp 1372 1453 1406
mp 344 1415 1454
refl 1
law 1456
subst 1138 1 0 1406 1457
mp 1411 1455 1458
intro 1459
imp 1429 206
spec 1461 1 1406
mp 1372 1462 1406
mp 206 1460 1463
mp 89 1406 1464
intro 1465
gen 1466
mp 1408 1410 1467
intro 1468
dne 1469
intro 1470
dne 1471
intro 1472
mp 1405 1406 1473
spec 1400 1 1406
imp 607 315
all 1476
all 1477
* 398 5
s 1479
= 657 1480
imp 1481 89
all 1482
imp 1483 89
* 1 1480
+ 1485 142
= 17 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1484 1491
imp 1492 89
imp 1493 89
imp 1478 1494
imp 1495 89
imp 1496 89
imp 246 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
subst 1505 5 0 1406 1406
mp 1399 1475 1506
intro 1507
gen 1508
intro 1509
mp 1404 1474 1510
intro 1511
gen 1512
intro 1513
imp 1388 319
imp 1515 89
imp 1516 89
imp 246 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
= 657 233
imp 1526 89
all 1527
imp 1528 89
+ 238 142
= 17 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 1529 1535
imp 1536 89
imp 1537 89
imp 1388 1538
imp 1539 89
imp 1540 89
imp 246 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1399 119
imp 1549 1550
all 1551
imp 1007 1385
all 1553
all 1554
imp 1555 1082
imp 1556 89
imp 1557 89
imp 246 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1555 1039
imp 1567 89
imp 1568 89
imp 246 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 119
imp 1566 1578
all 1579
all 1580
spec 1098 0 1406
spec 1581 0 1582
spec 1552 1 1583
spec 1551 0 1584
mp 1399 1585 1406
spec 330 0 1406
mp 1525 1586 1587
intro 1588
gen 1589
mp 1401 1514 1590
intro 1591
= 5 51
imp 1593 89
+ 1329 1
= 1595 17
imp 1596 89
all 1597
imp 1598 89
= 184 1329
imp 1600 89
all 1601
imp 1602 89
imp 1603 973
all 1604
all 1605
s 1329
* 1607 5
s 1608
= 1595 1609
imp 1610 89
all 1611
imp 1612 89
* 1 1609
+ 1614 51
= 17 1615
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1613 1620
imp 1621 89
imp 1622 89
imp 1606 1623
imp 1624 89
imp 1625 89
imp 246 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
= 1595 127
imp 1635 89
all 1636
imp 1637 89
imp 1603 865
all 1639
all 1640
imp 1641 1623
imp 1642 89
imp 1643 89
imp 246 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 1430
imp 1638 1653
= 1595 142
imp 1655 89
all 1656
imp 1657 89
imp 1603 1020
all 1659
all 1660
= 657 1609
imp 1662 89
all 1663
imp 1664 89
+ 1614 142
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1665 1671
imp 1672 89
imp 1673 89
imp 1661 1674
imp 1675 89
imp 1676 89
imp 246 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1218 1020
all 1686
all 1687
= 760 1223
imp 1689 89
all 1690
imp 1691 89
+ 1228 127
= 17 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1692 1698
imp 1699 89
imp 1700 89
imp 1688 1701
imp 1702 89
imp 1703 89
imp 246 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 123
imp 1685 1713
imp 1658 1714
all 1715
imp 1603 1167
all 1717
all 1718
imp 1719 1674
imp 1720 89
imp 1721 89
imp 246 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 1263
imp 1638 1731
all 1732
all 1733
v n11
= 59 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 276
all 1740
imp 1741 296
imp 1741 89
imp 1743 310
imp 1744 89
imp 1742 1745
imp 1746 89
imp 265 1747
imp 1218 1748
all 1749
all 1750
imp 1751 1237
imp 1752 89
imp 1753 89
imp 246 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1007 1748
all 1763
all 1764
imp 1765 1039
imp 1766 89
imp 1767 89
imp 246 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 123
imp 1762 1777
imp 147 1778
all 1779
all 1780
all 1781
spec 1269 5 1406
spec 1782 1329 1783
spec 1734 5 1784
spec 1716 51 1785
spec 1654 1 1786
mp 1599 1787 1406
imp 274 1293
all 1789
imp 1316 973
all 1791
all 1792
= 231 1331
imp 1794 89
all 1795
imp 1796 89
+ 1336 0
= 17 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1797 1803
imp 1804 89
imp 1805 89
imp 1793 1806
imp 1807 89
imp 1808 89
imp 246 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1316 865
all 1818
all 1819
imp 1820 1345
imp 1821 89
imp 1822 89
imp 246 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 593 1293
all 1832
= 926 1609
imp 1834 89
all 1835
imp 1836 89
+ 1614 398
= 17 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1837 1843
imp 1844 89
imp 1845 89
imp 1641 1846
imp 1847 89
imp 1848 89
imp 246 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1833 1857
imp 1831 1858
imp 778 1020
all 1860
all 1861
imp 1862 869
imp 1863 89
imp 1864 89
imp 246 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 468 276
all 1874
imp 888 1020
all 1876
all 1877
imp 1878 939
imp 1879 89
imp 1880 89
imp 246 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1875 1889
imp 1873 1890
all 1891
spec 954 5 1406
spec 1892 51 1893
spec 1859 0 1894
imp 102 275
imp 274 1896
all 1897
imp 1898 89
imp 976 319
imp 1900 89
imp 1901 89
imp 246 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 250 865
all 1911
all 1912
imp 1913 989
imp 1914 89
imp 1915 89
imp 246 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 593 1896
all 1925
imp 1926 89
imp 1927 1831
imp 1924 1928
imp 1875 89
imp 1878 908
imp 1931 89
imp 1932 89
imp 246 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1930 1941
imp 1873 1942
all 1943
spec 923 5 1406
spec 1944 0 1945
spec 1929 0 1946
spec 330 5 1406
mp 1910 1947 1948
= 51 5
= 1595 5
imp 1951 89
all 1952
imp 1953 89
= 51 1
imp 1955 89
imp 1954 1956
spec 204 51 1406
spec 1957 5 1958
mp 1599 1959 1406
= 1 17
refl 5
law 1962
subst 1961 5 51 1406 1963
mp 1950 1960 1964
intro 1965
= 70 0
imp 1967 89
all 1968
imp 1969 89
= 70 17
imp 1971 89
all 1972
imp 1973 89
spec 1897 5 1406
spec 92 5 1406
mp 1974 1975 1976
spec 102 5 1406
mp 1970 1977 1978
mp 1593 1966 1979
intro 1980
mp 1899 1949 1981
mp 1817 1895 1982
imp 1790 1297
imp 1297 1790
imp 1985 89
imp 1984 1986
spec 1302 5 1406
mp 1985 1406 1406
intro 1989
intro 1990
mp 1987 1988 1991
intro 1992
dne 1993
intro 1406
mp 1297 1994 1995
mp 1790 1983 1996
mp 1634 1788 1997
mp 1372 1998 1406
intro 1999
imp 1950 89
imp 1956 1954
imp 344 2002
spec 225 51 1406
spec 2003 5 2004
mp 340 2005 1406
refl 51
law 2007
subst 275 51 5 1406 2008
mp 1593 1406 2009
intro 2010
mp 2001 2006 2011
mp 1599 2000 2012
mp 344 1406 2013
intro 2014
imp 1955 344
spec 125 51 1406
spec 2016 1 2017
spec 1357 1 1406
subst 1505 5 51 1406 1406
mp 1356 2019 2020
subst 1138 1 51 2021 1457
mp 1955 2018 2022
mp 344 1406 2023
intro 2024
mp 1594 2015 2025
intro 2026
dne 2027
intro 2028
intro 2029
gen 2030
gen 2031
mp 1376 1592 2032
intro 2033
= 1595 1331
imp 2035 89
all 2036
imp 2037 89
+ 1336 51
= 17 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2038 2044
imp 2045 89
imp 2046 89
imp 1328 2047
imp 2048 89
imp 2049 89
imp 246 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
= 657 1331
imp 2059 89
all 2060
imp 2061 89
+ 1336 142
= 17 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2062 2068
imp 2069 89
imp 2070 89
imp 1328 2071
imp 2072 89
imp 2073 89
imp 246 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 1356 119
imp 2082 2083
all 2084
imp 1007 1325
all 2086
all 2087
imp 2088 1082
imp 2089 89
imp 2090 89
imp 246 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2088 1039
imp 2100 89
imp 2101 89
imp 246 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 119
imp 2099 2111
all 2112
all 2113
spec 1098 51 1406
spec 2114 51 2115
spec 2085 1 2116
spec 2084 51 2117
mp 1356 2118 1406
imp 1292 1896
all 2120
imp 250 1325
all 2122
all 2123
imp 2124 319
imp 2125 89
imp 2126 89
imp 246 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2124 989
imp 2136 89
imp 2137 89
imp 246 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
= 926 1331
imp 2147 89
all 2148
imp 2149 89
+ 1336 398
= 17 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2150 2156
imp 2157 89
imp 2158 89
imp 1328 2159
imp 2160 89
imp 2161 89
imp 246 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2121 2170
imp 2146 2171
imp 778 1325
all 2173
all 2174
imp 2175 869
imp 2176 89
imp 2177 89
imp 246 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 888 1325
all 2187
all 2188
imp 2189 939
imp 2190 89
imp 2191 89
imp 246 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 1318 2200
imp 2186 2201
all 2202
spec 954 51 1406
spec 2203 0 2204
spec 2172 0 2205
spec 330 51 1406
mp 2135 2206 2207
imp 2121 1297
imp 1297 2121
imp 2210 89
imp 2209 2211
spec 1311 0 1406
mp 2210 1406 1406
intro 2214
intro 2215
mp 2212 2213 2216
intro 2217
dne 2218
mp 1297 2219 1995
mp 2121 2208 2220
mp 2058 2119 2221
intro 2222
gen 2223
mp 1358 2034 2224
intro 2225
intro 1995
mp 1307 1406 2227
spec 1293 1 1406
mp 1292 2229 1406
intro 2230
intro 2231
gen 2232
intro 2233
mp 1308 2228 2234
intro 2235
gen 2236
mp 1312 2226 2237
intro 2238
mp 1298 1406 2227
mp 1299 2240 2234
intro 2241
gen 2242
mp 1303 2239 2243
intro 2244
spec 1287 1 1406
spec 1286 51 2246
mp 1292 2247 1406
spec 97 1 1406
mp 97 2248 2249
intro 2250
gen 2251
mp 1294 2245 2252
intro 2253
imp 1446 89
= 17 1
imp 379 2256
imp 136 2257
spec 229 5 1406
spec 2258 1 2259
= 353 5
imp 2261 89
all 2262
imp 2263 89
imp 207 136
imp 2264 2265
spec 1277 5 1406
spec 2266 1 2267
mp 1274 2268 1406
mp 207 2269 1406
mp 123 2260 2270
spec 1277 1 1406
spec 1276 5 2272
mp 383 2273 1406
mp 2255 2274 1406
mp 219 2271 2275
mp 119 1406 2276
intro 2277
subst 1961 5 0 1406 1963
subst 119 0 5 2279 1406
intro 2280
= 48 17
imp 2282 89
all 2283
imp 2284 89
spec 1283 5 1406
subst 274 1 0 1406 1406
mp 2285 2286 2287
mp 1446 2281 2288
subst 1138 1 5 2289 1457
mp 119 1406 2290
intro 2291
mp 207 2278 2292
intro 2293
dne 2294
mp 119 1406 2295
intro 2296
subst 2256 0 1 1458 1406
intro 2298
spec 1283 1 1406
subst 383 5 0 1406 1406
mp 1282 2300 2301
mp 206 2299 2302
mp 119 1406 2303
intro 2304
mp 2255 2297 2305
intro 2306
dne 2307
intro 2308
intro 2309
gen 2310
gen 2311
mp 1288 2254 2312
intro 2313
spec 49 1 1406
* 0 5
= 1 2316
refl 48
law 2318
subst 2317 48 5 1406 2319
subst 2256 48 0 2315 2320
mp 1446 1406 2321
intro 2322
gen 2323
mp 1281 1406 2324
intro 2325
dne 2326
intro 2327
gen 2328
mp 1284 2314 2329
intro 2330
+ 163 1
= 2332 17
imp 2333 89
all 2334
imp 2335 89
= 128 163
imp 2337 89
all 2338
imp 2339 89
= 143 161
imp 2341 89
all 2342
imp 2343 89
= 162 5
imp 2345 89
all 2346
imp 2347 89
imp 2348 730
imp 2344 2349
+ 464 1
= 2351 17
imp 2352 89
all 2353
imp 2354 89
= 2351 5
imp 2356 89
all 2357
imp 2358 89
imp 123 2359
imp 2355 2360
all 2361
spec 140 17 1406
spec 2362 70 2363
spec 2350 5 2364
* 142 5
= 143 2366
imp 2367 89
all 2368
imp 2369 89
imp 344 2370
spec 374 17 1406
spec 2371 1 2372
spec 1441 1 1442
spec 112 1 1406
mp 112 2374 2375
subst 206 0 1 1406 1448
mp 206 1406 2377
intro 2378
mp 1412 2376 2379
mp 344 2373 2380
mp 2340 2365 2381
= 163 1
imp 2383 2348
spec 125 70 1406
spec 2384 5 2385
mp 1271 2386 1406
mp 2336 2382 2387
intro 2388
* 17 0
mul0 17
law 2391
= 163 353
refl 70
law 2394
subst 2393 1 0 1406 2395
subst 2383 2390 0 2392 2396
= 1 163
subst 2398 70 5 1406 2395
subst 2256 70 0 2397 2399
mp 1446 1406 2400
intro 2401
mp 207 2389 2402
mp 132 1406 2403
intro 2404
gen 2405
mp 1273 1406 2406
intro 2407
dne 2408
intro 2409
intro 2410
gen 2411
gen 2412
mp 1278 2331 2413
intro 2414
= 25 150
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 132 2420
+ 818 464
= 184 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 1748
all 2427
all 2428
+ 614 127
s 2430
* 2431 5
s 2432
= 657 2433
imp 2434 89
all 2435
imp 2436 89
* 1 2433
+ 2438 142
= 17 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2437 2444
imp 2445 89
imp 2446 89
imp 2429 2447
imp 2448 89
imp 2449 89
imp 246 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
+ 1154 266
= 184 2459
imp 2460 89
all 2461
imp 2462 89
v n12
= 59 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 276
all 2469
imp 2470 296
imp 2470 89
imp 2472 310
imp 2473 89
imp 2471 2474
imp 2475 89
imp 265 2476
imp 2463 2477
all 2478
all 2479
+ 785 142
s 2481
* 2482 5
s 2483
= 760 2484
imp 2485 89
all 2486
imp 2487 89
* 1 2484
+ 2489 127
= 17 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2488 2495
imp 2496 89
imp 2497 89
imp 2480 2498
imp 2499 89
imp 2500 89
imp 246 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
= 8 148
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 730 2514
imp 2515 89
imp 2509 2516
+ 1735 266
= 184 2518
imp 2519 89
all 2520
imp 2521 89
v n13
= 59 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 276
all 2528
imp 2529 296
imp 2529 89
imp 2531 310
imp 2532 89
imp 2530 2533
imp 2534 89
imp 265 2535
imp 2522 2536
all 2537
all 2538
+ 818 142
s 2540
* 2541 5
s 2542
= 760 2543
imp 2544 89
all 2545
imp 2546 89
* 1 2543
+ 2548 127
= 17 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2547 2554
imp 2555 89
imp 2556 89
imp 2539 2557
imp 2558 89
imp 2559 89
imp 246 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
+ 464 17
= 8 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2359 2574
imp 2575 89
imp 2568 2576
all 2577
= 184 818
imp 2579 89
all 2580
imp 2581 89
imp 2582 1748
all 2583
all 2584
+ 658 1
* 1100 5
s 2587
= 2586 2588
imp 2589 89
all 2590
imp 2591 89
* 1 2588
+ 2593 464
= 17 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2592 2599
imp 2600 89
imp 2601 89
imp 2585 2602
imp 2603 89
imp 2604 89
imp 246 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
= 184 1154
imp 2614 89
all 2615
imp 2616 89
imp 2617 2477
all 2618
all 2619
s 785
* 2621 5
s 2622
= 760 2623
imp 2624 89
all 2625
imp 2626 89
* 1 2623
+ 2628 127
= 17 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 2627 2634
imp 2635 89
imp 2636 89
imp 2620 2637
imp 2638 89
imp 2639 89
imp 246 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
+ 2464 266
= 184 2649
imp 2650 89
all 2651
imp 2652 89
v n14
= 59 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 276
all 2659
imp 2660 296
imp 2660 89
imp 2662 310
imp 2663 89
imp 2661 2664
imp 2665 89
imp 265 2666
imp 2653 2667
all 2668
all 2669
+ 1154 142
s 2671
* 2672 5
s 2673
= 760 2674
imp 2675 89
all 2676
imp 2677 89
* 1 2674
+ 2679 127
= 17 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2678 2685
imp 2686 89
imp 2687 89
imp 2670 2688
imp 2689 89
imp 2690 89
imp 246 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 1207
all 2700
all 2701
imp 2648 2702
imp 778 2536
all 2704
all 2705
imp 2706 869
imp 2707 89
imp 2708 89
imp 246 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
v n15
= 59 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 276
all 2723
imp 2724 296
imp 2724 89
imp 2726 310
imp 2727 89
imp 2725 2728
imp 2729 89
imp 265 2730
imp 1153 2731
all 2732
all 2733
imp 2734 1188
imp 2735 89
imp 2736 89
imp 246 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 1207
all 2746
all 2747
imp 2717 2748
all 2749
spec 1213 464 1406
spec 2750 142 2751
spec 2703 17 2752
mp 2613 2753 1406
spec 2578 1 2754
spec 2517 5 2755
imp 607 2477
all 2757
all 2758
= 2586 1480
imp 2760 89
all 2761
imp 2762 89
+ 1485 464
= 17 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 2763 2769
imp 2770 89
imp 2771 89
imp 2759 2772
imp 2773 89
imp 2774 89
imp 246 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
= 1 571
refl 143
law 2785
subst 2784 143 127 1406 2786
subst 2783 127 143 2787 1406
mp 2458 2756 2788
mp 132 1406 1406
intro 2790
intro 2791
mp 2421 2789 2792
intro 2793
dne 2794
mp 132 1406 2795
intro 2796
gen 2797
mp 146 1406 2798
intro 2799
dne 2800
intro 2801
intro 2802
intro 2803
gen 2804
gen 2805
gen 2806
gen 2807
gen 2808
mp 1270 2415 2809
intro 2810
+ 785 884
= 184 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 1167
all 2817
all 2818
+ 266 656
s 2820
* 2821 5
s 2822
= 760 2823
imp 2824 89
all 2825
imp 2826 89
* 1 2823
+ 2828 127
= 17 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 2827 2834
imp 2835 89
imp 2836 89
imp 2819 2837
imp 2838 89
imp 2839 89
imp 246 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
+ 127 183
= 8 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 136 2854
imp 2855 89
imp 2848 2856
all 2857
imp 1209 2858
all 2859
+ 614 0
= 184 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 1020
all 2866
all 2867
+ 464 0
s 2869
* 2870 5
s 2871
= 760 2872
imp 2873 89
all 2874
imp 2875 89
* 1 2872
+ 2877 127
= 17 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2876 2883
imp 2884 89
imp 2885 89
imp 2868 2886
imp 2887 89
imp 2888 89
imp 246 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
+ 17 0
= 8 2898
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
imp 123 2903
imp 2904 89
imp 2897 2905
all 2906
ind 1209
imp 2256 136
spec 125 5 1406
spec 2909 1 2910
= 2586 1223
imp 2912 89
all 2913
imp 2914 89
+ 1228 464
= 17 2916
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 2915 2921
imp 2922 89
imp 2923 89
imp 1221 2924
imp 2925 89
imp 2926 89
imp 246 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 1221 1701
imp 2936 89
imp 2937 89
imp 246 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 2256
imp 2935 2947
= 657 2588
imp 2949 89
all 2950
imp 2951 89
+ 2593 142
= 17 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2952 2958
imp 2959 89
imp 2960 89
imp 2585 2961
imp 2962 89
imp 2963 89
imp 246 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
= 760 2588
imp 2973 89
all 2974
imp 2975 89
+ 2593 127
= 17 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 2976 2982
imp 2983 89
imp 2984 89
imp 2585 2985
imp 2986 89
imp 2987 89
imp 246 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 119
imp 2972 2997
all 2998
imp 1007 2477
all 3000
all 3001
imp 3002 1082
imp 3003 89
imp 3004 89
imp 246 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3002 1039
imp 3014 89
imp 3015 89
imp 246 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 119
imp 3013 3025
all 3026
all 3027
spec 1098 127 1406
spec 3028 17 3029
spec 2999 5 3030
spec 2948 1 3031
mp 1093 3032 1406
imp 607 1167
all 3034
all 3035
imp 3036 1494
imp 3037 89
imp 3038 89
imp 246 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
add0 17
law 3048
subst 3047 2898 17 3049 1406
mp 1050 3033 3050
mp 119 2911 3051
mp 123 1406 3052
+ 5 0
= 1 3054
spec 125 1 1406
spec 124 3054 3056
= 1 2898
add0 5
law 3059
refl 3054
law 3061
subst 3058 3054 5 3060 3062
subst 1961 5 1 3051 1963
subst 119 5 3054 3063 3064
mp 3055 3057 3065
mp 2902 3053 3066
intro 3067
intro 3068
gen 3069
mp 2907 2908 3070
+ 818 614
= 184 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 1748
all 3077
all 3078
+ 614 464
s 3080
* 3081 5
s 3082
= 760 3083
imp 3084 89
all 3085
imp 3086 89
* 1 3083
+ 3088 127
= 17 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 3087 3094
imp 3095 89
imp 3096 89
imp 3079 3097
imp 3098 89
imp 3099 89
imp 246 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 778 2477
all 3111
all 3112
imp 3113 869
imp 3114 89
imp 3115 89
imp 246 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
spec 959 142 1406
spec 3127 150 3128
= 143 17
imp 3130 89
all 3131
imp 3132 89
+ 142 398
= 25 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3133 3139
imp 3140 89
+ 142 127
= 8 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 730 3147
imp 3148 89
= 59 1171
imp 3150 89
all 3151
imp 3152 89
imp 3153 275
imp 964 3154
all 3155
imp 3156 89
+ 464 656
= 8 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 2359 3163
imp 3164 89
imp 3156 209
imp 3157 119
imp 3167 89
imp 3166 3168
s 3072
= 184 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 1748
all 3175
all 3176
s 3081
* 3178 5
s 3179
= 657 3180
imp 3181 89
all 3182
imp 3183 89
* 1 3180
+ 3185 142
= 17 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3184 3191
imp 3192 89
imp 3193 89
imp 3177 3194
imp 3195 89
imp 3196 89
imp 246 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
+ 1154 785
= 184 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 2477
all 3211
all 3212
s 1149
* 3214 5
s 3215
= 657 3216
imp 3217 89
all 3218
imp 3219 89
* 1 3216
+ 3221 142
= 17 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 3220 3227
imp 3228 89
imp 3229 89
imp 3213 3230
imp 3231 89
imp 3232 89
imp 246 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
s 3206
= 184 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 2477
all 3247
all 3248
s 3214
* 3250 5
s 3251
= 760 3252
imp 3253 89
all 3254
imp 3255 89
* 1 3252
+ 3257 127
= 17 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
imp 3256 3263
imp 3264 89
imp 3265 89
imp 3249 3266
imp 3267 89
imp 3268 89
imp 246 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
= 59 3080
imp 3278 89
all 3279
imp 3280 89
imp 3281 275
imp 856 3282
all 3283
imp 3284 1136
imp 3284 89
imp 3286 1138
imp 3287 89
imp 3285 3288
imp 3289 89
imp 3277 3290
imp 3241 3291
+ 1735 818
= 184 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 2536
all 3298
all 3299
* 3170 5
s 3301
= 657 3302
imp 3303 89
all 3304
imp 3305 89
* 1 3302
+ 3307 142
= 17 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3306 3313
imp 3314 89
imp 3315 89
imp 3300 3316
imp 3317 89
imp 3318 89
imp 246 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
s 3293
= 184 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 2536
all 3333
all 3334
s 3170
* 3336 5
s 3337
= 760 3338
imp 3339 89
all 3340
imp 3341 89
* 1 3338
+ 3343 127
= 17 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3342 3349
imp 3350 89
imp 3351 89
imp 3335 3352
imp 3353 89
imp 3354 89
imp 246 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
= 59 1149
imp 3364 89
all 3365
imp 3366 89
imp 3367 275
imp 1011 3368
all 3369
imp 3370 1136
imp 3370 89
imp 3372 1138
imp 3373 89
imp 3371 3374
imp 3375 89
imp 3363 3376
imp 3327 3377
all 3378
imp 1007 2667
all 3380
all 3381
imp 3382 1082
imp 3383 89
imp 3384 89
imp 246 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 1104 2667
all 3394
all 3395
imp 3396 1124
imp 3397 89
imp 3398 89
imp 246 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 1158 1051
all 3408
imp 3409 1136
imp 3409 89
imp 3411 1138
imp 3412 89
imp 3410 3413
imp 3414 89
imp 3407 3415
imp 3393 3416
all 3417
all 3418
spec 1147 464 1406
spec 3419 148 3420
spec 3379 1 3421
spec 3292 5 3422
mp 3108 3423 1406
+ 142 183
s 148
+ 464 398
= 3427 1
+ 17 142
+ 51 3429
+ 464 127
s 3431
= 1 3432
= 3432 1
+ 3429 51
+ 127 464
+ 3436 51
= 3437 1
+ 51 142
+ 17 3439
+ 127 231
+ 51 128
= 3441 3442
+ 142 8
+ 5 143
= 3444 3445
all 3446
spec 34 17 1406
spec 3447 51 3448
spec 3443 142 3449
+ 142 51
+ 17 3451
+ 464 51
+ 127 3453
= 3454 128
+ 1 464
= 2351 3456
spec 15 142 1406
spec 3457 51 3458
refl 3452
law 3460
subst 3455 3451 3439 3459 3461
+ 3436 1
+ 127 2351
= 3463 3464
+ 142 5
+ 3466 1
= 3467 3444
all 3468
spec 23 17 1406
spec 3469 142 3470
spec 3465 51 3471
subst 3438 3452 3440 3462 3472
subst 3438 3440 3430 3450 3473
s 3429
= 1 3437
+ 3429 0
s 3477
+ 3436 0
s 3479
= 3480 208
add0 3429
law 3482
refl 3478
law 3484
subst 3481 3477 3429 3483 3485
addS 3429 0
law 3487
subst 3438 3478 3475 3486 3488
refl 3435
law 3490
subst 3476 3435 3475 3489 3491
= 3432 208
spec 3457 17 3458
refl 3426
law 3495
subst 3493 148 3429 3494 3496
subst 3434 3475 3435 3492 3497
subst 3434 3435 3430 3474 3498
subst 3433 3426 3430 3499 3496
+ 51 17
+ 142 3501
+ 51 127
+ 464 3503
= 3504 1
+ 51 148
+ 51 3431
= 3507 231
refl 3506
law 3509
subst 3508 148 3429 3494 3510
+ 464 231
+ 51 2351
= 3512 3513
+ 266 8
+ 266 1
+ 5 3516
= 3515 3517
all 3518
spec 34 142 1406
spec 3519 51 3520
spec 3514 17 3521
subst 3505 3506 3430 3511 3522
= 3427 2351
= 398 1
+ 17 51
+ 1 127
= 128 3527
spec 15 17 1406
spec 3528 51 3529
+ 127 51
= 1 3531
= 3531 1
s 2898
+ 127 0
s 3535
= 3536 208
refl 3534
law 3538
subst 3537 2898 17 3049 3539
addS 17 0
law 3541
subst 3533 3534 183 3540 3542
refl 3526
law 3544
subst 3532 3526 183 3543 3545
subst 3525 3526 3501 3530 3546
refl 3425
law 3548
subst 3524 183 3501 3547 3549
subst 3428 3502 3430 3523 3550
subst 3428 3430 3426 3500 3551
subst 2783 3425 3426 3552 1406
mp 3205 3424 3553
mp 3167 1406 1406
intro 3555
intro 3556
mp 3169 3554 3557
intro 3558
dne 3559
mp 3157 3560 1406
subst 1961 5 1 3561 1963
= 8 3134
imp 3563 89
all 3564
imp 3565 89
mp 730 1406 1406
+ 3142 1
= 3568 3134
imp 3569 89
all 3570
imp 3571 89
+ 464 142
= 25 3573
imp 3574 89
all 3575
imp 3576 89
+ 3573 1
= 3578 5
imp 3579 89
all 3580
imp 3581 89
imp 3582 123
imp 3577 3583
spec 140 1 1406
spec 139 1200 3585
spec 3584 2849 3586
mp 3146 3587 1406
= 128 398
imp 3589 89
all 3590
imp 3591 89
= 143 142
imp 3593 89
all 3594
imp 3595 89
= 2351 464
imp 3597 89
all 3598
imp 3599 89
= 3578 571
imp 3601 89
all 3602
imp 3603 89
imp 730 3604
imp 3600 3605
= 3516 266
imp 3607 89
all 3608
imp 3609 89
+ 266 17
+ 3611 1
+ 266 5
= 3612 3613
imp 3614 89
all 3615
imp 3616 89
imp 123 3617
imp 3610 3618
all 3619
+ 614 1
= 3621 127
imp 3622 89
all 3623
imp 3624 89
+ 614 17
+ 3626 1
= 3627 150
imp 3628 89
all 3629
imp 3630 89
imp 123 3631
imp 3625 3632
all 3633
all 3634
spec 159 127 1406
spec 3635 127 3636
spec 3620 17 3637
spec 3606 183 3638
spec 107 127 1406
mp 3596 3639 3640
spec 117 17 1406
mp 3592 3641 3642
mp 3572 3588 3643
mp 3566 3567 3644
intro 3645
subst 3165 1 5 3562 3646
mp 3141 1406 3647
intro 3648
mp 3166 1406 1406
intro 3650
intro 3651
mp 3169 3554 3652
intro 3653
dne 3654
mp 3156 3655 1406
subst 1961 5 208 3656 1963
= 7 3134
imp 3658 89
all 3659
imp 3660 89
= 143 6
imp 3662 89
all 3663
imp 3664 89
= 3516 17
imp 3666 89
all 3667
imp 3668 89
= 3516 5
imp 3670 89
all 3671
imp 3672 89
imp 123 3673
imp 3669 3674
all 3675
spec 140 127 1406
spec 3676 1 3677
spec 2361 208 3678
mp 730 3679 1406
spec 117 1 1406
mp 117 3680 3681
mp 3665 1406 3682
= 7 6
imp 3684 89
all 3685
imp 3686 89
= 184 183
imp 3688 89
all 3689
imp 3690 89
imp 201 201
imp 3691 3692
= 760 17
imp 3694 89
all 3695
imp 3696 89
= 760 5
imp 3698 89
all 3699
imp 3700 89
imp 123 3701
imp 3697 3702
all 3703
spec 140 208 1406
spec 3704 208 3705
spec 3693 2849 3706
= 208 208
= 6 1
imp 3709 201
spec 125 208 1406
spec 3710 208 3711
refl 208
law 3713
mp 3708 3712 3714
mp 3687 3707 3715
s 3142
+ 3717 1
= 3718 3134
imp 3719 89
all 3720
imp 3721 89
= 7 3717
imp 3723 89
all 3724
imp 3725 89
s 3573
= 184 3727
imp 3728 89
all 3729
imp 3730 89
+ 3727 1
= 3732 5
imp 3733 89
all 3734
imp 3735 89
imp 3736 201
imp 3731 3737
s 1200
spec 3704 3739 3705
spec 3738 2849 3740
spec 190 1 1406
spec 189 1200 3742
mp 3146 3743 1406
mp 3726 3741 3744
= 3739 2849
= 3717 1
imp 3747 3736
spec 125 3739 1406
spec 3748 2849 3749
+ 17 127
+ 51 3751
= 1 3134
= 3134 1
+ 127 3501
+ 142 3503
= 3756 1
+ 51 1200
+ 51 3142
= 3759 231
+ 1 142
= 143 3761
spec 15 127 1406
spec 3762 17 3763
refl 3758
law 3765
subst 3760 1200 3751 3764 3766
+ 142 231
+ 51 143
= 3768 3769
+ 464 8
+ 5 2351
= 3771 3772
all 3773
spec 34 127 1406
spec 3774 51 3775
spec 3770 17 3776
subst 3757 3758 3752 3767 3777
= 3134 143
refl 2849
law 3780
subst 3779 183 3501 3547 3781
subst 3754 3755 3752 3778 3782
subst 3753 2849 3752 3783 3781
+ 3751 51
+ 127 142
+ 3786 51
= 3787 1
+ 17 3503
spec 3443 127 3449
+ 17 3531
+ 127 3451
= 3792 128
spec 3762 51 3763
refl 3791
law 3795
subst 3793 3531 3503 3794 3796
+ 3786 1
+ 127 143
= 3798 3799
spec 3469 127 3470
spec 3800 51 3801
subst 3788 3791 3789 3797 3802
subst 3788 3789 3752 3790 3803
s 3751
= 1 3787
+ 3751 0
s 3807
+ 3786 0
s 3809
= 3810 208
add0 3751
law 3812
refl 3808
law 3814
subst 3811 3807 3751 3813 3815
addS 3751 0
law 3817
subst 3788 3808 3805 3816 3818
refl 3785
law 3820
subst 3806 3785 3805 3819 3821
= 3717 208
refl 3739
law 3824
subst 3823 1200 3751 3764 3825
subst 3747 3805 3785 3822 3826
subst 3747 3785 3752 3804 3827
subst 3747 3752 2849 3784 3828
mp 3746 3750 3829
mp 3722 3745 3830
mp 3661 3716 3831
mp 3661 3683 3832
intro 3833
subst 3165 208 5 3657 3834
mp 3141 1406 3835
intro 3836
mp 3157 3649 3837
intro 3838
dne 3839
intro 3840
mp 3146 1406 1406
intro 3842
intro 3843
mp 3148 1406 3844
intro 3845
dne 3846
mp 3146 3841 3847
intro 3848
intro 3567
intro 3850
mp 3148 1406 3851
intro 3852
dne 3853
mp 730 3849 3854
intro 3855
= 760 3216
imp 3857 89
all 3858
imp 3859 89
+ 3221 127
= 17 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3860 3866
imp 3867 89
imp 3868 89
imp 3213 3869
imp 3870 89
imp 3871 89
imp 246 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
= 8 3573
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 2359 3885
imp 3886 89
imp 3880 3887
spec 3888 1 1406
mp 3108 3889 1406
mp 3149 3856 3890
mp 3141 1406 3891
intro 3892
gen 3893
mp 3110 3129 3894
intro 3895
dne 3896
intro 3897
gen 3898
intro 3899
gen 3900
mp 2860 3071 3901
intro 3902
gen 3903
gen 3904
gen 3905
mp 1214 2811 3906
intro 3907
+ 892 1
= 3909 1110
imp 3910 89
all 3911
imp 3912 89
+ 1115 656
= 17 3914
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 3913 3919
imp 3920 89
imp 3921 89
imp 1107 3922
imp 3923 89
imp 3924 89
imp 246 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
= 184 2621
imp 3934 89
all 3935
imp 3936 89
imp 3937 1167
all 3938
all 3939
s 884
* 3941 5
s 3942
= 657 3943
imp 3944 89
all 3945
imp 3946 89
* 1 3943
+ 3948 142
= 17 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 3947 3954
imp 3955 89
imp 3956 89
imp 3940 3957
imp 3958 89
imp 3959 89
imp 246 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
= 760 3943
imp 3969 89
all 3970
imp 3971 89
+ 3948 127
= 17 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3972 3978
imp 3979 89
imp 3980 89
imp 3940 3981
imp 3982 89
imp 3983 89
imp 246 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 119
imp 3968 3993
s 818
= 184 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 1748
all 4000
all 4001
s 1100
* 4003 5
s 4004
= 657 4005
imp 4006 89
all 4007
imp 4008 89
* 1 4005
+ 4010 142
= 17 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4009 4016
imp 4017 89
imp 4018 89
imp 4002 4019
imp 4020 89
imp 4021 89
imp 246 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
= 760 4005
imp 4031 89
all 4032
imp 4033 89
+ 4010 127
= 17 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4034 4040
imp 4041 89
imp 4042 89
imp 4002 4043
imp 4044 89
imp 4045 89
imp 246 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 119
imp 4030 4055
all 4056
spec 3028 183 3029
spec 4057 1 4058
spec 3994 6 4059
mp 1135 4060 1406
imp 468 275
imp 270 4062
all 4063
= 926 3943
imp 4065 89
all 4066
imp 4067 89
+ 3948 398
= 17 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4068 4074
imp 4075 89
imp 4076 89
imp 3940 4077
imp 4078 89
imp 4079 89
imp 246 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4064 4088
imp 2946 4089
imp 778 1748
all 4091
all 4092
imp 4093 869
imp 4094 89
imp 4095 89
imp 246 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 888 1748
all 4105
all 4106
imp 4107 939
imp 4108 89
imp 4109 89
imp 246 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 966 4118
imp 4104 4119
all 4120
spec 954 127 1406
spec 4121 17 4122
spec 4090 5 4123
mp 1093 4124 1406
mp 1053 4125 1406
mp 3933 4061 4126
intro 4127
mp 1137 1406 4128
= 657 1110
imp 4130 89
all 4131
imp 4132 89
+ 1115 142
= 17 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4133 4139
imp 4140 89
imp 4141 89
imp 1107 4142
imp 4143 89
imp 4144 89
imp 246 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
spec 3994 5 4059
mp 1135 4154 1406
imp 4064 89
imp 4156 3992
imp 2946 4157
imp 4107 908
imp 4159 89
imp 4160 89
imp 246 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 968 4169
imp 4104 4170
all 4171
spec 923 127 1406
spec 4172 17 4173
spec 4158 5 4174
mp 1093 4175 1406
mp 1055 4176 1406
mp 4153 4155 4177
intro 4178
mp 1139 4129 4179
intro 4180
intro 4181
intro 4182
gen 4183
gen 4184
gen 4185
gen 4186
mp 1148 3908 4187
intro 4188
imp 1135 119
imp 4153 4190
all 4191
all 4192
imp 1097 4193
all 4194
imp 1913 1538
imp 4196 89
imp 4197 89
imp 246 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 1924 119
imp 4206 4207
all 4208
all 4209
ind 1097
imp 250 1020
all 4212
all 4213
imp 4214 989
imp 4215 89
imp 4216 89
imp 246 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 206
spec 1002 17 1406
spec 4226 1 4227
mp 1924 4228 1406
subst 1138 1 0 4229 1457
spec 4226 5 4227
mp 4206 4231 1406
subst 2256 0 1 4230 4232
intro 4233
intro 4234
gen 4235
gen 4236
mp 4210 4211 4237
= 17 208
imp 4064 4239
imp 4156 2256
imp 4241 89
imp 4240 4242
imp 4243 89
imp 4244 89
imp 2946 4245
imp 4246 89
imp 4247 89
all 4248
imp 270 275
imp 964 4250
all 4251
imp 4252 209
imp 4252 89
imp 4254 119
imp 4255 89
imp 4253 4256
imp 4257 89
imp 4258 89
imp 2996 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 3992 4264
imp 856 1051
all 4266
imp 4267 209
imp 4267 89
imp 4269 119
imp 4270 89
imp 4268 4271
imp 4272 89
imp 4273 89
imp 3024 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4169 4279
all 4280
spec 1068 127 1406
spec 4281 17 4282
spec 4265 5 4283
mp 4153 4284 1406
imp 4252 4239
imp 4254 2256
imp 4287 89
imp 4286 4288
imp 4289 89
imp 4290 89
imp 2996 4291
imp 4292 89
imp 4293 89
all 4294
imp 964 275
imp 856 4296
all 4297
imp 4298 209
imp 4298 89
imp 4300 119
imp 4301 89
imp 4299 4302
imp 4303 89
imp 4304 89
imp 2648 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4054 4310
imp 888 2477
all 4312
all 4313
imp 4314 908
imp 4315 89
imp 4316 89
imp 246 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 1007 2536
all 4326
all 4327
imp 4328 1039
imp 4329 89
imp 4330 89
imp 246 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 1011 1051
all 4340
imp 4341 209
imp 4341 89
imp 4343 119
imp 4344 89
imp 4342 4345
imp 4346 89
imp 4347 89
imp 4339 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4325 4353
all 4354
spec 1068 142 1406
spec 4355 127 4356
spec 4311 5 4357
mp 3968 4358 1406
= 127 17
= 142 1
= 1 127
mp 4287 1406 1406
intro 4363
intro 4364
mp 4289 1406 4365
intro 4366
dne 4367
mp 4254 4368 1406
refl 17
law 4370
subst 4362 17 1 4369 4371
= 2586 2623
imp 4373 89
all 4374
imp 4375 89
+ 2628 464
= 17 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 4376 4382
imp 4383 89
imp 4384 89
imp 2620 4385
imp 4386 89
imp 4387 89
imp 246 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 2648 2256
imp 4396 4397
= 184 1735
imp 4399 89
all 4400
imp 4401 89
imp 4402 2536
all 4403
all 4404
* 3995 5
s 4406
= 657 4407
imp 4408 89
all 4409
imp 4410 89
* 1 4407
+ 4412 142
= 17 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4411 4418
imp 4419 89
imp 4420 89
imp 4405 4421
imp 4422 89
imp 4423 89
imp 246 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
= 760 4407
imp 4433 89
all 4434
imp 4435 89
+ 4412 127
= 17 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4436 4442
imp 4443 89
imp 4444 89
imp 4405 4445
imp 4446 89
imp 4447 89
imp 246 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 119
imp 4432 4457
all 4458
spec 4459 5 1406
spec 4398 1 4460
mp 2972 4461 1406
mp 2996 4462 1406
subst 2256 1 17 4372 4463
= 127 6
imp 4252 4465
= 127 5
imp 4254 4467
imp 4468 89
imp 4466 4469
mp 4468 1406 1406
intro 4471
intro 4472
mp 4470 1406 4473
intro 4474
dne 4475
mp 4254 4476 1406
subst 4361 5 17 4464 4477
mp 4360 1406 4478
intro 4479
= 183 1
mp 4286 1406 1406
intro 4482
intro 4483
mp 4289 1406 4484
intro 4485
dne 4486
mp 4252 4487 1406
subst 4362 17 208 4488 4371
= 183 208
refl 6
law 4491
subst 4490 5 1 4463 4492
subst 4481 208 17 4489 4493
mp 4466 1406 1406
intro 4495
intro 4496
mp 4470 1406 4497
intro 4498
dne 4499
mp 4252 4500 1406
subst 4361 6 17 4494 4501
mp 4360 1406 4502
intro 4503
mp 4254 4480 4504
intro 4505
dne 4506
intro 4507
mp 4290 1406 1406
intro 4509
intro 4510
mp 4292 1406 4511
intro 4512
dne 4513
mp 4290 4508 4514
intro 4515
mp 2996 1406 1406
intro 4517
intro 4518
mp 4292 1406 4519
intro 4520
dne 4521
mp 2996 4516 4522
intro 4523
mp 4293 4524 1406
mp 4360 1406 4525
intro 4526
gen 4527
mp 4295 4359 4528
intro 4529
dne 4530
intro 4531
mp 4244 1406 1406
intro 4533
intro 4534
mp 4246 1406 4535
intro 4536
dne 4537
mp 4244 4532 4538
intro 4539
mp 2946 1406 1406
intro 4541
intro 4542
mp 4246 1406 4543
intro 4544
dne 4545
mp 2946 4540 4546
intro 4547
mp 4247 4548 1406
mp 37 1406 4549
intro 4550
gen 4551
mp 4249 4285 4552
intro 4553
dne 4554
intro 4555
intro 4556
gen 4557
gen 4558
intro 4559
gen 4560
mp 4195 4238 4561
gen 4562
mp 1099 4189 4563
intro 4564
imp 4249 89
= 127 208
imp 4252 4567
= 127 1
imp 4254 4569
imp 4570 89
imp 4568 4571
imp 4572 89
imp 4573 89
imp 2996 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
* 658 17
s 4580
= 7 4581
imp 4582 89
all 4583
imp 4584 89
* 1 4581
+ 4586 5
= 127 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4585 4592
imp 4593 89
imp 4594 89
all 4595
= 464 258
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 256 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
all 4606
spec 435 5 1406
spec 4607 1 4608
spec 433 127 4609
= 142 208
imp 4298 4611
imp 4300 4361
imp 4613 89
imp 4612 4614
imp 4615 89
imp 4616 89
imp 2648 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
spec 4620 1 1406
= 142 239
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 237 4628
imp 4629 89
= 266 258
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
imp 256 4635
imp 4636 89
= 266 289
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 287 4642
imp 4643 89
imp 1160 4644
= 266 303
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 302 4650
imp 4651 89
imp 1162 4652
imp 4653 89
imp 4645 4654
imp 4655 89
imp 4637 4656
imp 1218 4657
all 4658
all 4659
= 184 1223
imp 4661 89
all 4662
imp 4663 89
+ 1228 17
= 142 4665
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 4664 4670
imp 4671 89
imp 4672 89
imp 4660 4673
imp 4674 89
imp 4675 89
imp 4630 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
spec 2994 17 1406
* 51 17
s 4683
= 231 4684
imp 4685 89
all 4686
imp 4687 89
* 1 4684
+ 4689 0
= 127 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4688 4695
imp 4696 89
* 281 142
s 4698
= 280 4699
imp 4700 89
all 4701
imp 4702 89
* 1 4699
+ 4704 6
= 464 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 4703 4710
imp 4711 89
imp 1013 4712
= 7 4699
imp 4714 89
all 4715
imp 4716 89
+ 4704 5
= 464 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4717 4723
imp 4724 89
imp 1015 4725
imp 4726 89
imp 4713 4727
imp 4728 89
imp 842 4729
imp 1007 4730
all 4731
all 4732
imp 4733 4595
imp 4734 89
imp 4735 89
imp 4697 4736
imp 4737 89
spec 4679 5 1406
mp 4697 1406 1406
= 760 2621
imp 4741 89
all 4742
imp 4743 89
= 7 484
imp 4745 89
all 4746
imp 4747 89
* 1 484
+ 4749 5
= 266 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4748 4755
imp 4756 89
* 925 464
s 4758
= 280 4759
imp 4760 89
all 4761
imp 4762 89
* 1 4759
+ 4764 6
= 266 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4763 4770
imp 4771 89
imp 3409 4772
= 7 4759
imp 4774 89
all 4775
imp 4776 89
+ 4764 5
= 266 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4777 4783
imp 4784 89
imp 3411 4785
imp 4786 89
imp 4773 4787
imp 4788 89
imp 4757 4789
imp 4744 4790
* 281 266
s 4792
= 280 4793
imp 4794 89
all 4795
imp 4796 89
* 1 4793
+ 4798 6
= 614 4799
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 4797 4804
imp 4805 89
imp 1741 4806
= 7 4793
imp 4808 89
all 4809
imp 4810 89
+ 4798 5
= 614 4812
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 4811 4817
imp 4818 89
imp 1743 4819
imp 4820 89
imp 4807 4821
imp 4822 89
imp 623 4823
imp 3999 4824
all 4825
spec 4826 5 1406
spec 4791 1 4827
= 3621 1100
imp 4829 89
all 4830
imp 4831 89
= 760 785
imp 4833 89
all 4834
imp 4835 89
+ 785 1
= 4837 5
imp 4838 89
all 4839
imp 4840 89
imp 4841 3701
imp 4836 4842
= 657 17
imp 4844 89
all 4845
imp 4846 89
= 657 5
imp 4848 89
all 4849
imp 4850 89
imp 123 4851
imp 4847 4852
all 4853
spec 140 6 1406
spec 4854 266 4855
spec 4843 884 4856
mp 1007 4857 1406
spec 117 266 1406
mp 4832 4858 4859
mp 1104 4828 4860
mp 842 4861 1406
intro 4862
intro 4863
gen 4864
gen 4865
mp 4733 1406 4866
mp 4594 4867 1406
intro 4868
mp 4735 4740 4869
intro 4870
mp 4738 4739 4871
intro 4872
mp 4681 4682 4873
intro 4874
mp 2996 1406 4875
* 1108 17
s 4877
= 280 4878
imp 4879 89
all 4880
imp 4881 89
* 1 4878
+ 4883 6
= 127 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4882 4889
imp 4890 89
= 657 4878
imp 4892 89
all 4893
imp 4894 89
+ 4883 142
= 127 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4895 4901
imp 4902 89
* 3941 127
s 4904
= 2586 4905
imp 4906 89
all 4907
imp 4908 89
* 1 4905
+ 4910 464
= 142 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4909 4916
imp 4917 89
= 7 4905
imp 4919 89
all 4920
imp 4921 89
+ 4910 5
= 142 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4922 4928
imp 4929 89
imp 4930 4361
imp 4918 4931
* 4003 142
s 4933
= 184 4934
imp 4935 89
all 4936
imp 4937 89
* 1 4934
+ 4939 17
= 464 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4938 4945
imp 4946 89
= 7 4934
imp 4948 89
all 4949
imp 4950 89
+ 4939 5
= 464 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4951 4957
imp 4958 89
imp 4959 119
imp 4947 4960
all 4961
= 184 484
imp 4963 89
all 4964
imp 4965 89
+ 4749 17
= 266 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
imp 4966 4972
imp 4973 89
imp 4757 119
imp 4974 4975
all 4976
all 4977
= 614 558
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 556 4983
imp 4984 89
= 614 712
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 711 4990
imp 4991 89
imp 4992 119
imp 4985 4993
all 4994
all 4995
all 4996
spec 725 17 1406
spec 4997 5 4998
spec 4978 656 4999
spec 4962 127 5000
spec 4932 208 5001
mp 4903 5002 1406
imp 4252 4891
= 7 4878
imp 5005 89
all 5006
imp 5007 89
+ 4883 5
= 127 5009
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
imp 5008 5014
imp 5015 89
imp 4254 5016
imp 5017 89
imp 5004 5018
= 2586 658
imp 5020 89
all 5021
imp 5022 89
+ 884 1
= 5024 884
imp 5025 89
all 5026
imp 5027 89
* 884 127
s 5029
= 7 5030
imp 5031 89
all 5032
imp 5033 89
* 1 5030
+ 5035 5
= 142 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5034 5041
imp 5042 89
= 280 4905
imp 5044 89
all 5045
imp 5046 89
+ 4910 6
= 142 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5047 5053
imp 5054 89
imp 4298 5055
imp 4300 4930
imp 5057 89
imp 5056 5058
imp 5059 89
imp 5043 5060
imp 5028 5061
imp 1104 4730
all 5063
spec 5064 142 1406
spec 5062 1 5065
spec 107 656 1406
mp 5023 5066 5067
mp 4594 5068 1406
mp 5004 1406 1406
intro 5070
intro 5071
mp 5019 5069 5072
intro 5073
dne 5074
mp 4252 5075 1406
mp 4891 5003 5076
intro 5077
mp 4568 1406 5078
spec 4932 1 5001
mp 4903 5080 1406
mp 5017 1406 1406
intro 5082
intro 5083
mp 5019 5069 5084
intro 5085
dne 5086
mp 4254 5087 1406
mp 5016 5081 5088
intro 5089
mp 4570 5079 5090
intro 5091
mp 4573 4876 5092
intro 5093
mp 4576 4623 5094
intro 5095
mp 4622 1406 5096
intro 5097
gen 5098
mp 4596 4610 5099
intro 5100
dne 5101
intro 5102
mp 907 1406 1406
intro 5104
intro 5105
mp 909 1406 5106
intro 5107
dne 5108
mp 907 5103 5109
intro 5110
mp 891 1406 1406
intro 5112
intro 5113
mp 909 1406 5114
intro 5115
dne 5116
mp 891 5111 5117
intro 5118
mp 910 1406 1406
intro 5120
intro 5121
mp 912 1406 5122
intro 5123
dne 5124
mp 910 5119 5125
intro 5126
mp 246 1406 1406
intro 5128
intro 5129
mp 912 1406 5130
intro 5131
dne 5132
mp 246 5127 5133
intro 5134
mp 913 5135 1406
mp 4579 1406 5136
intro 5137
gen 5138
mp 915 1406 5139
intro 5140
dne 5141
mp 4566 1406 5142
intro 5143
gen 5144
mp 918 1406 5145
intro 5146
dne 5147
intro 5148
gen 5149
gen 5150
gen 5151
mp 1069 4565 5152
intro 5153
= 17 0
= 657 4684
imp 5156 89
all 5157
imp 5158 89
+ 4689 142
= 127 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5159 5165
imp 5166 89
= 7 4684
imp 5168 89
all 5169
imp 5170 89
+ 4689 5
= 127 5172
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 5171 5177
imp 5178 89
imp 5179 4569
imp 5167 5180
* 51 127
s 5182
= 184 5183
imp 5184 89
all 5185
imp 5186 89
* 1 5183
+ 5188 17
= 142 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5187 5194
imp 5195 89
= 7 5183
imp 5197 89
all 5198
imp 5199 89
+ 5188 5
= 142 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 5200 5206
imp 5207 89
imp 5208 119
imp 5196 5209
all 5210
= 266 558
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 556 5216
imp 5217 89
= 266 712
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
imp 711 5223
imp 5224 89
imp 5225 119
imp 5218 5226
all 5227
all 5228
all 5229
spec 725 5 1406
spec 5230 1 5231
spec 723 0 5232
spec 5211 17 5233
spec 5181 0 5234
mp 988 5235 1406
mp 246 5236 1406
intro 5237
mp 988 1406 1406
intro 5239
intro 5240
mp 990 1406 5241
intro 5242
dne 5243
mp 988 5238 5244
intro 5245
mp 976 1406 1406
intro 5247
intro 5248
mp 990 1406 5249
intro 5250
dne 5251
mp 976 5246 5252
intro 5253
mp 991 1406 1406
intro 5255
intro 5256
mp 993 1406 5257
intro 5258
dne 5259
mp 991 5254 5260
intro 5261
mp 993 1406 5130
intro 5263
dne 5264
mp 246 5262 5265
intro 5266
mp 994 5267 1406
mp 5155 1406 5268
intro 5269
gen 5270
mp 996 1406 5271
intro 5272
dne 5273
mp 1446 1406 5274
intro 5275
gen 5276
mp 999 1406 5277
intro 5278
dne 5279
intro 5280
gen 5281
gen 5282
mp 1003 5154 5283
intro 5284
imp 919 89
all 5286
imp 5287 89
imp 958 5288
all 5289
imp 1000 89
all 5291
imp 5292 89
ind 958
spec 5291 0 1406
spec 330 1 1406
mp 330 5295 5296
intro 5297
mp 5293 5294 5298
imp 1135 89
all 5300
imp 5301 89
spec 5300 1 1406
imp 1055 1135
imp 1050 5304
imp 778 1167
all 5306
all 5307
imp 5308 869
imp 5309 89
imp 5310 89
imp 246 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 888 1167
all 5320
all 5321
imp 5322 908
imp 5323 89
imp 5324 89
imp 246 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 298 5333
imp 5319 5334
all 5335
spec 923 17 1406
spec 5336 5 5337
spec 5305 1 5338
mp 880 5339 1406
mp 883 5340 1406
mp 919 5303 5341
intro 5342
mp 5302 1406 5343
intro 5344
spec 5300 208 1406
= 926 1110
imp 5347 89
all 5348
imp 5349 89
+ 1115 398
= 17 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5350 5356
imp 5357 89
imp 5358 89
imp 1107 5359
imp 5360 89
imp 5361 89
imp 246 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 1053 5370
imp 1050 5371
imp 5322 939
imp 5373 89
imp 5374 89
imp 246 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 278 5383
imp 5319 5384
all 5385
spec 954 17 1406
spec 5386 5 5387
spec 5372 1 5388
mp 880 5389 1406
mp 882 5390 1406
mp 950 5346 5391
intro 5392
mp 5302 1406 5393
intro 5394
mp 883 5345 5395
intro 5396
dne 5397
mp 5302 1406 5398
intro 5399
gen 5400
mp 957 1406 5401
intro 5402
dne 5403
intro 5404
gen 5405
mp 5290 5299 5406
gen 5407
mp 960 5285 5408
intro 5409
+ 1108 1
= 5411 3943
imp 5412 89
all 5413
imp 5414 89
+ 3948 658
= 17 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5415 5421
imp 5422 89
imp 5423 89
imp 3940 5424
imp 5425 89
imp 5426 89
imp 246 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
= 7 481
imp 5436 89
all 5437
imp 5438 89
* 1 481
+ 5440 5
= 266 5441
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 5439 5446
imp 5447 89
imp 5448 265
imp 3937 5449
all 5450
all 5451
imp 5452 89
imp 5423 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 623 265
imp 3999 5461
all 5462
all 5463
imp 5464 89
imp 4042 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
= 818 787
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 784 5478
imp 5479 89
imp 5480 265
imp 778 5481
all 5482
all 5483
imp 5484 89
imp 774 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
all 5493
all 5494
spec 810 5 1406
spec 5495 1 5496
spec 808 398 5497
spec 5473 183 5498
+ 3941 1
= 5500 4005
imp 5501 89
all 5502
imp 5503 89
+ 4010 884
= 17 5505
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 5504 5510
imp 5511 89
imp 5512 89
imp 4002 5513
imp 5514 89
imp 5515 89
imp 246 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
s 1154
= 184 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 2477
all 5530
all 5531
+ 4003 1
s 2621
* 5534 5
s 5535
= 5533 5536
imp 5537 89
all 5538
imp 5539 89
* 1 5536
+ 5541 1100
= 17 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5540 5547
imp 5548 89
imp 5549 89
imp 5532 5550
imp 5551 89
imp 5552 89
imp 246 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 4298 5423
= 2586 3943
imp 5563 89
all 5564
imp 5565 89
+ 3948 464
= 17 5567
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 5566 5572
imp 5573 89
imp 4300 5574
imp 5575 89
imp 5562 5576
imp 5577 89
= 127 239
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 237 5583
imp 5584 89
= 464 289
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 287 5590
imp 5591 89
imp 1741 5592
= 464 303
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 302 5598
imp 5599 89
imp 1743 5600
imp 5601 89
imp 5593 5602
imp 5603 89
imp 4603 5604
imp 3999 5605
all 5606
all 5607
= 127 5505
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5504 5613
imp 5614 89
imp 5615 89
imp 5608 5616
imp 5617 89
imp 5618 89
imp 5585 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
spec 5559 5 1406
spec 5622 1 1406
= 231 5183
imp 5627 89
all 5628
imp 5629 89
+ 5188 0
= 142 5631
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
imp 5630 5636
imp 5637 89
= 231 884
imp 5639 89
all 5640
imp 5641 89
= 231 1100
imp 5643 89
all 5644
imp 5645 89
* 51 142
s 5647
= 7 5648
imp 5649 89
all 5650
imp 5651 89
* 1 5648
+ 5653 5
= 464 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5652 5659
imp 5660 89
imp 5661 5179
imp 5646 5662
spec 5451 0 1406
spec 5663 0 5664
spec 335 464 1406
mp 5642 5665 5666
mp 5638 5667 1406
mp 246 1406 5668
= 5 614
imp 5670 89
* 281 464
s 5672
= 280 5673
imp 5674 89
all 5675
imp 5676 89
* 1 5673
+ 5678 6
= 266 5679
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 5677 5684
imp 5685 89
+ 281 1
= 5687 2621
imp 5688 89
all 5689
imp 5690 89
= 926 3995
imp 5692 89
all 5693
imp 5694 89
* 925 266
s 5696
= 7 5697
imp 5698 89
all 5699
imp 5700 89
* 1 5697
+ 5702 5
= 614 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 5701 5708
imp 5709 89
* 925 142
s 5711
= 7 5712
imp 5713 89
all 5714
imp 5715 89
* 1 5712
+ 5717 5
= 464 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 5716 5723
imp 5724 89
imp 5710 5725
imp 5695 5726
imp 794 5448
imp 5529 5728
all 5729
spec 5730 6 1406
spec 5727 208 5731
= 926 6
imp 5733 89
all 5734
imp 5735 89
imp 3701 5736
spec 190 6 1406
spec 5737 614 5738
mp 1218 5739 1406
mp 5691 5732 5740
imp 1160 5686
= 7 5673
imp 5743 89
all 5744
imp 5745 89
+ 5678 5
= 266 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5746 5752
imp 5753 89
imp 1162 5754
imp 5755 89
imp 5742 5756
= 760 818
imp 5758 89
all 5759
imp 5760 89
* 398 266
s 5762
= 7 5763
imp 5764 89
all 5765
imp 5766 89
* 1 5763
+ 5768 5
= 614 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5767 5774
imp 5775 89
imp 1739 1051
all 5777
= 280 5697
imp 5779 89
all 5780
imp 5781 89
+ 5702 6
= 614 5783
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
imp 5782 5788
imp 5789 89
imp 5778 5790
imp 5778 89
imp 5792 5710
imp 5793 89
imp 5791 5794
imp 5795 89
imp 5776 5796
imp 5761 5797
* 281 614
s 5799
= 280 5800
imp 5801 89
all 5802
imp 5803 89
* 1 5800
+ 5805 6
= 785 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 5804 5811
imp 5812 89
imp 2470 5813
= 7 5800
imp 5815 89
all 5816
imp 5817 89
+ 5805 5
= 785 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5818 5824
imp 5825 89
imp 2472 5826
imp 5827 89
imp 5814 5828
imp 5829 89
imp 794 5830
imp 2617 5831
all 5832
spec 5833 5 1406
spec 5798 1 5834
mp 1218 5835 1406
all 5730
s 1735
= 184 5838
imp 5839 89
all 5840
imp 5841 89
imp 5842 828
all 5843
all 5844
= 760 3995
imp 5846 89
all 5847
imp 5848 89
imp 719 5776
imp 5849 5850
imp 5845 5851
s 2464
= 184 5853
imp 5854 89
all 5855
imp 5856 89
* 183 818
s 5858
= 7 5859
imp 5860 89
all 5861
imp 5862 89
* 1 5859
+ 5864 5
= 1154 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5863 5870
imp 5871 89
imp 5872 794
imp 5857 5873
all 5874
all 5875
imp 5448 794
imp 5529 5877
imp 5876 5878
all 5879
* 183 1154
s 5881
= 7 5882
imp 5883 89
all 5884
imp 5885 89
* 1 5882
+ 5887 5
= 1735 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5886 5893
imp 5894 89
imp 5895 827
imp 607 5896
all 5897
all 5898
imp 623 827
imp 835 5900
imp 5899 5901
all 5902
all 5903
* 183 1735
s 5905
= 7 5906
imp 5907 89
all 5908
imp 5909 89
* 1 5906
+ 5911 5
= 2464 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 5910 5917
imp 5918 89
= 1154 616
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 613 5924
imp 5925 89
imp 5919 5926
imp 607 5927
all 5928
all 5929
= 785 738
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 736 5935
imp 5936 89
imp 5937 5872
imp 835 5938
imp 5930 5939
all 5940
all 5941
all 5942
* 183 2464
s 5944
= 7 5945
imp 5946 89
all 5947
imp 5948 89
* 1 5945
+ 5950 5
= 2523 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5949 5956
imp 5957 89
imp 5958 623
imp 607 5959
all 5960
all 5961
imp 842 5895
imp 835 5963
imp 5962 5964
all 5965
all 5966
all 5967
all 5968
= 2654 820
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 817 5974
imp 5975 89
imp 5976 623
imp 607 5977
all 5978
all 5979
= 2464 616
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 613 5985
imp 5986 89
imp 842 5987
imp 835 5988
imp 5980 5989
all 5990
all 5991
all 5992
all 5993
all 5994
spec 851 464 1406
spec 5995 142 5996
spec 5969 127 5997
spec 5943 17 5998
spec 5904 1100 5999
spec 5880 5 6000
spec 5852 1 6001
mp 5837 6002 1406
mp 3937 6003 1406
mp 265 6004 1406
mp 5448 5836 6005
mp 5742 1406 1406
intro 6007
intro 6008
mp 5757 6006 6009
intro 6010
dne 6011
mp 1160 6012 1406
mp 5686 5741 6013
intro 6014
mp 1161 1406 6015
spec 5727 1 5731
mp 5691 6017 5740
mp 5755 1406 1406
intro 6019
intro 6020
mp 5757 6006 6021
intro 6022
dne 6023
mp 1162 6024 1406
mp 5754 6018 6025
intro 6026
mp 1163 6016 6027
intro 6028
intro 6029
= 25 785
imp 6031 89
all 6032
imp 6033 89
imp 2256 89
imp 6035 3701
imp 136 6036
spec 225 5 1406
spec 6037 614 6038
= 760 6
imp 6040 89
all 6041
imp 6042 89
imp 6043 136
spec 367 5 1406
spec 6044 614 6045
mp 3937 6046 1406
mp 6034 6039 6047
mp 5671 6048 1406
mp 1218 6030 6049
mp 1166 1406 6050
intro 6051
imp 1739 1304
all 6053
* 279 142
s 6055
= 5687 6056
imp 6057 89
all 6058
imp 6059 89
* 1 6056
+ 6061 183
= 464 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6060 6067
imp 6068 89
imp 6054 6069
imp 6054 89
= 184 6056
imp 6072 89
all 6073
imp 6074 89
+ 6061 17
= 464 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6075 6081
imp 6082 89
imp 6071 6083
imp 6084 89
imp 6070 6085
imp 6086 89
subst 1961 5 614 1406 1963
imp 1158 275
imp 1739 6089
all 6090
s 3995
* 6092 142
s 6093
= 280 6094
imp 6095 89
all 6096
imp 6097 89
* 1 6094
+ 6099 6
= 464 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6098 6105
imp 6106 89
imp 6091 6107
imp 6091 89
= 7 6094
imp 6110 89
all 6111
imp 6112 89
+ 6099 5
= 464 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6113 6119
imp 6120 89
imp 6109 6121
imp 6122 89
imp 6108 6123
imp 6124 89
* 2621 127
s 6126
= 7 6127
imp 6128 89
all 6129
imp 6130 89
* 1 6127
+ 6132 5
= 142 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6131 6138
imp 6139 89
+ 1100 1
= 6141 6127
imp 6142 89
all 6143
imp 6144 89
+ 6132 614
= 142 6146
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 6145 6151
imp 6152 89
+ 2621 1
* 3995 142
s 6155
= 6154 6156
imp 6157 89
all 6158
imp 6159 89
* 1 6156
+ 6161 785
= 464 6162
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 6160 6167
imp 6168 89
= 7 6156
imp 6170 89
all 6171
imp 6172 89
+ 6161 5
= 464 6174
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
imp 6173 6179
imp 6180 89
= 614 1
imp 6181 6182
imp 6169 6183
* 5525 464
s 6185
= 184 6186
imp 6187 89
all 6188
imp 6189 89
* 1 6186
+ 6191 17
= 266 6192
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
imp 6190 6197
imp 6198 89
= 7 6186
imp 6200 89
all 6201
imp 6202 89
+ 6191 5
= 266 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 6203 6209
imp 6210 89
imp 6211 119
imp 6199 6212
all 6213
= 184 5763
imp 6215 89
all 6216
imp 6217 89
+ 5768 17
= 614 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6218 6224
imp 6225 89
imp 5776 119
imp 6226 6227
all 6228
all 6229
= 785 558
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 556 6235
imp 6236 89
= 785 712
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 711 6242
imp 6243 89
imp 6244 119
imp 6237 6245
all 6246
all 6247
all 6248
spec 725 127 1406
spec 6249 17 6250
spec 6230 614 6251
spec 6214 266 6252
spec 6184 1 6253
* 2621 464
s 6255
= 6141 6256
imp 6257 89
all 6258
imp 6259 89
* 1 6256
+ 6261 614
= 266 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6260 6267
imp 6268 89
= 6154 2621
imp 6270 89
all 6271
imp 6272 89
+ 3995 1
= 6274 3995
imp 6275 89
all 6276
imp 6277 89
* 3995 266
s 6279
= 7 6280
imp 6281 89
all 6282
imp 6283 89
* 1 6280
+ 6285 5
= 614 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 6284 6291
imp 6292 89
imp 6293 6181
imp 6278 6294
spec 5730 614 1406
spec 6295 266 6296
spec 107 1100 1406
mp 6273 6297 6298
mp 6269 6299 1406
mp 6153 6254 6300
= 184 521
imp 6302 89
all 6303
imp 6304 89
* 1 521
+ 6306 17
= 464 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 6305 6312
imp 6313 89
subst 6314 5 614 1406 1406
mp 6140 6301 6315
subst 6125 266 1 6316 1406
subst 6087 614 5 6088 6317
mp 1166 1406 6318
intro 6319
mp 5671 6052 6320
intro 6321
dne 6322
intro 6323
intro 6324
gen 6325
gen 6326
mp 3940 1406 6327
mp 5423 6328 1406
intro 6329
mp 5426 5669 6330
intro 6331
mp 5429 5626 6332
intro 6333
mp 5624 5625 6334
intro 6335
intro 6336
mp 5562 1406 1995
mp 4298 1406 1406
intro 6339
dne 6340
intro 6341
mp 5575 6338 6342
intro 6343
mp 5578 6337 6344
intro 6345
mp 5452 1406 1406
intro 6347
intro 6348
mp 5454 1406 6349
intro 6350
dne 6351
mp 5452 6346 6352
intro 6353
mp 5423 1406 1406
intro 6355
intro 6356
mp 5454 1406 6357
intro 6358
dne 6359
mp 5423 6354 6360
intro 6361
mp 5455 6362 1406
mp 5561 1406 6363
intro 6364
gen 6365
mp 5457 1406 6366
intro 6367
dne 6368
mp 5524 1406 6369
intro 6370
gen 6371
mp 5460 5499 6372
intro 6373
dne 6374
intro 6375
mp 774 1406 1406
intro 6377
intro 6378
mp 870 1406 6379
intro 6380
dne 6381
mp 774 6376 6382
intro 6383
mp 868 1406 1406
intro 6385
intro 6386
mp 870 1406 6387
intro 6388
dne 6389
mp 868 6384 6390
intro 6391
mp 871 1406 1406
intro 6393
intro 6394
mp 873 1406 6395
intro 6396
dne 6397
mp 871 6392 6398
intro 6399
mp 873 1406 5130
intro 6401
dne 6402
mp 246 6400 6403
intro 6404
mp 874 6405 1406
mp 5435 1406 6406
intro 6407
gen 6408
mp 876 1406 6409
intro 6410
dne 6411
mp 3933 1406 6412
intro 6413
gen 6414
mp 879 1406 6415
intro 6416
dne 6417
intro 6418
intro 6419
gen 6420
gen 6421
gen 6422
mp 955 5410 6423
intro 6424
imp 5574 89
imp 3940 6426
imp 6427 89
imp 6428 89
imp 246 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 5574 5453
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
spec 5473 17 5498
= 5024 4005
imp 6446 89
all 6447
imp 6448 89
+ 4010 266
= 17 6450
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 6449 6455
imp 6456 89
imp 6457 89
imp 4002 6458
imp 6459 89
imp 6460 89
imp 246 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
= 6141 5536
imp 6470 89
all 6471
imp 6472 89
+ 5541 614
= 17 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6473 6479
imp 6480 89
imp 6481 89
imp 5532 6482
imp 6483 89
imp 6484 89
imp 246 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
= 127 6450
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6449 6498
imp 6499 89
imp 6500 89
imp 5608 6501
imp 6502 89
imp 6503 89
imp 5585 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
spec 6491 5 1406
spec 6507 1 1406
mp 5574 6328 1406
intro 6512
mp 6428 5669 6513
intro 6514
mp 6431 6511 6515
intro 6516
mp 6509 6510 6517
intro 6518
intro 6519
mp 5562 1406 6342
mp 5575 6521 1995
intro 6522
mp 5578 6520 6523
intro 6524
mp 6438 1406 6349
intro 6526
dne 6527
mp 5452 6525 6528
intro 6529
mp 5574 1406 1406
intro 6531
intro 6532
mp 6438 1406 6533
intro 6534
dne 6535
mp 5574 6530 6536
intro 6537
mp 6439 6538 1406
mp 6493 1406 6539
intro 6540
gen 6541
mp 6441 1406 6542
intro 6543
dne 6544
mp 6469 1406 6545
intro 6546
gen 6547
mp 6444 6445 6548
intro 6549
dne 6550
intro 6551
mp 774 6552 6382
intro 6553
mp 868 6554 6390
intro 6555
mp 871 6556 6398
intro 6557
mp 246 6558 6403
intro 6559
mp 874 6560 1406
mp 6437 1406 6561
intro 6562
gen 6563
mp 876 1406 6564
intro 6565
dne 6566
mp 4153 1406 6567
intro 6568
gen 6569
mp 879 1406 6570
intro 6571
dne 6572
intro 6573
intro 6574
gen 6575
gen 6576
gen 6577
mp 924 6425 6578
intro 6579
* 398 614
s 6581
= 7 6582
imp 6583 89
all 6584
imp 6585 89
* 1 6582
+ 6587 5
= 785 6588
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
imp 6586 6593
imp 6594 89
imp 6595 89
all 6596
imp 827 89
all 6598
imp 6599 89
= 1154 258
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 256 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
all 6610
spec 435 266 1406
spec 6611 464 6612
spec 6600 5 6613
= 184 6582
imp 6615 89
all 6616
imp 6617 89
+ 6587 17
= 785 6619
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
imp 6618 6624
imp 6625 89
* 656 785
s 6627
= 7 6628
imp 6629 89
all 6630
imp 6631 89
* 1 6628
+ 6633 5
= 818 6634
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 6632 6639
imp 6640 89
* 656 266
s 6642
= 184 6643
imp 6644 89
all 6645
imp 6646 89
* 1 6643
+ 6648 17
= 614 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6647 6654
imp 6655 89
= 7 6643
imp 6657 89
all 6658
imp 6659 89
+ 6648 5
= 614 6661
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 6660 6666
imp 6667 89
imp 6668 119
imp 6656 6669
* 658 614
s 6671
= 184 6672
imp 6673 89
all 6674
imp 6675 89
* 1 6672
+ 6677 17
= 785 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6676 6683
imp 6684 89
= 7 6672
imp 6686 89
all 6687
imp 6688 89
+ 6677 5
= 785 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6689 6695
imp 6696 89
imp 6697 119
imp 6685 6698
all 6699
* 398 785
s 6701
= 184 6702
imp 6703 89
all 6704
imp 6705 89
* 1 6702
+ 6707 17
= 818 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6706 6713
imp 6714 89
= 7 6702
imp 6716 89
all 6717
imp 6718 89
+ 6707 5
= 818 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6719 6725
imp 6726 89
imp 6727 119
imp 6715 6728
all 6729
all 6730
= 1154 558
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 556 6736
imp 6737 89
= 1154 712
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 711 6743
imp 6744 89
imp 6745 119
imp 6738 6746
all 6747
all 6748
all 6749
spec 725 464 1406
spec 6750 142 6751
spec 6731 17 6752
spec 6700 1 6753
spec 6670 5 6754
= 760 142
imp 6756 89
all 6757
imp 6758 89
= 657 464
imp 6760 89
all 6761
imp 6762 89
imp 6641 6668
imp 6763 6764
imp 778 5873
all 6766
spec 6767 17 1406
spec 6765 1 6768
mp 6759 6769 1406
mp 6595 6770 1406
mp 4757 6755 6771
mp 4974 6772 1406
subst 6641 1 5 6773 1406
mp 6626 1406 6774
intro 6775
gen 6776
mp 6597 6614 6777
intro 6778
dne 6779
intro 6780
intro 6781
intro 6782
gen 6783
gen 6784
gen 6785
gen 6786
gen 6787
gen 6788
gen 6789
mp 852 6580 6790
intro 6791
imp 463 383
imp 344 6793
all 6794
+ 2569 1
= 6796 5
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 6795 6801
imp 6802 89
imp 6803 89
imp 344 6804
imp 6805 89
imp 6806 89
all 6807
+ 266 127
+ 6809 1
= 6810 5
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 386 6815
imp 6816 89
imp 6817 89
imp 344 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
spec 396 128 1406
spec 6823 5 6824
imp 827 265
imp 1007 6826
all 6827
all 6828
imp 6829 89
imp 1081 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 794 745
imp 778 6839
all 6840
all 6841
imp 6842 89
all 6843
= 8 464
imp 6845 89
all 6846
imp 6847 89
imp 6848 383
imp 344 6849
all 6850
imp 827 745
imp 1007 6852
all 6853
all 6854
imp 6855 89
all 6856
imp 6857 89
imp 3673 6858
imp 6851 6859
imp 344 6860
= 3621 5
imp 6862 89
all 6863
imp 6864 89
imp 5872 745
imp 607 6866
all 6867
all 6868
imp 6869 89
all 6870
imp 6871 89
imp 6865 6872
imp 386 6873
imp 344 6874
all 6875
= 1735 616
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 613 6881
imp 6882 89
imp 6883 745
imp 607 6884
all 6885
all 6886
imp 6887 89
all 6888
imp 6889 89
imp 4841 6890
imp 386 6891
imp 344 6892
all 6893
all 6894
spec 758 142 1406
spec 6895 127 6896
spec 6876 17 6897
spec 6861 1 6898
mp 344 6899 1406
mp 6795 6900 1406
= 2351 2569
imp 6902 89
all 6903
imp 6904 89
= 3516 6809
imp 6906 89
all 6907
imp 6908 89
imp 6814 3673
imp 6909 6910
= 3621 17
imp 6912 89
all 6913
imp 6914 89
imp 123 6865
imp 6915 6916
all 6917
spec 140 142 1406
spec 6918 3466 6919
spec 6911 1 6920
= 3466 3466
spec 6903 5 1406
refl 3466
law 6924
mp 6922 6923 6925
intro 6926
mp 6905 6921 6927
mp 6800 6928 1406
mp 2359 6901 6929
imp 5872 265
imp 1218 6931
all 6932
all 6933
imp 6934 89
imp 2923 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
* 658 127
s 6944
= 657 6945
imp 6946 89
all 6947
imp 6948 89
* 1 6945
+ 6950 142
= 5 6951
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 6949 6956
imp 6957 89
= 142 5441
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 5439 6963
imp 6964 89
= 127 5441
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 5439 6970
imp 6971 89
imp 6965 6972
imp 1007 6973
all 6974
all 6975
imp 6976 89
imp 6958 6977
imp 6978 89
imp 6979 89
all 6980
imp 6848 274
imp 344 6982
all 6983
= 8 266
imp 6985 89
all 6986
imp 6987 89
imp 6988 593
imp 344 6989
all 6990
* 884 142
s 6992
= 184 6993
imp 6994 89
all 6995
imp 6996 89
* 1 6993
+ 6998 17
= 5 6999
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 6997 7004
imp 7005 89
= 464 616
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 613 7011
imp 7012 89
imp 7013 630
imp 1218 7014
all 7015
all 7016
imp 7017 89
imp 7006 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 379 7023
imp 6991 7024
imp 589 7025
imp 379 468
imp 344 7027
all 7028
= 5 4967
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
imp 4966 7034
imp 7035 89
= 266 787
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 784 7041
imp 7042 89
= 127 787
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 784 7048
imp 7049 89
imp 7043 7050
imp 607 7051
all 7052
all 7053
imp 7054 89
imp 7036 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 463 7060
imp 7029 7061
imp 459 7062
all 7063
spec 646 1 1406
spec 645 5 7065
spec 7064 127 7066
spec 7026 17 7067
mp 340 7068 1406
mp 6984 7069 1406
= 6810 17
imp 7071 89
all 7072
imp 7073 89
= 128 6809
imp 7075 89
all 7076
imp 7077 89
+ 614 142
= 143 7079
imp 7080 89
all 7081
imp 7082 89
+ 7079 1
= 7084 5
imp 7085 89
all 7086
imp 7087 89
imp 7088 730
imp 7083 7089
spec 2362 2569 2363
spec 7090 5 7091
+ 17 464
= 7093 2569
spec 7076 464 1406
spec 3528 464 3529
mp 7094 7095 7096
intro 7097
mp 7078 7092 7098
mp 7074 7099 1406
mp 132 7070 7100
= 5024 2588
imp 7102 89
all 7103
imp 7104 89
+ 2593 266
= 17 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 7105 7111
imp 7112 89
imp 5895 265
imp 2582 7114
all 7115
all 7116
imp 7117 89
imp 7113 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
spec 7124 1 1406
imp 827 6972
imp 1007 7128
all 7129
all 7130
imp 7131 89
imp 6958 7132
imp 7133 89
spec 6938 17 1406
mp 6958 1406 1406
= 464 5769
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 5767 7141
imp 7142 89
= 142 5769
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 5767 7148
imp 7149 89
imp 7143 7150
imp 4836 7151
= 464 787
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 784 7157
imp 7158 89
imp 7043 7159
imp 2582 7160
all 7161
spec 7162 5 1406
spec 7152 1 7163
mp 1007 7164 1406
* 398 818
s 7166
= 7 7167
imp 7168 89
all 7169
imp 7170 89
* 1 7167
+ 7172 5
= 1154 7173
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 7171 7178
imp 7179 89
imp 7180 7143
imp 4836 7181
imp 5895 7043
imp 2582 7183
all 7184
spec 7185 5 1406
spec 7182 1 7186
mp 1007 7187 1406
mp 827 7188 1406
mp 6965 7165 7189
intro 7190
intro 7191
gen 7192
gen 7193
mp 7131 7136 7194
intro 7195
mp 7134 7135 7196
intro 7197
mp 6940 7127 7198
intro 7199
intro 7200
mp 6976 1406 1406
intro 7202
intro 7203
mp 6978 1406 7204
intro 7205
dne 7206
mp 6976 7201 7207
intro 7208
intro 7136
intro 7210
mp 6978 1406 7211
intro 7212
dne 7213
mp 6958 7209 7214
intro 7215
mp 6979 7216 1406
mp 7126 1406 7217
intro 7218
gen 7219
mp 6981 7101 7220
intro 7221
dne 7222
mp 6943 1406 7223
intro 7224
gen 7225
mp 6844 6930 7226
intro 7227
dne 7228
intro 7229
mp 6800 1406 1406
intro 7231
intro 7232
mp 6802 1406 7233
intro 7234
dne 7235
mp 6800 7230 7236
intro 7237
mp 6795 1406 1406
intro 7239
intro 7240
mp 6802 1406 7241
intro 7242
dne 7243
mp 6795 7238 7244
intro 7245
mp 6803 1406 1406
intro 7247
intro 7248
mp 6805 1406 7249
intro 7250
dne 7251
mp 6803 7246 7252
intro 7253
mp 344 1406 1406
intro 7255
intro 7256
mp 6805 1406 7257
intro 7258
dne 7259
mp 344 7254 7260
intro 7261
mp 6806 7262 1406
mp 6838 1406 7263
intro 7264
gen 7265
mp 6808 6825 7266
intro 7267
dne 7268
gen 7269
gen 7270
gen 7271
gen 7272
mp 811 6792 7273
intro 7274
= 184 142
imp 7276 89
all 7277
imp 7278 89
imp 794 6972
imp 7279 7280
all 7281
all 7282
imp 7283 89
all 7284
imp 7285 89
imp 379 7286
all 7287
= 25 17
imp 7289 89
all 7290
imp 7291 89
spec 7287 5 1406
spec 107 5 1406
mp 7292 7293 7294
intro 7295
= 184 656
imp 7297 89
all 7298
imp 7299 89
imp 7300 7280
all 7301
all 7302
imp 7303 89
all 7304
imp 7305 89
imp 519 7306
imp 7287 7307
all 7308
imp 250 746
all 7310
all 7311
imp 7312 89
all 7313
imp 7314 89
imp 1439 7315
ind 7287
= 0 258
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 256 7322
imp 7323 89
imp 5448 7324
imp 250 7325
all 7326
all 7327
spec 7313 0 1406
= 184 17
imp 7330 89
all 7331
imp 7332 89
spec 196 5 1406
= 760 0
imp 7335 89
all 7336
imp 7337 89
imp 112 3701
imp 7338 7339
spec 4854 0 4855
spec 7340 5 7341
mp 250 7342 1406
mp 1439 7343 1444
mp 7333 7334 7344
intro 7345
dne 7346
intro 7347
intro 7348
gen 7349
gen 7350
mp 7328 7329 7351
intro 7352
intro 7353
mp 7316 7317 7354
mp 379 1406 1406
= 184 658
imp 7357 89
all 7358
imp 7359 89
imp 827 630
imp 7360 7361
all 7362
all 7363
imp 7364 89
all 7365
imp 7366 89
imp 5776 89
all 7368
imp 794 89
all 7370
imp 7371 89
= 818 258
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 256 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
all 7382
spec 435 464 1406
spec 7383 142 7384
spec 7372 5 7385
imp 5872 7050
imp 888 7387
all 7388
all 7389
imp 7390 89
all 7391
imp 7392 89
* 656 464
s 7394
= 184 7395
imp 7396 89
all 7397
imp 7398 89
* 1 7395
+ 7400 17
= 5 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7399 7406
imp 7407 89
imp 7159 7050
imp 778 7409
all 7410
all 7411
imp 7412 89
imp 7408 7413
imp 7414 89
imp 7415 89
all 7416
= 231 464
imp 7418 89
all 7419
imp 7420 89
imp 6848 270
imp 344 7422
all 7423
* 658 266
s 7425
= 184 7426
imp 7427 89
all 7428
imp 7429 89
* 1 7426
+ 7431 17
= 5 7432
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 7430 7437
imp 7438 89
= 266 820
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
imp 817 7444
imp 7445 89
= 127 820
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 817 7451
imp 7452 89
imp 7446 7453
imp 1007 7454
all 7455
all 7456
imp 7457 89
imp 7439 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 6848 7463
imp 7424 7464
imp 7421 7465
= 231 266
imp 7467 89
all 7468
imp 7469 89
imp 379 964
imp 344 7471
all 7472
= 5 6619
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 6618 7478
imp 7479 89
= 614 5865
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
imp 5863 7485
imp 7486 89
= 127 5865
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
imp 5863 7492
imp 7493 89
imp 7487 7494
imp 607 7495
all 7496
all 7497
imp 7498 89
imp 7480 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 6988 7504
imp 7473 7505
imp 7470 7506
all 7507
= 785 616
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 613 7513
imp 7514 89
imp 7515 630
imp 607 7516
all 7517
all 7518
imp 7519 89
imp 603 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 379 7525
imp 596 7526
imp 589 7527
all 7528
all 7529
spec 646 5 1406
spec 7530 127 7531
spec 7508 17 7532
spec 7466 1 7533
mp 459 7534 1406
= 8 614
imp 7536 89
all 7537
imp 7538 89
imp 7539 270
imp 344 7540
spec 7541 1 1406
mp 344 7542 1406
= 143 266
imp 7544 89
all 7545
imp 7546 89
= 25 464
imp 7548 89
all 7549
imp 7550 89
imp 2359 123
imp 7551 7552
spec 139 127 3585
spec 7553 464 7554
mp 463 7555 1406
mp 7547 7556 1406
mp 6988 7543 7557
intro 7558
intro 7559
gen 7560
mp 471 7535 7561
= 3621 142
imp 7563 89
all 7564
imp 7565 89
imp 4841 123
imp 6034 7567
spec 139 266 3585
spec 7568 127 7569
* 656 614
s 7571
= 7 7572
imp 7573 89
all 7574
imp 7575 89
* 1 7572
+ 7577 5
= 785 7578
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 7576 7583
imp 7584 89
= 8 785
imp 7586 89
all 7587
imp 7588 89
imp 7585 7589
= 8 818
imp 7591 89
all 7592
imp 7593 89
imp 827 7594
all 7595
= 8 1154
imp 7597 89
all 7598
imp 7599 89
imp 6607 7600
all 7601
all 7602
spec 651 266 1406
spec 7603 464 7604
spec 7596 17 7605
spec 7590 1 7606
mp 5776 7607 1406
mp 7539 7570 7608
mp 7566 7609 1406
mp 463 7562 7610
imp 5895 7453
imp 1104 7612
all 7613
all 7614
imp 7615 89
all 7616
imp 7617 89
spec 7616 1 1406
= 5 464
imp 7620 89
= 760 614
imp 7622 89
all 7623
imp 7624 89
= 266 6720
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
imp 6719 7630
imp 7631 89
= 142 6720
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 6719 7637
imp 7638 89
imp 7632 7639
imp 7625 7640
= 464 5865
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 5863 7646
imp 7647 89
imp 7487 7648
imp 1218 7649
all 7650
spec 7651 5 1406
spec 7641 1 7652
mp 778 7653 1406
* 398 1154
s 7655
= 7 7656
imp 7657 89
all 7658
imp 7659 89
* 1 7656
+ 7661 5
= 1735 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7660 7667
imp 7668 89
imp 7669 7632
imp 7625 7670
imp 5919 7487
imp 1218 7672
all 7673
spec 7674 5 1406
spec 7671 1 7675
mp 778 7676 1406
mp 5872 7677 1406
mp 7159 7654 7678
intro 7679
= 25 266
imp 7681 89
all 7682
imp 7683 89
spec 6037 464 6038
spec 6044 464 6045
mp 888 7686 1406
mp 7684 7685 7687
mp 7621 7688 1406
mp 778 7680 7689
mp 7050 1406 7690
intro 7691
* 6 785
s 7693
= 184 7694
imp 7695 89
all 7696
imp 7697 89
* 1 7694
+ 7699 17
= 142 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7698 7705
imp 7706 89
subst 1961 5 464 1406 1963
* 884 818
s 7709
= 7 7710
imp 7711 89
all 7712
imp 7713 89
* 1 7710
+ 7715 5
= 1154 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7714 7721
imp 7722 89
* 1100 785
s 7724
= 7 7725
imp 7726 89
all 7727
imp 7728 89
* 1 7725
+ 7730 5
= 142 7731
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 7729 7736
imp 7737 89
= 657 7710
imp 7739 89
all 7740
imp 7741 89
+ 7715 142
= 1154 7743
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
imp 7742 7748
imp 7749 89
* 1100 1154
s 7751
= 2586 7752
imp 7753 89
all 7754
imp 7755 89
* 1 7752
+ 7757 464
= 1735 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 7756 7763
imp 7764 89
= 7 7752
imp 7766 89
all 7767
imp 7768 89
+ 7757 5
= 1735 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7769 7775
imp 7776 89
imp 7777 4361
imp 7765 7778
* 2621 1735
s 7780
= 184 7781
imp 7782 89
all 7783
imp 7784 89
* 1 7781
+ 7786 17
= 2464 7787
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
imp 7785 7792
imp 7793 89
= 7 7781
imp 7795 89
all 7796
imp 7797 89
+ 7786 5
= 2464 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 7798 7804
imp 7805 89
imp 7806 119
imp 7794 7807
all 7808
* 398 2464
s 7810
= 184 7811
imp 7812 89
all 7813
imp 7814 89
* 1 7811
+ 7816 17
= 2523 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 7815 7822
imp 7823 89
= 7 7811
imp 7825 89
all 7826
imp 7827 89
+ 7816 5
= 2523 7829
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
imp 7828 7834
imp 7835 89
imp 7836 119
imp 7824 7837
all 7838
all 7839
= 2654 558
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
imp 556 7845
imp 7846 89
= 2654 712
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 711 7852
imp 7853 89
imp 7854 119
imp 7847 7855
all 7856
all 7857
all 7858
spec 725 818 1406
spec 7859 785 7860
spec 7840 464 7861
spec 7809 127 7862
spec 7779 1 7863
mp 7750 7864 1406
mp 7723 7865 1406
subst 7738 127 1 7866 1406
intro 7867
* 6 1154
s 7869
= 184 7870
imp 7871 89
all 7872
imp 7873 89
* 1 7870
+ 7875 17
= 1735 7876
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 7874 7881
imp 7882 89
= 1 266
refl 464
law 7885
subst 7884 464 5 7708 7886
subst 7883 5 464 7887 1406
mp 7723 7868 7888
subst 7707 464 5 7708 7889
mp 7050 1406 7890
intro 7891
mp 7621 7692 7892
intro 7893
dne 7894
intro 7895
intro 7896
gen 7897
gen 7898
mp 7390 7619 7899
intro 7900
intro 7901
mp 7412 1406 1406
intro 7903
intro 7904
mp 7414 1406 7905
intro 7906
dne 7907
mp 7412 7902 7908
intro 7909
mp 7408 1406 1406
intro 7911
intro 7912
mp 7414 1406 7913
intro 7914
dne 7915
mp 7408 7910 7916
intro 7917
mp 7415 7918 1406
mp 7618 1406 7919
intro 7920
gen 7921
mp 7417 7611 7922
intro 7923
dne 7924
mp 7393 1406 7925
intro 7926
gen 7927
mp 7369 7386 7928
intro 7929
dne 7930
mp 7367 1406 7931
intro 7932
gen 7933
mp 7285 7356 7934
intro 7935
dne 7936
intro 7937
= 25 183
imp 7939 89
all 7940
imp 7941 89
imp 201 123
imp 7942 7943
spec 139 208 3585
spec 7944 17 7945
mp 117 7946 3681
mp 519 7947 1406
mp 379 7938 7948
intro 7949
intro 7950
gen 7951
mp 7309 7355 7952
mp 7288 7296 7953
intro 7954
intro 7955
intro 7956
gen 7957
gen 7958
gen 7959
gen 7960
mp 759 7275 7961
intro 7962
+ 566 5
= 7964 464
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
imp 711 7969
imp 7970 89
+ 566 17
= 7972 464
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 556 7977
imp 7978 89
= 760 7395
imp 7980 89
all 7981
imp 7982 89
* 7395 1
+ 7984 127
= 7985 266
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
imp 7983 7990
imp 7991 89
= 7 7395
imp 7993 89
all 7994
imp 7995 89
+ 7984 5
= 7997 266
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
imp 7996 8002
imp 8003 89
imp 8004 2256
imp 7992 8005
* 7426 1
+ 8007 17
= 8008 614
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 7430 8013
imp 8014 89
= 7 7426
imp 8016 89
all 8017
imp 8018 89
+ 8007 5
= 8020 614
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 8019 8025
imp 8026 89
imp 8027 119
imp 8015 8028
all 8029
= 682 785
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 681 8035
imp 8036 89
= 404 785
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
imp 402 8042
imp 8043 89
imp 8044 119
imp 8037 8045
all 8046
all 8047
spec 701 142 1406
spec 8048 251 8049
spec 8030 5 8050
spec 8006 1 8051
+ 7400 5
= 266 8053
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 7996 8058
imp 8059 89
imp 8060 8004
* 609 1
+ 8062 5
= 8063 614
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
imp 613 8068
imp 8069 89
imp 623 8070
all 8071
= 785 258
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
imp 256 8077
imp 8078 89
= 418 785
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
imp 256 8084
imp 8085 89
imp 8079 8086
all 8087
all 8088
spec 706 142 1406
spec 8089 127 8090
spec 8072 17 8091
spec 8061 5 8092
mp 565 8093 1406
mp 7979 8052 8094
spec 8061 1 8092
mp 719 8096 1406
mp 7971 8095 8097
intro 8098
intro 8099
gen 8100
gen 8101
gen 8102
gen 8103
gen 8104
mp 726 7963 8105
intro 8106
mp 256 1406 1406
intro 8108
intro 8109
mp 264 1406 8110
intro 8111
dne 8112
mp 256 1406 8113
mp 262 1406 1406
intro 8115
intro 8116
mp 264 1406 8117
intro 8118
dne 8119
spec 7974 1 1406
* 524 5
+ 8122 17
= 8123 1
= 1 464
refl 142
law 8126
subst 8125 142 258 1406 8127
= 8123 42
= 566 557
spec 66 252 1406
spec 8130 1 8131
refl 418
law 8133
subst 8129 417 257 8132 8134
subst 8124 258 142 8128 8135
mp 419 8121 8136
intro 8137
mp 7976 1406 8138
intro 8139
gen 8140
mp 261 8120 8141
intro 8142
dne 8143
mp 422 8114 8144
intro 8145
intro 8146
gen 8147
gen 8148
gen 8149
gen 8150
mp 707 8107 8151
intro 8152
imp 668 89
all 8154
+ 663 17
= 664 8156
= 3761 3527
= 142 127
imp 8158 8159
= 3456 13
= 464 5
imp 8161 8162
all 8163
spec 46 127 1406
spec 8164 17 8165
spec 8160 663 8166
+ 4580 142
= 8168 1
= 266 1
* 658 1
+ 8171 127
+ 4580 127
= 8172 8173
= 760 658
imp 8175 89
all 8176
imp 8177 89
= 657 884
imp 8179 89
all 8180
imp 8181 89
+ 1024 127
= 8183 266
+ 8171 142
= 8185 266
imp 8186 219
imp 8184 8187
imp 8182 8188
= 2586 1100
imp 8190 89
all 8191
imp 8192 89
+ 1222 142
= 8194 614
* 884 1
+ 8196 464
= 8197 614
imp 8198 219
imp 8195 8199
imp 8193 8200
all 8201
= 5024 2621
imp 8203 89
all 8204
imp 8205 89
+ 2587 464
= 8207 785
* 1100 1
+ 8209 17
= 8210 785
imp 8211 219
imp 8208 8212
imp 8206 8213
all 8214
all 8215
= 657 3995
imp 8217 89
all 8218
imp 8219 89
+ 2622 127
= 8221 818
* 2621 1
+ 8223 17
= 8224 818
imp 8225 219
imp 8222 8226
imp 8220 8227
all 8228
all 8229
all 8230
= 664 1154
= 667 1154
imp 8233 219
imp 8232 8234
imp 662 8235
all 8236
all 8237
all 8238
all 8239
spec 676 464 1406
spec 8240 142 8241
spec 8231 17 8242
spec 8216 127 8243
spec 8202 1 8244
spec 8189 5 8245
mp 8178 8246 1406
mp 668 8247 1406
mp 665 8248 1406
mp 123 2260 8249
= 2586 884
imp 8251 89
all 8252
imp 8253 89
= 8168 266
= 8172 266
imp 8256 379
imp 8255 8257
imp 8254 8258
= 5024 1100
imp 8260 89
all 8261
imp 8262 89
+ 1222 464
= 8264 614
+ 8196 142
= 8266 614
imp 8267 219
imp 8265 8268
imp 8263 8269
all 8270
= 6141 2621
imp 8272 89
all 8273
imp 8274 89
+ 2587 266
= 8276 785
imp 8277 8212
imp 8275 8278
all 8279
all 8280
spec 8231 127 8242
spec 8281 17 8282
spec 8271 5 8283
spec 8259 1 8284
mp 662 8285 1406
mp 665 8286 1406
mp 668 8287 1406
mp 219 8250 8288
subst 1961 5 1 8289 1963
subst 1138 1 5 8290 1457
refl 8156
law 8292
subst 8174 5 1 8291 8293
= 1 8183
refl 667
law 8296
subst 8295 667 464 1406 8297
subst 8170 667 8156 8294 8298
subst 8169 464 8156 8299 1406
mp 8157 8167 8300
mp 4360 1406 8301
intro 8302
gen 8303
mp 8155 1406 8304
intro 8305
dne 8306
mp 37 1406 8307
intro 8308
gen 8309
mp 685 1406 8310
intro 8311
dne 8312
intro 8313
mp 693 1406 1406
intro 8315
intro 8316
mp 695 1406 8317
intro 8318
dne 8319
mp 693 8314 8320
intro 8321
mp 402 1406 1406
intro 8323
intro 8324
mp 695 1406 8325
intro 8326
dne 8327
mp 402 8322 8328
intro 8329
mp 696 8330 1406
intro 8331
mp 686 1406 1406
intro 8333
intro 8334
mp 688 1406 8335
intro 8336
dne 8337
mp 686 8332 8338
intro 8339
mp 681 1406 1406
intro 8341
intro 8342
mp 688 1406 8343
intro 8344
dne 8345
mp 681 8340 8346
intro 8347
mp 689 8348 1406
intro 8349
intro 8350
gen 8351
gen 8352
gen 8353
gen 8354
mp 702 8153 8355
intro 8356
s 8168
+ 8358 1
= 8359 8168
imp 8360 89
all 8361
imp 8362 89
spec 196 664 1406
+ 8183 1
= 8365 8168
imp 8366 89
all 8367
imp 8368 89
= 8359 8183
imp 8370 89
all 8371
imp 8372 89
+ 5029 464
s 8374
+ 8375 1
* 884 17
+ 8377 142
= 8376 8378
imp 8379 89
all 8380
imp 8381 89
+ 8378 1
= 8383 5
imp 8384 89
all 8385
imp 8386 89
= 8376 5
imp 8388 89
all 8389
imp 8390 89
imp 8387 8391
imp 8382 8392
* 1100 142
+ 8394 266
s 8395
+ 8396 1
= 8397 17
imp 8398 89
all 8399
imp 8400 89
= 8397 5
imp 8402 89
all 8403
imp 8404 89
imp 123 8405
imp 8401 8406
all 8407
s 664
spec 140 8409 1406
spec 8408 667 8410
spec 8393 664 8411
+ 4580 658
+ 8413 1
= 8414 8183
imp 8415 89
all 8416
imp 8417 89
= 8359 8413
imp 8419 89
all 8420
imp 8421 89
+ 5029 884
= 8376 8423
imp 8424 89
all 8425
imp 8426 89
+ 8423 1
= 8428 5
imp 8429 89
all 8430
imp 8431 89
imp 8432 8391
imp 8427 8433
+ 663 656
spec 8408 8435 8410
spec 8434 667 8436
+ 4580 656
+ 8438 1
= 8439 8413
imp 8440 89
all 8441
imp 8442 89
= 8359 8438
imp 8444 89
all 8445
imp 8446 89
+ 5029 658
= 8376 8448
imp 8449 89
all 8450
imp 8451 89
+ 8448 1
= 8453 5
imp 8454 89
all 8455
imp 8456 89
imp 8457 8391
imp 8452 8458
+ 663 398
spec 8408 8460 8410
spec 8459 8435 8461
= 8409 8460
= 8358 1
imp 8464 8391
spec 125 8409 1406
spec 8465 8460 8466
= 1 8438
addS 663 127
law 8469
refl 8460
law 8471
subst 8468 8460 8409 8470 8472
mp 8463 8467 8473
mp 8447 8462 8474
+ 4580 1
= 8476 4580
imp 8477 89
all 8478
imp 8479 89
+ 5029 1
= 8481 5029
imp 8482 89
all 8483
imp 8484 89
= 2586 5
imp 8486 89
all 8487
imp 8488 89
+ 5029 5
= 8453 8490
imp 8491 89
all 8492
imp 8493 89
imp 8489 8494
imp 8485 8495
+ 8394 1
= 8497 8394
imp 8498 89
all 8499
imp 8500 89
+ 8394 17
+ 8502 1
+ 8394 5
= 8503 8504
imp 8505 89
all 8506
imp 8507 89
imp 123 8508
imp 8501 8509
all 8510
+ 6255 1
= 8512 127
imp 8513 89
all 8514
imp 8515 89
+ 6255 17
+ 8517 1
= 8518 150
imp 8519 89
all 8520
imp 8521 89
imp 123 8522
imp 8516 8523
all 8524
all 8525
spec 159 663 1406
spec 8526 663 8527
spec 8511 398 8528
spec 8496 656 8529
spec 107 663 1406
mp 8480 8530 8531
mp 662 8532 1406
mp 8443 8475 8533
mp 8422 8437 8534
+ 1024 1
= 8536 8183
imp 8537 89
all 8538
imp 8539 89
= 8414 1024
imp 8541 89
all 8542
imp 8543 89
= 8428 8377
imp 8545 89
all 8546
imp 8547 89
+ 8377 1
= 8549 5
imp 8550 89
all 8551
imp 8552 89
imp 8553 8432
imp 8548 8554
+ 8394 1100
+ 8556 1
= 8557 17
imp 8558 89
all 8559
imp 8560 89
= 8557 5
imp 8562 89
all 8563
imp 8564 89
imp 123 8565
imp 8561 8566
all 8567
spec 140 8435 1406
spec 8568 666 8569
spec 8555 667 8570
* 658 183
+ 8572 1
= 8573 1024
imp 8574 89
all 8575
imp 8576 89
= 8414 8572
imp 8578 89
all 8579
imp 8580 89
* 884 398
= 8428 8582
imp 8583 89
all 8584
imp 8585 89
+ 8582 1
= 8587 5
imp 8588 89
all 8589
imp 8590 89
imp 8591 8432
imp 8586 8592
* 656 6
spec 8568 8594 8569
spec 8593 666 8595
= 8435 8594
= 8413 1
imp 8598 8432
spec 125 8435 1406
spec 8599 8594 8600
= 1 8572
mulS 656 5
law 8603
refl 8594
law 8605
subst 8602 8594 8435 8604 8606
mp 8597 8601 8607
mp 8581 8596 8608
= 8587 1222
imp 8610 89
all 8611
imp 8612 89
imp 3701 8613
imp 5028 8614
= 6141 1100
imp 8616 89
all 8617
imp 8618 89
* 1100 17
+ 8620 1
= 8621 2587
imp 8622 89
all 8623
imp 8624 89
imp 123 8625
imp 8619 8626
all 8627
= 6154 127
imp 8629 89
all 8630
imp 8631 89
* 2621 17
+ 8633 1
= 8634 163
imp 8635 89
all 8636
imp 8637 89
imp 123 8638
imp 8632 8639
all 8640
all 8641
spec 172 656 1406
spec 8642 656 8643
spec 8628 6 8644
spec 8615 1 8645
mp 5023 8646 5067
mp 201 8647 1406
mp 8577 8609 8648
mp 8544 8571 8649
= 667 667
spec 8538 17 1406
mp 8651 8652 8297
intro 8653
mp 8540 8650 8654
mp 8418 8535 8655
mp 8373 8412 8656
= 667 664
= 8183 1
imp 8659 8387
spec 125 667 1406
spec 8660 664 8661
= 1 8168
refl 664
law 8664
subst 8663 664 464 1406 8665
subst 8659 464 664 8666 1406
mp 8658 8662 8667
mp 8369 8657 8668
mp 8363 8364 8669
intro 8670
imp 219 89
spec 654 1 1406
spec 653 5 8673
mp 8672 8674 1406
mp 201 8671 8675
intro 8676
dne 8677
intro 8678
intro 8679
intro 8680
gen 8681
gen 8682
gen 8683
gen 8684
gen 8685
gen 8686
mp 677 8357 8687
intro 8688
imp 1138 89
spec 225 1 1406
spec 224 5 8691
imp 387 379
spec 221 5 1406
spec 8693 1 8694
mp 215 8695 1406
mp 219 8692 8696
subst 1138 1 5 1406 1457
mp 119 2911 8698
mp 123 1406 8699
intro 8700
mp 8690 8697 8701
intro 8702
gen 8703
gen 8704
mp 655 8689 8705
intro 8706
+ 5 257
= 8708 142
spec 7549 257 1406
* 5 524
+ 17 8711
= 8712 1
= 25 42
spec 15 5 1406
spec 8714 257 8715
subst 8713 258 142 8128 8716
mp 8709 8710 8717
intro 8718
mp 7551 1406 8719
intro 8720
gen 8721
mp 261 8120 8722
intro 8723
dne 8724
intro 8725
gen 8726
gen 8727
gen 8728
gen 8729
mp 652 8707 8730
intro 8731
= 7 142
imp 8733 89
all 8734
imp 8735 89
* 6 464
s 8737
* 8738 1
* 7395 17
s 8740
= 8739 8741
imp 8742 89
all 8743
imp 8744 89
imp 8736 8745
all 8746
imp 8747 89
all 8748
imp 219 468
imp 344 8750
all 8751
* 6 266
s 8753
* 8754 1
* 5763 17
s 8756
= 8755 8757
imp 8758 89
all 8759
imp 8760 89
imp 519 8761
all 8762
imp 8763 89
all 8764
imp 8765 89
imp 8752 8766
imp 459 8767
spec 538 17 1406
spec 8768 5 8769
mp 589 8770 1406
mp 596 8771 1406
+ 7400 127
= 5 8773
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
imp 7983 8778
imp 8779 89
imp 794 7050
imp 778 8781
all 8782
all 8783
imp 8784 89
imp 8780 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
s 8122
* 523 464
+ 8792 17
* 8791 8793
+ 464 8794
= 8795 558
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
imp 556 8800
imp 8801 89
* 7426 127
s 8803
* 7425 614
+ 8805 142
* 8804 8806
+ 614 8807
= 8808 616
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 613 8813
imp 8814 89
imp 623 8815
imp 607 8816
all 8817
all 8818
imp 8819 89
imp 8802 8820
imp 8821 89
s 417
* 251 142
+ 8824 5
* 8823 8825
+ 142 8826
spec 8788 8827 1406
= 25 523
imp 8829 89
all 8830
imp 8831 89
imp 136 6043
spec 190 5 1406
spec 8833 251 8834
= 143 523
imp 8836 89
all 8837
imp 8838 89
= 25 142
imp 8840 89
all 8841
imp 8842 89
= 128 464
imp 8844 89
all 8845
imp 8846 89
imp 2359 136
imp 8847 8848
imp 123 730
imp 3133 8850
all 8851
spec 140 5 1406
spec 8852 127 8853
spec 8849 251 8854
mp 8843 8855 1406
+ 5647 1
= 8857 523
imp 8858 89
all 8859
imp 8860 89
= 143 5647
imp 8862 89
all 8863
imp 8864 89
* 51 464
= 2351 8866
imp 8867 89
all 8868
imp 8869 89
+ 8866 1
= 8871 5
imp 8872 89
all 8873
imp 8874 89
imp 8875 2359
imp 8870 8876
spec 3676 5182 3677
spec 8877 251 8878
= 127 5182
imp 4361 2359
spec 125 127 1406
spec 8881 5182 8882
= 1 5647
spec 56 127 1406
refl 5182
law 8886
subst 8884 5182 127 8885 8887
mp 8880 8883 8888
mp 8865 8879 8889
= 231 398
imp 8891 89
all 8892
imp 8893 89
= 231 656
imp 8895 89
all 8896
imp 8897 89
= 8871 663
imp 8899 89
all 8900
imp 8901 89
imp 2359 8902
imp 8898 8903
= 231 658
imp 8905 89
all 8906
imp 8907 89
+ 4683 1
= 8909 1024
imp 8910 89
all 8911
imp 8912 89
imp 123 8913
imp 8908 8914
all 8915
= 8909 163
imp 8917 89
all 8918
imp 8919 89
imp 123 8920
imp 589 8921
all 8922
all 8923
spec 172 51 1406
spec 8924 183 8925
spec 8916 127 8926
spec 8904 127 8927
spec 335 17 1406
mp 8894 8928 8929
mp 3596 8930 3640
mp 8861 8890 8931
mp 8839 8856 8932
mp 8832 8835 8933
mp 556 1406 8934
* 1 8825
+ 8936 142
* 8937 252
+ 8938 5
= 8827 8939
spec 8797 8937 1406
s 566
* 8942 8793
+ 464 8943
* 1 8793
+ 8945 464
* 8946 524
+ 8947 17
= 8944 8948
s 7984
* 7394 266
+ 8951 5
* 8950 8952
+ 266 8953
* 1 8952
+ 8955 266
* 8956 7395
+ 8957 5
= 8954 8958
all 8959
s 8007
* 7425 17
+ 8962 5
* 8961 8963
+ 17 8964
* 1 8963
+ 8966 17
* 8967 7426
+ 8968 5
= 8965 8969
all 8970
all 8971
spec 551 251 1406
spec 8972 142 8973
spec 8960 5 8974
spec 8949 1 8975
mp 8940 8941 8976
intro 8977
mp 8799 8935 8978
intro 8979
mp 8802 1406 8980
= 8062 8807
imp 8982 89
all 8983
imp 8984 89
* 6582 1
= 8986 5
imp 8987 89
all 8988
imp 8989 89
+ 785 5
= 8991 6619
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
imp 6618 8996
imp 8997 89
imp 8990 8998
imp 6626 8999
+ 8951 127
* 8741 9001
= 184 6628
imp 9003 89
all 9004
imp 9005 89
+ 6633 17
= 818 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 9006 9012
imp 9013 89
* 6628 1
= 9015 5
imp 9016 89
all 9017
imp 9018 89
+ 818 5
= 9020 9007
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
imp 9006 9025
imp 9026 89
imp 9019 9027
imp 9014 9028
all 9029
= 184 7167
imp 9031 89
all 9032
imp 9033 89
+ 7172 17
= 1154 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 9034 9040
imp 9041 89
* 7167 1
= 9043 5
imp 9044 89
all 9045
imp 9046 89
+ 1154 5
= 9048 9035
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
imp 9034 9053
imp 9054 89
imp 9047 9055
imp 9042 9056
all 9057
all 9058
= 1735 558
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 556 9064
imp 9065 89
+ 1735 5
= 9067 558
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
imp 556 9072
imp 9073 89
imp 570 9074
imp 9066 9075
all 9076
all 9077
all 9078
spec 584 266 1406
spec 9079 464 9080
spec 9059 5 9081
spec 9030 1 9082
spec 9000 9002 9083
mp 623 9084 1406
= 8062 8804
imp 9086 89
all 9087
imp 9088 89
* 884 614
s 9090
* 9091 142
s 9092
= 8986 9093
imp 9094 89
all 9095
imp 9096 89
* 9093 5
= 8986 9098
imp 9099 89
all 9100
imp 9101 89
imp 9097 9102
= 9015 17
imp 9104 89
all 9105
imp 9106 89
= 9015 69
imp 9108 89
all 9109
imp 9110 89
imp 9107 9111
all 9112
spec 364 8738 1406
spec 9113 8741 9114
spec 9103 9001 9115
= 7 266
imp 9117 89
all 9118
imp 9119 89
* 6 614
s 9121
* 9122 1
= 9123 9093
imp 9124 89
all 9125
imp 9126 89
imp 9120 9127
spec 9128 5 1406
mp 607 9129 1406
mp 9089 9116 9130
mp 8985 9085 9131
intro 9132
intro 9133
gen 9134
gen 9135
mp 8819 8981 9136
intro 9137
mp 8822 8828 9138
intro 9139
mp 8790 1406 9140
intro 9141
gen 9142
mp 8749 8772 9143
intro 9144
dne 9145
intro 9146
intro 9147
intro 9148
gen 9149
gen 9150
gen 9151
gen 9152
mp 647 8732 9153
intro 9154
mp 556 1406 1406
intro 9156
intro 9157
mp 564 1406 9158
intro 9159
dne 9160
mp 556 1406 9161
mp 562 1406 1406
intro 9163
intro 9164
mp 564 1406 9165
intro 9166
dne 9167
= 3611 8773
imp 9169 89
all 9170
imp 9171 89
= 7984 17
imp 9173 89
all 9174
+ 7431 142
= 2430 9176
imp 9177 89
all 9178
imp 9179 89
* 8 7395
+ 9181 127
= 3611 9182
spec 9178 8 1406
* 18 7426
+ 9185 142
= 3527 9186
* 5 7395
+ 9188 127
= 1 614
refl 266
law 9191
subst 9190 266 9189 1406 9192
* 17 7426
+ 9194 142
+ 9195 1
= 9196 9186
* 7426 5
= 1 9198
refl 7984
law 9200
subst 9199 7984 17 1406 9201
subst 4362 17 7984 9202 4371
+ 9195 9198
= 9204 1
* 142 464
* 1 9206
* 1 464
* 5 9206
* 5 464
+ 9210 127
+ 9209 9211
+ 5 9212
+ 9208 9213
+ 9207 9214
+ 1 9215
= 1 9186
= 9186 1
+ 9209 9210
+ 5 9219
+ 9208 9220
+ 9207 9221
+ 1 9222
+ 9223 127
* 464 266
* 5 9225
* 5 266
* 17 9225
* 17 266
+ 9228 9229
+ 17 9230
+ 9227 9231
+ 9226 9232
+ 5 9233
+ 9234 142
= 9235 1
+ 9222 127
+ 1 9237
+ 9233 142
+ 5 9239
= 9240 8
= 9239 1
+ 9221 127
+ 9207 9243
+ 9232 142
+ 9226 9245
+ 9226 1
= 9246 9247
= 9245 1
+ 9220 127
+ 9208 9250
+ 9231 142
+ 9227 9252
+ 9227 1
= 9253 9254
= 9252 1
+ 9219 127
+ 5 9257
+ 9230 142
+ 17 9259
= 9260 25
+ 9230 1
+ 9229 1
+ 9228 9263
= 9262 9264
* 266 614
* 127 9266
+ 9267 5
+ 9268 1
+ 9267 8
= 9269 9270
all 9271
spec 23 9209 1406
spec 9272 9210 9273
spec 9265 127 9274
refl 9258
law 9276
subst 9261 9257 9212 9275 9277
+ 9231 1
+ 17 9262
= 9279 9280
+ 127 8
= 174 9282
all 9283
spec 23 5 1406
spec 9284 9219 9285
spec 9281 127 9286
subst 9256 9258 9213 9278 9287
refl 9251
law 9289
subst 9255 9250 9213 9288 9290
+ 9232 1
+ 9227 9279
= 9292 9293
* 17 614
+ 9295 5
+ 9296 1
+ 9295 8
= 9297 9298
all 9299
spec 23 9208 1406
spec 9300 9220 9301
spec 9294 127 9302
subst 9249 9251 9214 9291 9303
refl 9244
law 9305
subst 9248 9243 9214 9304 9306
+ 9233 1
+ 9226 9292
= 9308 9309
* 17 9266
+ 9311 5
+ 9312 1
+ 9311 8
= 9313 9314
all 9315
spec 23 9207 1406
spec 9316 9221 9317
spec 9310 127 9318
subst 9242 9244 9215 9307 9319
refl 9238
law 9321
subst 9241 9237 9215 9320 9322
+ 9234 1
+ 5 9308
= 9324 9325
spec 23 1 1406
spec 22 9222 9327
spec 9326 127 9328
subst 9236 9238 9216 9323 9329
= 9186 3761
= 9185 1
+ 9206 464
+ 51 9333
* 13 9334
+ 5 17
+ 9225 266
+ 51 9337
* 9336 9338
= 9339 1
+ 9207 9208
+ 1 9341
+ 9342 9220
+ 9226 9227
+ 5 9344
+ 9345 9231
= 9346 1
+ 9341 9220
+ 1 9348
+ 9344 9231
+ 5 9350
= 9351 8
+ 9344 1
+ 9226 9254
= 9353 9354
spec 9316 9208 9317
spec 9355 9220 9356
refl 9349
law 9358
subst 9352 9348 9222 9357 9359
+ 9345 1
+ 5 9353
= 9361 9362
spec 22 9341 9327
spec 9363 9220 9364
subst 9347 9349 9223 9360 9365
* 1 9334
* 5 9334
+ 9367 9368
* 5 9338
* 17 9338
+ 9370 9371
= 9372 1
+ 9342 9368
+ 9345 9371
= 9375 9361
= 9371 1
* 5 51
* 5 9333
+ 9378 9379
* 17 51
* 17 9337
+ 9381 9382
= 9383 1
+ 5 9379
+ 17 9382
= 9386 25
+ 9225 1
* 17 9388
+ 9228 70
= 9389 9390
* 127 8
+ 163 353
= 9392 9393
all 9394
spec 74 5 1406
spec 9395 9206 9396
spec 9391 464 9397
refl 9385
law 9399
subst 9387 9379 9219 9398 9400
+ 1 9382
= 9383 9402
spec 53 5 1406
refl 9380
law 9405
subst 9403 9378 5 9404 9406
subst 9384 9385 9220 9401 9407
* 17 231
+ 9381 70
= 9409 9410
spec 9395 51 9396
spec 9411 9333 9412
subst 9377 9380 9220 9408 9413
refl 9374
law 9415
subst 9376 9368 9220 9414 9416
+ 1 9371
= 9372 9418
= 9370 1
* 1 9333
+ 52 9421
* 5 9337
+ 9378 9423
= 9424 1
+ 1 9421
+ 5 9423
= 9427 8
* 5 9388
+ 9226 59
= 9429 9430
spec 74 1 1406
spec 73 9206 9432
spec 9431 464 9433
refl 9426
law 9435
subst 9428 9421 9341 9434 9436
+ 1 9423
= 9424 9438
spec 53 1 1406
refl 9422
law 9441
subst 9439 52 1 9440 9442
subst 9425 9426 9342 9437 9443
* 5 231
+ 9378 59
= 9445 9446
spec 73 51 9432
spec 9447 9333 9448
subst 9420 9422 9342 9444 9449
refl 9369
law 9451
subst 9419 9367 9342 9450 9452
subst 9373 9374 9343 9417 9453
* 9336 1
+ 59 70
= 9455 9456
spec 80 1 1406
spec 79 5 9458
spec 9457 9334 9459
subst 9340 9369 9343 9454 9460
subst 9340 9343 9223 9366 9461
* 13 7395
* 9336 7426
= 9464 9455
= 7426 1
+ 9333 51
+ 9337 51
= 9468 1
+ 51 464
+ 9206 9470
+ 9225 231
+ 51 9388
= 9472 9473
+ 9266 8
+ 9266 1
+ 5 9476
= 9475 9477
all 9478
spec 34 9206 1406
spec 9479 51 9480
spec 9474 464 9481
+ 9206 3453
+ 266 51
+ 9225 9484
= 9485 9388
+ 1 266
= 3516 9487
spec 15 464 1406
spec 9488 51 9489
refl 9483
law 9491
subst 9486 3453 9470 9490 9492
+ 9337 1
+ 9225 3516
= 9494 9495
+ 9266 5
+ 9497 1
= 9498 9475
all 9499
spec 23 9206 1406
spec 9500 464 9501
spec 9496 51 9502
subst 9469 9483 9471 9493 9503
subst 9469 9471 9334 9482 9504
s 9333
= 1 9468
+ 9333 0
s 9508
+ 9337 0
s 9510
= 9511 208
add0 9333
law 9513
refl 9509
law 9515
subst 9512 9508 9333 9514 9516
addS 9333 0
law 9518
subst 9469 9509 9506 9517 9519
refl 9467
law 9521
subst 9507 9467 9506 9520 9522
= 7426 208
= 7425 1
* 3439 464
* 9470 266
= 9527 1
+ 464 9206
spec 9488 9206 9489
+ 8866 9206
* 51 266
+ 9532 9225
+ 1 9225
= 9533 9534
spec 56 464 1406
refl 9531
law 9537
subst 9535 8866 464 9536 9538
* 9470 1
* 464 1
+ 55 9541
= 9540 9542
+ 51 5
* 9544 1
+ 55 59
= 9545 9546
all 9547
spec 80 51 1406
spec 9548 142 9549
spec 9543 464 9550
subst 9528 9531 9529 9539 9551
subst 9528 9529 9333 9530 9552
* 1 266
= 7425 9554
= 658 1
= 1 3453
= 3453 1
+ 142 0
s 9559
= 2870 208
add0 142
law 9562
refl 9560
law 9564
subst 9561 9559 142 9563 9565
addS 142 0
law 9567
subst 9558 9560 656 9566 9568
refl 3451
law 9570
subst 9557 3451 656 9569 9571
subst 9556 3451 3439 3459 9572
refl 7394
law 9574
subst 9555 656 3439 9573 9575
subst 9525 9526 9333 9553 9576
refl 7395
law 9578
subst 9524 7394 9333 9577 9579
subst 9466 9506 9467 9523 9580
subst 9466 9467 9334 9505 9581
refl 9463
law 9583
subst 9465 7395 9334 9582 9584
= 9185 7431
spec 8714 1 8715
refl 9181
law 9588
subst 9586 8 13 9587 9589
subst 9332 9463 9335 9585 9590
subst 9332 9335 9223 9462 9591
refl 9182
law 9593
subst 9331 9181 9223 9592 9594
subst 9218 9224 9216 9330 9595
subst 9217 9182 9216 9596 9594
+ 9213 9342
+ 9229 142
+ 9228 9599
+ 17 9600
+ 9601 9345
= 9602 1
+ 9208 9212
+ 9207 9604
+ 1 9605
+ 5 9606
+ 9227 9600
+ 9226 9608
+ 5 9609
+ 17 9610
= 9611 1
+ 5 9605
+ 1 9613
+ 17 9609
+ 5 9615
= 9616 8
= 9615 1
+ 5 9604
+ 9207 9619
+ 17 9608
+ 9226 9621
= 9622 9247
+ 17 9254
+ 9227 25
= 9624 9625
+ 5 128
= 9282 9627
all 9628
spec 34 5 1406
spec 9629 9208 9630
spec 9626 9212 9631
refl 9620
law 9633
subst 9623 9619 9214 9632 9634
+ 17 9247
+ 9226 25
= 9636 9637
spec 9629 9207 9630
spec 9638 9604 9639
subst 9618 9620 9215 9635 9640
refl 9614
law 9642
subst 9617 9613 9215 9641 9643
spec 9629 1 9630
spec 32 9605 9645
subst 9612 9614 9216 9644 9646
+ 9212 9342
+ 5 9648
+ 9600 9345
+ 17 9650
= 9651 25
= 9650 1
+ 9208 9211
+ 9207 9654
+ 1 9655
+ 9209 9656
+ 9227 9599
+ 9226 9658
+ 5 9659
+ 9228 9660
= 9661 1
+ 9209 9655
+ 1 9663
+ 9228 9659
+ 5 9665
= 9666 8
= 9665 1
+ 9209 9654
+ 9207 9669
+ 9228 9658
+ 9226 9671
= 9672 9247
+ 9228 9254
+ 9228 1
+ 9227 9675
= 9674 9676
+ 9267 1
+ 5 9678
= 9270 9679
all 9680
spec 34 9209 1406
spec 9681 9208 9682
spec 9677 9211 9683
refl 9670
law 9685
subst 9673 9669 9604 9684 9686
+ 9228 9247
+ 9226 9675
= 9688 9689
spec 9681 9207 9682
spec 9690 9654 9691
subst 9668 9670 9605 9687 9692
refl 9664
law 9694
subst 9667 9663 9605 9693 9695
+ 9228 8
+ 5 9675
= 9697 9698
spec 9681 1 9682
spec 9699 9655 9700
subst 9662 9664 9606 9696 9701
+ 9211 9342
+ 9209 9703
+ 9599 9345
+ 9228 9705
= 9706 9675
= 9705 1
+ 9208 127
+ 9207 9709
+ 1 9710
+ 9210 9711
+ 9227 142
+ 9226 9713
+ 5 9714
+ 9229 9715
= 9716 1
+ 9210 9710
+ 1 9718
+ 9229 9714
+ 5 9720
= 9721 8
= 9720 1
+ 9210 9709
+ 9207 9724
+ 9229 9713
+ 9226 9726
= 9727 9247
+ 9229 9254
+ 9227 9263
= 9729 9730
* 127 614
+ 9732 8
+ 9732 1
+ 5 9734
= 9733 9735
all 9736
spec 34 9210 1406
spec 9737 9208 9738
spec 9731 127 9739
refl 9725
law 9741
subst 9728 9724 9654 9740 9742
+ 9229 9247
+ 9226 9263
= 9744 9745
spec 9737 9207 9738
spec 9746 9709 9747
subst 9723 9725 9655 9743 9748
refl 9719
law 9750
subst 9722 9718 9655 9749 9751
+ 9229 8
+ 5 9263
= 9753 9754
spec 9737 1 9738
spec 9755 9710 9756
subst 9717 9719 9656 9752 9757
+ 127 9342
+ 9210 9759
+ 142 9345
+ 9229 9761
= 9762 9263
= 9761 1
+ 127 9341
+ 1 9765
+ 142 9344
+ 5 9767
= 9768 8
= 9767 1
+ 127 9208
+ 9207 9771
+ 142 9227
+ 9226 9773
= 9774 9247
spec 3762 9208 3763
refl 9772
law 9777
subst 9775 9771 9709 9776 9778
+ 142 9247
+ 9226 143
= 9780 9781
spec 3774 9207 3775
spec 9782 9208 9783
subst 9770 9772 9710 9779 9784
refl 9766
law 9786
subst 9769 9765 9710 9785 9787
spec 3774 1 3775
spec 3446 9341 9789
subst 9764 9766 9711 9788 9790
refl 9760
law 9792
subst 9763 9759 9711 9791 9793
+ 9599 1
+ 9229 143
= 9795 9796
+ 9732 5
+ 9798 1
= 9799 9733
all 9800
spec 23 9210 1406
spec 9801 127 9802
spec 9797 9342 9803
subst 9708 9760 9712 9794 9804
subst 9708 9712 9656 9758 9805
refl 9704
law 9807
subst 9707 9703 9656 9806 9808
+ 9600 1
+ 9228 9795
= 9810 9811
spec 9272 9211 9273
spec 9812 9342 9813
subst 9653 9704 9657 9809 9814
subst 9653 9657 9606 9702 9815
refl 9649
law 9817
subst 9652 9648 9606 9816 9818
+ 9601 1
+ 17 9810
= 9820 9821
spec 9284 9212 9285
spec 9822 9342 9823
subst 9603 9649 9607 9819 9824
subst 9603 9607 9216 9647 9825
+ 9213 7984
+ 9601 9198
= 9828 9820
= 9198 1
* 9334 1
* 9338 5
= 9832 1
* 9333 1
+ 55 9834
* 9337 5
+ 232 9836
= 9837 1
+ 1 9834
+ 5 9836
= 9840 8
= 9836 1
* 9206 1
+ 9843 9541
* 9225 5
* 266 5
+ 9845 9846
= 9847 1
+ 9207 9541
+ 9226 9846
= 9850 9247
* 266 1
= 9852 9554
spec 66 464 1406
spec 9853 1 9854
refl 9849
law 9856
subst 9851 9541 9208 9855 9857
+ 1 9846
= 9847 9859
= 9845 1
* 142 9208
* 464 9227
= 9863 1
* 1 142
* 9865 464
* 9210 1
* 5 9541
= 9867 9868
spec 86 1 1406
spec 85 142 9870
spec 9869 464 9871
* 142 1
* 9873 464
* 464 5
* 9875 266
= 9876 9554
= 9541 9208
spec 66 142 1406
spec 9878 1 9879
refl 9874
law 9881
subst 9877 9873 9865 9880 9882
= 1 9876
* 9875 1
* 464 59
= 9885 9886
* 9846 1
* 266 59
= 9888 9889
all 9890
spec 86 142 1406
spec 9891 1 9892
spec 9887 464 9893
subst 9884 9874 9862 9894 9882
subst 9864 9874 9866 9883 9895
subst 9864 9866 9207 9872 9896
* 142 9541
* 464 9846
= 9899 9541
refl 9898
law 9901
subst 9900 9541 9208 9855 9902
* 9225 1
* 464 9852
= 9904 9905
spec 9891 464 9892
spec 9906 1 9907
subst 9861 9898 9862 9903 9908
subst 9861 9862 9207 9897 9909
refl 9844
law 9911
subst 9860 9843 9207 9910 9912
subst 9848 9849 9341 9858 9913
* 9337 1
+ 9904 9852
= 9915 9916
* 9497 1
* 9266 1
+ 9919 59
= 9918 9920
all 9921
spec 80 9206 1406
spec 9922 464 9923
spec 9917 1 9924
subst 9842 9844 9341 9914 9925
refl 9839
law 9927
subst 9841 9834 9341 9926 9928
+ 1 9836
= 9837 9930
spec 56 1 1406
refl 9835
law 9933
subst 9931 55 1 9932 9934
subst 9838 9839 9342 9929 9935
* 9338 1
+ 55 9915
= 9937 9938
spec 9548 9333 9549
spec 9939 1 9940
subst 9833 9835 9342 9936 9941
= 9198 64
subst 9943 7395 9334 9582 9201
subst 9830 9831 9342 9942 9944
refl 9827
law 9946
subst 9829 7984 9342 9945 9947
+ 1 9198
= 9204 9949
= 9195 1
= 9195 3761
= 9194 1
= 9194 70
refl 9188
law 9955
subst 9954 7395 9334 9582 9956
subst 9953 9368 9220 9414 9957
refl 9189
law 9959
subst 9952 9188 9220 9958 9960
subst 9951 9250 9213 9288 9961
+ 9189 7984
refl 9963
law 9964
subst 9950 9189 9213 9962 9965
subst 9205 9827 9598 9948 9966
subst 9205 9598 9216 9826 9967
subst 9205 9216 9182 9597 9968
subst 9197 7984 17 9203 9969
subst 9187 9189 266 9193 9970
mp 9183 9184 9971
intro 9972
mp 9180 1406 9973
intro 9974
gen 9975
mp 9175 1406 9976
intro 9977
dne 9978
mp 9172 1406 9979
intro 9980
gen 9981
mp 561 9168 9982
intro 9983
dne 9984
mp 575 9162 9985
intro 9986
intro 9987
intro 9988
gen 9989
gen 9990
gen 9991
gen 9992
gen 9993
mp 585 9155 9994
intro 9995
* 142 127
+ 9997 17
* 761 9998
+ 127 9999
= 10000 1
* 5 127
* 1 10002
* 17 127
* 1 10004
* 127 127
* 17 10006
* 1 10007
+ 17 10004
+ 5 10009
+ 10008 10010
+ 10005 10011
+ 10003 10012
+ 64 10013
* 5 9998
+ 10015 127
* 10016 656
+ 10017 17
= 1 10018
= 10018 1
+ 10008 10009
+ 10005 10021
+ 10003 10022
+ 64 10023
+ 10024 5
* 5 17
* 17 142
* 5 10027
* 127 142
* 5 10029
* 142 142
* 127 10031
* 5 10032
+ 127 10029
+ 10033 10034
+ 10030 10035
+ 10028 10036
+ 10026 10037
+ 10038 17
= 10039 1
+ 10023 5
+ 64 10041
+ 10037 17
+ 10026 10043
+ 10026 1
= 10044 10045
= 10043 1
+ 10022 5
+ 10003 10048
+ 10036 17
+ 10028 10050
+ 10028 1
= 10051 10052
= 10050 1
+ 10021 5
+ 10005 10055
+ 10035 17
+ 10030 10057
+ 10030 1
= 10058 10059
= 10057 1
+ 10009 5
+ 10008 10062
+ 10034 17
+ 10033 10064
+ 10033 1
= 10065 10066
= 10064 1
+ 5 10004
+ 17 10069
+ 127 25
+ 17 128
= 10071 10072
spec 3447 5 3448
spec 10073 10004 10074
+ 10004 5
+ 17 10076
+ 10029 17
+ 127 10078
= 10079 128
+ 10029 1
+ 1 10029
= 10081 10082
spec 15 10004 1406
spec 10083 5 10084
refl 10077
law 10086
subst 10080 10076 10069 10085 10087
+ 10034 1
+ 127 10081
= 10089 10090
spec 3469 10004 3470
spec 10091 5 10092
subst 10068 10077 10070 10088 10093
subst 10068 10070 10010 10075 10094
refl 10063
law 10096
subst 10067 10062 10010 10095 10097
+ 10035 1
+ 10033 10089
= 10099 10100
* 464 464
* 142 10102
* 17 10103
+ 10104 5
+ 10105 1
+ 10104 8
= 10106 10107
all 10108
spec 23 10008 1406
spec 10109 10009 10110
spec 10101 5 10111
subst 10061 10063 10011 10098 10112
refl 10056
law 10114
subst 10060 10055 10011 10113 10115
+ 10036 1
+ 10030 10099
= 10117 10118
* 17 9206
+ 10120 5
+ 10121 1
+ 10120 8
= 10122 10123
all 10124
spec 23 10005 1406
spec 10125 10021 10126
spec 10119 5 10127
subst 10054 10056 10012 10116 10128
refl 10049
law 10130
subst 10053 10048 10012 10129 10131
+ 10037 1
+ 10028 10117
= 10133 10134
* 127 464
* 17 10136
+ 10137 5
+ 10138 1
+ 10137 8
= 10139 10140
all 10141
spec 23 10003 1406
spec 10142 10022 10143
spec 10135 5 10144
subst 10047 10049 10013 10132 10145
refl 10042
law 10147
subst 10046 10041 10013 10146 10148
+ 10038 1
+ 10026 10133
= 10150 10151
+ 10076 1
+ 10004 8
= 10153 10154
all 10155
spec 23 64 1406
spec 10156 10023 10157
spec 10152 5 10158
subst 10040 10042 10014 10149 10159
= 10018 42
= 10017 1
+ 10005 17
+ 64 10163
* 10164 3503
+ 10030 127
+ 10026 10166
* 10167 3439
= 10168 1
+ 64 10003
+ 10170 10022
+ 10026 10028
+ 10172 1
+ 10026 10052
= 10173 10174
spec 10156 10003 10157
spec 10175 10022 10176
* 64 3503
* 10163 3503
+ 10178 10179
* 10026 3439
* 10166 3439
+ 10181 10182
= 10183 1
+ 10170 10179
+ 10172 10182
= 10186 10173
= 10182 1
+ 10005 10008
+ 10189 10009
+ 10030 10033
+ 10191 1
+ 10030 10066
= 10192 10193
spec 10125 10008 10126
spec 10194 10009 10195
* 10005 3503
* 17 3503
+ 10197 10198
* 10030 3439
* 127 3439
+ 10200 10201
= 10202 1
+ 10189 10198
+ 10191 10201
= 10205 10192
= 10201 1
+ 9381 10004
* 127 51
+ 10209 10029
= 10210 10082
spec 53 17 1406
refl 10208
law 10213
subst 10211 9381 17 10212 10214
* 127 231
+ 10209 353
= 10216 10217
* 142 8
+ 2366 9873
= 10219 10220
all 10221
spec 74 17 1406
spec 10222 51 10223
spec 10218 127 10224
subst 10207 10208 10009 10215 10225
refl 10204
law 10227
subst 10206 10198 10009 10226 10228
+ 1 10201
= 10202 10230
= 10200 1
* 10005 51
* 10005 127
+ 10233 10234
* 10030 51
* 10030 142
+ 10236 10237
= 10238 1
+ 10005 10234
+ 10030 10237
= 10241 10059
= 10237 1
* 10004 127
* 1 10244
* 10029 142
* 5 10246
= 10247 59
* 10029 1
* 127 9873
= 10249 10250
* 2366 1
* 142 59
= 10252 10253
all 10254
spec 86 17 1406
spec 10255 127 10256
spec 10251 127 10257
refl 10245
law 10259
subst 10248 10244 10007 10258 10260
* 10030 1
* 5 10249
= 10262 10263
spec 85 10004 9870
spec 10264 127 10265
subst 10243 10245 10008 10261 10266
refl 10240
law 10268
subst 10242 10234 10008 10267 10269
+ 1 10237
= 10238 10271
spec 53 10005 1406
refl 10235
law 10274
subst 10272 10233 10005 10273 10275
subst 10239 10240 10189 10270 10276
* 10030 231
+ 10236 10262
= 10278 10279
* 10120 8
* 10120 5
* 10120 1
+ 10282 10283
= 10281 10284
all 10285
spec 74 10005 1406
spec 10286 51 10287
spec 10280 127 10288
subst 10232 10235 10189 10277 10289
refl 10199
law 10291
subst 10231 10197 10189 10290 10292
subst 10203 10204 10190 10229 10293
* 10166 1
+ 10262 353
= 10295 10296
* 10121 1
+ 10283 59
= 10298 10299
all 10300
spec 80 10005 1406
spec 10301 17 10302
spec 10297 3503 10303
subst 10188 10199 10190 10294 10304
subst 10188 10190 10022 10196 10305
refl 10185
law 10307
subst 10187 10179 10022 10306 10308
+ 1 10182
= 10183 10310
= 10181 1
* 64 51
* 64 127
+ 10313 10314
* 10026 51
* 10026 142
+ 10316 10317
= 10318 1
+ 64 10314
+ 10026 10317
= 10321 10045
* 10026 1
* 5 70
= 10323 10324
spec 85 5 9870
spec 10325 127 10326
refl 10320
law 10328
subst 10322 10314 10003 10327 10329
+ 1 10317
= 10318 10331
spec 53 64 1406
refl 10315
law 10334
subst 10332 10313 64 10333 10335
subst 10319 10320 10170 10330 10336
* 10026 231
+ 10316 10323
= 10338 10339
* 10004 8
* 10004 5
* 10004 1
+ 10342 10343
= 10341 10344
all 10345
spec 74 64 1406
spec 10346 51 10347
spec 10340 127 10348
subst 10312 10315 10170 10337 10349
refl 10180
law 10351
subst 10311 10178 10170 10350 10352
subst 10184 10185 10171 10309 10353
* 10167 1
+ 10323 10295
= 10355 10356
* 10076 1
+ 10343 59
= 10358 10359
all 10360
spec 80 64 1406
spec 10361 10163 10362
spec 10357 3503 10363
subst 10169 10180 10171 10354 10364
subst 10169 10171 10024 10177 10365
* 10164 398
* 10167 656
= 10368 10355
= 656 1
= 1 3451
= 3451 1
= 9560 208
add0 127
law 10374
refl 3536
law 10376
subst 10373 3535 127 10375 10377
addS 127 0
law 10379
subst 10372 3536 398 10378 10380
refl 3531
law 10382
subst 10371 3531 398 10381 10383
subst 10370 3531 3503 3794 10384
refl 10367
law 10386
subst 10369 398 3503 10385 10387
* 1 656
= 10017 10389
= 10016 1
+ 64 10005
+ 10392 17
+ 10026 10030
+ 10394 1
+ 10026 10059
= 10395 10396
spec 10156 10005 10157
spec 10397 17 10398
= 10016 3527
= 10015 1
* 1 10069
* 5 25
+ 10026 59
= 10403 10404
spec 73 5 9432
spec 10405 10004 10406
= 10015 59
= 9998 1
= 9998 42
= 9873 9865
spec 66 127 1406
spec 10411 17 10412
refl 541
law 10414
subst 10410 448 10004 10413 10415
subst 10409 10076 10069 10085 10416
refl 544
law 10418
subst 10408 541 10069 10417 10419
subst 10401 10402 10392 10407 10420
refl 545
law 10422
subst 10400 544 10392 10421 10423
subst 10391 10393 10164 10399 10424
refl 546
law 10426
subst 10390 545 10164 10425 10427
subst 10162 10367 10165 10388 10428
subst 10162 10165 10024 10366 10429
refl 547
law 10431
subst 10161 546 10024 10430 10432
subst 10020 10025 10014 10160 10433
subst 10019 547 10014 10434 10432
+ 10008 10069
+ 10005 10436
+ 10003 10437
+ 64 10438
+ 17 10439
+ 17 10029
+ 10033 10441
+ 10030 10442
+ 10028 10443
+ 10026 10444
+ 127 10445
= 10446 1
+ 17 10438
+ 64 10448
+ 127 10444
+ 10026 10450
= 10451 10045
= 10450 1
+ 17 10437
+ 10003 10454
+ 127 10443
+ 10028 10456
= 10457 10052
= 10456 1
+ 17 10436
+ 10005 10460
+ 127 10442
+ 10030 10462
= 10463 10059
= 10462 1
+ 10008 10070
+ 127 10441
+ 10033 10467
= 10468 10066
refl 10466
law 10470
subst 10469 10070 10010 10075 10471
+ 127 10066
+ 10033 128
= 10473 10474
spec 3447 10008 3448
spec 10475 10069 10476
subst 10465 10466 10011 10472 10477
refl 10461
law 10479
subst 10464 10460 10011 10478 10480
+ 127 10059
+ 10030 128
= 10482 10483
spec 3447 10005 3448
spec 10484 10436 10485
subst 10459 10461 10012 10481 10486
refl 10455
law 10488
subst 10458 10454 10012 10487 10489
+ 127 10052
+ 10028 128
= 10491 10492
spec 3447 10003 3448
spec 10493 10437 10494
subst 10453 10455 10013 10490 10495
refl 10449
law 10497
subst 10452 10448 10013 10496 10498
+ 127 10045
+ 10026 128
= 10500 10501
spec 3447 64 3448
spec 10502 10438 10503
subst 10447 10449 10014 10499 10504
= 10000 128
= 9999 1
* 1 127
+ 1 10508
+ 51 10509
* 10510 10069
* 5 142
+ 5 10512
+ 51 10513
* 10514 10441
= 10515 1
+ 10003 10189
+ 64 10517
+ 10069 10518
+ 10028 10191
+ 10026 10520
+ 10441 10521
= 10522 1
+ 10008 10004
+ 10005 10524
+ 10003 10525
+ 64 10526
+ 5 10527
+ 10033 10029
+ 10030 10529
+ 10028 10530
+ 10026 10531
+ 17 10532
= 10533 1
+ 5 10526
+ 64 10535
+ 17 10531
+ 10026 10537
= 10538 10045
= 10537 1
+ 5 10525
+ 10003 10541
+ 17 10530
+ 10028 10543
= 10544 10052
= 10543 1
+ 5 10524
+ 10005 10547
+ 17 10529
+ 10030 10549
= 10550 10059
+ 17 10066
+ 10033 25
= 10552 10553
spec 9629 10008 9630
spec 10554 10004 10555
refl 10548
law 10557
subst 10551 10547 10436 10556 10558
+ 17 10059
+ 10030 25
= 10560 10561
spec 9629 10005 9630
spec 10562 10524 10563
subst 10546 10548 10437 10559 10564
refl 10542
law 10566
subst 10545 10541 10437 10565 10567
+ 17 10052
+ 10028 25
= 10569 10570
spec 9629 10003 9630
spec 10571 10525 10572
subst 10540 10542 10438 10568 10573
refl 10536
law 10575
subst 10539 10535 10438 10574 10576
+ 17 10045
+ 10026 25
= 10578 10579
spec 9629 64 9630
spec 10580 10526 10581
subst 10534 10536 10439 10577 10582
+ 10004 10518
+ 5 10584
+ 10029 10521
+ 17 10586
= 10587 25
= 10586 1
+ 10004 10517
+ 64 10590
+ 10029 10520
+ 10026 10592
= 10593 10045
= 10592 1
+ 10004 10189
+ 10003 10596
+ 10029 10191
+ 10028 10598
= 10599 10052
= 10598 1
+ 10004 10008
+ 10005 10602
+ 10029 10033
+ 10030 10604
= 10605 10059
spec 10083 10008 10084
refl 10603
law 10608
subst 10606 10602 10524 10607 10609
+ 10029 10059
+ 10030 10081
= 10611 10612
+ 9206 8
+ 9206 1
+ 5 10615
= 10614 10616
all 10617
spec 34 10004 1406
spec 10618 10005 10619
spec 10613 10008 10620
subst 10601 10603 10525 10610 10621
refl 10597
law 10623
subst 10600 10596 10525 10622 10624
+ 10029 10052
+ 10028 10081
= 10626 10627
spec 10618 10003 10619
spec 10628 10189 10629
subst 10595 10597 10526 10625 10630
refl 10591
law 10632
subst 10594 10590 10526 10631 10633
+ 10029 10045
+ 10026 10081
= 10635 10636
spec 10618 64 10619
spec 10637 10517 10638
subst 10589 10591 10527 10634 10639
refl 10585
law 10641
subst 10588 10584 10527 10640 10642
+ 10441 1
+ 17 10081
= 10644 10645
spec 9284 10004 9285
spec 10646 10518 10647
subst 10523 10585 10528 10643 10648
subst 10523 10528 10439 10583 10649
* 51 10069
* 10509 10069
+ 10651 10652
* 51 10441
* 10513 10441
+ 10654 10655
= 10656 1
+ 10069 10652
+ 10441 10655
= 10659 10644
= 10655 1
+ 10003 10008
+ 10392 10662
+ 10028 10033
+ 10394 10664
= 10665 1
+ 10005 10662
+ 64 10667
+ 10030 10664
+ 10026 10669
= 10670 10045
+ 10030 10052
+ 10028 10059
= 10672 10673
+ 10120 1
+ 5 10675
= 10123 10676
all 10677
spec 34 10005 1406
spec 10678 10003 10679
spec 10674 10008 10680
refl 10668
law 10682
subst 10671 10667 10517 10681 10683
spec 10397 10662 10398
subst 10666 10668 10518 10684 10685
* 10508 10069
+ 10402 10687
* 5 10441
* 10512 10441
+ 10689 10690
= 10691 1
+ 10392 10687
+ 10394 10690
= 10694 10395
= 10690 1
* 10508 5
* 10508 10004
+ 10697 10698
* 10512 17
* 10512 10029
+ 10700 10701
= 10702 1
+ 10003 10698
+ 10028 10701
= 10705 10052
= 10701 1
* 127 10004
* 1 10708
* 142 10029
* 5 10710
= 10711 59
= 10710 1
* 448 127
* 9997 142
= 10715 9865
refl 10714
law 10717
subst 10716 448 10004 10413 10718
= 1 10715
* 9997 1
* 142 353
= 10721 10722
all 9887
spec 86 127 1406
spec 10724 17 10725
spec 10723 127 10726
subst 10720 10714 10708 10727 10718
subst 10713 10714 10244 10719 10728
subst 10713 10244 10007 10258 10729
refl 10709
law 10731
subst 10712 10708 10007 10730 10732
* 10512 1
* 5 9873
= 10734 10735
spec 85 127 9870
spec 10736 10004 10737
subst 10707 10709 10008 10733 10738
refl 10704
law 10740
subst 10706 10698 10008 10739 10741
+ 1 10701
= 10702 10743
= 10700 1
* 1 163
* 5 161
= 10747 59
spec 10411 5 10412
refl 10746
law 10750
subst 10748 163 10002 10749 10751
spec 10736 5 10737
subst 10745 10746 10003 10752 10753
refl 10699
law 10755
subst 10744 10697 10003 10754 10756
subst 10703 10704 10662 10742 10757
* 10512 25
+ 10700 10734
= 10759 10760
* 17 464
* 10762 8
* 10762 5
* 10762 1
+ 10764 10765
= 10763 10766
all 10767
spec 74 10508 1406
spec 10768 5 10769
spec 10761 10004 10770
subst 10696 10699 10662 10758 10771
refl 10693
law 10773
subst 10695 10687 10662 10772 10774
+ 1 10690
= 10691 10776
refl 10688
law 10778
subst 10777 10402 10392 10407 10779
subst 10692 10693 10663 10775 10780
* 10513 1
+ 59 10734
= 10782 10783
spec 79 10508 9458
spec 10784 10069 10785
subst 10661 10688 10663 10781 10786
subst 10661 10663 10518 10686 10787
refl 10658
law 10789
subst 10660 10652 10518 10788 10790
+ 1 10655
= 10656 10792
= 10654 1
* 51 10004
+ 232 10795
* 51 10029
+ 4683 10797
= 10798 1
+ 5 10795
+ 17 10797
= 10801 25
spec 56 10004 1406
refl 10800
law 10804
subst 10802 10795 10004 10803 10805
+ 1 10797
= 10798 10807
spec 56 5 1406
refl 10796
law 10810
subst 10808 232 5 10809 10811
subst 10799 10800 10069 10806 10812
* 51 25
+ 4683 55
= 10814 10815
* 51 8
+ 232 55
= 10817 10818
all 10819
spec 74 51 1406
spec 10820 5 10821
spec 10816 10004 10822
subst 10794 10796 10069 10813 10823
refl 10653
law 10825
subst 10793 10651 10069 10824 10826
subst 10657 10658 10519 10791 10827
* 10514 1
+ 55 10782
= 10829 10830
spec 9548 10509 9549
spec 10831 10069 10832
subst 10516 10653 10519 10828 10833
subst 10516 10519 10439 10650 10834
* 10510 541
* 10514 9998
= 10837 10829
refl 10836
law 10839
subst 10838 541 10069 10417 10840
* 1 9998
= 9999 10842
= 761 1
+ 10509 51
+ 10513 51
= 10846 1
+ 51 10508
+ 1 10848
+ 5 231
+ 51 8
= 10850 10851
spec 34 1 1406
spec 33 51 10853
spec 10852 10508 10854
+ 10508 51
+ 1 10856
+ 10512 51
+ 5 10858
= 10859 8
+ 10512 1
+ 1 10512
= 10861 10862
spec 15 10508 1406
spec 10863 51 10864
refl 10857
law 10866
subst 10860 10856 10848 10865 10867
+ 10513 1
+ 5 10861
= 10869 10870
spec 22 10508 9327
spec 10871 51 10872
subst 10847 10857 10849 10868 10873
subst 10847 10849 10510 10855 10874
s 10509
= 1 10846
+ 10509 0
s 10878
+ 10513 0
s 10880
= 10881 208
add0 10509
law 10883
refl 10879
law 10885
subst 10882 10878 10509 10884 10886
addS 10509 0
law 10888
subst 10847 10879 10876 10887 10889
refl 10845
law 10891
subst 10877 10845 10876 10890 10892
= 761 208
= 663 1
* 3503 1
* 3439 5
= 10897 1
+ 55 353
+ 232 2366
= 10900 1
+ 1 353
+ 5 2366
= 10903 8
spec 10411 1 10412
refl 10902
law 10906
subst 10904 353 10508 10905 10907
+ 1 2366
= 10900 10909
refl 10899
law 10911
subst 10910 55 1 9932 10912
subst 10901 10902 10509 10908 10913
* 3439 1
+ 55 9873
= 10915 10916
spec 9548 127 9549
spec 10917 1 10918
subst 10898 10899 10509 10914 10919
= 663 64
refl 403
law 10922
subst 10921 398 3503 10385 10923
subst 10895 10896 10509 10920 10924
refl 540
law 10926
subst 10894 403 10509 10925 10927
subst 10844 10876 10845 10893 10928
subst 10844 10845 10510 10875 10929
refl 542
law 10931
subst 10843 540 10510 10930 10932
subst 10507 10836 10511 10841 10933
subst 10507 10511 10439 10835 10934
refl 543
law 10936
subst 10506 542 10439 10935 10937
subst 10001 10440 10014 10505 10938
subst 10001 10014 547 10435 10939
gen 10940
gen 10941
gen 10942
gen 10943
mp 552 9996 10944
intro 10945
imp 519 8745
all 10947
imp 10948 89
all 10949
imp 10950 89
imp 219 10951
all 10952
spec 10952 1 1406
spec 107 1 1406
mp 107 10954 10955
intro 10956
imp 402 8745
all 10958
imp 10959 89
all 10960
imp 10961 89
imp 479 10962
imp 10952 10963
all 10964
= 7 0
imp 10966 89
all 10967
imp 10968 89
imp 10969 530
all 10970
imp 10971 89
all 10972
imp 10973 89
imp 112 10974
ind 10952
* 6 127
s 10977
* 10978 1
* 252 0
s 10980
= 10979 10981
imp 10982 89
all 10983
imp 10984 89
imp 10969 10985
all 10986
spec 10972 0 1406
spec 196 1 1406
imp 112 201
imp 250 10990
spec 3704 0 3705
spec 10991 1 10992
mp 10969 10993 1406
mp 112 10994 2375
mp 195 10989 10995
intro 10996
dne 10997
intro 10998
gen 10999
mp 10987 10988 11000
intro 11001
intro 11002
mp 10975 10976 11003
spec 7944 5 7945
mp 117 11005 3681
mp 479 11006 1406
mp 219 1406 11007
= 7 656
imp 11009 89
all 11010
imp 11011 89
* 7426 17
s 11013
= 8755 11014
imp 11015 89
all 11016
imp 11017 89
imp 11012 11018
all 11019
imp 11020 89
all 11021
imp 11022 89
* 484 5
= 11024 8950
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
all 11029
= 128 127
imp 11031 89
all 11032
imp 11033 89
* 609 5
= 11035 8961
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 8736 11042
imp 3596 11043
imp 7424 11044
imp 7421 11045
imp 6988 964
imp 344 11047
all 11048
* 780 5
s 8986
= 11050 11051
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 479 11058
imp 7551 11059
imp 11049 11060
imp 7470 11061
all 11062
= 231 614
imp 11064 89
all 11065
imp 11066 89
imp 463 856
imp 344 11068
all 11069
* 813 5
* 6702 1
s 11072
= 11071 11073
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 479 11080
imp 475 11081
imp 11070 11082
imp 11067 11083
all 11084
all 11085
spec 500 127 1406
spec 11086 17 11087
spec 11063 17 11088
spec 11046 5 11089
mp 459 11090 1406
mp 471 11091 1406
spec 107 17 1406
mp 11034 11092 11093
mp 835 11094 1406
= 7 658
imp 11096 89
all 11097
imp 11098 89
* 9091 17
s 11100
= 9123 11101
imp 11102 89
all 11103
imp 11104 89
imp 11099 11105
all 11106
imp 11107 89
all 11108
imp 11109 89
= 7 884
imp 11111 89
all 11112
imp 11113 89
* 7694 1
* 7725 17
s 11116
= 11115 11117
imp 11118 89
all 11119
imp 11120 89
imp 11114 11121
all 11122
imp 11123 89
all 11124
imp 11125 89
* 142 11101
+ 11127 17
* 9091 11128
s 11129
= 9123 11130
imp 11131 89
all 11132
imp 11133 89
imp 11099 11134
all 11135
* 17 8950
+ 11137 1
spec 11124 11138 1406
* 813 1
= 11140 5
imp 11141 89
all 11142
imp 11143 89
s 9198
* 8804 11145
* 127 11145
+ 11147 5
* 7426 11148
s 11149
= 1 11130
* 9091 1
s 11152
* 142 11153
+ 11154 1
* 9091 11155
s 11156
* 9093 11153
= 11157 11158
* 7725 1
s 11160
* 5 11161
+ 11162 1
* 7725 11163
s 11164
* 7725 5
s 11166
* 11167 11161
= 11165 11168
all 11169
spec 511 7426 1406
spec 11170 127 11171
spec 11159 5 11172
refl 11150
law 11174
subst 11151 11150 11146 11173 11175
= 1 142
imp 11177 89
* 9093 11101
= 9123 11179
imp 11180 89
all 11181
imp 11182 89
* 7725 464
s 11184
= 11140 11185
imp 11186 89
all 11187
imp 11188 89
* 11185 5
= 11140 11190
imp 11191 89
all 11192
imp 11193 89
imp 11189 11194
= 9043 17
imp 11196 89
all 11197
imp 11198 89
= 9043 69
imp 11200 89
all 11201
imp 11202 89
imp 11199 11203
all 11204
* 208 266
s 11206
spec 364 11207 1406
spec 11205 8804 11208
spec 11195 11145 11209
= 7 464
imp 11211 89
all 11212
imp 11213 89
= 11115 11185
imp 11215 89
all 11216
imp 11217 89
imp 9120 11218
spec 11219 1 1406
spec 224 142 8691
spec 367 1 1406
spec 366 142 11222
mp 11099 11223 1406
mp 6848 11221 11224
mp 11178 11225 1406
mp 11214 11220 11226
mp 9127 11210 11227
mp 11183 1406 11228
intro 11229
* 7725 127
s 11231
* 11185 11232
= 11115 11233
imp 11234 89
all 11235
imp 11236 89
subst 1138 1 142 1406 1457
* 884 785
s 11239
* 11240 1
= 11241 5
imp 11242 89
all 11243
imp 11244 89
* 11145 8804
= 1 11179
* 9093 1
* 1 9093
= 11248 11249
spec 66 8804 1406
spec 11250 11145 11251
refl 11146
law 11253
subst 11247 11146 11246 11252 11254
* 6672 1
= 11256 11101
imp 11257 89
all 11258
imp 11259 89
= 11241 11232
imp 11261 89
all 11262
imp 11263 89
* 11232 5
= 11241 11265
imp 11266 89
all 11267
imp 11268 89
imp 11264 11269
* 1100 818
s 11271
* 11272 1
= 11273 17
imp 11274 89
all 11275
imp 11276 89
= 11273 69
imp 11278 89
all 11279
imp 11280 89
imp 11277 11281
all 11282
spec 364 6643 1406
spec 11283 11145 11284
spec 11270 8804 11285
* 6643 17
= 11287 11145
spec 11258 17 1406
mp 11288 11289 1406
intro 11290
mp 11260 11286 11291
subst 11245 11246 11146 11255 11292
subst 11237 142 1 11238 11293
mp 11183 1406 11294
intro 11295
mp 11178 11230 11296
intro 11297
dne 11298
subst 11144 11146 11150 11176 11299
intro 11300
gen 11301
mp 11136 11139 11302
intro 11303
mp 11126 1406 11304
intro 11305
gen 11306
mp 11027 1406 11307
intro 11308
dne 11309
mp 11110 1406 11310
intro 11311
gen 11312
mp 11030 11095 11313
intro 11314
dne 11315
mp 11023 1406 11316
intro 11317
gen 11318
mp 10950 11008 11319
intro 11320
dne 11321
intro 11322
intro 11323
gen 11324
mp 10965 11004 11325
mp 10953 10957 11326
intro 11327
intro 11328
gen 11329
gen 11330
mp 539 10946 11331
intro 11332
s 163
* 17 11334
+ 11335 5
* 127 11336
s 11337
= 11338 1
* 17 17
* 5 11340
* 1 11341
* 1 17
+ 11343 10026
+ 11342 11344
+ 51 11345
s 448
* 11347 11334
= 1 11348
= 11348 1
+ 51 10026
+ 51 11343
* 11351 11352
+ 51 10004
+ 51 10002
* 11354 11355
= 11356 1
+ 11342 10026
+ 11352 11358
* 5 10007
+ 11360 10004
+ 11355 11361
= 11362 1
+ 11343 11358
+ 51 11364
+ 10002 11361
+ 51 11366
= 11367 231
+ 11360 1
+ 10002 11369
+ 10002 1
+ 11360 11371
= 11370 11372
+ 10027 8
+ 10027 1
+ 5 11375
= 11374 11376
all 11377
spec 34 11343 1406
spec 11378 11342 11379
spec 11373 10026 11380
refl 11365
law 11382
subst 11368 11364 11345 11381 11383
+ 11355 1
+ 51 11371
= 11385 11386
+ 9544 1
= 11388 10851
all 11389
spec 23 51 1406
spec 11390 11343 11391
spec 11387 11358 11392
subst 11363 11365 11346 11384 11393
* 51 11352
* 10026 11352
+ 11395 11396
* 51 11355
* 10004 11355
+ 11398 11399
= 11400 1
+ 11352 11396
+ 11355 11399
= 11403 11385
= 11399 1
+ 10026 11342
+ 10004 1
+ 1 10004
= 11407 11408
spec 15 10026 1406
spec 11409 11342 11410
* 10026 11343
+ 10316 11412
* 10004 51
* 10004 10002
+ 11414 11415
= 11416 1
+ 10026 11412
+ 10004 11415
= 11419 11407
= 11415 1
* 1 11340
* 5 11422
* 5 10006
* 17 11424
= 11425 1
* 64 11340
spec 10325 11340 10326
* 59 11340
* 69 10006
* 1 10006
= 11430 11431
= 70 11343
spec 66 5 1406
spec 11433 1 11434
refl 11429
law 11436
subst 11432 59 64 11435 11437
= 1 11430
* 163 1
* 127 59
= 11440 11441
all 11442
spec 86 5 1406
spec 11443 1 11444
spec 84 11340 11445
subst 11439 11429 11423 11446 11437
subst 11426 11429 11427 11438 11447
subst 11426 11427 11342 11428 11448
* 17 11343
* 5 11450
* 127 10002
* 17 11452
= 11453 70
= 11452 1
* 11343 17
* 10002 1
* 5 353
= 11457 11458
spec 85 17 9870
spec 11459 17 11460
* 70 17
* 163 127
= 11463 10508
= 353 10508
spec 66 17 1406
spec 11465 1 11466
refl 11462
law 11468
subst 11464 70 11343 11467 11469
= 1 11463
spec 10255 1 10256
spec 11442 17 11472
subst 11471 11462 11450 11473 11469
subst 11455 11462 11456 11470 11474
subst 11455 11456 11422 11461 11475
refl 11451
law 11477
subst 11454 11450 11422 11476 11478
* 17 353
= 10343 11480
spec 11443 17 11444
spec 11481 11343 11482
subst 11421 11451 11423 11479 11483
subst 11421 11423 11342 11449 11484
refl 11418
law 11486
subst 11420 11412 11342 11485 11487
+ 1 11415
= 11416 11489
spec 53 10026 1406
refl 11413
law 11492
subst 11490 10316 10026 11491 11493
subst 11417 11418 11406 11488 11494
* 10004 231
+ 11414 10343
= 11496 11497
* 10029 8
* 10029 5
+ 11500 10249
= 11499 11501
all 11502
spec 74 10026 1406
spec 11503 51 11504
spec 11498 11343 11505
subst 11405 11413 11406 11495 11506
subst 11405 11406 11358 11411 11507
refl 11402
law 11509
subst 11404 11396 11358 11508 11510
+ 1 11399
= 11400 11512
= 11398 1
* 51 51
* 51 11343
+ 11515 11516
* 51 10002
+ 11515 11518
= 11519 1
+ 51 11516
+ 51 11518
= 11522 231
spec 56 11343 1406
refl 11521
law 11525
subst 11523 11516 11343 11524 11526
+ 1 11518
= 11519 11528
spec 56 51 1406
refl 11517
law 11531
subst 11529 11515 51 11530 11532
subst 11520 11521 11352 11527 11533
* 51 231
+ 11515 55
= 11535 11536
spec 10820 51 10821
spec 11537 11343 11538
subst 11514 11517 11352 11534 11539
refl 11397
law 11541
subst 11513 11395 11352 11540 11542
subst 11401 11402 11359 11511 11543
* 11354 1
+ 55 10343
= 11545 11546
spec 9548 10026 9549
spec 11547 11352 11548
subst 11357 11397 11359 11544 11549
subst 11357 11359 11346 11394 11550
* 11351 502
* 11354 11334
= 11553 11545
= 11334 1
+ 11343 51
+ 1 10002
= 11371 11557
spec 15 11343 1406
spec 11558 51 11559
s 11343
+ 10002 51
= 1 11562
= 11562 1
+ 11343 0
s 11565
+ 10002 0
s 11567
= 11568 208
add0 11343
law 11570
refl 11566
law 11572
subst 11569 11565 11343 11571 11573
addS 11343 0
law 11575
subst 11564 11566 11561 11574 11576
refl 11556
law 11578
subst 11563 11556 11561 11577 11579
= 11334 208
refl 502
law 11582
subst 11581 70 11343 11467 11583
subst 11555 11561 11556 11580 11584
subst 11555 11556 11352 11560 11585
refl 11552
law 11587
subst 11554 502 11352 11586 11588
* 1 11334
= 11348 11590
= 11347 1
+ 10026 51
spec 11409 51 11410
s 10026
+ 10004 51
= 1 11596
= 11596 1
+ 10026 0
s 11599
+ 10004 0
s 11601
= 11602 208
add0 10026
law 11604
refl 11600
law 11606
subst 11603 11599 10026 11605 11607
addS 10026 0
law 11609
subst 11598 11600 11595 11608 11610
refl 11593
law 11612
subst 11597 11593 11595 11611 11613
= 11347 208
spec 11465 5 11466
refl 507
law 11617
subst 11615 69 10026 11616 11618
subst 11592 11595 11593 11614 11619
subst 11592 11593 11351 11594 11620
refl 508
law 11622
subst 11591 507 11351 11621 11623
subst 11350 11552 11353 11589 11624
subst 11350 11353 11346 11551 11625
subst 11349 508 11346 11626 11623
+ 11345 51
+ 10002 10004
+ 11360 11629
+ 11630 51
= 11631 1
+ 51 11344
+ 11342 11633
+ 11360 231
+ 51 11369
= 11635 11636
* 17 10032
+ 11638 8
+ 11638 1
+ 5 11640
= 11639 11641
all 11642
spec 34 11342 1406
spec 11643 51 11644
spec 11637 11344 11645
+ 11344 51
+ 11342 11647
+ 11629 51
+ 11360 11649
= 11650 11369
= 11649 1
+ 11343 11351
+ 10002 231
= 11654 11386
spec 11378 51 11379
spec 11655 10026 11656
+ 11343 11593
+ 10002 11596
= 11659 11371
refl 11658
law 11661
subst 11660 11593 11351 11594 11662
+ 11629 1
+ 10002 11407
= 11664 11665
+ 10027 5
+ 11667 1
= 11668 11374
all 11669
spec 23 11343 1406
spec 11670 10026 11671
spec 11666 51 11672
subst 11652 11658 11653 11663 11673
subst 11652 11653 11633 11657 11674
refl 11648
law 11676
subst 11651 11647 11633 11675 11677
+ 11630 1
+ 11360 11664
= 11679 11680
+ 11638 5
+ 11682 1
= 11683 11639
all 11684
spec 23 11342 1406
spec 11685 11344 11686
spec 11681 51 11687
subst 11632 11648 11634 11678 11688
subst 11632 11634 11346 11646 11689
s 11345
= 1 11631
+ 11345 0
s 11693
+ 11630 0
s 11695
= 11696 208
add0 11345
law 11698
refl 11694
law 11700
subst 11697 11693 11345 11699 11701
addS 11345 0
law 11703
subst 11632 11694 11691 11702 11704
refl 11628
law 11706
subst 11692 11628 11691 11705 11707
= 11338 208
= 11337 1
* 1 10026
+ 11711 5
+ 1 11712
* 17 11713
* 5 10004
+ 11715 17
+ 5 11716
* 127 11717
= 11718 1
* 17 11712
+ 70 11720
* 127 11716
+ 163 11722
= 11723 1
+ 11343 11720
+ 10002 11722
= 11726 11371
= 11722 1
* 17 11711
+ 11729 69
* 127 11715
+ 11731 448
= 11732 1
+ 11342 69
+ 11360 448
= 11735 11369
refl 11734
law 11737
subst 11736 69 10026 11616 11738
+ 1 448
= 11732 11740
= 11731 1
* 17 10026
* 1 11743
* 5 10708
= 11745 59
= 10708 1
* 10026 17
spec 11481 17 11482
* 69 17
= 10714 10508
refl 11750
law 11752
subst 11751 69 10026 11616 11753
= 1 10714
* 448 1
* 127 70
= 11756 11757
spec 10255 5 10256
spec 11758 17 11759
subst 11755 11750 11743 11760 11753
subst 11747 11750 11748 11754 11761
subst 11747 11748 11341 11749 11762
refl 11744
law 11764
subst 11746 11743 11341 11763 11765
* 11343 10026
spec 11459 10026 11460
* 70 10026
* 163 10004
= 11770 10005
refl 11769
law 11772
subst 11771 70 11343 11467 11773
= 1 11770
spec 11442 10026 11472
subst 11775 11769 11729 11776 11773
subst 11742 11769 11767 11774 11777
subst 11742 11767 11744 11768 11778
subst 11742 11744 11342 11766 11779
refl 11730
law 11781
subst 11741 11729 11342 11780 11782
subst 11733 11734 11358 11739 11783
+ 11715 1
* 127 11785
+ 11731 353
= 11786 11787
spec 10222 11711 10223
spec 11788 5 11789
subst 11728 11730 11358 11784 11790
refl 11725
law 11792
subst 11727 11720 11358 11791 11793
+ 1 11722
= 11723 11795
refl 11721
law 11797
subst 11796 70 11343 11467 11798
subst 11724 11725 11364 11794 11799
spec 10222 1 10223
spec 9394 11712 11801
subst 11719 11721 11364 11800 11802
subst 11719 11364 11345 11381 11803
= 11337 353
= 11336 1
+ 11712 1
+ 11716 5
= 11808 1
+ 11711 13
+ 11715 8
+ 5 11785
= 11811 11812
* 17 10029
+ 11814 8
+ 11814 1
+ 5 11816
= 11815 11817
all 11818
spec 34 11711 1406
spec 11819 1 11820
spec 11813 5 11821
+ 11711 8
+ 11715 18
= 11824 11785
refl 11823
law 11826
subst 11825 8 13 9587 11827
+ 11716 1
+ 11715 25
= 11829 11830
+ 11814 5
+ 11832 1
= 11833 11815
all 11834
spec 23 11711 1406
spec 11835 5 11836
spec 11831 1 11837
subst 11809 11823 11810 11828 11838
subst 11809 11810 11713 11822 11839
= 11336 13
= 11335 1
* 5 11352
* 17 11355
= 11844 1
+ 5 11711
spec 8714 11711 8715
* 5 11343
+ 9378 11848
* 17 10002
+ 9381 11850
= 11851 1
+ 5 11848
+ 17 11850
= 11854 25
= 11850 1
* 64 17
spec 10325 17 10326
* 59 17
* 69 127
= 11860 10508
refl 11859
law 11862
subst 11861 59 64 11435 11863
= 1 11860
spec 84 17 11445
subst 11865 11859 11848 11866 11863
subst 11856 11859 11857 11864 11867
subst 11856 11857 11711 11858 11868
refl 11853
law 11870
subst 11855 11848 11711 11869 11871
+ 1 11850
= 11851 11873
refl 11849
law 11875
subst 11874 9378 5 9404 11876
subst 11852 11853 11846 11872 11877
spec 9411 11343 9412
subst 11845 11849 11846 11878 11879
subst 11845 11846 11712 11847 11880
= 11335 70
refl 503
law 11883
subst 11882 502 11352 11586 11884
subst 11842 11843 11712 11881 11885
refl 504
law 11887
subst 11841 503 11712 11886 11888
subst 11806 11807 11713 11840 11889
refl 505
law 11891
subst 11805 504 11713 11890 11892
subst 11710 11714 11345 11804 11893
refl 506
law 11895
subst 11709 505 11345 11894 11896
subst 11339 11691 11628 11708 11897
subst 11339 11628 11346 11690 11898
subst 11339 11346 508 11627 11899
gen 11900
gen 11901
gen 11902
mp 512 11333 11903
intro 11904
* 5763 5
* 6643 1
s 11907
= 11906 11908
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
all 11913
imp 11914 89
= 58 464
imp 11916 89
all 11917
spec 7423 208 1406
spec 335 1 1406
mp 335 11919 11920
= 128 142
imp 11922 89
all 11923
imp 11924 89
imp 730 201
imp 7279 11926
spec 3704 17 3705
spec 11927 127 11928
+ 208 5
= 11930 17
spec 517 5 1406
+ 6 17
= 11933 1
+ 51 13
+ 183 5
= 1 11936
= 11936 1
+ 3501 5
= 11939 1
+ 51 18
= 11941 231
refl 10851
law 11943
subst 11942 8 13 9587 11944
+ 3501 1
+ 51 25
= 11946 11947
spec 11390 5 11391
spec 11948 1 11949
subst 11940 10851 11935 11945 11950
= 11936 13
+ 5 51
spec 8714 51 8715
= 1 3526
= 3526 1
s 3054
= 3534 208
refl 11957
law 11959
subst 11958 3054 5 3060 11960
addS 5 0
law 11962
subst 11956 11957 6 11961 11963
refl 11953
law 11965
subst 11955 11953 6 11964 11966
subst 4481 11953 9544 11954 11967
refl 7
law 11969
subst 11952 6 9544 11968 11970
subst 11938 11388 11935 11951 11971
subst 11937 7 11935 11972 11970
+ 231 5
spec 11390 1 11391
spec 11389 5 11975
= 11933 42
+ 1 51
spec 15 1 1406
spec 14 51 11979
= 1 11953
= 11953 1
+ 1 0
s 11983
= 11957 208
add0 1
law 11986
refl 11984
law 11988
subst 11985 11983 1 11987 11989
addS 1 0
law 11991
subst 11982 11984 208 11990 11992
refl 11978
law 11994
subst 11981 11978 208 11993 11995
subst 3709 11978 231 11980 11996
refl 11930
law 11998
subst 11977 208 231 11997 11999
subst 11934 11974 11935 11976 12000
subst 11934 11935 7 11973 12001
subst 11934 7 17 1406 12002
mp 11931 11932 12003
intro 12004
mp 519 11929 12005
mp 11925 12006 1406
mp 8736 11921 12007
* 7572 5
s 11256
= 12009 12010
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
* 5763 1
* 5762 5762
* 5762 12019
s 12020
= 12018 12021
imp 12022 89
all 12023
= 231 5762
imp 12025 89
all 12026
imp 12027 89
spec 446 480 1406
= 231 663
imp 12030 89
all 12031
imp 12032 89
imp 344 12033
imp 8898 12034
spec 351 183 1406
spec 12035 464 12036
mp 8894 12037 8929
mp 7470 12038 1406
mp 12028 12029 12039
* 658 785
s 12041
* 12042 5
s 11241
= 12043 12044
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
* 656 17
* 656 7571
* 12052 12053
+ 12054 5
* 7572 12055
= 12056 12010
imp 12057 89
all 12058
imp 12059 89
* 398 5762
* 1479 12061
+ 12062 1
spec 12049 12063 1406
* 5763 12063
* 6643 12062
s 12066
= 12065 12067
spec 12058 12062 1406
= 12056 1
* 5763 12062
+ 12071 12018
* 7572 12054
+ 12073 12009
= 12074 1
+ 12071 12021
* 7571 7571
* 7571 12077
s 12078
+ 12073 12079
= 12080 1
* 608 12062
s 12082
+ 12071 12083
* 6581 12054
s 12085
+ 12073 12086
= 12087 1
+ 5763 608
* 12089 12062
s 12090
+ 7572 6581
* 12092 12054
s 12093
* 1 12054
s 12095
= 12094 12096
= 1 6672
= 6672 1
+ 398 183
* 12100 266
s 12101
+ 656 398
* 12103 614
s 12104
= 12105 1
+ 5762 608
s 12107
= 1 12092
+ 7572 1
+ 7571 1
s 12111
= 12110 12112
spec 11 5762 1406
spec 12113 608 12114
refl 12089
law 12116
subst 12109 12089 12108 12115 12117
= 12105 208
* 12103 1
+ 666 403
= 12120 12121
+ 658 5
* 12123 1
+ 8171 59
= 12124 12125
all 12126
spec 80 398 1406
spec 12127 183 12128
spec 12122 266 12129
refl 12102
law 12131
subst 12119 12101 12107 12130 12132
subst 12106 12108 12089 12118 12133
* 1 614
s 12135
= 6672 12136
+ 398 17
s 12138
= 1 12103
addS 398 17
law 12141
refl 12100
law 12143
subst 12140 12100 12139 12142 12144
= 658 208
+ 656 127
= 1 12147
refl 12138
law 12149
subst 12148 12138 142 1406 12150
refl 656
law 12152
subst 12146 142 12138 12151 12153
subst 9556 12139 12100 12145 12154
refl 6643
law 12156
subst 12137 656 12100 12155 12157
subst 12099 12102 12089 12134 12158
subst 12098 6643 12089 12159 12157
refl 12091
law 12161
subst 12097 12089 6643 12160 12162
+ 12071 12082
s 12164
+ 12073 12085
s 12166
= 12167 208
= 1 12093
* 12092 1
* 7572 1
* 6581 1
+ 12171 12172
= 12170 12173
+ 12042 5
* 12175 1
* 12042 1
+ 12177 59
= 12176 12178
all 12179
spec 80 5763 1406
spec 12180 608 12181
spec 12174 12062 12182
refl 12090
law 12184
subst 12169 12090 12164 12183 12185
refl 12165
law 12187
subst 12168 12164 12090 12186 12188
addS 12071 12082
law 12190
subst 12088 12165 12091 12189 12191
subst 12088 12091 12067 12163 12192
+ 12073 208
= 12080 12194
= 1 12085
= 12085 1
* 183 1479
* 266 12061
* 12198 12199
* 614 12053
* 1 12201
= 12202 12078
* 398 12052
= 1 12204
= 12204 1
* 183 5
* 398 12207
* 398 17
* 656 12209
= 12210 666
refl 12208
law 12212
subst 12211 12207 266 1406 12213
+ 11715 10002
+ 10026 12215
+ 5 12216
= 1 12210
= 12210 1
+ 5 10026
* 3503 12220
* 3439 10009
= 12222 1
+ 12220 12215
+ 10009 1
+ 17 11407
= 12225 12226
spec 9284 10026 9285
spec 12227 12215 12228
* 51 12220
* 127 12220
+ 12230 12231
* 51 10009
* 142 10009
+ 12233 12234
= 12235 1
+ 12220 12231
+ 10009 12234
= 12238 12225
= 12234 1
+ 10002 11715
+ 1 10027
= 11375 12242
spec 15 10002 1406
spec 12243 11715 12244
* 127 10026
+ 163 12246
* 142 10004
+ 161 12248
= 12249 1
+ 10002 12246
+ 10027 12248
= 12252 11375
= 12248 1
* 5 448
* 17 9997
= 12256 70
refl 12255
law 12258
subst 12257 448 10004 10413 12259
* 10002 17
* 10027 1
* 17 9873
= 12262 12263
spec 11443 127 11444
spec 12264 17 12265
* 163 17
* 161 127
= 12268 10508
refl 12267
law 12270
subst 12269 163 10002 10749 12271
= 1 12268
* 161 1
* 142 70
= 12274 12275
spec 10724 5 10725
spec 12276 17 12277
subst 12273 12267 12246 12278 12271
subst 12254 12267 12261 12272 12279
subst 12254 12261 12255 12266 12280
subst 12254 12255 11715 12260 12281
refl 12251
law 12283
subst 12253 12246 11715 12282 12284
+ 1 12248
= 12249 12286
refl 12247
law 12288
subst 12287 163 10002 10749 12289
subst 12250 12251 12241 12285 12290
* 142 25
+ 161 9873
= 12292 12293
* 464 8
+ 9875 9541
= 12295 12296
all 12297
spec 74 127 1406
spec 12298 5 12299
spec 12294 10026 12300
subst 12240 12247 12241 12291 12301
subst 12240 12241 12215 12245 12302
refl 12237
law 12304
subst 12239 12231 12215 12303 12305
+ 1 12234
= 12235 12307
= 12233 1
* 51 10026
+ 232 12310
+ 4683 10795
= 12312 1
+ 5 12310
+ 17 10795
= 12315 25
spec 56 10026 1406
refl 12314
law 12318
subst 12316 12310 10026 12317 12319
+ 1 10795
= 12312 12321
refl 12311
law 12323
subst 12322 232 5 10809 12324
subst 12313 12314 12220 12320 12325
spec 10816 10026 10822
subst 12309 12311 12220 12326 12327
refl 12232
law 12329
subst 12308 12230 12220 12328 12330
subst 12236 12237 12224 12306 12331
spec 10917 12220 10918
subst 12223 12232 12224 12332 12333
subst 12223 12224 12217 12229 12334
* 3503 12207
* 3439 12209
= 12337 10915
= 12209 1
* 3501 5
* 3503 17
= 12341 1
+ 232 69
+ 4683 448
= 12344 1
+ 5 69
+ 17 448
= 12347 25
refl 12346
law 12349
subst 12348 69 10026 11616 12350
= 12344 11740
refl 12343
law 12353
subst 12352 232 5 10809 12354
subst 12345 12346 12220 12351 12355
= 10896 10899
spec 9548 17 9549
spec 12357 5 12358
subst 12342 12343 12220 12356 12359
= 12209 11343
refl 12207
law 12362
subst 12361 183 3501 3547 12363
subst 12339 12340 12220 12360 12364
refl 12336
law 12366
subst 12338 12207 12220 12365 12367
* 1 12209
= 12210 12369
subst 12370 398 3503 10385 12213
subst 12219 12336 12221 12368 12371
subst 12219 12221 12217 12335 12372
subst 12218 12208 12217 12373 12213
+ 5 10002
* 3501 12375
+ 17 10027
* 3503 12377
= 12378 1
+ 10026 11715
+ 12375 12380
+ 10004 11814
+ 12377 12382
= 12383 1
+ 10002 12380
+ 5 12385
+ 10027 12382
+ 17 12387
= 12388 25
= 12387 1
+ 10026 12241
+ 10027 11814
+ 10004 12392
= 12393 11407
refl 12391
law 12395
subst 12394 12241 12215 12245 12396
+ 10027 11407
+ 10004 11375
= 12398 12399
+ 10136 8
+ 10136 1
+ 5 12402
= 12401 12403
all 12404
spec 34 10002 1406
spec 12405 10026 12406
spec 12400 11715 12407
subst 12390 12391 12216 12397 12408
refl 12386
law 12410
subst 12389 12385 12216 12409 12411
+ 12377 1
+ 17 11375
= 12413 12414
spec 9284 10002 9285
spec 12415 12380 12416
subst 12384 12386 12217 12412 12417
* 51 12375
* 17 12375
+ 12419 12420
* 51 12377
* 127 12377
+ 12422 12423
= 12424 1
+ 12375 12420
+ 12377 12423
= 12427 12413
= 12423 1
+ 69 11850
* 127 10027
+ 448 12431
= 12432 1
+ 10026 11850
+ 10004 12431
= 12435 11407
= 12431 1
* 10026 127
spec 11481 127 11482
* 448 142
= 12440 9865
refl 11860
law 12442
subst 12441 69 10026 11616 12443
= 1 12440
spec 11758 127 11759
subst 12445 11860 11850 12446 12443
subst 12437 11860 12438 12444 12447
subst 12437 12438 11715 12439 12448
refl 12434
law 12450
subst 12436 11850 11715 12449 12451
+ 1 12431
= 12432 12453
refl 12430
law 12455
subst 12454 69 10026 11616 12456
subst 12433 12434 12380 12452 12457
* 127 25
+ 448 353
= 12459 12460
spec 10222 5 10223
spec 12461 10002 12462
subst 12429 12430 12380 12458 12463
refl 12426
law 12465
subst 12428 12420 12380 12464 12466
+ 1 12423
= 12424 12468
= 12422 1
+ 232 11518
* 51 10027
+ 4683 12472
= 12473 1
+ 5 11518
+ 17 12472
= 12476 25
spec 56 10002 1406
refl 12475
law 12479
subst 12477 11518 10002 12478 12480
+ 1 12472
= 12473 12482
refl 12471
law 12484
subst 12483 232 5 10809 12485
subst 12474 12475 12375 12481 12486
spec 10816 10002 10822
subst 12470 12471 12375 12487 12488
refl 12421
law 12490
subst 12469 12419 12375 12489 12491
subst 12425 12426 12381 12467 12492
spec 12357 12375 12358
subst 12379 12421 12381 12493 12494
subst 12379 12381 12217 12418 12495
* 3501 1479
* 3503 12052
= 12498 10896
= 12052 1
* 3503 5
* 3439 17
= 12502 1
+ 232 163
+ 4683 161
= 12505 1
+ 5 163
+ 17 161
= 12508 25
refl 12507
law 12510
subst 12509 163 10002 10749 12511
+ 1 161
= 12505 12513
refl 12504
law 12515
subst 12514 232 5 10809 12516
subst 12506 12507 12375 12512 12517
spec 10917 5 10918
subst 12503 12504 12375 12518 12519
= 12052 11343
refl 1479
law 12522
subst 12521 398 3503 10385 12523
subst 12500 12501 12375 12520 12524
refl 12497
law 12526
subst 12499 1479 12375 12525 12527
* 1 12052
= 12204 12529
refl 12198
law 12531
subst 12530 183 3501 3547 12532
subst 12206 12497 12376 12528 12533
subst 12206 12376 12217 12496 12534
subst 12206 12217 12208 12374 12535
subst 12206 12208 5762 12214 12536
subst 12205 12198 5762 12537 12532
* 7571 1
= 12539 12078
= 1 12201
= 12201 1
* 266 398
* 12543 5762
* 614 656
* 12545 7571
* 1 7571
= 12546 12547
* 614 1
= 12549 12135
spec 66 266 1406
spec 12550 398 12551
refl 12544
law 12553
subst 12548 12543 5762 12552 12554
= 1 12546
* 12545 1
* 614 666
= 12557 12558
* 785 5
* 12560 1
* 785 59
= 12561 12562
all 12563
spec 86 266 1406
spec 12564 398 12565
spec 12559 5762 12566
subst 12556 12544 12199 12567 12554
subst 12542 12544 12019 12555 12568
refl 12199
law 12570
subst 12541 12199 12019 12569 12571
refl 12020
law 12573
subst 12540 12019 12199 12572 12574
subst 12203 5762 12198 12538 12575
* 12052 1
* 6581 12577
* 12204 12549
= 12578 12579
* 6627 59
* 785 1
* 663 12582
= 12581 12583
all 12584
* 4580 59
* 1024 70
= 12586 12587
all 12588
all 12589
spec 454 183 1406
spec 12590 266 12591
spec 12585 1479 12592
spec 12580 12061 12593
subst 12197 12200 12020 12576 12594
refl 12082
law 12596
subst 12196 12082 12020 12595 12597
refl 12076
law 12599
subst 12195 12020 12082 12598 12600
subst 12081 12084 12067 12193 12601
+ 12073 1
= 12074 12603
refl 12072
law 12605
subst 12604 12018 12021 1406 12606
subst 12075 12076 12067 12602 12607
+ 12054 1
* 7572 12609
+ 12073 12171
= 12610 12611
* 12042 8
+ 12043 12177
= 12613 12614
all 12615
spec 74 5763 1406
spec 12616 12062 12617
spec 12612 1 12618
subst 12070 12072 12067 12608 12619
mp 12068 12069 12620
intro 12621
mp 12060 12064 12622
intro 12623
mp 12051 1406 12624
intro 12625
gen 12626
mp 12024 12040 12627
intro 12628
dne 12629
mp 12017 1406 12630
intro 12631
gen 12632
mp 11918 12008 12633
intro 12634
dne 12635
mp 11915 1406 12636
intro 12637
gen 12638
mp 478 1406 12639
intro 12640
dne 12641
intro 12642
intro 12643
intro 12644
intro 12645
gen 12646
gen 12647
gen 12648
gen 12649
mp 501 11905 12650
intro 12651
* 9997 69
= 12653 1
* 127 83
* 127 69
* 142 12656
= 12657 1
* 127 10324
* 161 163
= 1 12660
spec 12276 70 12277
refl 450
law 12663
subst 12661 450 12659 12662 12664
= 12657 9873
= 12656 1
* 17 163
= 1 12668
= 12668 1
= 12668 70
refl 10324
law 12672
subst 12671 70 11343 11467 12673
subst 12670 11848 11711 11869 12674
subst 12669 10324 11711 12675 12673
* 17 64
= 12246 1
* 1 69
= 12255 59
refl 12679
law 12681
subst 12680 69 10026 11616 12682
* 11343 5
spec 11459 5 11460
* 70 5
= 12267 11343
refl 12686
law 12688
subst 12687 70 11343 11467 12689
= 1 12267
spec 11442 5 11472
subst 12691 12686 12677 12692 12689
subst 12678 12686 12684 12690 12693
subst 12678 12684 12679 12685 12694
subst 12678 12679 11711 12683 12695
= 12656 353
refl 83
law 12698
subst 12697 59 64 11435 12699
subst 12667 12677 11711 12696 12700
subst 12667 11711 10324 12676 12701
refl 12655
law 12703
subst 12666 83 10324 12702 12704
subst 12658 12659 450 12665 12705
spec 10723 59 10726
subst 12654 12655 450 12706 12707
gen 12708
gen 12709
gen 12710
gen 12711
mp 455 12652 12712
intro 12713
spec 437 1 1406
mp 344 12715 1406
* 183 1
* 17 11340
s 12718
= 12717 12719
imp 12720 89
all 12721
imp 12722 89
s 59
* 6 12724
= 12725 441
spec 12721 12724 1406
s 64
* 208 12728
* 1 1
* 1 12730
s 12731
= 12729 12732
subst 1961 5 208 1406 1963
* 6 5
s 12735
* 279 12736
= 12737 1
+ 12730 12731
+ 12730 12739
+ 12730 12740
+ 1 12741
+ 1 12742
+ 1 12743
+ 51 12744
+ 51 12745
* 208 208
* 208 12747
s 12748
* 6 6
* 6 12750
s 12751
= 1 12752
= 12752 1
+ 12745 51
+ 439 440
+ 439 12756
+ 439 12757
+ 5 12758
+ 5 12759
+ 5 12760
+ 51 12761
+ 12762 51
= 12763 1
+ 12744 51
+ 51 12765
+ 12761 51
+ 51 12767
= 12768 231
= 12767 1
+ 51 12743
+ 1 12771
spec 10852 12743 10854
+ 12743 51
+ 1 12774
+ 12760 51
+ 5 12776
= 12777 8
= 12776 1
+ 51 12742
+ 1 12780
spec 10852 12742 10854
+ 12742 51
+ 1 12783
+ 12759 51
+ 5 12785
= 12786 8
= 12785 1
+ 51 12741
+ 1 12789
spec 10852 12741 10854
+ 12741 51
+ 1 12792
+ 12758 51
+ 5 12794
= 12795 8
= 12794 1
+ 51 12740
+ 12730 12798
+ 439 231
+ 439 1
+ 51 12801
= 12800 12802
+ 11340 8
+ 11340 1
+ 5 12805
= 12804 12806
all 12807
spec 34 12730 1406
spec 12808 51 12809
spec 12803 12740 12810
+ 12740 51
+ 12730 12812
+ 12757 51
+ 439 12814
= 12815 12801
= 12814 1
+ 51 12739
+ 12730 12818
spec 12803 12739 12810
+ 12739 51
+ 12730 12821
+ 12756 51
+ 439 12823
= 12824 12801
= 12823 1
+ 51 12731
+ 12730 12827
spec 12803 12731 12810
+ 12731 51
+ 12730 12830
+ 440 51
+ 439 12832
= 12833 12801
+ 440 1
+ 1 440
= 12835 12836
spec 15 12731 1406
spec 12837 51 12838
refl 12831
law 12840
subst 12834 12830 12827 12839 12841
+ 12756 1
+ 439 12835
= 12843 12844
+ 11340 5
+ 12846 1
= 12847 12804
all 12848
spec 23 12730 1406
spec 12849 12731 12850
spec 12845 51 12851
subst 12826 12831 12828 12842 12852
subst 12826 12828 12818 12829 12853
refl 12822
law 12855
subst 12825 12821 12818 12854 12856
+ 12757 1
+ 439 12843
= 12858 12859
spec 12849 12739 12850
spec 12860 51 12861
subst 12817 12822 12819 12857 12862
subst 12817 12819 12798 12820 12863
refl 12813
law 12865
subst 12816 12812 12798 12864 12866
+ 12758 1
+ 439 12858
= 12868 12869
spec 12849 12740 12850
spec 12870 51 12871
subst 12797 12813 12799 12867 12872
subst 12797 12799 12789 12811 12873
refl 12793
law 12875
subst 12796 12792 12789 12874 12876
+ 12759 1
+ 5 12868
= 12878 12879
spec 22 12741 9327
spec 12880 51 12881
subst 12788 12793 12790 12877 12882
subst 12788 12790 12780 12791 12883
refl 12784
law 12885
subst 12787 12783 12780 12884 12886
+ 12760 1
+ 5 12878
= 12888 12889
spec 22 12742 9327
spec 12890 51 12891
subst 12779 12784 12781 12887 12892
subst 12779 12781 12771 12782 12893
refl 12775
law 12895
subst 12778 12774 12771 12894 12896
+ 12761 1
+ 5 12888
= 12898 12899
spec 22 12743 9327
spec 12900 51 12901
subst 12770 12775 12772 12897 12902
subst 12770 12772 12745 12773 12903
refl 12766
law 12905
subst 12769 12765 12745 12904 12906
+ 12762 1
+ 51 12898
= 12908 12909
spec 11390 12744 11391
spec 12910 51 12911
subst 12764 12766 12746 12907 12912
s 12745
= 1 12763
+ 12745 0
s 12916
+ 12762 0
s 12918
= 12919 208
add0 12745
law 12921
refl 12917
law 12923
subst 12920 12916 12745 12922 12924
addS 12745 0
law 12926
subst 12764 12917 12914 12925 12927
refl 12755
law 12929
subst 12915 12755 12914 12928 12930
= 12752 208
= 12751 1
+ 1 12730
+ 1 12934
+ 51 12935
* 231 12936
+ 5 439
+ 5 12938
+ 51 12939
* 9544 12940
= 12941 1
+ 1 12740
+ 12936 12943
+ 5 12757
+ 12940 12945
= 12946 1
+ 12935 12943
+ 51 12948
+ 12939 12945
+ 51 12950
= 12951 231
= 12950 1
+ 12934 12943
+ 1 12954
+ 12938 12945
+ 5 12956
= 12957 8
= 12956 1
+ 12730 12943
+ 1 12960
+ 439 12945
+ 5 12962
= 12963 8
+ 439 8
+ 5 12801
= 12965 12966
spec 12808 1 12809
spec 12967 12740 12968
refl 12961
law 12970
subst 12964 12960 12742 12969 12971
+ 12938 1
= 12973 12966
spec 22 12730 9327
spec 12974 12943 12975
subst 12959 12961 12743 12972 12976
refl 12955
law 12978
subst 12958 12954 12743 12977 12979
+ 12939 1
+ 5 12973
= 12981 12982
spec 22 12934 9327
spec 12983 12943 12984
subst 12953 12955 12744 12980 12985
refl 12949
law 12987
subst 12952 12948 12744 12986 12988
+ 12940 1
+ 51 12981
= 12990 12991
spec 11390 12935 11391
spec 12992 12943 12993
subst 12947 12949 12745 12989 12994
* 51 12936
* 1 12936
+ 12996 12997
* 51 12940
* 5 12940
+ 12999 13000
= 13001 1
+ 12936 12997
+ 12940 13000
= 13004 12990
= 13000 1
* 1 12935
+ 52 13007
* 5 12939
+ 9378 13009
= 13010 1
+ 1 13007
+ 5 13009
= 13013 8
= 13009 1
* 1 12934
+ 12730 13016
* 5 12938
+ 439 13018
= 13019 12801
* 5 8
+ 439 59
= 13021 13022
spec 73 1 9432
spec 13023 12730 13024
refl 13017
law 13026
subst 13020 13016 12739 13025 13027
spec 13023 12934 13024
subst 13015 13017 12740 13028 13029
refl 13012
law 13031
subst 13014 13007 12740 13030 13032
+ 1 13009
= 13010 13034
refl 13008
law 13036
subst 13035 52 1 9440 13037
subst 13011 13012 12943 13033 13038
spec 9447 12935 9448
subst 13006 13008 12943 13039 13040
refl 13003
law 13042
subst 13005 12997 12943 13041 13043
+ 1 13000
= 13001 13045
= 12999 1
* 51 12935
+ 11515 13048
* 51 12939
+ 11515 13050
= 13051 1
+ 51 13048
+ 51 13050
= 13054 231
= 13050 1
* 51 12934
+ 55 13057
* 51 12938
+ 232 13059
= 13060 1
+ 1 13057
+ 5 13059
= 13063 8
= 13059 1
* 51 12730
+ 55 13066
* 51 439
+ 232 13068
= 13069 1
+ 1 13066
+ 5 13068
= 13072 8
spec 56 12730 1406
refl 13071
law 13075
subst 13073 13066 12730 13074 13076
+ 1 13068
= 13069 13078
refl 13067
law 13080
subst 13079 55 1 9932 13081
subst 13070 13071 12934 13077 13082
spec 10820 1 10821
spec 10819 12730 13084
subst 13065 13067 12934 13083 13085
refl 13062
law 13087
subst 13064 13057 12934 13086 13088
+ 1 13059
= 13060 13090
refl 13058
law 13092
subst 13091 55 1 9932 13093
subst 13061 13062 12935 13089 13094
spec 10819 12934 13084
subst 13056 13058 12935 13095 13096
refl 13053
law 13098
subst 13055 13048 12935 13097 13099
+ 1 13050
= 13051 13101
refl 13049
law 13103
subst 13102 11515 51 11530 13104
subst 13052 13053 12936 13100 13105
spec 11537 12935 11538
subst 13047 13049 12936 13106 13107
refl 12998
law 13109
subst 13046 12996 12936 13108 13110
subst 13002 13003 12944 13044 13111
spec 9548 1 9549
spec 9547 12936 13113
subst 12942 12998 12944 13112 13114
subst 12942 12944 12745 12995 13115
* 231 12747
* 9544 12750
= 13118 9545
= 12750 1
* 231 231
* 9544 9544
= 13122 1
+ 231 12934
spec 11389 12934 11975
* 1 231
+ 11535 13126
* 51 9544
* 5 9544
+ 13128 13129
= 13130 1
+ 231 13126
+ 9544 13129
= 13133 11388
= 13129 1
+ 52 12730
+ 9378 439
+ 1 439
= 13137 13138
refl 13136
law 13140
subst 13139 52 1 9440 13141
spec 9447 1 9448
subst 13135 13136 12934 13142 13143
refl 13132
law 13145
subst 13134 13126 12934 13144 13146
+ 1 13129
= 13130 13148
= 13128 1
+ 11515 232
= 13151 1
+ 51 55
+ 51 232
= 13154 231
refl 13153
law 13156
subst 13155 55 1 9932 13157
+ 1 232
= 13151 13159
refl 11536
law 13161
subst 13160 11515 51 11530 13162
subst 13152 13153 231 13158 13163
spec 11537 1 11538
subst 13150 11536 231 13164 13165
refl 13127
law 13167
subst 13149 11535 231 13166 13168
subst 13131 13132 13124 13147 13169
spec 9547 231 13113
subst 13123 13127 13124 13170 13171
subst 13123 13124 12936 13125 13172
* 231 208
* 9544 6
= 13175 9545
refl 13174
law 13177
subst 13176 208 231 11997 13178
* 1 6
= 12750 13180
refl 12747
law 13182
subst 13181 208 231 11997 13183
subst 13120 13174 13121 13179 13184
subst 13120 13121 12936 13173 13185
refl 13117
law 13187
subst 13119 12747 12936 13186 13188
* 1 12750
= 12751 13190
refl 12748
law 13192
subst 13191 208 231 11997 13193
subst 12933 13117 12937 13189 13194
subst 12933 12937 12745 13116 13195
refl 12749
law 13197
subst 12932 12748 12745 13196 13198
subst 12754 12914 12755 12931 13199
subst 12754 12755 12746 12913 13200
subst 12753 12749 12746 13201 13198
+ 51 231
+ 51 12934
* 13203 13204
+ 51 9544
+ 51 12938
* 13206 13207
= 13208 1
+ 1 12943
+ 51 13210
+ 13204 13211
+ 5 12945
+ 51 13213
+ 13207 13214
= 13215 1
+ 12934 13211
+ 51 13217
+ 12938 13214
+ 51 13219
= 13220 231
= 13219 1
+ 12730 13211
+ 1 13223
+ 439 13214
+ 5 13225
= 13226 8
= 13225 1
+ 12730 13210
+ 51 13229
+ 439 13213
+ 51 13231
= 13232 231
= 13231 1
spec 12967 12943 12968
subst 13234 12961 12743 12972 13235
refl 13230
law 13237
subst 13233 13229 12743 13236 13238
spec 12803 13210 12810
subst 13228 13230 12771 13239 13240
refl 13224
law 13242
subst 13227 13223 12771 13241 13243
spec 12974 13211 12975
subst 13222 13224 12772 13244 13245
subst 13222 12772 12745 12773 13246
refl 13218
law 13248
subst 13221 13217 12745 13247 13249
+ 13207 1
+ 51 12973
= 13251 13252
spec 11390 12934 11391
spec 13253 13211 13254
subst 13216 13218 12746 13250 13255
* 51 13204
* 231 13204
+ 13257 13258
* 51 13207
* 9544 13207
+ 13260 13261
= 13262 1
+ 13204 13258
+ 13207 13261
= 13265 13251
= 13261 1
+ 1 12739
+ 13204 13268
+ 5 12756
+ 13207 13270
= 13271 1
+ 12934 13268
+ 51 13273
+ 12938 13270
+ 51 13275
= 13276 231
= 13275 1
+ 12730 13268
+ 1 13279
+ 439 13270
+ 5 13281
= 13282 8
spec 12967 12739 12968
refl 13280
law 13285
subst 13283 13279 12943 13284 13286
spec 12974 13268 12975
subst 13278 13280 13210 13287 13288
refl 13274
law 13290
subst 13277 13273 13210 13289 13291
spec 13253 13268 13254
subst 13272 13274 13211 13292 13293
* 1 13204
+ 13257 13295
* 5 13207
+ 13260 13297
= 13298 1
+ 13204 13295
+ 13207 13297
= 13301 13251
= 13297 1
+ 52 13016
+ 9378 13018
= 13305 1
+ 1 13016
+ 5 13018
= 13308 8
refl 13307
law 13310
subst 13309 13016 12739 13025 13311
+ 1 13018
= 13305 13313
refl 13304
law 13315
subst 13314 52 1 9440 13316
subst 13306 13307 13268 13312 13317
spec 9447 12934 9448
subst 13303 13304 13268 13318 13319
refl 13300
law 13321
subst 13302 13295 13268 13320 13322
+ 1 13297
= 13298 13324
= 13260 1
+ 11515 13057
+ 11515 13059
= 13328 1
+ 51 13057
+ 51 13059
= 13331 231
refl 13330
law 13333
subst 13332 13057 12934 13086 13334
= 13328 13090
refl 13327
law 13337
subst 13336 11515 51 11530 13338
subst 13329 13330 13204 13335 13339
spec 11537 12934 11538
subst 13326 13327 13204 13340 13341
refl 13296
law 13343
subst 13325 13257 13204 13342 13344
subst 13299 13300 13269 13323 13345
spec 9547 13204 13113
subst 13267 13296 13269 13346 13347
subst 13267 13269 13211 13294 13348
refl 13264
law 13350
subst 13266 13258 13211 13349 13351
+ 1 13261
= 13262 13353
refl 13259
law 13355
subst 13354 13257 13204 13342 13356
subst 13263 13264 13212 13352 13357
* 13206 1
+ 55 9545
= 13359 13360
spec 9548 231 9549
spec 13361 13204 13362
subst 13209 13259 13212 13358 13363
subst 13209 13212 12746 13256 13364
* 208 1
s 13366
* 13203 13367
* 13206 12736
= 13369 13359
= 12736 1
+ 12934 51
+ 12938 51
= 13373 1
+ 51 12730
+ 1 13375
spec 10852 12730 10854
+ 12730 51
+ 1 13378
+ 439 51
+ 5 13380
= 13381 8
= 12801 13138
spec 15 12730 1406
spec 13383 51 13384
refl 13379
law 13386
subst 13382 13378 13375 13385 13387
spec 12974 51 12975
subst 13374 13379 13376 13388 13389
subst 13374 13376 13204 13377 13390
s 12934
= 1 13373
+ 12934 0
s 13394
+ 12938 0
s 13396
= 13397 208
add0 12934
law 13399
refl 13395
law 13401
subst 13398 13394 12934 13400 13402
addS 12934 0
law 13404
subst 13374 13395 13392 13403 13405
refl 13372
law 13407
subst 13393 13372 13392 13406 13408
= 12736 208
= 12735 1
* 231 1
* 9544 5
= 13413 1
+ 55 12730
+ 232 439
= 13416 13138
refl 13415
law 13418
subst 13417 55 1 9932 13419
spec 9547 1 13113
subst 13414 13415 12934 13420 13421
= 12735 64
refl 13366
law 13424
subst 13423 208 231 11997 13425
subst 13411 13412 12934 13422 13426
refl 13367
law 13428
subst 13410 13366 12934 13427 13429
subst 13371 13392 13372 13409 13430
subst 13371 13372 13204 13391 13431
refl 13368
law 13433
subst 13370 13367 13204 13432 13434
* 1 12736
= 12737 13436
s 208
= 279 1
+ 231 51
+ 9544 51
= 13441 1
+ 51 11978
+ 51 11953
= 13444 231
refl 13443
law 13446
subst 13445 11978 231 11980 13447
spec 11389 51 11975
subst 13442 13443 13203 13448 13449
s 231
= 1 13441
+ 231 0
s 13453
+ 9544 0
s 13455
= 13456 208
add0 231
law 13458
refl 13454
law 13460
subst 13457 13453 231 13459 13461
addS 231 0
law 13463
subst 13442 13454 13451 13462 13464
refl 13440
law 13466
subst 13452 13440 13451 13465 13467
= 279 208
refl 13438
law 13470
subst 13469 208 231 11997 13471
subst 13439 13451 13440 13468 13472
subst 13439 13440 13203 13450 13473
* 13438 13367
refl 13475
law 13476
subst 13437 13438 13203 13474 13477
subst 12738 13368 13205 13435 13478
subst 12738 13205 12746 13365 13479
subst 12738 12746 12749 13202 13480
subst 12733 208 5 12734 13481
mp 12726 12727 13482
intro 13483
mp 12723 1406 13484
intro 13485
gen 13486
mp 211 12716 13487
intro 13488
dne 13489
intro 13490
gen 13491
mp 447 12714 13492
intro 13493
spec 213 1 1406
mp 344 1415 1406
mp 1411 13496 1458
intro 13497
mp 207 13495 13498
intro 13499
gen 13500
mp 438 13494 13501
intro 13502
imp 425 89
all 13504
= 7964 17
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
imp 711 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
* 208 5
spec 415 13516 1406
spec 13515 17 13517
imp 719 89
all 13519
imp 13520 89
spec 13519 1 1406
imp 7971 719
* 481 1
+ 13524 5
= 13525 266
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
imp 5439 13530
imp 13531 89
imp 13532 5448
all 13533
= 418 614
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
imp 256 13539
imp 13540 89
= 614 258
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
imp 256 13546
imp 13547 89
imp 13541 13548
all 13549
all 13550
spec 429 127 1406
spec 13551 17 13552
spec 13534 5 13553
spec 13523 1 13554
mp 425 13555 1406
mp 265 13522 13556
intro 13557
mp 13521 1406 13558
intro 13559
gen 13560
mp 13505 13518 13561
intro 13562
dne 13563
gen 13564
gen 13565
gen 13566
mp 436 13503 13567
intro 13568
mp 424 1406 8110
intro 13570
dne 13571
mp 256 1406 13572
mp 422 1406 1406
intro 13574
intro 13575
mp 424 1406 13576
intro 13577
dne 13578
spec 560 1 1406
= 464 1
= 1 8123
subst 13582 418 142 1406 8134
subst 13581 418 258 8135 13583
mp 259 13580 13584
intro 13585
mp 562 1406 13586
intro 13587
gen 13588
mp 421 13579 13589
intro 13590
dne 13591
mp 262 13573 13592
intro 13593
intro 13594
gen 13595
gen 13596
gen 13597
gen 13598
mp 430 13569 13599
intro 13600
= 404 183
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
imp 402 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 414 13611
all 13612
= 7 183
imp 13614 89
all 13615
imp 13616 89
+ 12717 5
= 13618 0
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
imp 13617 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
ind 414
+ 58 0
= 13630 0
imp 13631 89
all 13632
imp 13633 89
imp 13634 89
imp 335 13635
imp 13636 89
spec 13626 0 1406
mp 335 1406 11920
* 208 0
+ 13640 0
= 13641 0
spec 13632 0 1406
* 6 0
+ 13644 0
= 13645 1
mul0 208
law 13647
add0 13640
law 13649
subst 13646 13640 0 13648 13650
mp 13642 13643 13651
intro 13652
mp 13634 13639 13653
intro 13654
mp 13637 13638 13655
intro 13656
mp 13628 13629 13657
+ 666 5
= 13659 398
imp 13660 89
all 13661
imp 13662 89
imp 13663 89
imp 11012 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
mp 408 1406 1406
intro 13670
intro 13671
mp 410 1406 13672
intro 13673
dne 13674
+ 8171 5
= 13676 656
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
imp 11099 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
= 6 398
imp 13687 89
= 5687 656
imp 13689 89
all 13690
imp 13691 89
+ 666 183
= 13693 398
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
imp 13692 13698
imp 13699 89
spec 13684 6 1406
imp 4481 89
= 926 5
imp 13703 89
all 13704
imp 13705 89
imp 13702 13706
imp 3701 13707
spec 225 6 1406
spec 13708 398 13709
mp 7300 13710 1406
mp 13688 13711 1406
mp 13692 1406 13712
+ 403 6
= 13714 183
spec 13695 1 1406
+ 663 183
= 13717 1
s 404
s 8156
= 13720 208
refl 13719
law 13722
subst 13721 404 17 1406 13723
addS 403 5
law 13725
subst 13718 13719 183 13724 13726
mp 13715 13716 13727
intro 13728
mp 13697 13713 13729
intro 13730
mp 13700 13701 13731
intro 13732
mp 13686 1406 13733
intro 13734
+ 666 0
= 13736 398
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
imp 8898 13741
imp 13742 89
spec 13684 0 1406
spec 335 127 1406
mp 8898 1406 13745
* 398 208
+ 13747 0
= 13748 183
spec 13738 208 1406
+ 8594 0
= 13751 1
+ 403 398
= 8435 1
+ 64 1
+ 64 183
= 13755 13756
= 1 656
= 1 183
subst 13759 6 398 1406 4492
refl 398
law 13761
subst 13758 398 6 13760 13762
+ 58 6
refl 13764
law 13765
subst 13757 6 398 13763 13766
subst 13754 13714 183 13727 13767
mulS 398 1
law 13769
add0 13747
law 13771
subst 13752 13747 13753 13770 13772
subst 13752 13753 183 13768 13773
mp 13749 13750 13774
intro 13775
mp 13740 13746 13776
intro 13777
mp 13743 13744 13778
intro 13779
mp 13686 1406 13780
intro 13781
mp 13688 13735 13782
intro 13783
dne 13784
mp 13686 1406 13785
intro 13786
gen 13787
mp 407 13675 13788
intro 13789
dne 13790
intro 13791
mp 410 1406 8325
intro 13793
dne 13794
mp 402 13792 13795
mp 13669 1406 13796
intro 13797
gen 13798
mp 413 1406 13799
intro 13800
dne 13801
intro 13802
gen 13803
mp 13613 13658 13804
gen 13805
mp 416 13601 13806
intro 13807
= 8 398
imp 13809 89
all 13810
imp 13811 89
imp 13812 383
imp 344 13813
all 13814
imp 13815 387
imp 13816 89
imp 13817 89
imp 344 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
imp 395 13823
all 13824
= 8 0
imp 13826 89
all 13827
imp 13828 89
imp 13829 383
imp 344 13830
all 13831
imp 13832 215
imp 13833 89
imp 13834 89
imp 344 13835
imp 13836 89
imp 13837 89
all 13838
imp 13839 89
ind 395
= 59 183
imp 13842 89
all 13843
imp 13844 89
imp 13829 13845
imp 344 13846
all 13847
imp 117 89
imp 13848 13849
imp 13850 89
imp 13851 89
imp 335 13852
imp 13853 89
spec 13838 208 1406
= 231 0
imp 13856 89
all 13857
imp 13858 89
spec 196 0 1406
imp 123 344
imp 340 13861
all 13862
spec 140 51 1406
spec 13863 1 13864
spec 13862 0 13865
mp 344 13866 1406
mp 13829 13867 1406
mp 13859 13860 13868
intro 13869
dne 13870
intro 13871
intro 13872
gen 13873
mp 13848 1406 13874
mp 117 13875 3681
intro 13876
mp 13851 13639 13877
intro 13878
mp 13854 13855 13879
intro 13880
mp 13840 13841 13881
= 8 656
imp 13883 89
all 13884
imp 13885 89
imp 13886 383
imp 344 13887
all 13888
imp 730 89
imp 13889 13890
imp 13891 89
imp 13892 89
imp 344 13893
imp 13894 89
imp 13895 89
all 13896
imp 13897 89
* 5 183
= 231 13899
imp 13900 89
all 13901
imp 13902 89
* 17 398
= 59 13904
imp 13905 89
all 13906
imp 13907 89
imp 13812 13908
imp 344 13909
all 13910
= 128 13899
imp 13912 89
all 13913
imp 13914 89
imp 13915 89
imp 13911 13916
imp 13917 89
imp 13918 89
imp 13903 13919
imp 13920 89
spec 13896 13180 1406
= 231 183
imp 13923 89
all 13924
imp 13925 89
spec 351 1 1406
spec 350 6 13927
mp 344 13928 1406
spec 335 5 1406
mp 13926 13929 13930
mp 13903 1406 13931
imp 13759 89
= 70 127
imp 13934 89
all 13935
imp 13936 89
= 70 163
imp 13938 89
all 13939
imp 13940 89
imp 13937 13941
spec 364 1 1406
spec 363 5 13943
spec 13942 183 13944
imp 463 274
imp 344 13946
spec 13947 1 1406
mp 344 13948 1406
spec 366 17 11222
spec 224 183 8691
mp 13812 13951 1406
mp 13933 13952 1406
mp 402 13950 13953
mp 379 13949 13954
mp 383 13945 13955
mp 13908 1406 13956
intro 13957
= 64 13899
spec 13906 5 1406
= 11343 13904
subst 1138 1 183 1406 1457
* 1 398
= 403 13963
spec 66 183 1406
spec 13964 5 13965
subst 13961 183 1 13962 13966
mp 13959 13960 13967
intro 13968
mp 13908 1406 13969
intro 13970
mp 13933 13958 13971
intro 13972
dne 13973
intro 13974
intro 13975
gen 13976
mp 13911 1406 13977
= 8 13899
imp 13979 89
all 13980
imp 13981 89
spec 2362 1 2363
spec 8851 13180 13983
mp 136 13984 1406
spec 374 1 1406
spec 373 6 13986
mp 13926 13987 13930
mp 13982 13985 13988
mp 13915 13978 13989
intro 13990
mp 13918 13932 13991
intro 13992
mp 13921 13922 13993
intro 13994
intro 13995
mp 136 1406 1406
intro 13997
intro 13998
mp 388 1406 13999
intro 14000
dne 14001
mp 136 13996 14002
intro 14003
mp 386 1406 1406
intro 14005
intro 14006
mp 388 1406 14007
intro 14008
dne 14009
mp 386 14004 14010
intro 14011
mp 389 1406 1406
intro 14013
intro 14014
mp 391 1406 14015
intro 14016
dne 14017
mp 389 14012 14018
intro 14019
mp 391 1406 7257
intro 14021
dne 14022
mp 344 14020 14023
intro 14024
mp 392 14025 1406
mp 13898 1406 14026
intro 14027
gen 14028
mp 394 1406 14029
intro 14030
dne 14031
intro 14032
gen 14033
mp 13825 13882 14034
gen 14035
mp 397 13808 14036
intro 14037
+ 9381 1
= 14039 69
imp 14040 89
all 14041
imp 14042 89
= 25 9381
imp 14044 89
all 14045
imp 14046 89
= 128 10209
imp 14048 89
all 14049
imp 14050 89
+ 10209 1
= 14052 5
imp 14053 89
all 14054
imp 14055 89
imp 14056 136
imp 14051 14057
spec 8852 9378 8853
spec 14058 59 14059
= 5 9378
spec 2909 9378 2910
= 1 9381
refl 9378
law 14064
subst 14063 9378 5 9404 14065
mp 14061 14062 14066
mp 14047 14060 14067
= 14052 163
imp 14069 89
all 14070
imp 14071 89
imp 344 14072
imp 11034 14073
= 162 2366
imp 14075 89
all 14076
imp 14077 89
imp 123 14078
imp 3596 14079
all 14080
= 2351 127
imp 14082 89
all 14083
imp 14084 89
* 464 17
+ 14086 1
= 14087 163
imp 14088 89
all 14089
imp 14090 89
imp 123 14091
imp 14085 14092
all 14093
all 14094
spec 172 5 1406
spec 14095 5 14096
spec 14081 51 14097
spec 14074 1 14098
mp 7292 14099 7294
mp 344 14100 1406
mp 14043 14068 14101
intro 14102
gen 14103
gen 14104
mp 375 14038 14105
intro 14106
+ 3526 1
= 14108 11953
imp 14109 89
all 14110
imp 14111 89
= 3467 18
imp 14113 89
all 14114
imp 14115 89
imp 14116 3133
all 14117
spec 181 5 1406
spec 14118 1 14119
spec 179 51 14120
= 184 11953
imp 14122 89
all 14123
imp 14124 89
= 14108 183
imp 14126 89
all 14127
imp 14128 89
+ 3531 1
= 14130 398
imp 14131 89
all 14132
imp 14133 89
= 14130 5
imp 14135 89
all 14136
imp 14137 89
imp 3701 14138
imp 14134 14139
+ 3451 1
= 14141 17
imp 14142 89
all 14143
imp 14144 89
= 14141 5
imp 14146 89
all 14147
imp 14148 89
imp 123 14149
imp 14145 14150
all 14151
spec 140 11953 1406
spec 14152 6 14153
spec 14140 11978 14154
= 11953 6
imp 11956 14138
spec 125 11953 1406
spec 14157 6 14158
subst 13759 6 9544 11968 4492
subst 11956 9544 6 14160 11954
mp 14156 14159 14161
mp 14129 14155 14162
= 7 11953
imp 14164 89
all 14165
imp 14166 89
= 760 183
imp 14168 89
all 14169
imp 14170 89
imp 201 3701
imp 14171 14172
spec 4854 208 4855
spec 14173 11978 14174
mp 188 14175 1406
= 208 11978
spec 3710 11978 3711
subst 11981 11978 231 11980 11995
subst 3709 231 11978 14179 11997
mp 14177 14178 14180
mp 14167 14176 14181
mp 14125 14163 14182
mp 14112 14121 14183
intro 14184
gen 14185
gen 14186
mp 368 14107 14187
intro 14188
= 9873 448
imp 14190 89
all 14191
imp 14192 89
* 127 64
= 14194 69
spec 14191 64 1406
* 142 10026
= 14197 1
* 353 5
* 2366 17
= 14200 11343
refl 14199
law 14202
subst 14201 353 17 1406 14203
= 1 14200
spec 10724 1 10725
spec 10254 5 14206
subst 14205 14199 14194 14207 14203
subst 14198 14199 69 14204 14208
mp 14195 14196 14209
intro 14210
mp 14193 1406 14211
intro 14212
gen 14213
mp 356 1406 14214
intro 14215
dne 14216
intro 14217
gen 14218
gen 14219
gen 14220
mp 365 14189 14221
intro 14222
+ 11515 1
= 14224 69
imp 14225 89
all 14226
imp 14227 89
= 231 11515
imp 14229 89
all 14230
imp 14231 89
= 14224 5
imp 14233 89
all 14234
imp 14235 89
imp 14236 344
imp 14232 14237
spec 13863 11515 13864
spec 14238 59 14239
= 51 11515
spec 2016 11515 2017
= 1 11515
refl 11515
law 14244
subst 14243 11515 51 11530 14245
mp 14241 14242 14246
mp 14232 14240 14247
= 14224 163
imp 14249 89
all 14250
imp 14251 89
imp 344 14252
imp 589 14253
= 8909 2366
imp 14255 89
all 14256
imp 14257 89
imp 123 14258
imp 459 14259
all 14260
spec 8924 5 8925
spec 14261 51 14262
spec 14254 1 14263
mp 340 14264 1406
mp 344 14265 1406
mp 14228 14248 14266
intro 14267
intro 14268
gen 14269
gen 14270
mp 352 14223 14271
intro 14272
imp 112 335
spec 190 0 1406
spec 14274 1 14275
mp 112 14276 2375
gen 14277
mp 336 14273 14278
intro 14279
= 0 239
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 237 14285
imp 14286 89
= 0 289
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
imp 287 14292
imp 14293 89
imp 1875 14294
= 0 303
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
imp 302 14300
imp 14301 89
imp 1930 14302
imp 14303 89
imp 14295 14304
imp 14305 89
imp 7324 14306
imp 250 14307
all 14308
all 14309
imp 14287 89
imp 14310 14311
imp 14312 89
imp 14313 89
imp 14287 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
spec 328 0 1406
* 51 0
s 14321
= 231 14322
imp 14323 89
all 14324
imp 14325 89
* 1 14322
+ 14327 0
= 0 14328
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
imp 14326 14333
imp 14334 89
* 183 0
s 14336
= 7 14337
imp 14338 89
all 14339
imp 14340 89
* 1 14337
+ 14342 5
= 0 14343
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
imp 14341 14348
imp 14349 89
* 281 0
s 14351
= 280 14352
imp 14353 89
all 14354
imp 14355 89
* 1 14352
+ 14357 6
= 0 14358
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
imp 14356 14363
imp 14364 89
imp 882 14365
= 7 14352
imp 14367 89
all 14368
imp 14369 89
+ 14357 5
= 0 14371
imp 14372 89
all 14373
imp 14374 89
imp 14375 89
imp 14370 14376
imp 14377 89
imp 883 14378
imp 14379 89
imp 14366 14380
imp 14381 89
imp 14350 14382
imp 250 14383
all 14384
all 14385
imp 14335 89
imp 14386 14387
imp 14388 89
imp 14389 89
imp 14335 14390
imp 14391 89
spec 14317 0 1406
+ 51 0
= 14394 14322
spec 14324 0 1406
= 14394 1
= 1 14322
= 14322 208
mul0 51
law 14400
refl 14322
law 14402
subst 14399 14321 0 14401 14403
subst 14398 14322 51 14404 14403
add0 51
law 14406
subst 14397 51 14322 14405 14407
mp 14395 14396 14408
intro 14409
mp 14326 1406 14410
* 0 14322
+ 14412 0
= 0 14413
spec 14330 0 1406
= 1 14413
= 14413 1
+ 0 0
add0 0
law 14419
= 14413 11983
= 14412 1
* 0 51
spec 49 51 1406
= 14412 48
refl 14412
law 14426
subst 14425 14322 51 14404 14427
subst 14422 14423 0 14424 14428
refl 14413
law 14430
subst 14421 14412 0 14429 14431
subst 14417 14418 0 14420 14432
subst 14416 14413 0 14433 14431
mp 14414 14415 14434
intro 14435
mp 14332 14411 14436
intro 14437
mp 14335 1406 14438
mp 14386 1406 7351
mp 14335 14440 14438
intro 14441
mp 14389 14439 14442
intro 14443
mp 14392 14393 14444
intro 14445
mp 14319 14320 14446
intro 14447
gen 14448
mp 331 14280 14449
intro 14450
spec 4854 1 4855
spec 3703 5 14452
spec 6037 1 6038
mp 123 14454 1406
mp 202 14455 1406
mp 201 14453 14456
mp 219 14457 1406
mp 7333 7334 14458
intro 14459
dne 14460
intro 14461
intro 14462
gen 14463
gen 14464
mp 230 14451 14465
intro 14466
mp 207 13495 1406
= 657 127
imp 14469 89
all 14470
imp 14471 89
spec 14470 1 1406
+ 656 5
= 14474 1
= 1 148
refl 150
law 14477
subst 14476 150 17 1406 14478
subst 4362 17 150 14479 4371
= 14474 143
+ 51 3527
+ 127 208
+ 142 6
= 1 14484
= 14484 1
+ 142 9544
= 14487 1
+ 51 3466
= 14489 231
spec 3762 1 3763
refl 3442
law 14492
subst 14490 128 3527 14491 14493
spec 3770 1 3776
subst 14488 3442 14482 14494 14495
= 14484 143
refl 14483
law 14498
subst 14497 208 231 11997 14499
subst 14486 3441 14482 14496 14500
subst 14485 14483 14482 14501 14499
+ 3503 1
+ 3439 5
= 14504 1
+ 3439 1
= 14506 3769
spec 11390 127 11391
spec 14507 1 14508
subst 14505 3442 14482 14494 14509
= 14474 13
refl 760
law 14512
subst 14511 398 3503 10385 14513
subst 14475 14503 14482 14510 14514
subst 14475 14482 14483 14502 14515
subst 14481 208 5 12734 14516
subst 14475 150 17 14480 14517
mp 3694 14473 14518
intro 14519
mp 14472 1406 14520
intro 14521
gen 14522
mp 211 14468 14523
intro 14524
dne 14525
mp 3697 1406 14526
intro 14527
= 127 128
= 1 3535
refl 2898
law 14531
subst 14530 2898 17 3049 14532
subst 14529 0 1 1458 14533
subst 4569 25 5 1406 14534
mp 37 1406 14535
intro 14536
dne 14537
mp 3697 1406 14538
intro 14539
mp 207 14528 14540
intro 14541
dne 14542
mp 3697 1406 14543
intro 14544
gen 14545
mp 122 1406 14546
intro 14547
dne 14548
intro 14549
intro 14550
gen 14551
gen 14552
mp 226 14467 14553
intro 14554
imp 201 89
= 8 183
imp 14557 89
all 14558
imp 14559 89
imp 14556 14560
all 14561
imp 221 14562
all 14563
imp 112 89
imp 14565 13829
all 14566
ind 221
mp 112 1406 2375
intro 14569
dne 14570
intro 14571
gen 14572
mp 14567 14568 14573
= 25 398
imp 14575 89
all 14576
imp 14577 89
spec 189 17 3742
imp 13890 463
spec 14580 1 1406
= 657 6
imp 14582 89
all 14583
imp 14584 89
imp 730 14585
spec 190 17 1406
spec 14586 1 14587
mp 136 14588 1406
subst 4851 208 5 12734 14589
mp 3697 1406 14590
intro 14591
mp 387 14581 14592
mp 379 14579 14593
subst 13886 208 5 12734 14594
mp 14578 1406 14595
intro 14596
gen 14597
mp 211 14468 14598
intro 14599
dne 14600
mp 14560 1406 14601
intro 14602
spec 112 6 1406
subst 13812 0 1 1458 14604
mp 14560 1406 14605
intro 14606
mp 207 14603 14607
intro 14608
dne 14609
intro 14610
gen 14611
intro 14612
gen 14613
mp 14564 14574 14614
mp 222 14555 14615
intro 14616
= 208 0
imp 14618 89
= 6 208
imp 14620 89
all 14621
imp 14622 89
imp 14619 14623
imp 213 14624
all 14625
= 0 0
imp 14627 89
= 0 208
imp 14629 89
all 14630
imp 14631 89
imp 14628 14632
ind 213
mp 14627 1406 1448
intro 14635
dne 14636
intro 14637
mp 14633 14634 14638
spec 14621 1 1406
mp 3708 14640 3714
intro 14641
intro 14642
intro 14643
gen 14644
mp 14626 14639 14645
mp 214 14617 14646
intro 14647
mp 201 14453 1406
spec 124 5 3056
subst 1961 5 1 1406 1963
mp 1138 14650 14651
mp 219 14649 14652
mp 7333 7334 14653
intro 14654
intro 14655
gen 14656
gen 14657
mp 205 14648 14658
intro 14659
nz 1
law 14661
+ 5 208
= 14663 3054
+ 1 6
= 14665 11983
= 6 0
imp 14666 14667
+ 1 183
= 14669 13
= 183 5
imp 14670 14671
all 14672
spec 46 208 1406
spec 14673 0 14674
spec 14668 5 14675
+ 17 6
= 14677 1
subst 11938 5 3054 3063 1406
+ 17 9544
= 14680 1
+ 17 231
= 14682 11947
spec 9629 51 9630
spec 14683 1 14684
subst 14681 10851 11935 11945 14685
= 14677 25
refl 14663
law 14688
subst 14687 208 231 11997 14689
subst 14678 10850 11935 14686 14690
subst 14678 11935 7 11973 14691
subst 14678 7 3054 14679 14692
mp 14664 14676 14693
mp 14618 14662 14694
mp 89 1406 14695
intro 14696
gen 14697
mp 194 1406 14698
intro 14699
dne 14700
intro 14701
gen 14702
mp 197 14660 14703
intro 14704
spec 14169 1 1406
+ 398 5
= 14707 208
= 1 150
refl 25
law 14710
subst 14709 25 5 1406 14711
subst 1961 5 25 14712 1963
= 14707 1
+ 51 42
s 25
s 150
= 1 14717
= 14717 1
+ 42 51
+ 5 127
+ 14721 51
= 14722 1
+ 1 3501
spec 10852 17 10854
+ 1 3526
+ 5 3531
= 14727 8
refl 14726
law 14729
subst 14728 3526 3501 3530 14730
+ 14721 1
= 14732 9627
spec 22 17 9327
spec 14733 51 14734
subst 14723 14726 14724 14731 14735
subst 14723 14724 14715 14725 14736
s 42
= 1 14722
+ 42 0
s 14740
+ 14721 0
s 14742
= 14743 208
add0 42
law 14745
refl 14741
law 14747
subst 14744 14740 42 14746 14748
addS 42 0
law 14750
subst 14723 14741 14738 14749 14751
refl 14720
law 14753
subst 14739 14720 14738 14752 14754
= 14717 208
spec 3528 1 3529
refl 14716
law 14758
subst 14756 25 42 14757 14759
subst 14719 14738 14720 14755 14760
subst 14719 14720 14715 14737 14761
subst 14718 14716 14715 14762 14759
+ 3503 5
= 14764 1
+ 51 150
= 14766 231
refl 11947
law 14768
subst 14767 25 42 14757 14769
= 14503 3442
spec 11390 17 11391
spec 14771 1 14772
subst 14765 11947 14715 14770 14773
= 14707 13
refl 184
law 14776
subst 14775 183 3501 3547 14777
subst 14714 11946 14715 14774 14778
subst 14714 14715 14716 14763 14779
subst 14708 25 5 14713 14780
mp 185 14706 14781
intro 14782
mp 14171 1406 14783
intro 14784
gen 14785
mp 122 1406 14786
intro 14787
dne 14788
intro 14789
gen 14790
gen 14791
mp 191 14705 14792
intro 14793
spec 145 1 1406
+ 128 5
= 14796 18
= 3467 128
= 3466 127
imp 14798 14799
= 6796 8
= 2569 5
imp 14801 14802
all 14803
spec 40 128 1406
spec 14804 17 14805
spec 14800 5 14806
+ 3466 17
= 14808 1
+ 1 14721
+ 148 5
= 1 14811
= 14811 1
+ 3429 5
= 14814 1
+ 5 3527
spec 32 127 9645
+ 17 3466
= 14818 25
refl 9627
law 14820
subst 14819 128 3527 14491 14821
+ 3429 1
+ 17 143
= 14823 14824
spec 9284 127 9285
spec 14825 1 14826
subst 14815 9627 14816 14822 14827
subst 14815 14816 14810 14817 14828
= 14811 13
spec 3762 5 3763
refl 174
law 14832
subst 14830 150 14721 14831 14833
subst 14813 14732 14810 14829 14834
subst 14812 174 14810 14835 14833
+ 3527 5
+ 5 142
+ 14838 17
= 14839 1
+ 1 150
+ 5 148
= 14842 8
refl 14841
law 14844
subst 14843 150 14721 14831 14845
+ 14838 1
= 14847 3445
spec 22 127 9327
spec 14848 5 14849
subst 14840 14841 14810 14846 14850
= 14808 42
refl 14796
law 14853
subst 14852 128 3527 14491 14854
subst 14809 14837 14810 14851 14855
subst 14809 14810 174 14836 14856
subst 14809 174 18 1406 14857
mp 14797 14807 14858
mp 129 14795 14859
intro 14860
mp 147 1406 14861
intro 14862
gen 14863
mp 177 1406 14864
intro 14865
dne 14866
intro 14867
gen 14868
gen 14869
gen 14870
mp 182 14794 14871
intro 14872
* 464 127
+ 14874 1
= 14875 161
imp 14876 89
all 14877
imp 14878 89
* 266 142
+ 14880 1
= 14881 14874
imp 14882 89
all 14883
imp 14884 89
+ 10002 9873
+ 14874 14886
= 14887 161
spec 14883 14886 1406
+ 10027 64
+ 14880 14890
= 14891 10508
= 1 3611
refl 571
law 14894
subst 14893 571 142 1406 14895
subst 8125 142 571 14896 8127
* 3611 5
+ 10027 14898
+ 14880 14899
* 3611 1
= 14900 14901
= 1 3466
refl 128
law 14904
subst 14903 128 17 1406 14905
subst 4362 17 128 14906 4371
= 14900 1
+ 10002 10136
+ 9208 14909
+ 64 14910
* 571 128
* 3611 3466
= 1 14913
= 14913 1
+ 5 464
* 14916 3527
+ 17 266
* 14918 14838
= 14919 1
+ 64 10002
+ 9208 10136
+ 14921 14922
+ 10026 10027
* 142 266
+ 9227 14925
+ 14924 14926
= 14927 1
+ 10002 14922
+ 64 14929
+ 10027 14926
+ 10026 14931
= 14932 10045
+ 10027 9254
+ 9227 11375
= 14934 14935
spec 12405 9208 12406
spec 14936 10136 14937
refl 14930
law 14939
subst 14933 14929 14910 14938 14940
+ 14924 1
+ 10026 11375
= 14942 14943
spec 10156 10002 10157
spec 14944 14922 14945
subst 14928 14930 14911 14941 14946
* 5 3527
* 464 3527
+ 14948 14949
* 17 14838
* 266 14838
+ 14951 14952
= 14953 1
+ 14921 14949
+ 14924 14952
= 14956 14942
= 14952 1
+ 9541 14874
+ 9846 14880
= 14960 1
+ 9208 14874
+ 9227 14880
= 14963 9254
spec 9853 127 9854
refl 14962
law 14966
subst 14964 14874 10136 14965 14967
+ 1 14880
= 14960 14969
refl 14959
law 14971
subst 14970 9541 9208 9855 14972
subst 14961 14962 14922 14968 14973
* 266 8
+ 9846 9852
= 14975 14976
* 614 8
* 614 5
+ 14979 12549
= 14978 14980
all 14981
spec 74 464 1406
spec 14982 1 14983
spec 14977 127 14984
subst 14958 14959 14922 14974 14985
refl 14955
law 14987
subst 14957 14949 14922 14986 14988
+ 1 14952
= 14953 14990
= 14951 1
+ 59 10002
+ 69 10027
= 14994 12242
refl 14993
law 14996
subst 14995 59 64 11435 14997
spec 9395 1 9396
spec 72 127 14999
subst 14992 14993 14921 14998 15000
refl 14950
law 15002
subst 14991 14948 14921 15001 15003
subst 14954 14955 14923 14989 15004
* 14918 1
+ 70 9852
= 15006 15007
* 150 1
+ 353 59
= 15009 15010
all 15011
spec 80 5 1406
spec 15012 464 15013
spec 15008 3527 15014
subst 14920 14950 14923 15005 15015
subst 14920 14923 14911 14947 15016
* 14916 128
* 14918 3466
= 15019 15006
refl 15018
law 15021
subst 15020 128 3527 14491 15022
* 1 3466
= 14913 15024
spec 9488 5 9489
refl 14912
law 15027
subst 15025 571 14916 15026 15028
subst 14915 15018 14917 15023 15029
subst 14915 14917 14911 15017 15030
subst 14914 14912 14911 15031 15028
+ 9208 10002
+ 64 15033
+ 10136 15034
+ 9227 10027
+ 10026 15036
+ 14925 15037
= 15038 1
+ 10136 15033
+ 64 15040
+ 14925 15036
+ 10026 15042
= 15043 10045
= 15042 1
+ 10136 10002
+ 9208 15046
+ 14925 10027
+ 9227 15048
= 15049 9254
+ 14925 1
+ 1 14925
= 15051 15052
spec 15 10136 1406
spec 15053 10002 15054
refl 15047
law 15056
subst 15050 15046 14909 15055 15057
+ 14925 9254
+ 9227 15051
= 15059 15060
* 464 614
+ 15062 8
+ 15062 1
+ 5 15064
= 15063 15065
all 15066
spec 34 10136 1406
spec 15067 9208 15068
spec 15061 10002 15069
subst 15045 15047 14910 15058 15070
refl 15041
law 15072
subst 15044 15040 14910 15071 15073
+ 14925 10045
+ 10026 15051
= 15075 15076
spec 15067 64 15068
spec 15077 15033 15078
subst 15039 15041 14911 15074 15079
* 571 1
+ 10002 15081
+ 10136 15082
+ 14925 14899
= 15084 15051
= 14899 1
+ 64 9208
+ 10002 15087
+ 10026 9227
+ 10027 15089
= 15090 1
+ 10002 9208
+ 64 15092
+ 10027 9227
+ 10026 15094
= 15095 10045
spec 12243 9208 12244
refl 15093
law 15098
subst 15096 15092 15033 15097 15099
+ 10027 10045
= 15101 14943
spec 12405 64 12406
spec 15102 9208 15103
subst 15091 15093 15034 15100 15104
= 14899 11375
= 14898 1
* 14916 1
* 14918 5
= 15109 1
+ 59 9541
+ 69 9846
= 15112 1
+ 64 9541
+ 10026 9846
= 15115 10045
refl 15114
law 15117
subst 15116 9541 9208 9855 15118
= 15112 9859
refl 15111
law 15121
subst 15120 59 64 11435 15122
subst 15113 15114 15087 15119 15123
spec 15008 1 15014
subst 15110 15111 15087 15124 15125
= 14898 64
refl 15081
law 15128
subst 15127 571 14916 15026 15129
subst 15107 15108 15087 15126 15130
refl 15082
law 15132
subst 15106 15081 15087 15131 15133
subst 15086 15088 15034 15105 15134
refl 15083
law 15136
subst 15085 15082 15034 15135 15137
+ 1 14899
= 14900 15139
+ 14874 15082
refl 15141
law 15142
subst 15140 14874 10136 14965 15143
subst 14908 15083 15035 15138 15144
subst 14908 15035 14911 15080 15145
subst 14908 14911 14912 15032 15146
subst 14902 128 17 14907 15147
subst 14892 571 142 14897 15148
mp 14888 14889 15149
intro 15150
mp 14885 1406 15151
intro 15152
gen 15153
mp 131 1406 15154
intro 15155
dne 15156
mp 14879 1406 15157
intro 15158
gen 15159
mp 146 1406 15160
intro 15161
dne 15162
intro 15163
intro 15164
gen 15165
gen 15166
gen 15167
gen 15168
mp 173 14873 15169
intro 15170
+ 3431 1
= 15172 148
imp 15173 89
all 15174
imp 15175 89
+ 1171 1
= 15177 3431
imp 15178 89
all 15179
imp 15180 89
+ 3431 8
= 15182 148
spec 15179 8 1406
+ 1171 18
= 15185 3527
= 15185 3612
= 15185 1
+ 5 3436
+ 1 15189
+ 571 128
+ 3611 3466
= 1 15192
= 15192 1
+ 14916 3527
+ 14918 14838
= 15196 1
+ 1 3436
+ 5 15198
spec 32 3436 9645
+ 464 3527
+ 5 15201
+ 266 14838
+ 17 15203
= 15204 25
= 15203 1
+ 1 3431
+ 5 1171
= 15208 8
spec 9488 127 9489
refl 15207
law 15211
subst 15209 3431 3436 15210 15212
+ 614 8
+ 5 3621
= 15214 15215
all 15216
spec 34 464 1406
spec 15217 1 15218
spec 3518 127 15219
subst 15206 15207 15198 15213 15220
refl 15202
law 15222
subst 15205 15201 15198 15221 15223
+ 14918 1
+ 17 3516
= 15225 15226
spec 9284 464 9285
spec 15227 3527 15228
subst 15197 15202 15199 15224 15229
subst 15197 15199 15190 15200 15230
+ 14916 128
+ 14918 3466
= 15233 15225
refl 15232
law 15235
subst 15234 128 3527 14491 15236
+ 1 3466
= 15192 15238
refl 15191
law 15240
subst 15239 571 14916 15026 15241
subst 15194 15232 15195 15237 15242
subst 15194 15195 15190 15231 15243
subst 15193 15191 15190 15244 15241
+ 3436 13
+ 142 266
+ 15247 9336
= 15248 1
+ 1 14916
+ 127 15250
+ 5 14918
+ 142 15252
= 15253 1
+ 127 14916
+ 1 15255
+ 142 14918
+ 5 15257
= 15258 8
+ 142 25
= 15260 14824
spec 3774 5 3775
spec 15261 464 15262
refl 15256
law 15264
subst 15259 15255 15189 15263 15265
spec 3446 14916 9789
subst 15254 15256 15190 15266 15267
+ 464 13
+ 127 15269
+ 266 9336
+ 142 15271
= 15272 143
= 15271 1
+ 1 571
+ 5 3611
= 15276 8
refl 15275
law 15278
subst 15277 571 14916 15026 15279
spec 3518 5 15219
subst 15274 15275 15250 15280 15281
refl 15270
law 15283
subst 15273 15269 15250 15282 15284
+ 15247 1
+ 142 3516
= 15286 15287
+ 571 1
= 15289 3771
all 15290
spec 23 127 1406
spec 15291 464 15292
spec 15288 13 15293
subst 15249 15270 15251 15285 15294
subst 15249 15251 15190 15268 15295
+ 3436 8
+ 15247 18
= 15298 15286
refl 15297
law 15300
subst 15299 8 13 9587 15301
+ 1 18
= 15185 15303
refl 15182
law 15305
subst 15304 3431 3436 15210 15306
subst 15188 15297 15246 15302 15307
subst 15188 15246 15190 15296 15308
subst 15188 15190 15191 15245 15309
subst 15187 128 17 14907 15310
subst 15186 571 142 14897 15311
mp 15183 15184 15312
intro 15313
mp 15181 1406 15314
intro 15315
gen 15316
mp 131 1406 15317
intro 15318
dne 15319
mp 15176 1406 15320
intro 15321
gen 15322
mp 146 1406 15323
intro 15324
dne 15325
intro 15326
intro 15327
gen 15328
gen 15329
gen 15330
gen 15331
mp 160 15171 15332
intro 15333
= 3444 17
spec 14083 8 1406
+ 464 18
= 15337 1
= 15337 13
= 1 2569
subst 15340 3466 127 1406 6925
refl 127
law 15342
subst 11177 127 3466 15341 15343
+ 1 14838
+ 2569 5
= 1 15346
= 15346 1
+ 7093 5
= 15349 1
+ 5 3761
spec 32 142 9645
+ 17 571
= 15353 25
spec 3457 1 3458
refl 3445
law 15356
subst 15354 143 3761 15355 15357
+ 7093 1
+ 17 2351
= 15359 15360
spec 9284 142 9285
spec 15361 1 15362
subst 15350 3445 15351 15358 15363
subst 15350 15351 15345 15352 15364
= 15346 13
spec 3457 5 3458
refl 3467
law 15368
subst 15366 3466 14838 15367 15369
subst 15348 14847 15345 15365 15370
subst 15347 3467 15345 15371 15369
+ 142 13
+ 464 9336
= 15374 1
+ 5 2569
= 15376 8
refl 15238
law 15378
subst 15377 3466 14838 15367 15379
spec 3519 1 3520
spec 3773 5 15381
subst 15375 15238 15345 15380 15382
= 15337 2351
refl 3444
law 15385
subst 15384 8 13 9587 15386
subst 15338 15373 15345 15383 15387
subst 15338 15345 3467 15372 15388
subst 15339 3466 127 15344 15389
subst 15338 128 17 14907 15390
mp 15335 15336 15391
intro 15392
mp 14085 1406 15393
intro 15394
gen 15395
mp 131 1406 15396
intro 15397
dne 15398
mp 3133 1406 15399
intro 15400
gen 15401
mp 131 1406 15402
intro 15403
dne 15404
intro 15405
intro 15406
gen 15407
gen 15408
gen 15409
mp 141 15334 15410
intro 15411
= 3054 1
spec 121 0 1406
= 2898 1
subst 15415 5 1 1406 3060
mp 15413 15414 15416
intro 15417
intro 15418
gen 15419
gen 15420
mp 126 15412 15421
intro 15422
= 11978 208
spec 115 51 1406
subst 1136 208 231 11997 3714
subst 11982 231 208 15426 11980
mp 15424 15425 15427
intro 15428
gen 15429
mp 118 15423 15430
intro 15431
spec 110 1 1406
spec 3 1 1406
mp 3 15433 15434
intro 15435
gen 15436
mp 113 15432 15437
intro 15438
= 11983 1
spec 105 0 1406
mp 15440 15441 11987
intro 15442
gen 15443
mp 108 15439 15444
intro 15445
* 1 0
= 15447 0
spec 100 0 1406
mul0 1
law 15450
mp 15448 15449 15451
intro 15452
gen 15453
mp 103 15446 15454
intro 15455
spec 95 1 1406
mp 56 15457 9932
intro 15458
gen 15459
mp 98 15456 15460
intro 15461
spec 90 51 1406
mp 53 15463 9440
intro 15464
gen 15465
mp 93 15462 15466
intro 15467
* 69 208
* 5 208
* 17 15470
= 15469 15471
imp 84 15472
all 15473
* 59 0
* 5 15447
= 15475 15476
ind 84
* 69 0
= 15479 1
* 5 0
= 2390 70
= 1 15481
refl 15447
law 15484
subst 15483 15447 0 15451 15485
refl 15481
law 15487
subst 15482 0 15447 15486 15488
= 1 2390
mul0 5
law 15491
subst 15490 15481 0 15492 15488
subst 1411 15481 15476 15489 15493
mul0 59
law 15495
subst 15480 0 15476 15494 15496
mp 15477 15478 15497
* 448 6
= 15499 1
+ 82 69
* 448 5
+ 15502 448
= 15503 1
+ 83 69
+ 12656 448
= 15506 1
+ 59 5
* 17 15508
+ 69 17
* 127 15510
= 15511 353
* 17 6
= 1 15513
mulS 5 1
law 15515
refl 15470
law 15517
subst 15514 15470 15508 15516 15518
refl 15509
law 15520
subst 15512 15508 15470 15519 15521
= 1 15511
+ 69 1
* 127 15524
+ 12656 353
= 15525 15526
spec 10222 59 10223
spec 15527 5 15528
subst 15523 15509 15505 15529 15521
subst 15507 15509 15471 15522 15530
= 15503 11740
refl 15501
law 15533
subst 15532 82 83 1406 15534
subst 15504 15505 15471 15531 15535
mulS 69 1
law 15537
subst 15500 15501 15471 15536 15538
intro 15539
gen 15540
mp 15474 15498 15541
gen 15542
gen 15543
mp 87 15468 15544
intro 15545
* 1200 5
= 15547 1
* 1 18
* 5 1200
= 15550 1
+ 11343 64
+ 10002 10026
= 15553 1
+ 70 64
+ 163 10026
= 15556 2332
spec 66 1 1406
spec 65 5 15558
refl 15555
law 15560
subst 15557 64 59 15559 15561
+ 1 10026
= 15553 15563
spec 65 17 15558
refl 15552
law 15566
subst 15564 11343 70 15565 15567
subst 15554 15555 77 15562 15568
* 5 128
+ 10002 59
= 15570 15571
spec 73 17 9432
spec 15572 5 15573
subst 15551 15552 77 15569 15574
* 1200 1
* 1 1200
= 15576 15577
spec 66 18 1406
spec 15578 1 15579
subst 15548 15549 77 15575 15580
gen 15581
gen 15582
gen 15583
mp 81 15546 15584
intro 15585
* 17 14663
* 17 208
+ 69 15588
= 15587 15589
imp 72 15590
all 15591
* 5 11983
+ 59 15481
= 15593 15594
ind 72
* 17 3054
= 15597 1
= 69 1
+ 59 0
+ 69 0
= 15601 15524
refl 15600
law 15603
subst 15602 0 15481 15493 15604
= 1 15601
add0 59
law 15607
subst 15606 15600 59 15608 15604
subst 15599 15600 15594 15605 15609
= 15597 70
refl 15593
law 15612
subst 15611 11983 1 11987 15613
subst 15598 59 15594 15610 15614
mp 15595 15596 15615
* 127 14677
= 15617 1
* 17 9
s 18
* 127 15620
= 15621 1
+ 68 17
* 127 18
+ 15624 127
= 15625 1
+ 71 17
+ 448 163
+ 15628 127
= 15629 1
+ 70 17
+ 69 15631
+ 163 127
+ 448 15633
+ 448 1
= 15634 15635
* 127 6
= 1 15637
mulS 17 1
law 15639
refl 15588
law 15641
subst 15638 15588 15631 15640 15642
refl 15632
law 15644
subst 15636 15631 15588 15643 15645
+ 15628 1
+ 448 2332
= 15647 15648
+ 9997 5
+ 15650 1
+ 9997 8
= 15651 15652
all 15653
spec 23 69 1406
spec 15654 70 15655
spec 15649 17 15656
subst 15630 15632 15589 15646 15657
= 15625 3527
refl 15623
law 15660
subst 15659 68 71 1406 15661
subst 15626 15627 15589 15658 15662
mulS 17 8
law 15664
subst 15622 15623 15589 15663 15665
= 15617 353
addS 5 1
law 15668
refl 15587
law 15670
subst 15667 14663 9 15669 15671
subst 15618 15619 15589 15666 15672
intro 15673
gen 15674
mp 15592 15616 15675
gen 15676
gen 15677
mp 75 15586 15678
intro 15679
= 15470 13516
imp 65 15681
all 15682
= 15447 48
ind 65
= 15481 1
subst 2317 48 0 2315 2319
subst 15686 0 48 15687 15451
mp 15684 15685 15688
= 15513 1
= 15510 1
+ 64 5
* 6 17
= 1 15693
spec 62 1 1406
spec 61 5 15695
refl 13516
law 15697
subst 15694 13516 15692 15696 15698
= 15510 42
refl 15508
law 15701
subst 15700 59 64 1406 15702
subst 15691 15692 13516 15699 15703
subst 15690 15508 13516 15704 15516
intro 15705
gen 15706
mp 15683 15689 15707
gen 15708
mp 67 15680 15709
intro 15710
* 6 208
+ 15470 208
= 15712 15713
imp 61 15714
all 15715
+ 15447 0
= 13640 15717
ind 61
= 13644 1
+ 15481 0
= 1 15721
add0 15447
law 15723
refl 15717
law 15725
subst 15722 15717 15447 15724 15726
subst 1411 15447 15717 15727 15486
subst 15720 0 15717 15728 13648
mp 15718 15719 15729
* 183 6
= 15731 1
+ 12207 183
= 15733 1
+ 60 6
+ 69 5
+ 15736 183
= 15737 1
+ 60 5
s 15739
+ 15736 17
s 15741
= 15742 1
+ 15508 1
s 15744
+ 15510 5
s 15746
= 15747 1
+ 15508 208
+ 15510 6
= 15750 14665
refl 15749
law 15752
subst 15751 15508 15470 15519 15753
= 1 15750
addS 15508 1
law 15756
subst 15755 15749 15745 15757 15753
subst 15748 15749 15713 15754 15758
= 15742 208
+ 15736 1
+ 15524 5
= 15761 15762
+ 541 1
+ 15635 5
= 15764 15765
all 15766
spec 29 59 1406
spec 15767 1 15768
spec 15763 5 15769
refl 15740
law 15771
subst 15760 15739 15744 15770 15772
subst 15743 15745 15713 15759 15773
addS 60 5
law 15775
subst 15738 15740 15713 15774 15776
= 15733 14669
subst 15778 58 60 1406 13766
subst 15734 15735 15713 15777 15779
mulS 6 1
law 15781
subst 15732 13764 15713 15780 15782
intro 15783
gen 15784
mp 15716 15730 15785
gen 15786
mp 63 15711 15787
intro 15788
* 51 208
= 15790 208
imp 56 15791
all 15792
= 14321 0
ind 56
mp 15794 15795 14401
* 51 6
= 15797 1
+ 55 51
+ 232 51
= 15800 1
+ 55 0
s 15802
+ 232 0
s 15804
= 15805 1
s 55
= 233 208
refl 15807
law 15809
subst 15808 55 1 1406 15810
= 15805 208
add0 55
law 15813
refl 15803
law 15815
subst 15812 15802 55 15814 15816
subst 15806 15807 208 15811 15817
addS 55 0
law 15819
subst 15801 15803 208 15818 15820
mulS 51 1
law 15822
subst 15798 15799 208 15821 15823
intro 15824
gen 15825
mp 15793 15796 15826
mp 57 15789 15827
intro 15828
= 9378 1
+ 15447 1
+ 15481 5
= 15832 1
= 15832 13
refl 15831
law 15835
subst 15834 15447 0 15451 15836
subst 15833 2 1 15434 15837
mulS 1 0
law 15839
subst 15830 15831 1 15838 15840
gen 15841
mp 54 15829 15842
intro 15843
* 0 208
= 15845 0
imp 49 15846
all 15847
* 0 0
= 15849 0
ind 49
mul0 0
law 15852
mp 15850 15851 15853
* 0 6
= 15855 1
+ 48 0
+ 2316 0
= 15858 1
add0 48
law 15860
subst 15859 48 0 1406 15861
mulS 0 1
law 15863
subst 15856 15857 0 15862 15864
intro 15865
gen 15866
mp 15848 15854 15867
mp 50 15844 15868
intro 15869
= 128 25
imp 15871 4360
= 143 8
= 142 5
imp 15873 15874
all 15875
spec 40 17 1406
spec 15876 5 15877
spec 15872 1 15878
= 150 1
= 14721 1
spec 14 5 11979
subst 15881 13 8 15882 1406
subst 15880 42 8 15883 14757
mp 36 15879 15884
intro 15885
gen 15886
gen 15887
gen 15888
mp 47 15870 15889
intro 15890
+ 17 208
= 15892 14663
imp 15893 37
imp 38 15894
all 15895
= 3054 11983
imp 15897 119
ind 38
subst 15415 11983 1 11987 1406
subst 2256 3054 1 15900 3063
intro 15901
mp 15898 15899 15902
= 14716 9
inj 25 8
law 15905
+ 127 6
= 15907 1
subst 15908 14663 9 15669 1406
= 1 15907
addS 17 1
law 15911
refl 15892
law 15913
subst 15910 15892 14716 15912 15914
subst 14719 15892 9 15909 15915
mp 15904 15906 15916
mp 36 1406 15917
intro 15918
intro 15919
gen 15920
mp 15896 15903 15921
gen 15922
gen 15923
mp 41 15891 15924
intro 15925
+ 127 18
= 15927 1
+ 1200 5
= 15929 1
+ 9336 1
+ 3751 1
= 15932 10072
spec 9284 17 9285
spec 15933 1 15934
= 15929 13
spec 3528 5 3529
refl 19
law 15938
subst 15936 18 9336 15937 15939
subst 15930 15931 31 15935 15940
= 1 15929
+ 1200 1
= 15943 10071
spec 3469 5 3470
spec 15944 1 15945
subst 15942 19 20 15946 15939
subst 15928 19 31 15941 15947
gen 15948
gen 15949
gen 15950
mp 35 15926 15951
intro 15952
+ 17 13
+ 150 17
= 1 15955
spec 3469 1 3470
spec 9283 5 15957
refl 26
law 15959
subst 15956 26 15954 15958 15960
= 15927 128
refl 20
law 15963
subst 15962 8 13 9587 15964
subst 15928 15954 26 15961 15965
subst 15930 20 26 15966 15946
gen 15967
gen 15968
gen 15969
mp 30 15953 15970
intro 15971
+ 18 208
+ 17 14663
= 15973 15974
imp 21 15975
all 15976
+ 8 0
+ 5 11983
= 15978 15979
ind 21
+ 18 0
= 15982 1
= 18 25
refl 11983
law 15985
subst 3055 11983 1 11987 15986
refl 8
law 15988
subst 15984 1 11983 15987 15989
add0 8
law 15991
subst 15983 8 15979 15990 15992
mp 15980 15981 15993
+ 1200 6
= 15995 1
s 19
s 15929
= 15998 1
s 20
s 15927
= 16001 1
+ 17 9
+ 127 15620
= 16004 128
= 1 14677
subst 16006 14663 9 15669 14689
refl 16003
law 16008
subst 16005 9 14663 16007 16009
= 1 16004
addS 17 8
law 16012
subst 16011 16003 16000 16013 16009
subst 16002 16003 15974 16010 16014
= 15998 208
refl 15997
law 16017
subst 16016 19 20 1406 16018
subst 15999 16000 15974 16015 16019
addS 18 1
law 16021
subst 15996 15997 15974 16020 16022
intro 16023
gen 16024
mp 15977 15994 16025
gen 16026
gen 16027
mp 24 15972 16028
intro 16029
= 14663 11930
imp 14 16031
all 16032
= 11983 2
ind 14
+ 0 5
= 1 16036
refl 2
law 16038
subst 16037 2 1 15434 16039
subst 15413 1 2 16040 11987
mp 16034 16035 16041
= 15620 1
s 13
= 1 11933
spec 11 1 1406
spec 10 5 16046
subst 16045 11930 16044 16047 11999
= 15620 208
refl 9
law 16050
subst 16049 8 13 1406 16051
subst 16043 16044 11930 16048 16052
subst 14678 9 11930 16053 15669
intro 16054
gen 16055
mp 16033 16042 16056
gen 16057
mp 16 16030 16058
intro 16059
+ 6 208
s 14663
= 16061 16062
imp 10 16063
all 16064
+ 208 0
= 16066 11984
ind 10
+ 6 0
= 16069 1
subst 14620 1 11983 15987 3714
add0 208
law 16072
subst 16070 208 11984 16071 16073
mp 16067 16068 16074
+ 183 6
= 16076 1
s 7
s 11936
= 16079 1
s 9
s 15620
= 16082 208
refl 16081
law 16084
subst 16083 9 14663 16007 16085
= 16079 208
refl 16078
law 16088
subst 16087 7 9 1406 16089
subst 16080 16081 16062 16086 16090
addS 6 1
law 16092
subst 16077 16078 16062 16091 16093
intro 16094
gen 16095
mp 16065 16075 16096
gen 16097
mp 12 16060 16098
intro 16099
+ 0 208
= 16101 208
imp 3 16102
all 16103
= 14418 0
ind 3
mp 16105 16106 14420
+ 0 6
= 16108 1
s 2
s 16036
= 16111 208
refl 16110
law 16113
subst 16112 2 1 1406 16114
addS 0 1
law 16116
subst 16109 16110 208 16115 16117
intro 16118
gen 16119
mp 16104 16107 16120
mp 4 16100 16121"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 10 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0))) → (n0 = 0)) → (((n0 = 0) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (n1 = 0))) → (n0 = 0)) ∧ ((n0 = 0) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (n1 = 0)))))) :=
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
