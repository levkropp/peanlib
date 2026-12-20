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
+ 4 2
= 132 12
imp 133 8
all 134
imp 135 8
imp 131 136
all 137
all 138"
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
+ 51 1
* 51 5
s 342
= 341 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 0
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
= 169 0
imp 357 89
all 358
imp 359 89
v n7
= 59 361
imp 362 89
all 363
imp 364 89
= 59 112
imp 366 89
all 367
imp 368 89
= 1 51
imp 369 370
imp 365 371
all 372
s 6
+ 374 1
s 168
* 376 112
s 377
= 375 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 6
= 127 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 373 391
imp 373 89
= 7 378
imp 394 89
all 395
imp 396 89
+ 383 5
= 127 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 397 403
imp 404 89
imp 393 405
imp 406 89
imp 392 407
imp 408 89
imp 292 409
imp 360 410
all 411
all 412
+ 246 1
= 414 343
imp 415 89
all 416
imp 417 89
+ 348 112
= 17 419
imp 420 89
all 421
imp 422 89
imp 423 89
imp 418 424
imp 425 89
imp 426 89
imp 413 427
imp 428 89
imp 429 89
imp 356 430
imp 431 89
imp 432 89
all 433
imp 434 89
imp 435 89
all 436
imp 437 89
imp 438 191
all 439
all 440
= 341 6
imp 442 89
all 443
imp 444 89
all 445
= 264 17
imp 447 89
all 448
imp 449 89
imp 450 89
imp 263 451
imp 452 89
imp 453 89
all 454
imp 455 89
all 456
all 457
imp 301 292
all 459
all 460
all 461
all 462
imp 292 89
all 464
imp 465 89
all 466
all 467
all 468
v n6
s 470
= 169 471
imp 472 89
all 473
imp 474 89
v n8
= 59 476
imp 477 89
all 478
imp 479 89
imp 480 371
all 481
imp 482 391
imp 482 89
imp 484 405
imp 485 89
imp 483 486
imp 487 89
imp 292 488
imp 475 489
all 490
all 491
s 223
* 493 5
s 494
= 414 495
imp 496 89
all 497
imp 498 89
* 1 495
+ 500 112
= 17 501
imp 502 89
all 503
imp 504 89
imp 505 89
imp 499 506
imp 507 89
imp 508 89
imp 492 509
imp 510 89
imp 511 89
imp 356 512
imp 513 89
imp 514 89
all 515
imp 516 89
imp 517 89
all 518
imp 519 89
= 169 361
imp 521 89
all 522
imp 523 89
v n9
= 59 525
imp 526 89
all 527
imp 528 89
imp 529 371
all 530
imp 531 391
imp 531 89
imp 533 405
imp 534 89
imp 532 535
imp 536 89
imp 292 537
imp 524 538
all 539
all 540
* 226 5
s 542
= 414 543
imp 544 89
all 545
imp 546 89
* 1 543
+ 548 112
= 17 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
imp 556 89
imp 541 557
imp 558 89
imp 559 89
imp 356 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 565 89
all 566
imp 567 89
= 59 225
imp 569 89
all 570
imp 571 89
= 59 127
imp 573 89
all 574
imp 575 89
imp 576 370
imp 572 577
all 578
imp 579 194
imp 579 89
imp 581 104
imp 582 89
imp 580 583
imp 584 89
imp 585 89
imp 568 586
imp 587 89
imp 588 89
all 589
imp 590 89
imp 520 591
all 592
all 593
all 594
= 224 543
imp 596 89
all 597
imp 598 89
+ 548 127
= 17 600
imp 601 89
all 602
imp 603 89
imp 604 89
imp 599 605
imp 606 89
imp 607 89
imp 541 608
imp 609 89
imp 610 89
imp 356 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 568 104
imp 619 620
all 621
all 622
all 623
all 624
= 59 470
imp 626 89
all 627
imp 628 89
imp 629 371
all 630
imp 631 391
imp 631 89
imp 633 405
imp 634 89
imp 632 635
imp 636 89
imp 292 637
imp 360 638
all 639
all 640
imp 356 89
imp 641 642
imp 643 89
imp 644 89
imp 356 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 650 89
all 651
imp 652 89
all 653
= 341 17
imp 655 89
all 656
imp 657 89
= 341 5
imp 659 89
all 660
imp 661 89
= 341 69
imp 663 89
all 664
imp 665 89
imp 662 666
imp 658 667
all 668
all 669
* 112 1
= 671 17
imp 672 89
all 673
imp 674 89
= 671 69
imp 676 89
all 677
imp 678 89
imp 675 679
all 680
all 681
all 682
imp 173 108
all 684
all 685
= 25 69
imp 687 89
all 688
imp 689 89
imp 662 690
all 691
all 692
= 8 112
imp 694 89
all 695
imp 696 89
= 59 17
imp 698 89
all 699
imp 700 89
imp 697 701
imp 662 702
all 703
imp 121 89
imp 704 705
imp 706 89
imp 707 89
imp 662 708
imp 709 89
imp 710 89
all 711
imp 712 89
all 713
all 714
imp 662 197
all 716
* 5 5
* 5 718
s 719
= 58 720
imp 721 89
all 722
imp 723 89
imp 662 724
all 725
* 112 17
* 727 59
* 148 70
= 728 729
all 730
all 731
all 732
all 733
= 341 127
imp 735 89
all 736
imp 737 89
= 8 127
imp 739 89
all 740
imp 741 89
imp 742 572
imp 662 743
all 744
= 25 112
imp 746 89
all 747
imp 748 89
* 168 225
s 750
* 751 5
* 246 225
s 753
* 754 1
s 755
= 752 756
imp 757 89
all 758
imp 759 89
imp 760 89
all 761
imp 762 89
imp 219 763
imp 749 764
imp 745 765
imp 738 766
all 767
all 768
all 769
all 770
s 70
* 5 772
+ 773 1
* 17 774
s 775
s 69
* 777 772
= 776 778
all 779
all 780
all 781
imp 204 369
imp 662 783
all 784
= 7 112
imp 786 89
all 787
imp 788 89
* 6 127
s 790
* 791 1
* 308 17
s 793
= 792 794
imp 795 89
all 796
imp 797 89
imp 789 798
all 799
imp 800 89
all 801
imp 802 89
imp 785 803
imp 658 804
all 805
all 806
s 251
+ 727 5
* 808 809
+ 17 810
* 1 809
+ 812 17
* 813 246
+ 814 5
= 811 815
all 816
all 817
all 818
all 819
* 308 1
= 821 5
imp 822 89
all 823
imp 824 89
+ 225 5
= 826 314
imp 827 89
all 828
imp 829 89
imp 830 89
imp 312 831
imp 832 89
imp 825 833
imp 321 834
all 835
all 836
all 837
all 838
all 839
= 341 112
imp 841 89
all 842
imp 843 89
imp 697 576
imp 662 845
all 846
= 5 314
imp 848 89
all 849
imp 850 89
imp 851 89
imp 312 852
imp 853 89
= 169 225
imp 855 89
all 856
imp 857 89
* 168 470
s 859
= 7 860
imp 861 89
all 862
imp 863 89
* 1 860
+ 865 5
= 361 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 864 871
imp 872 89
= 112 866
imp 874 89
all 875
imp 876 89
imp 877 89
imp 864 878
imp 879 89
imp 873 880
imp 858 881
all 882
all 883
imp 884 89
imp 854 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 697 890
imp 847 891
imp 844 892
all 893
all 894
all 895
all 896
imp 292 742
all 898
all 899
all 900
all 901
= 128 5
imp 903 89
all 904
imp 905 89
* 168 127
s 907
= 7 908
imp 909 89
all 910
imp 911 89
* 1 908
+ 913 5
= 112 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 912 919
imp 920 89
imp 873 921
imp 858 922
all 923
all 924
imp 925 89
all 926
imp 927 89
imp 906 928
imp 704 929
imp 662 930
all 931
all 932
all 933
all 934
s 231
= 414 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 112
= 17 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
= 169 470
imp 950 89
all 951
imp 952 89
* 168 361
s 954
= 7 955
imp 956 89
all 957
imp 958 89
* 1 955
+ 960 5
= 476 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 959 966
imp 967 89
imp 968 292
imp 953 969
all 970
all 971
imp 972 89
imp 949 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
all 981
all 982
all 983
all 984
* 168 476
s 986
= 7 987
imp 988 89
all 989
imp 990 89
* 1 987
+ 992 5
= 525 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 991 998
imp 999 89
imp 1000 873
imp 858 1001
all 1002
all 1003
= 169 112
imp 1005 89
all 1006
imp 1007 89
= 225 914
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 912 1013
imp 1014 89
imp 1015 873
imp 1008 1016
imp 1004 1017
all 1018
all 1019
all 1020
all 1021
all 1022
all 1023
all 1024
imp 953 489
all 1026
all 1027
imp 949 89
imp 1028 1029
imp 1030 89
imp 1031 89
imp 356 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 576 371
all 1041
imp 1042 89
imp 1043 520
imp 1040 1044
all 1045
all 1046
all 1047
s 246
+ 1049 1
= 1050 495
imp 1051 89
all 1052
imp 1053 89
+ 500 246
= 17 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1054 1060
imp 1061 89
imp 1062 89
imp 492 1063
imp 1064 89
imp 1065 89
imp 356 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1042 1074
imp 1040 1075
all 1076
all 1077
all 1078
imp 1040 89
all 1080
imp 1081 89
all 1082
all 1083
s 361
= 169 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 538
all 1090
all 1091
s 226
* 1093 5
s 1094
= 414 1095
imp 1096 89
all 1097
imp 1098 89
* 1 1095
+ 1100 112
= 17 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1099 1106
imp 1107 89
imp 1108 89
imp 1092 1109
imp 1110 89
imp 1111 89
imp 356 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
= 1 6
imp 579 1121
= 1 5
imp 581 1123
imp 1124 89
imp 1122 1125
imp 1126 89
imp 1120 1127
imp 619 1128
all 1129
all 1130
all 1131
all 1132
+ 476 470
= 169 1134
imp 1135 89
all 1136
imp 1137 89
v n10
= 59 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 371
all 1144
imp 1145 391
imp 1145 89
imp 1147 405
imp 1148 89
imp 1146 1149
imp 1150 89
imp 292 1151
imp 1138 1152
all 1153
all 1154
+ 470 127
s 1156
* 1157 5
s 1158
= 414 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 112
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
imp 356 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
+ 112 17
= 8 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 121 1190
imp 1191 89
imp 1184 1192
all 1193
all 1194
imp 1040 1195
all 1196
all 1197
all 1198
imp 1040 204
all 1200
all 1201
all 1202
imp 953 410
all 1204
all 1205
imp 1206 1029
imp 1207 89
imp 1208 89
imp 356 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 524 489
all 1218
all 1219
imp 1220 557
imp 1221 89
imp 1222 89
imp 356 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 697
imp 953 538
all 1233
all 1234
imp 1235 1029
imp 1236 89
imp 1237 89
imp 356 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 204
all 1247
hyp
spec 1202 5 1249
spec 1248 5 1250
spec 1232 1 1251
mp 1217 1252 1249
intro 1253
gen 1254
gen 1255
intro 1256
= 25 17
imp 1258 89
all 1259
imp 1260 89
imp 108 108
imp 1261 1262
spec 125 1 1249
spec 124 1 1264
spec 1263 5 1265
= 1 1
spec 110 1 1249
spec 109 1 1268
refl 1
law 1270
mp 1267 1269 1271
mp 92 1266 1272
+ 0 17
+ 1274 1
= 1275 17
imp 1276 89
all 1277
imp 1278 89
= 8 1274
imp 1280 89
all 1281
imp 1282 89
+ 0 112
= 25 1284
imp 1285 89
all 1286
imp 1287 89
+ 1284 1
= 1289 5
imp 1290 89
all 1291
imp 1292 89
imp 1293 108
imp 1288 1294
+ 0 5
spec 124 1296 1264
spec 1295 5 1297
imp 1283 89
imp 97 1299
+ 0 470
= 169 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 489
all 1306
all 1307
+ 0 127
s 1309
* 1310 5
s 1311
= 414 1312
imp 1313 89
all 1314
imp 1315 89
* 1 1312
+ 1317 112
= 17 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 1316 1323
imp 1324 89
imp 1325 89
imp 1308 1326
imp 1327 89
imp 1328 89
imp 356 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
+ 0 361
= 169 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 538
all 1343
all 1344
+ 0 225
s 1346
* 1347 5
s 1348
= 414 1349
imp 1350 89
all 1351
imp 1352 89
* 1 1349
+ 1354 112
= 17 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1353 1360
imp 1361 89
imp 1362 89
imp 1345 1363
imp 1364 89
imp 1365 89
imp 356 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
= 8 1284
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 97 1379
imp 1380 89
imp 1374 1381
imp 1305 1152
all 1383
all 1384
imp 1385 1326
imp 1386 89
imp 1387 89
imp 356 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1300 89
imp 1396 1397
all 1398
imp 360 489
all 1400
all 1401
imp 1402 642
imp 1403 89
imp 1404 89
imp 356 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 360 538
all 1414
all 1415
imp 1416 427
imp 1417 89
imp 1418 89
imp 356 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
v n11
= 59 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 371
all 1433
imp 1434 391
imp 1434 89
imp 1436 405
imp 1437 89
imp 1435 1438
imp 1439 89
imp 292 1440
imp 1305 1441
all 1442
all 1443
imp 1444 1326
imp 1445 89
imp 1446 89
imp 356 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 1192
all 1456
all 1457
imp 1427 1458
imp 953 1152
all 1460
all 1461
imp 1462 1029
imp 1463 89
imp 1464 89
imp 356 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
v n12
= 59 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 371
all 1479
imp 1480 391
imp 1480 89
imp 1482 405
imp 1483 89
imp 1481 1484
imp 1485 89
imp 292 1486
imp 1138 1487
all 1488
all 1489
imp 1490 1173
imp 1491 89
imp 1492 89
imp 356 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 1192
all 1502
all 1503
imp 1473 1504
all 1505
spec 1198 17 1249
spec 1506 0 1507
spec 1459 0 1508
spec 653 17 1249
mp 1413 1509 1510
spec 1399 5 1511
spec 1382 1 1512
imp 858 538
all 1514
all 1515
* 246 5
s 1517
= 224 1518
imp 1519 89
all 1520
imp 1521 89
* 1 1518
+ 1523 127
= 17 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
imp 1522 1529
imp 1530 89
imp 1531 89
imp 1516 1532
imp 1533 89
imp 1534 89
imp 356 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
= 1 1274
spec 3 5 1249
refl 1296
law 1546
subst 1544 1296 5 1545 1547
subst 1543 5 1296 1548 1249
mp 1337 1513 1549
mp 1283 1249 1249
intro 1551
intro 1552
mp 1300 1550 1553
intro 1554
dne 1555
mp 1283 1298 1556
= 1296 5
= 1274 1
imp 1559 1293
spec 110 1296 1249
spec 1560 5 1561
mp 1558 1562 1545
mp 1279 1557 1563
mp 204 1273 1564
intro 1565
gen 1566
gen 1567
gen 1568
mp 1203 1257 1569
intro 1570
+ 476 471
= 169 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 1152
all 1577
all 1578
+ 470 223
s 1580
* 1581 5
s 1582
= 414 1583
imp 1584 89
all 1585
imp 1586 89
* 1 1583
+ 1588 112
= 17 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1587 1594
imp 1595 89
imp 1596 89
imp 1579 1597
imp 1598 89
imp 1599 89
imp 356 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
+ 112 168
= 8 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 121 1614
imp 1615 89
imp 1608 1616
all 1617
imp 1194 1618
all 1619
+ 361 0
= 169 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 538
all 1626
all 1627
+ 225 0
s 1629
* 1630 5
s 1631
= 414 1632
imp 1633 89
all 1634
imp 1635 89
* 1 1632
+ 1637 112
= 17 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1636 1643
imp 1644 89
imp 1645 89
imp 1628 1646
imp 1647 89
imp 1648 89
imp 356 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
+ 17 0
= 8 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 108 1663
imp 1664 89
imp 1657 1665
all 1666
ind 1194
= 17 1
imp 1669 121
spec 110 5 1249
spec 1670 1 1671
= 169 476
imp 1673 89
all 1674
imp 1675 89
imp 1676 1152
all 1677
all 1678
+ 226 1
* 471 5
s 1681
= 1680 1682
imp 1683 89
all 1684
imp 1685 89
* 1 1682
+ 1687 225
= 17 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1686 1693
imp 1694 89
imp 1695 89
imp 1679 1696
imp 1697 89
imp 1698 89
imp 356 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
= 414 1682
imp 1708 89
all 1709
imp 1710 89
+ 1687 112
= 17 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1711 1717
imp 1718 89
imp 1719 89
imp 1679 1720
imp 1721 89
imp 1722 89
imp 356 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 1669
imp 1707 1732
= 169 525
imp 1734 89
all 1735
imp 1736 89
imp 1737 1441
all 1738
all 1739
* 1085 5
s 1741
= 224 1742
imp 1743 89
all 1744
imp 1745 89
* 1 1742
+ 1747 127
= 17 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1746 1753
imp 1754 89
imp 1755 89
imp 1740 1756
imp 1757 89
imp 1758 89
imp 356 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
= 414 1742
imp 1768 89
all 1769
imp 1770 89
+ 1747 112
= 17 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1771 1777
imp 1778 89
imp 1779 89
imp 1740 1780
imp 1781 89
imp 1782 89
imp 356 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 104
imp 1767 1792
all 1793
imp 524 1487
all 1795
all 1796
imp 1797 608
imp 1798 89
imp 1799 89
imp 356 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1797 557
imp 1809 89
imp 1810 89
imp 356 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 104
imp 1808 1820
all 1821
all 1822
spec 624 112 1249
spec 1823 17 1824
spec 1794 5 1825
spec 1733 1 1826
mp 619 1827 1249
imp 858 1152
all 1829
all 1830
imp 1831 1532
imp 1832 89
imp 1833 89
imp 356 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
add0 17
law 1843
subst 1842 1658 17 1844 1249
mp 568 1828 1845
mp 104 1672 1846
mp 108 1249 1847
+ 5 0
= 1 1849
spec 109 1849 1268
= 1 1658
add0 5
law 1853
refl 1849
law 1855
subst 1852 1849 5 1854 1856
= 1 17
refl 5
law 1859
subst 1858 5 1 1846 1860
subst 104 5 1849 1857 1861
mp 1850 1851 1862
mp 1662 1848 1863
intro 1864
intro 1865
gen 1866
mp 1667 1668 1867
+ 525 361
= 169 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 1441
all 1874
all 1875
+ 361 225
s 1877
* 1878 5
s 1879
= 414 1880
imp 1881 89
all 1882
imp 1883 89
* 1 1880
+ 1885 112
= 17 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1884 1891
imp 1892 89
imp 1893 89
imp 1876 1894
imp 1895 89
imp 1896 89
imp 356 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 953 1487
all 1908
all 1909
imp 1910 1029
imp 1911 89
imp 1912 89
imp 356 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
spec 1083 127 1249
spec 1924 135 1925
= 128 17
imp 1927 89
all 1928
imp 1929 89
+ 127 246
= 25 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1930 1936
imp 1937 89
+ 127 112
= 8 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 906 1944
imp 1945 89
= 59 1156
imp 1947 89
all 1948
imp 1949 89
imp 1950 370
imp 365 1951
all 1952
imp 1953 89
+ 225 1
= 1955 5
imp 1956 89
all 1957
imp 1958 89
+ 225 223
= 8 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1959 1965
imp 1966 89
imp 1953 194
imp 1954 104
imp 1969 89
imp 1968 1970
s 1869
= 169 1972
imp 1973 89
all 1974
imp 1975 89
imp 1976 1441
all 1977
all 1978
s 1878
* 1980 5
s 1981
= 224 1982
imp 1983 89
all 1984
imp 1985 89
* 1 1982
+ 1987 127
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1986 1993
imp 1994 89
imp 1995 89
imp 1979 1996
imp 1997 89
imp 1998 89
imp 356 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
+ 1139 476
= 169 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 1487
all 2013
all 2014
s 1134
* 2016 5
s 2017
= 224 2018
imp 2019 89
all 2020
imp 2021 89
* 1 2018
+ 2023 127
= 17 2024
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
imp 2022 2029
imp 2030 89
imp 2031 89
imp 2015 2032
imp 2033 89
imp 2034 89
imp 356 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
s 2008
= 169 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 1487
all 2049
all 2050
s 2016
* 2052 5
s 2053
= 414 2054
imp 2055 89
all 2056
imp 2057 89
* 1 2054
+ 2059 112
= 17 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2058 2065
imp 2066 89
imp 2067 89
imp 2051 2068
imp 2069 89
imp 2070 89
imp 356 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
= 59 1877
imp 2080 89
all 2081
imp 2082 89
imp 2083 370
imp 480 2084
all 2085
imp 2086 1121
imp 2086 89
imp 2088 1123
imp 2089 89
imp 2087 2090
imp 2091 89
imp 2079 2092
imp 2043 2093
+ 1428 525
= 169 2095
imp 2096 89
all 2097
imp 2098 89
v n13
= 59 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 371
all 2105
imp 2106 391
imp 2106 89
imp 2108 405
imp 2109 89
imp 2107 2110
imp 2111 89
imp 292 2112
imp 2099 2113
all 2114
all 2115
* 1972 5
s 2117
= 224 2118
imp 2119 89
all 2120
imp 2121 89
* 1 2118
+ 2123 127
= 17 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2122 2129
imp 2130 89
imp 2131 89
imp 2116 2132
imp 2133 89
imp 2134 89
imp 356 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
s 2095
= 169 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 2113
all 2149
all 2150
s 1972
* 2152 5
s 2153
= 414 2154
imp 2155 89
all 2156
imp 2157 89
* 1 2154
+ 2159 112
= 17 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 2158 2165
imp 2166 89
imp 2167 89
imp 2151 2168
imp 2169 89
imp 2170 89
imp 356 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
= 59 1134
imp 2180 89
all 2181
imp 2182 89
imp 2183 370
imp 529 2184
all 2185
imp 2186 1121
imp 2186 89
imp 2188 1123
imp 2189 89
imp 2187 2190
imp 2191 89
imp 2179 2192
imp 2143 2193
all 2194
v n14
= 59 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 371
all 2201
imp 2202 391
imp 2202 89
imp 2204 405
imp 2205 89
imp 2203 2206
imp 2207 89
imp 292 2208
imp 524 2209
all 2210
all 2211
imp 2212 608
imp 2213 89
imp 2214 89
imp 356 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 1089 2209
all 2224
all 2225
imp 2226 1109
imp 2227 89
imp 2228 89
imp 356 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 1143 577
all 2238
imp 2239 1121
imp 2239 89
imp 2241 1123
imp 2242 89
imp 2240 2243
imp 2244 89
imp 2237 2245
imp 2223 2246
all 2247
all 2248
spec 1132 225 1249
spec 2249 133 2250
spec 2195 1 2251
spec 2094 5 2252
mp 1905 2253 1249
imp 858 1487
all 2255
all 2256
= 1680 1518
imp 2258 89
all 2259
imp 2260 89
+ 1523 225
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
imp 2269 89
imp 2257 2270
imp 2271 89
imp 2272 89
imp 356 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
+ 127 168
s 133
+ 225 246
= 2284 1
+ 17 127
+ 51 2286
+ 225 112
s 2288
= 1 2289
= 2289 1
+ 2286 51
+ 112 225
+ 2293 51
= 2294 1
+ 51 127
+ 17 2296
+ 112 341
+ 51 113
= 2298 2299
+ 127 8
+ 5 128
= 2301 2302
all 2303
spec 34 17 1249
spec 2304 51 2305
spec 2300 127 2306
+ 127 51
+ 17 2308
+ 225 51
+ 112 2310
= 2311 113
+ 1 225
= 1955 2313
spec 15 127 1249
spec 2314 51 2315
refl 2309
law 2317
subst 2312 2308 2296 2316 2318
+ 2293 1
+ 112 1955
= 2320 2321
+ 127 5
+ 2323 1
= 2324 2301
all 2325
spec 23 17 1249
spec 2326 127 2327
spec 2322 51 2328
subst 2295 2309 2297 2319 2329
subst 2295 2297 2287 2307 2330
s 2286
= 1 2294
+ 2286 0
s 2334
+ 2293 0
s 2336
= 2337 193
add0 2286
law 2339
refl 2335
law 2341
subst 2338 2334 2286 2340 2342
addS 2286 0
law 2344
subst 2295 2335 2332 2343 2345
refl 2292
law 2347
subst 2333 2292 2332 2346 2348
= 2289 193
spec 2314 17 2315
refl 2283
law 2352
subst 2350 133 2286 2351 2353
subst 2291 2332 2292 2349 2354
subst 2291 2292 2287 2331 2355
subst 2290 2283 2287 2356 2353
+ 51 17
+ 127 2358
+ 51 112
+ 225 2360
= 2361 1
+ 51 133
+ 51 2288
= 2364 341
refl 2363
law 2366
subst 2365 133 2286 2351 2367
+ 225 341
+ 51 1955
= 2369 2370
+ 470 8
+ 470 1
+ 5 2373
= 2372 2374
all 2375
spec 34 127 1249
spec 2376 51 2377
spec 2371 17 2378
subst 2362 2363 2287 2368 2379
= 2284 1955
= 246 1
+ 17 51
+ 1 112
= 113 2384
spec 15 17 1249
spec 2385 51 2386
+ 112 51
= 1 2388
= 2388 1
s 1658
+ 112 0
s 2392
= 2393 193
refl 2391
law 2395
subst 2394 1658 17 1844 2396
addS 17 0
law 2398
subst 2390 2391 168 2397 2399
refl 2383
law 2401
subst 2389 2383 168 2400 2402
subst 2382 2383 2358 2387 2403
refl 2282
law 2405
subst 2381 168 2358 2404 2406
subst 2285 2359 2287 2380 2407
subst 2285 2287 2283 2357 2408
subst 2281 2282 2283 2409 1249
mp 2007 2254 2410
mp 1969 1249 1249
intro 2412
intro 2413
mp 1971 2411 2414
intro 2415
dne 2416
mp 1954 2417 1249
subst 1858 5 1 2418 1860
= 8 1931
imp 2420 89
all 2421
imp 2422 89
mp 906 1249 1249
+ 1939 1
= 2425 1931
imp 2426 89
all 2427
imp 2428 89
+ 225 127
= 25 2430
imp 2431 89
all 2432
imp 2433 89
+ 2430 1
= 2435 5
imp 2436 89
all 2437
imp 2438 89
imp 2439 108
imp 2434 2440
spec 124 1185 1264
spec 2441 1609 2442
mp 1943 2443 1249
= 113 246
imp 2445 89
all 2446
imp 2447 89
= 128 127
imp 2449 89
all 2450
imp 2451 89
= 1955 225
imp 2453 89
all 2454
imp 2455 89
= 2435 826
imp 2457 89
all 2458
imp 2459 89
imp 906 2460
imp 2456 2461
= 2373 470
imp 2463 89
all 2464
imp 2465 89
+ 470 17
+ 2467 1
+ 470 5
= 2468 2469
imp 2470 89
all 2471
imp 2472 89
imp 108 2473
imp 2466 2474
all 2475
+ 361 1
= 2477 112
imp 2478 89
all 2479
imp 2480 89
+ 361 17
+ 2482 1
= 2483 135
imp 2484 89
all 2485
imp 2486 89
imp 108 2487
imp 2481 2488
all 2489
all 2490
spec 144 112 1249
spec 2491 112 2492
spec 2476 17 2493
spec 2462 168 2494
spec 92 112 1249
mp 2452 2495 2496
spec 102 17 1249
mp 2448 2497 2498
mp 2429 2444 2499
mp 2423 2424 2500
intro 2501
subst 1967 1 5 2419 2502
mp 1938 1249 2503
intro 2504
mp 1968 1249 1249
intro 2506
intro 2507
mp 1971 2411 2508
intro 2509
dne 2510
mp 1953 2511 1249
subst 1858 5 193 2512 1860
= 7 1931
imp 2514 89
all 2515
imp 2516 89
= 128 6
imp 2518 89
all 2519
imp 2520 89
= 1955 17
imp 2522 89
all 2523
imp 2524 89
imp 108 1959
imp 2525 2526
= 2373 17
imp 2528 89
all 2529
imp 2530 89
= 2373 5
imp 2532 89
all 2533
imp 2534 89
imp 108 2535
imp 2531 2536
all 2537
spec 125 112 1249
spec 2538 1 2539
spec 2527 193 2540
mp 906 2541 1249
spec 102 1 1249
mp 102 2542 2543
mp 2521 1249 2544
= 7 6
imp 2546 89
all 2547
imp 2548 89
= 169 168
imp 2550 89
all 2551
imp 2552 89
imp 186 186
imp 2553 2554
= 414 17
imp 2556 89
all 2557
imp 2558 89
= 414 5
imp 2560 89
all 2561
imp 2562 89
imp 108 2563
imp 2559 2564
all 2565
spec 125 193 1249
spec 2566 193 2567
spec 2555 1609 2568
= 193 193
= 6 1
imp 2571 186
spec 110 193 1249
spec 2572 193 2573
refl 193
law 2575
mp 2570 2574 2576
mp 2549 2569 2577
s 1939
+ 2579 1
= 2580 1931
imp 2581 89
all 2582
imp 2583 89
= 7 2579
imp 2585 89
all 2586
imp 2587 89
s 2430
= 169 2589
imp 2590 89
all 2591
imp 2592 89
+ 2589 1
= 2594 5
imp 2595 89
all 2596
imp 2597 89
imp 2598 186
imp 2593 2599
s 1185
spec 2566 2601 2567
spec 2600 1609 2602
spec 175 1 1249
spec 174 1185 2604
mp 1943 2605 1249
mp 2588 2603 2606
= 2601 1609
= 2579 1
imp 2609 2598
spec 110 2601 1249
spec 2610 1609 2611
+ 17 112
+ 51 2613
= 1 1931
= 1931 1
+ 112 2358
+ 127 2360
= 2618 1
+ 51 1185
+ 51 1939
= 2621 341
+ 1 127
= 128 2623
spec 15 112 1249
spec 2624 17 2625
refl 2620
law 2627
subst 2622 1185 2613 2626 2628
+ 127 341
+ 51 128
= 2630 2631
+ 225 8
+ 5 1955
= 2633 2634
all 2635
spec 34 112 1249
spec 2636 51 2637
spec 2632 17 2638
subst 2619 2620 2614 2629 2639
= 1931 128
refl 1609
law 2642
subst 2641 168 2358 2404 2643
subst 2616 2617 2614 2640 2644
subst 2615 1609 2614 2645 2643
+ 2613 51
+ 112 127
+ 2648 51
= 2649 1
+ 17 2360
spec 2300 112 2306
+ 17 2388
+ 112 2308
= 2654 113
spec 2624 51 2625
refl 2653
law 2657
subst 2655 2388 2360 2656 2658
+ 2648 1
+ 112 128
= 2660 2661
spec 2326 112 2327
spec 2662 51 2663
subst 2650 2653 2651 2659 2664
subst 2650 2651 2614 2652 2665
s 2613
= 1 2649
+ 2613 0
s 2669
+ 2648 0
s 2671
= 2672 193
add0 2613
law 2674
refl 2670
law 2676
subst 2673 2669 2613 2675 2677
addS 2613 0
law 2679
subst 2650 2670 2667 2678 2680
refl 2647
law 2682
subst 2668 2647 2667 2681 2683
= 2579 193
refl 2601
law 2686
subst 2685 1185 2613 2626 2687
subst 2609 2667 2647 2684 2688
subst 2609 2647 2614 2666 2689
subst 2609 2614 1609 2646 2690
mp 2608 2612 2691
mp 2584 2607 2692
mp 2517 2578 2693
mp 2517 2545 2694
intro 2695
subst 1967 193 5 2513 2696
mp 1938 1249 2697
intro 2698
mp 1954 2505 2699
intro 2700
dne 2701
intro 2702
mp 1943 1249 1249
intro 2704
intro 2705
mp 1945 1249 2706
intro 2707
dne 2708
mp 1943 2703 2709
intro 2710
intro 2424
intro 2712
mp 1945 1249 2713
intro 2714
dne 2715
mp 906 2711 2716
intro 2717
= 414 2018
imp 2719 89
all 2720
imp 2721 89
+ 2023 112
= 17 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2722 2728
imp 2729 89
imp 2730 89
imp 2015 2731
imp 2732 89
imp 2733 89
imp 356 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
= 8 2430
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 1959 2747
imp 2748 89
imp 2742 2749
spec 2750 1 1249
mp 1905 2751 1249
mp 1946 2718 2752
mp 1938 1249 2753
intro 2754
gen 2755
mp 1907 1926 2756
intro 2757
dne 2758
intro 2759
gen 2760
intro 2761
gen 2762
mp 1620 1868 2763
intro 2764
gen 2765
gen 2766
gen 2767
mp 1199 1571 2768
intro 2769
+ 493 1
= 2771 1095
imp 2772 89
all 2773
imp 2774 89
+ 1100 223
= 17 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2775 2781
imp 2782 89
imp 2783 89
imp 1092 2784
imp 2785 89
imp 2786 89
imp 356 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
s 476
= 169 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 1152
all 2801
all 2802
s 471
* 2804 5
s 2805
= 224 2806
imp 2807 89
all 2808
imp 2809 89
* 1 2806
+ 2811 127
= 17 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2810 2817
imp 2818 89
imp 2819 89
imp 2803 2820
imp 2821 89
imp 2822 89
imp 356 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
= 414 2806
imp 2832 89
all 2833
imp 2834 89
+ 2811 112
= 17 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2835 2841
imp 2842 89
imp 2843 89
imp 2803 2844
imp 2845 89
imp 2846 89
imp 356 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 104
imp 2831 2856
s 525
= 169 2858
imp 2859 89
all 2860
imp 2861 89
imp 2862 1441
all 2863
all 2864
s 1085
* 2866 5
s 2867
= 224 2868
imp 2869 89
all 2870
imp 2871 89
* 1 2868
+ 2873 127
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2872 2879
imp 2880 89
imp 2881 89
imp 2865 2882
imp 2883 89
imp 2884 89
imp 356 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
= 414 2868
imp 2894 89
all 2895
imp 2896 89
+ 2873 112
= 17 2898
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
imp 2897 2903
imp 2904 89
imp 2905 89
imp 2865 2906
imp 2907 89
imp 2908 89
imp 356 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 104
imp 2893 2918
all 2919
spec 1823 168 1824
spec 2920 1 2921
spec 2857 6 2922
mp 1120 2923 1249
imp 572 370
imp 629 2925
all 2926
= 1050 2806
imp 2928 89
all 2929
imp 2930 89
+ 2811 246
= 17 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2931 2937
imp 2938 89
imp 2939 89
imp 2803 2940
imp 2941 89
imp 2942 89
imp 356 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2927 2951
imp 1731 2952
imp 953 1441
all 2954
all 2955
imp 2956 1029
imp 2957 89
imp 2958 89
imp 356 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 475 1441
all 2968
all 2969
imp 2970 1063
imp 2971 89
imp 2972 89
imp 356 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 373 2981
imp 2967 2982
all 2983
spec 1078 112 1249
spec 2984 17 2985
spec 2953 5 2986
mp 619 2987 1249
mp 579 2988 1249
mp 2795 2924 2989
intro 2990
mp 1122 1249 2991
= 224 1095
imp 2993 89
all 2994
imp 2995 89
+ 1100 127
= 17 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2996 3002
imp 3003 89
imp 3004 89
imp 1092 3005
imp 3006 89
imp 3007 89
imp 356 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
spec 2857 5 2922
mp 1120 3017 1249
imp 2927 89
imp 3019 2855
imp 1731 3020
imp 2970 509
imp 3022 89
imp 3023 89
imp 356 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 393 3032
imp 2967 3033
all 3034
spec 1047 112 1249
spec 3035 17 3036
spec 3021 5 3037
mp 619 3038 1249
mp 581 3039 1249
mp 3016 3018 3040
intro 3041
mp 1124 2992 3042
intro 3043
intro 3044
intro 3045
gen 3046
gen 3047
gen 3048
gen 3049
mp 1133 2770 3050
intro 3051
imp 520 89
all 3053
imp 3054 89
imp 1082 3055
all 3056
imp 438 89
all 3058
imp 3059 89
ind 1082
spec 3058 0 1249
spec 653 1 1249
mp 653 3062 3063
intro 3064
mp 3060 3061 3065
imp 1120 89
all 3067
imp 3068 89
spec 3067 1 1249
imp 581 1120
imp 568 3071
imp 475 1152
all 3073
all 3074
imp 3075 509
imp 3076 89
imp 3077 89
imp 356 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 633 3086
imp 1473 3087
all 3088
spec 1047 17 1249
spec 3089 5 3090
spec 3072 1 3091
mp 1040 3092 1249
mp 1043 3093 1249
mp 520 3070 3094
intro 3095
mp 3069 1249 3096
intro 3097
spec 3067 193 1249
= 1050 1095
imp 3100 89
all 3101
imp 3102 89
+ 1100 246
= 17 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3103 3109
imp 3110 89
imp 3111 89
imp 1092 3112
imp 3113 89
imp 3114 89
imp 356 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 579 3123
imp 568 3124
imp 3075 1063
imp 3126 89
imp 3127 89
imp 356 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 631 3136
imp 1473 3137
all 3138
spec 1078 17 1249
spec 3139 5 3140
spec 3125 1 3141
mp 1040 3142 1249
mp 1042 3143 1249
mp 1074 3099 3144
intro 3145
mp 3069 1249 3146
intro 3147
mp 1043 3098 3148
intro 3149
dne 3150
mp 3069 1249 3151
intro 3152
gen 3153
mp 1081 1249 3154
intro 3155
dne 3156
intro 3157
gen 3158
mp 3057 3066 3159
gen 3160
mp 1084 3052 3161
intro 3162
+ 1093 1
= 3164 2806
imp 3165 89
all 3166
imp 3167 89
+ 2811 226
= 17 3169
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
imp 3168 3174
imp 3175 89
imp 3176 89
imp 2803 3177
imp 3178 89
imp 3179 89
imp 356 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
= 7 751
imp 3189 89
all 3190
imp 3191 89
* 1 751
+ 3193 5
= 470 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3192 3199
imp 3200 89
imp 3201 292
imp 2800 3202
all 3203
all 3204
imp 3205 89
imp 3176 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 873 292
imp 2862 3214
all 3215
all 3216
imp 3217 89
imp 2905 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
= 525 961
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 959 3231
imp 3232 89
imp 3233 292
imp 953 3234
all 3235
all 3236
imp 3237 89
imp 949 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
all 3246
all 3247
spec 984 5 1249
spec 3248 1 3249
spec 982 246 3250
spec 3226 168 3251
+ 2804 1
= 3253 2868
imp 3254 89
all 3255
imp 3256 89
+ 2873 471
= 17 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
imp 3257 3263
imp 3264 89
imp 3265 89
imp 2865 3266
imp 3267 89
imp 3268 89
imp 356 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
s 1139
= 169 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 1487
all 3283
all 3284
+ 2866 1
s 2796
* 3287 5
s 3288
= 3286 3289
imp 3290 89
all 3291
imp 3292 89
* 1 3289
+ 3294 1085
= 17 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3293 3300
imp 3301 89
imp 3302 89
imp 3285 3303
imp 3304 89
imp 3305 89
imp 356 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 365 370
imp 480 3315
all 3316
imp 3317 3176
imp 3317 89
= 1680 2806
imp 3320 89
all 3321
imp 3322 89
+ 2811 225
= 17 3324
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
imp 3323 3329
imp 3330 89
imp 3319 3331
imp 3332 89
imp 3318 3333
imp 3334 89
= 112 349
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 347 3340
imp 3341 89
= 225 285
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 283 3347
imp 3348 89
= 225 384
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 382 3354
imp 3355 89
imp 1434 3356
= 225 398
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 397 3362
imp 3363 89
imp 1436 3364
imp 3365 89
imp 3357 3366
imp 3367 89
imp 3349 3368
imp 2862 3369
all 3370
all 3371
= 112 3258
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3257 3377
imp 3378 89
imp 3379 89
imp 3372 3380
imp 3381 89
imp 3382 89
imp 3342 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
spec 3312 5 1249
spec 3386 1 1249
* 51 112
s 3391
= 341 3392
imp 3393 89
all 3394
imp 3395 89
* 1 3392
+ 3397 0
= 127 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3396 3403
imp 3404 89
= 341 471
imp 3406 89
all 3407
imp 3408 89
= 341 1085
imp 3410 89
all 3411
imp 3412 89
* 51 127
s 3414
= 7 3415
imp 3416 89
all 3417
imp 3418 89
* 1 3415
+ 3420 5
= 225 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3419 3426
imp 3427 89
* 51 17
s 3429
= 7 3430
imp 3431 89
all 3432
imp 3433 89
* 1 3430
+ 3435 5
= 112 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3434 3441
imp 3442 89
imp 3428 3443
imp 3413 3444
spec 3204 0 1249
spec 3445 0 3446
spec 445 225 1249
mp 3409 3447 3448
mp 3405 3449 1249
mp 356 1249 3450
= 5 361
imp 3452 89
* 376 225
s 3454
= 375 3455
imp 3456 89
all 3457
imp 3458 89
* 1 3455
+ 3460 6
= 470 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 3459 3466
imp 3467 89
+ 376 1
= 3469 2796
imp 3470 89
all 3471
imp 3472 89
= 1050 2858
imp 3474 89
all 3475
imp 3476 89
* 1049 470
s 3478
= 7 3479
imp 3480 89
all 3481
imp 3482 89
* 1 3479
+ 3484 5
= 361 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 3483 3490
imp 3491 89
* 1049 127
s 3493
= 7 3494
imp 3495 89
all 3496
imp 3497 89
* 1 3494
+ 3499 5
= 225 3500
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 3498 3505
imp 3506 89
imp 3492 3507
imp 3477 3508
imp 968 3201
imp 3282 3510
all 3511
spec 3512 6 1249
spec 3509 193 3513
= 1050 6
imp 3515 89
all 3516
imp 3517 89
imp 2563 3518
spec 175 6 1249
spec 3519 361 3520
mp 1676 3521 1249
mp 3473 3514 3522
imp 1145 3468
= 7 3455
imp 3525 89
all 3526
imp 3527 89
+ 3460 5
= 470 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3528 3534
imp 3535 89
imp 1147 3536
imp 3537 89
imp 3524 3538
= 414 525
imp 3540 89
all 3541
imp 3542 89
* 246 470
s 3544
= 7 3545
imp 3546 89
all 3547
imp 3548 89
* 1 3545
+ 3550 5
= 361 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3549 3556
imp 3557 89
imp 1432 577
all 3559
= 375 3479
imp 3561 89
all 3562
imp 3563 89
+ 3484 6
= 361 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3564 3570
imp 3571 89
imp 3560 3572
imp 3560 89
imp 3574 3492
imp 3575 89
imp 3573 3576
imp 3577 89
imp 3558 3578
imp 3543 3579
= 169 1139
imp 3581 89
all 3582
imp 3583 89
* 376 361
s 3585
= 375 3586
imp 3587 89
all 3588
imp 3589 89
* 1 3586
+ 3591 6
= 476 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3590 3597
imp 3598 89
imp 1480 3599
= 7 3586
imp 3601 89
all 3602
imp 3603 89
+ 3591 5
= 476 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3604 3610
imp 3611 89
imp 1482 3612
imp 3613 89
imp 3600 3614
imp 3615 89
imp 968 3616
imp 3584 3617
all 3618
spec 3619 5 1249
spec 3580 1 3620
mp 1676 3621 1249
all 3512
s 1428
= 169 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 1001
all 3629
all 3630
= 414 2858
imp 3632 89
all 3633
imp 3634 89
imp 333 3558
imp 3635 3636
imp 3631 3637
s 1474
= 169 3639
imp 3640 89
all 3641
imp 3642 89
* 168 525
s 3644
= 7 3645
imp 3646 89
all 3647
imp 3648 89
* 1 3645
+ 3650 5
= 1139 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3649 3656
imp 3657 89
imp 3658 968
imp 3643 3659
all 3660
all 3661
imp 3201 968
imp 3282 3663
imp 3662 3664
all 3665
* 168 1139
s 3667
= 7 3668
imp 3669 89
all 3670
imp 3671 89
* 1 3668
+ 3673 5
= 1428 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3672 3679
imp 3680 89
imp 3681 1000
imp 858 3682
all 3683
all 3684
imp 873 1000
imp 1008 3686
imp 3685 3687
all 3688
all 3689
* 168 1428
s 3691
= 7 3692
imp 3693 89
all 3694
imp 3695 89
* 1 3692
+ 3697 5
= 1474 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3696 3703
imp 3704 89
= 1139 866
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 864 3710
imp 3711 89
imp 3705 3712
imp 858 3713
all 3714
all 3715
= 476 914
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 912 3721
imp 3722 89
imp 3723 3658
imp 1008 3724
imp 3716 3725
all 3726
all 3727
all 3728
* 168 1474
s 3730
= 7 3731
imp 3732 89
all 3733
imp 3734 89
* 1 3731
+ 3736 5
= 2100 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
imp 3735 3742
imp 3743 89
imp 3744 873
imp 858 3745
all 3746
all 3747
imp 1015 3681
imp 1008 3749
imp 3748 3750
all 3751
all 3752
all 3753
all 3754
= 2196 993
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 991 3760
imp 3761 89
imp 3762 873
imp 858 3763
all 3764
all 3765
= 1474 866
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 864 3771
imp 3772 89
imp 1015 3773
imp 1008 3774
imp 3766 3775
all 3776
all 3777
all 3778
all 3779
all 3780
spec 1024 225 1249
spec 3781 127 3782
spec 3755 112 3783
spec 3729 17 3784
spec 3690 1085 3785
spec 3666 5 3786
spec 3638 1 3787
mp 3623 3788 1249
mp 2800 3789 1249
mp 292 3790 1249
mp 3201 3622 3791
mp 3524 1249 1249
intro 3793
intro 3794
mp 3539 3792 3795
intro 3796
dne 3797
mp 1145 3798 1249
mp 3468 3523 3799
intro 3800
mp 1146 1249 3801
spec 3509 1 3513
mp 3473 3803 3522
mp 3537 1249 1249
intro 3805
intro 3806
mp 3539 3792 3807
intro 3808
dne 3809
mp 1147 3810 1249
mp 3536 3804 3811
intro 3812
mp 1148 3802 3813
intro 3814
intro 3815
= 25 476
imp 3817 89
all 3818
imp 3819 89
imp 1669 89
imp 3821 2563
imp 121 3822
spec 210 5 1249
spec 3823 361 3824
= 414 6
imp 3826 89
all 3827
imp 3828 89
imp 3829 121
spec 685 5 1249
spec 3830 361 3831
mp 2800 3832 1249
mp 3820 3825 3833
mp 3453 3834 1249
mp 1676 3816 3835
mp 1151 1249 3836
intro 3837
imp 701 370
imp 1432 3839
all 3840
* 374 127
s 3842
= 3469 3843
imp 3844 89
all 3845
imp 3846 89
* 1 3843
+ 3848 168
= 225 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3847 3854
imp 3855 89
imp 3841 3856
imp 3841 89
= 169 3843
imp 3859 89
all 3860
imp 3861 89
+ 3848 17
= 225 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3862 3868
imp 3869 89
imp 3858 3870
imp 3871 89
imp 3857 3872
imp 3873 89
subst 1858 5 361 1249 1860
imp 1143 370
imp 1432 3876
all 3877
s 2858
* 3879 127
s 3880
= 375 3881
imp 3882 89
all 3883
imp 3884 89
* 1 3881
+ 3886 6
= 225 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3885 3892
imp 3893 89
imp 3878 3894
imp 3878 89
= 7 3881
imp 3897 89
all 3898
imp 3899 89
+ 3886 5
= 225 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3900 3906
imp 3907 89
imp 3896 3908
imp 3909 89
imp 3895 3910
imp 3911 89
* 2796 112
s 3913
= 7 3914
imp 3915 89
all 3916
imp 3917 89
* 1 3914
+ 3919 5
= 127 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 3918 3925
imp 3926 89
+ 1085 1
= 3928 3914
imp 3929 89
all 3930
imp 3931 89
+ 3919 361
= 127 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3932 3938
imp 3939 89
+ 2796 1
* 2858 127
s 3942
= 3941 3943
imp 3944 89
all 3945
imp 3946 89
* 1 3943
+ 3948 476
= 225 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 3947 3954
imp 3955 89
= 7 3943
imp 3957 89
all 3958
imp 3959 89
+ 3948 5
= 225 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
imp 3960 3966
imp 3967 89
= 361 1
imp 3968 3969
imp 3956 3970
* 3278 225
s 3972
= 169 3973
imp 3974 89
all 3975
imp 3976 89
* 1 3973
+ 3978 17
= 470 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
imp 3977 3984
imp 3985 89
= 7 3973
imp 3987 89
all 3988
imp 3989 89
+ 3978 5
= 470 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3990 3996
imp 3997 89
imp 3998 104
imp 3986 3999
all 4000
= 169 3545
imp 4002 89
all 4003
imp 4004 89
+ 3550 17
= 361 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4005 4011
imp 4012 89
imp 3558 104
imp 4013 4014
all 4015
all 4016
= 476 314
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 312 4022
imp 4023 89
= 476 326
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 325 4029
imp 4030 89
imp 4031 104
imp 4024 4032
all 4033
all 4034
all 4035
spec 339 112 1249
spec 4036 17 4037
spec 4017 361 4038
spec 4001 470 4039
spec 3971 1 4040
* 2796 225
s 4042
= 3928 4043
imp 4044 89
all 4045
imp 4046 89
* 1 4043
+ 4048 361
= 470 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 4047 4054
imp 4055 89
= 3941 2796
imp 4057 89
all 4058
imp 4059 89
+ 2858 1
= 4061 2858
imp 4062 89
all 4063
imp 4064 89
* 2858 470
s 4066
= 7 4067
imp 4068 89
all 4069
imp 4070 89
* 1 4067
+ 4072 5
= 361 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4071 4078
imp 4079 89
imp 4080 3968
imp 4065 4081
spec 3512 361 1249
spec 4082 470 4083
spec 92 1085 1249
mp 4060 4084 4085
mp 4056 4086 1249
mp 3940 4041 4087
= 169 791
imp 4089 89
all 4090
imp 4091 89
* 1 791
+ 4093 17
= 225 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4092 4099
imp 4100 89
subst 4101 5 361 1249 1249
mp 3927 4088 4102
subst 3912 470 1 4103 1249
subst 3874 361 5 3875 4104
mp 1151 1249 4105
intro 4106
mp 3453 3838 4107
intro 4108
dne 4109
intro 4110
intro 4111
gen 4112
gen 4113
mp 2803 1249 4114
mp 3176 4115 1249
intro 4116
mp 3179 3451 4117
intro 4118
mp 3182 3390 4119
intro 4120
mp 3388 3389 4121
intro 4122
intro 4123
intro 1249
mp 3318 1249 4125
mp 3317 1249 1249
intro 4127
dne 4128
intro 4129
mp 3332 4126 4130
intro 4131
mp 3335 4124 4132
intro 4133
mp 3205 1249 1249
intro 4135
intro 4136
mp 3207 1249 4137
intro 4138
dne 4139
mp 3205 4134 4140
intro 4141
mp 3176 1249 1249
intro 4143
intro 4144
mp 3207 1249 4145
intro 4146
dne 4147
mp 3176 4142 4148
intro 4149
mp 3208 4150 1249
mp 3314 1249 4151
intro 4152
gen 4153
mp 3210 1249 4154
intro 4155
dne 4156
mp 3277 1249 4157
intro 4158
gen 4159
mp 3213 3252 4160
intro 4161
dne 4162
intro 4163
mp 949 1249 1249
intro 4165
intro 4166
mp 1030 1249 4167
intro 4168
dne 4169
mp 949 4164 4170
intro 4171
mp 1028 1249 1249
intro 4173
intro 4174
mp 1030 1249 4175
intro 4176
dne 4177
mp 1028 4172 4178
intro 4179
mp 1031 1249 1249
intro 4181
intro 4182
mp 1033 1249 4183
intro 4184
dne 4185
mp 1031 4180 4186
intro 4187
mp 356 1249 1249
intro 4189
intro 4190
mp 1033 1249 4191
intro 4192
dne 4193
mp 356 4188 4194
intro 4195
mp 1034 4196 1249
mp 3188 1249 4197
intro 4198
gen 4199
mp 1036 1249 4200
intro 4201
dne 4202
mp 2795 1249 4203
intro 4204
gen 4205
mp 1039 1249 4206
intro 4207
dne 4208
intro 4209
intro 4210
gen 4211
gen 4212
gen 4213
mp 1079 3163 4214
intro 4215
imp 3331 89
imp 2803 4217
imp 4218 89
imp 4219 89
imp 356 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 3331 3206
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
spec 3226 17 3251
+ 471 1
= 4237 2868
imp 4238 89
all 4239
imp 4240 89
+ 2873 470
= 17 4242
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
imp 4241 4247
imp 4248 89
imp 4249 89
imp 2865 4250
imp 4251 89
imp 4252 89
imp 356 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
= 3928 3289
imp 4262 89
all 4263
imp 4264 89
+ 3294 361
= 17 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4265 4271
imp 4272 89
imp 4273 89
imp 3285 4274
imp 4275 89
imp 4276 89
imp 356 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
= 112 4242
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4241 4290
imp 4291 89
imp 4292 89
imp 3372 4293
imp 4294 89
imp 4295 89
imp 3342 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
spec 4283 5 1249
spec 4299 1 1249
mp 3331 4115 1249
intro 4304
mp 4219 3451 4305
intro 4306
mp 4222 4303 4307
intro 4308
mp 4301 4302 4309
intro 4310
intro 4311
mp 3318 1249 4130
mp 3332 4313 4125
intro 4314
mp 3335 4312 4315
intro 4316
mp 4229 1249 4137
intro 4318
dne 4319
mp 3205 4317 4320
intro 4321
mp 3331 1249 1249
intro 4323
intro 4324
mp 4229 1249 4325
intro 4326
dne 4327
mp 3331 4322 4328
intro 4329
mp 4230 4330 1249
mp 4285 1249 4331
intro 4332
gen 4333
mp 4232 1249 4334
intro 4335
dne 4336
mp 4261 1249 4337
intro 4338
gen 4339
mp 4235 4236 4340
intro 4341
dne 4342
intro 4343
mp 949 4344 4170
intro 4345
mp 1028 4346 4178
intro 4347
mp 1031 4348 4186
intro 4349
mp 356 4350 4194
intro 4351
mp 1034 4352 1249
mp 4228 1249 4353
intro 4354
gen 4355
mp 1036 1249 4356
intro 4357
dne 4358
mp 3016 1249 4359
intro 4360
gen 4361
mp 1039 1249 4362
intro 4363
dne 4364
intro 4365
intro 4366
gen 4367
gen 4368
gen 4369
mp 1048 4216 4370
intro 4371
* 246 361
s 4373
= 7 4374
imp 4375 89
all 4376
imp 4377 89
* 1 4374
+ 4379 5
= 476 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4378 4385
imp 4386 89
imp 4387 89
all 4388
imp 1000 89
all 4390
imp 4391 89
= 1139 285
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 283 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
all 4402
spec 468 470 1249
spec 4403 225 4404
spec 4392 5 4405
= 169 4374
imp 4407 89
all 4408
imp 4409 89
+ 4379 17
= 476 4411
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 4410 4416
imp 4417 89
* 223 476
s 4419
= 7 4420
imp 4421 89
all 4422
imp 4423 89
* 1 4420
+ 4425 5
= 525 4426
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
imp 4424 4431
imp 4432 89
= 169 754
imp 4434 89
all 4435
imp 4436 89
* 1 754
+ 4438 17
= 470 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 4437 4444
imp 4445 89
= 7 754
imp 4447 89
all 4448
imp 4449 89
+ 4438 5
= 470 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4450 4456
imp 4457 89
* 223 470
s 4459
= 169 4460
imp 4461 89
all 4462
imp 4463 89
* 1 4460
+ 4465 17
= 361 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4464 4471
imp 4472 89
= 7 4460
imp 4474 89
all 4475
imp 4476 89
+ 4465 5
= 361 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4477 4483
imp 4484 89
imp 4485 104
imp 4473 4486
* 226 361
s 4488
= 169 4489
imp 4490 89
all 4491
imp 4492 89
* 1 4489
+ 4494 17
= 476 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4493 4500
imp 4501 89
= 7 4489
imp 4503 89
all 4504
imp 4505 89
+ 4494 5
= 476 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4506 4512
imp 4513 89
imp 4514 104
imp 4502 4515
all 4516
* 246 476
s 4518
= 169 4519
imp 4520 89
all 4521
imp 4522 89
* 1 4519
+ 4524 17
= 525 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4523 4530
imp 4531 89
= 7 4519
imp 4533 89
all 4534
imp 4535 89
+ 4524 5
= 525 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
imp 4536 4542
imp 4543 89
imp 4544 104
imp 4532 4545
all 4546
all 4547
= 1139 314
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 312 4553
imp 4554 89
= 1139 326
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 325 4560
imp 4561 89
imp 4562 104
imp 4555 4563
all 4564
all 4565
all 4566
spec 339 225 1249
spec 4567 127 4568
spec 4548 17 4569
spec 4517 1 4570
spec 4487 5 4571
= 414 127
imp 4573 89
all 4574
imp 4575 89
= 224 225
imp 4577 89
all 4578
imp 4579 89
imp 4433 4485
imp 4580 4581
imp 953 3659
all 4583
spec 4584 17 1249
spec 4582 1 4585
mp 4576 4586 1249
mp 4387 4587 1249
mp 4458 4572 4588
mp 4446 4589 1249
subst 4433 1 5 4590 1249
mp 4418 1249 4591
intro 4592
gen 4593
mp 4389 4406 4594
intro 4595
dne 4596
intro 4597
intro 4598
intro 4599
gen 4600
gen 4601
gen 4602
gen 4603
gen 4604
gen 4605
gen 4606
mp 1025 4372 4607
intro 4608
imp 742 701
imp 662 4610
all 4611
+ 225 17
+ 4613 1
= 4614 5
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4612 4619
imp 4620 89
imp 4621 89
imp 662 4622
imp 4623 89
imp 4624 89
all 4625
+ 470 112
+ 4627 1
= 4628 5
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 704 4633
imp 4634 89
imp 4635 89
imp 662 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
spec 714 113 1249
spec 4641 5 4642
imp 1000 292
imp 524 4644
all 4645
all 4646
imp 4647 89
imp 607 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 968 921
imp 953 4657
all 4658
all 4659
imp 4660 89
all 4661
= 8 225
imp 4663 89
all 4664
imp 4665 89
imp 4666 701
imp 662 4667
all 4668
imp 1000 921
imp 524 4670
all 4671
all 4672
imp 4673 89
all 4674
imp 4675 89
imp 2535 4676
imp 4669 4677
imp 662 4678
= 2477 5
imp 4680 89
all 4681
imp 4682 89
imp 3658 921
imp 858 4684
all 4685
all 4686
imp 4687 89
all 4688
imp 4689 89
imp 4683 4690
imp 704 4691
imp 662 4692
all 4693
+ 476 1
= 4695 5
imp 4696 89
all 4697
imp 4698 89
= 1428 866
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 864 4704
imp 4705 89
imp 4706 921
imp 858 4707
all 4708
all 4709
imp 4710 89
all 4711
imp 4712 89
imp 4699 4713
imp 704 4714
imp 662 4715
all 4716
all 4717
spec 934 127 1249
spec 4718 112 4719
spec 4694 17 4720
spec 4679 1 4721
mp 662 4722 1249
mp 4612 4723 1249
= 1955 4613
imp 4725 89
all 4726
imp 4727 89
= 2373 4627
imp 4729 89
all 4730
imp 4731 89
imp 4632 2535
imp 4732 4733
= 2477 17
imp 4735 89
all 4736
imp 4737 89
imp 108 4683
imp 4738 4739
all 4740
spec 125 127 1249
spec 4741 2323 4742
spec 4734 1 4743
= 2323 2323
spec 4726 5 1249
refl 2323
law 4747
mp 4745 4746 4748
intro 4749
mp 4728 4744 4750
mp 4618 4751 1249
mp 1959 4724 4752
imp 3658 292
imp 1676 4754
all 4755
all 4756
imp 4757 89
imp 1695 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
* 226 112
s 4767
= 224 4768
imp 4769 89
all 4770
imp 4771 89
* 1 4768
+ 4773 127
= 5 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4772 4779
imp 4780 89
= 127 3194
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 3192 4786
imp 4787 89
= 112 3194
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 3192 4793
imp 4794 89
imp 4788 4795
imp 524 4796
all 4797
all 4798
imp 4799 89
imp 4781 4800
imp 4801 89
imp 4802 89
all 4803
imp 4666 369
imp 662 4805
all 4806
= 8 470
imp 4808 89
all 4809
imp 4810 89
imp 4811 576
imp 662 4812
all 4813
* 471 127
s 4815
= 169 4816
imp 4817 89
all 4818
imp 4819 89
* 1 4816
+ 4821 17
= 5 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4820 4827
imp 4828 89
= 225 866
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 864 4834
imp 4835 89
imp 4836 880
imp 1676 4837
all 4838
all 4839
imp 4840 89
imp 4829 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 697 4846
imp 4814 4847
imp 844 4848
imp 697 572
imp 662 4850
all 4851
= 5 4439
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 4437 4857
imp 4858 89
= 470 961
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 959 4864
imp 4865 89
= 112 961
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 959 4871
imp 4872 89
imp 4866 4873
imp 858 4874
all 4875
all 4876
imp 4877 89
imp 4859 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 742 4883
imp 4852 4884
imp 738 4885
all 4886
spec 896 1 1249
spec 895 5 4888
spec 4887 112 4889
spec 4849 17 4890
mp 658 4891 1249
mp 4807 4892 1249
= 4628 17
imp 4894 89
all 4895
imp 4896 89
= 113 4627
imp 4898 89
all 4899
imp 4900 89
+ 361 127
= 128 4902
imp 4903 89
all 4904
imp 4905 89
+ 4902 1
= 4907 5
imp 4908 89
all 4909
imp 4910 89
imp 4911 906
imp 4906 4912
all 2527
spec 125 17 1249
spec 4914 4613 4915
spec 4913 5 4916
+ 17 225
= 4918 4613
spec 4899 225 1249
spec 2385 225 2386
mp 4919 4920 4921
intro 4922
mp 4901 4917 4923
mp 4897 4924 1249
mp 117 4893 4925
= 4237 1742
imp 4927 89
all 4928
imp 4929 89
+ 1747 470
= 17 4931
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 4930 4936
imp 4937 89
imp 3681 292
imp 1737 4939
all 4940
all 4941
imp 4942 89
imp 4938 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
spec 4949 1 1249
imp 1000 4795
imp 524 4953
all 4954
all 4955
imp 4956 89
imp 4781 4957
imp 4958 89
spec 4761 17 1249
mp 4781 1249 1249
= 414 476
imp 4962 89
all 4963
imp 4964 89
= 225 3551
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 3549 4970
imp 4971 89
= 127 3551
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 3549 4977
imp 4978 89
imp 4972 4979
imp 4965 4980
= 225 961
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 959 4986
imp 4987 89
imp 4866 4988
imp 1737 4989
all 4990
spec 4991 5 1249
spec 4981 1 4992
mp 524 4993 1249
* 246 525
s 4995
= 7 4996
imp 4997 89
all 4998
imp 4999 89
* 1 4996
+ 5001 5
= 1139 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 5000 5007
imp 5008 89
imp 5009 4972
imp 4965 5010
imp 3681 4866
imp 1737 5012
all 5013
spec 5014 5 1249
spec 5011 1 5015
mp 524 5016 1249
mp 1000 5017 1249
mp 4788 4994 5018
intro 5019
intro 5020
gen 5021
gen 5022
mp 4956 4961 5023
intro 5024
mp 4959 4960 5025
intro 5026
mp 4763 4952 5027
intro 5028
intro 5029
mp 4799 1249 1249
intro 5031
intro 5032
mp 4801 1249 5033
intro 5034
dne 5035
mp 4799 5030 5036
intro 5037
intro 4961
intro 5039
mp 4801 1249 5040
intro 5041
dne 5042
mp 4781 5038 5043
intro 5044
mp 4802 5045 1249
mp 4951 1249 5046
intro 5047
gen 5048
mp 4804 4926 5049
intro 5050
dne 5051
mp 4766 1249 5052
intro 5053
gen 5054
mp 4662 4753 5055
intro 5056
dne 5057
intro 5058
mp 4618 1249 1249
intro 5060
intro 5061
mp 4620 1249 5062
intro 5063
dne 5064
mp 4618 5059 5065
intro 5066
mp 4612 1249 1249
intro 5068
intro 5069
mp 4620 1249 5070
intro 5071
dne 5072
mp 4612 5067 5073
intro 5074
mp 4621 1249 1249
intro 5076
intro 5077
mp 4623 1249 5078
intro 5079
dne 5080
mp 4621 5075 5081
intro 5082
mp 662 1249 1249
intro 5084
intro 5085
mp 4623 1249 5086
intro 5087
dne 5088
mp 662 5083 5089
intro 5090
mp 4624 5091 1249
mp 4656 1249 5092
intro 5093
gen 5094
mp 4626 4643 5095
intro 5096
dne 5097
gen 5098
gen 5099
gen 5100
gen 5101
mp 985 4609 5102
intro 5103
= 169 127
imp 5105 89
all 5106
imp 5107 89
imp 968 4795
imp 5108 5109
all 5110
all 5111
imp 5112 89
all 5113
imp 5114 89
imp 697 5115
all 5116
spec 5116 5 1249
spec 92 5 1249
mp 1261 5118 5119
intro 5120
= 169 223
imp 5122 89
all 5123
imp 5124 89
imp 5125 5109
all 5126
all 5127
imp 5128 89
all 5129
imp 5130 89
imp 789 5131
imp 5116 5132
all 5133
= 2 17
imp 5135 89
all 5136
imp 5137 89
imp 360 922
all 5139
all 5140
imp 5141 89
all 5142
imp 5143 89
imp 5138 5144
ind 5116
= 0 285
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 283 5151
imp 5152 89
imp 3201 5153
imp 360 5154
all 5155
all 5156
spec 5142 0 1249
= 169 17
imp 5159 89
all 5160
imp 5161 89
spec 181 5 1249
= 414 0
imp 5164 89
all 5165
imp 5166 89
imp 97 2563
imp 5167 5168
= 224 17
imp 5170 89
all 5171
imp 5172 89
= 224 5
imp 5174 89
all 5175
imp 5176 89
imp 108 5177
imp 5173 5178
all 5179
spec 125 6 1249
spec 5180 0 5181
spec 5169 5 5182
mp 360 5183 1249
spec 97 5 1249
mp 5138 5184 5185
mp 5162 5163 5186
intro 5187
dne 5188
intro 5189
intro 5190
gen 5191
gen 5192
mp 5157 5158 5193
intro 5194
intro 5195
mp 5145 5146 5196
mp 697 1249 1249
= 169 226
imp 5199 89
all 5200
imp 5201 89
imp 1000 880
imp 5202 5203
all 5204
all 5205
imp 5206 89
all 5207
imp 5208 89
imp 3558 89
all 5210
imp 968 89
all 5212
imp 5213 89
= 525 285
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 283 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
all 5224
spec 468 225 1249
spec 5225 127 5226
spec 5214 5 5227
imp 3658 4873
imp 475 5229
all 5230
all 5231
imp 5232 89
all 5233
imp 5234 89
* 223 225
s 5236
= 169 5237
imp 5238 89
all 5239
imp 5240 89
* 1 5237
+ 5242 17
= 5 5243
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 5241 5248
imp 5249 89
imp 4988 4873
imp 953 5251
all 5252
all 5253
imp 5254 89
imp 5250 5255
imp 5256 89
imp 5257 89
all 5258
= 341 225
imp 5260 89
all 5261
imp 5262 89
imp 4666 629
imp 662 5264
all 5265
* 226 470
s 5267
= 169 5268
imp 5269 89
all 5270
imp 5271 89
* 1 5268
+ 5273 17
= 5 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5272 5279
imp 5280 89
= 470 993
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 991 5286
imp 5287 89
= 112 993
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 991 5293
imp 5294 89
imp 5288 5295
imp 524 5296
all 5297
all 5298
imp 5299 89
imp 5281 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 4666 5305
imp 5266 5306
imp 5263 5307
= 341 470
imp 5309 89
all 5310
imp 5311 89
imp 697 365
imp 662 5313
all 5314
= 5 4411
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 4410 5320
imp 5321 89
= 361 3651
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 3649 5327
imp 5328 89
= 112 3651
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 3649 5334
imp 5335 89
imp 5329 5336
imp 858 5337
all 5338
all 5339
imp 5340 89
imp 5322 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 4811 5346
imp 5315 5347
imp 5312 5348
all 5349
= 476 866
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 864 5355
imp 5356 89
imp 5357 880
imp 858 5358
all 5359
all 5360
imp 5361 89
imp 854 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 697 5367
imp 847 5368
imp 844 5369
all 5370
all 5371
spec 896 5 1249
spec 5372 112 5373
spec 5350 17 5374
spec 5308 1 5375
mp 738 5376 1249
= 8 361
imp 5378 89
all 5379
imp 5380 89
imp 5381 629
imp 662 5382
spec 5383 1 1249
mp 662 5384 1249
= 128 470
imp 5386 89
all 5387
imp 5388 89
= 25 225
imp 5390 89
all 5391
imp 5392 89
imp 1959 108
imp 5393 5394
spec 124 112 1264
spec 5395 225 5396
mp 742 5397 1249
mp 5389 5398 1249
mp 4811 5385 5399
intro 5400
intro 5401
gen 5402
mp 745 5377 5403
= 2477 127
imp 5405 89
all 5406
imp 5407 89
imp 4699 108
imp 3820 5409
spec 124 470 1264
spec 5410 112 5411
* 223 361
s 5413
= 7 5414
imp 5415 89
all 5416
imp 5417 89
* 1 5414
+ 5419 5
= 476 5420
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 5418 5425
imp 5426 89
= 8 476
imp 5428 89
all 5429
imp 5430 89
imp 5427 5431
= 8 525
imp 5433 89
all 5434
imp 5435 89
imp 1000 5436
all 5437
= 8 1139
imp 5439 89
all 5440
imp 5441 89
imp 4399 5442
all 5443
all 5444
spec 901 470 1249
spec 5445 225 5446
spec 5438 17 5447
spec 5432 1 5448
mp 3558 5449 1249
mp 5381 5412 5450
mp 5408 5451 1249
mp 742 5404 5452
imp 3681 5295
imp 1089 5454
all 5455
all 5456
imp 5457 89
all 5458
imp 5459 89
spec 5458 1 1249
= 5 225
imp 5462 89
= 414 361
imp 5464 89
all 5465
imp 5466 89
= 470 4537
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 4536 5472
imp 5473 89
= 127 4537
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 4536 5479
imp 5480 89
imp 5474 5481
imp 5467 5482
= 225 3651
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 3649 5488
imp 5489 89
imp 5329 5490
imp 1676 5491
all 5492
spec 5493 5 1249
spec 5483 1 5494
mp 953 5495 1249
* 246 1139
s 5497
= 7 5498
imp 5499 89
all 5500
imp 5501 89
* 1 5498
+ 5503 5
= 1428 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5502 5509
imp 5510 89
imp 5511 5474
imp 5467 5512
imp 3705 5329
imp 1676 5514
all 5515
spec 5516 5 1249
spec 5513 1 5517
mp 953 5518 1249
mp 3658 5519 1249
mp 4988 5496 5520
intro 5521
= 25 470
imp 5523 89
all 5524
imp 5525 89
spec 3823 225 3824
spec 3830 225 3831
mp 475 5528 1249
mp 5526 5527 5529
mp 5463 5530 1249
mp 953 5522 5531
mp 4873 1249 5532
intro 5533
* 6 476
s 5535
= 169 5536
imp 5537 89
all 5538
imp 5539 89
* 1 5536
+ 5541 17
= 127 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5540 5547
imp 5548 89
subst 1858 5 225 1249 1860
* 471 525
s 5551
= 7 5552
imp 5553 89
all 5554
imp 5555 89
* 1 5552
+ 5557 5
= 1139 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
imp 5556 5563
imp 5564 89
* 1085 476
s 5566
= 7 5567
imp 5568 89
all 5569
imp 5570 89
* 1 5567
+ 5572 5
= 127 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 5571 5578
imp 5579 89
= 224 5552
imp 5581 89
all 5582
imp 5583 89
+ 5557 127
= 1139 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 5584 5590
imp 5591 89
* 1085 1139
s 5593
= 1680 5594
imp 5595 89
all 5596
imp 5597 89
* 1 5594
+ 5599 225
= 1428 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5598 5605
imp 5606 89
= 7 5594
imp 5608 89
all 5609
imp 5610 89
+ 5599 5
= 1428 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5611 5617
imp 5618 89
= 127 1
imp 5619 5620
imp 5607 5621
* 2796 1428
s 5623
= 169 5624
imp 5625 89
all 5626
imp 5627 89
* 1 5624
+ 5629 17
= 1474 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5628 5635
imp 5636 89
= 7 5624
imp 5638 89
all 5639
imp 5640 89
+ 5629 5
= 1474 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5641 5647
imp 5648 89
imp 5649 104
imp 5637 5650
all 5651
* 246 1474
s 5653
= 169 5654
imp 5655 89
all 5656
imp 5657 89
* 1 5654
+ 5659 17
= 2100 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 5658 5665
imp 5666 89
= 7 5654
imp 5668 89
all 5669
imp 5670 89
+ 5659 5
= 2100 5672
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 5671 5677
imp 5678 89
imp 5679 104
imp 5667 5680
all 5681
all 5682
= 2196 314
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 312 5688
imp 5689 89
= 2196 326
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 325 5695
imp 5696 89
imp 5697 104
imp 5690 5698
all 5699
all 5700
all 5701
spec 339 525 1249
spec 5702 476 5703
spec 5683 225 5704
spec 5652 112 5705
spec 5622 1 5706
mp 5592 5707 1249
mp 5565 5708 1249
subst 5580 112 1 5709 1249
intro 5710
* 6 1139
s 5712
= 169 5713
imp 5714 89
all 5715
imp 5716 89
* 1 5713
+ 5718 17
= 1428 5719
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5717 5724
imp 5725 89
= 1 470
refl 225
law 5728
subst 5727 225 5 5550 5729
subst 5726 5 225 5730 1249
mp 5565 5711 5731
subst 5549 225 5 5550 5732
mp 4873 1249 5733
intro 5734
mp 5463 5534 5735
intro 5736
dne 5737
intro 5738
intro 5739
gen 5740
gen 5741
mp 5232 5461 5742
intro 5743
intro 5744
mp 5254 1249 1249
intro 5746
intro 5747
mp 5256 1249 5748
intro 5749
dne 5750
mp 5254 5745 5751
intro 5752
mp 5250 1249 1249
intro 5754
intro 5755
mp 5256 1249 5756
intro 5757
dne 5758
mp 5250 5753 5759
intro 5760
mp 5257 5761 1249
mp 5460 1249 5762
intro 5763
gen 5764
mp 5259 5453 5765
intro 5766
dne 5767
mp 5235 1249 5768
intro 5769
gen 5770
mp 5211 5228 5771
intro 5772
dne 5773
mp 5209 1249 5774
intro 5775
gen 5776
mp 5114 5198 5777
intro 5778
dne 5779
intro 5780
= 25 168
imp 5782 89
all 5783
imp 5784 89
imp 186 108
imp 5785 5786
spec 124 193 1264
spec 5787 17 5788
mp 102 5789 2543
mp 789 5790 1249
mp 697 5781 5791
intro 5792
intro 5793
gen 5794
mp 5134 5197 5795
mp 5117 5121 5796
intro 5797
intro 5798
intro 5799
gen 5800
gen 5801
gen 5802
gen 5803
mp 935 5104 5804
intro 5805
mp 289 1249 1249
intro 5807
intro 5808
mp 291 1249 5809
intro 5810
dne 5811
+ 5 284
= 5813 127
spec 5391 284 1249
* 5 308
+ 17 5816
= 5817 1
= 1 225
refl 127
law 5820
subst 5819 127 285 1249 5821
= 25 42
spec 15 5 1249
spec 5823 284 5824
subst 5818 285 127 5822 5825
mp 5814 5815 5826
intro 5827
mp 5393 1249 5828
intro 5829
gen 5830
mp 288 5812 5831
intro 5832
dne 5833
intro 5834
gen 5835
gen 5836
gen 5837
gen 5838
mp 902 5806 5839
intro 5840
= 7 127
imp 5842 89
all 5843
imp 5844 89
* 6 225
s 5846
* 5847 1
* 5237 17
s 5849
= 5848 5850
imp 5851 89
all 5852
imp 5853 89
imp 5845 5854
all 5855
imp 5856 89
all 5857
imp 204 572
imp 662 5859
all 5860
* 6 470
s 5862
* 5863 1
* 3545 17
s 5865
= 5864 5866
imp 5867 89
all 5868
imp 5869 89
imp 789 5870
all 5871
imp 5872 89
all 5873
imp 5874 89
imp 5861 5875
imp 738 5876
spec 806 17 1249
spec 5877 5 5878
mp 844 5879 1249
mp 847 5880 1249
= 414 5237
imp 5882 89
all 5883
imp 5884 89
+ 5242 112
= 5 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 5885 5891
imp 5892 89
imp 968 4873
imp 953 5894
all 5895
all 5896
imp 5897 89
imp 5893 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
* 308 5
s 5904
* 307 225
+ 5906 17
* 5905 5907
+ 225 5908
= 5909 314
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 312 5914
imp 5915 89
* 5268 112
s 5917
* 5267 361
+ 5919 127
* 5918 5920
+ 361 5921
= 5922 866
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
imp 864 5927
imp 5928 89
imp 873 5929
imp 858 5930
all 5931
all 5932
imp 5933 89
imp 5916 5934
imp 5935 89
s 293
* 278 127
+ 5938 5
* 5937 5939
+ 127 5940
spec 5901 5941 1249
= 25 307
imp 5943 89
all 5944
imp 5945 89
imp 121 3829
spec 175 5 1249
spec 5947 278 5948
= 128 307
imp 5950 89
all 5951
imp 5952 89
= 25 127
imp 5954 89
all 5955
imp 5956 89
= 113 225
imp 5958 89
all 5959
imp 5960 89
imp 1959 121
imp 5961 5962
imp 108 906
imp 1930 5964
all 5965
spec 125 5 1249
spec 5966 112 5967
spec 5963 278 5968
mp 5957 5969 1249
+ 3414 1
= 5971 307
imp 5972 89
all 5973
imp 5974 89
= 128 3414
imp 5976 89
all 5977
imp 5978 89
* 51 225
= 1955 5980
imp 5981 89
all 5982
imp 5983 89
+ 5980 1
= 5985 5
imp 5986 89
all 5987
imp 5988 89
imp 5989 1959
imp 5984 5990
spec 2538 3391 2539
spec 5991 278 5992
= 112 3391
imp 5620 1959
spec 110 112 1249
spec 5995 3391 5996
= 1 3414
spec 56 112 1249
refl 3391
law 6000
subst 5998 3391 112 5999 6001
mp 5994 5997 6002
mp 5979 5993 6003
= 341 246
imp 6005 89
all 6006
imp 6007 89
= 341 223
imp 6009 89
all 6010
imp 6011 89
= 5985 231
imp 6013 89
all 6014
imp 6015 89
imp 1959 6016
imp 6012 6017
= 341 226
imp 6019 89
all 6020
imp 6021 89
+ 3429 1
= 6023 542
imp 6024 89
all 6025
imp 6026 89
imp 108 6027
imp 6022 6028
all 6029
= 6023 148
imp 6031 89
all 6032
imp 6033 89
imp 108 6034
imp 844 6035
all 6036
all 6037
spec 157 51 1249
spec 6038 168 6039
spec 6030 112 6040
spec 6018 112 6041
spec 445 17 1249
mp 6008 6042 6043
mp 2452 6044 2496
mp 5975 6004 6045
mp 5953 5970 6046
mp 5946 5949 6047
mp 312 1249 6048
* 1 5939
+ 6050 127
* 6051 279
+ 6052 5
= 5941 6053
spec 5911 6051 1249
s 821
* 6056 5907
+ 225 6057
* 1 5907
+ 6059 225
* 6060 308
+ 6061 17
= 6058 6062
* 5237 1
s 6064
* 5236 470
+ 6066 5
* 6065 6067
+ 470 6068
* 1 6067
+ 6070 470
* 6071 5237
+ 6072 5
= 6069 6073
all 6074
* 5268 1
s 6076
* 5267 17
+ 6078 5
* 6077 6079
+ 17 6080
* 1 6079
+ 6082 17
* 6083 5268
+ 6084 5
= 6081 6085
all 6086
all 6087
spec 819 278 1249
spec 6088 127 6089
spec 6075 5 6090
spec 6063 1 6091
mp 6054 6055 6092
intro 6093
mp 5913 6049 6094
intro 6095
mp 5916 1249 6096
* 860 1
= 6098 5921
imp 6099 89
all 6100
imp 6101 89
* 4374 1
= 6103 5
imp 6104 89
all 6105
imp 6106 89
+ 476 5
= 6108 4411
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 4410 6113
imp 6114 89
imp 6107 6115
imp 4418 6116
+ 6066 112
* 5850 6118
= 169 4420
imp 6120 89
all 6121
imp 6122 89
+ 4425 17
= 525 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6123 6129
imp 6130 89
* 4420 1
= 6132 5
imp 6133 89
all 6134
imp 6135 89
+ 525 5
= 6137 6124
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6123 6142
imp 6143 89
imp 6136 6144
imp 6131 6145
all 6146
= 169 4996
imp 6148 89
all 6149
imp 6150 89
+ 5001 17
= 1139 6152
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 6151 6157
imp 6158 89
* 4996 1
= 6160 5
imp 6161 89
all 6162
imp 6163 89
+ 1139 5
= 6165 6152
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6151 6170
imp 6171 89
imp 6164 6172
imp 6159 6173
all 6174
all 6175
= 1428 314
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 312 6181
imp 6182 89
+ 1428 5
= 6184 314
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 312 6189
imp 6190 89
imp 825 6191
imp 6183 6192
all 6193
all 6194
all 6195
spec 839 470 1249
spec 6196 225 6197
spec 6176 5 6198
spec 6147 1 6199
spec 6117 6119 6200
mp 873 6201 1249
= 6098 5918
imp 6203 89
all 6204
imp 6205 89
* 471 361
s 6207
* 6208 127
s 6209
= 6103 6210
imp 6211 89
all 6212
imp 6213 89
* 6210 5
= 6103 6215
imp 6216 89
all 6217
imp 6218 89
imp 6214 6219
= 6132 17
imp 6221 89
all 6222
imp 6223 89
= 6132 69
imp 6225 89
all 6226
imp 6227 89
imp 6224 6228
all 6229
spec 682 5847 1249
spec 6230 5850 6231
spec 6220 6118 6232
= 7 470
imp 6234 89
all 6235
imp 6236 89
* 6 361
s 6238
* 6239 1
= 6240 6210
imp 6241 89
all 6242
imp 6243 89
imp 6237 6244
spec 6245 5 1249
mp 858 6246 1249
mp 6206 6233 6247
mp 6102 6202 6248
intro 6249
intro 6250
gen 6251
gen 6252
mp 5933 6097 6253
intro 6254
mp 5936 5942 6255
intro 6256
mp 5903 1249 6257
intro 6258
gen 6259
mp 5858 5881 6260
intro 6261
dne 6262
intro 6263
intro 6264
intro 6265
gen 6266
gen 6267
gen 6268
gen 6269
mp 897 5841 6270
intro 6271
mp 312 1249 1249
intro 6273
intro 6274
mp 320 1249 6275
intro 6276
dne 6277
mp 312 1249 6278
mp 318 1249 1249
intro 6280
intro 6281
mp 320 1249 6282
intro 6283
dne 6284
= 2467 5886
imp 6286 89
all 6287
imp 6288 89
= 6064 17
imp 6290 89
all 6291
+ 361 112
+ 5273 127
= 6293 6294
imp 6295 89
all 6296
imp 6297 89
* 8 5237
+ 6299 112
= 2467 6300
spec 6296 8 1249
* 18 5268
+ 6303 127
= 2384 6304
* 5 5237
+ 6306 112
= 1 361
refl 470
law 6309
subst 6308 470 6307 1249 6310
* 17 5268
+ 6312 127
+ 6313 1
= 6314 6304
= 1 112
* 5268 5
= 1 6317
refl 6064
law 6319
subst 6318 6064 17 1249 6320
refl 17
law 6322
subst 6316 17 6064 6321 6323
+ 6313 6317
= 6325 1
* 127 225
* 1 6327
* 1 225
* 5 6327
* 5 225
+ 6331 112
+ 6330 6332
+ 5 6333
+ 6329 6334
+ 6328 6335
+ 1 6336
= 1 6304
= 6304 1
+ 6330 6331
+ 5 6340
+ 6329 6341
+ 6328 6342
+ 1 6343
+ 6344 112
* 225 470
* 5 6346
* 5 470
* 17 6346
* 17 470
+ 6349 6350
+ 17 6351
+ 6348 6352
+ 6347 6353
+ 5 6354
+ 6355 127
= 6356 1
+ 6343 112
+ 1 6358
+ 6354 127
+ 5 6360
= 6361 8
= 6360 1
+ 6342 112
+ 6328 6364
+ 6353 127
+ 6347 6366
+ 6347 1
= 6367 6368
= 6366 1
+ 6341 112
+ 6329 6371
+ 6352 127
+ 6348 6373
+ 6348 1
= 6374 6375
= 6373 1
+ 6340 112
+ 5 6378
+ 6351 127
+ 17 6380
= 6381 25
+ 6351 1
+ 6350 1
+ 6349 6384
= 6383 6385
* 470 361
* 112 6387
+ 6388 5
+ 6389 1
+ 6388 8
= 6390 6391
all 6392
spec 23 6330 1249
spec 6393 6331 6394
spec 6386 112 6395
refl 6379
law 6397
subst 6382 6378 6333 6396 6398
+ 6352 1
+ 17 6383
= 6400 6401
+ 112 8
= 159 6403
all 6404
spec 23 5 1249
spec 6405 6340 6406
spec 6402 112 6407
subst 6377 6379 6334 6399 6408
refl 6372
law 6410
subst 6376 6371 6334 6409 6411
+ 6353 1
+ 6348 6400
= 6413 6414
* 17 361
+ 6416 5
+ 6417 1
+ 6416 8
= 6418 6419
all 6420
spec 23 6329 1249
spec 6421 6341 6422
spec 6415 112 6423
subst 6370 6372 6335 6412 6424
refl 6365
law 6426
subst 6369 6364 6335 6425 6427
+ 6354 1
+ 6347 6413
= 6429 6430
* 17 6387
+ 6432 5
+ 6433 1
+ 6432 8
= 6434 6435
all 6436
spec 23 6328 1249
spec 6437 6342 6438
spec 6431 112 6439
subst 6363 6365 6336 6428 6440
refl 6359
law 6442
subst 6362 6358 6336 6441 6443
+ 6355 1
+ 5 6429
= 6445 6446
spec 23 1 1249
spec 22 6343 6448
spec 6447 112 6449
subst 6357 6359 6337 6444 6450
= 6304 2623
= 6303 1
+ 6327 225
+ 51 6454
* 13 6455
+ 5 17
+ 6346 470
+ 51 6458
* 6457 6459
= 6460 1
+ 6328 6329
+ 1 6462
+ 6463 6341
+ 6347 6348
+ 5 6465
+ 6466 6352
= 6467 1
+ 6462 6341
+ 1 6469
+ 6465 6352
+ 5 6471
= 6472 8
+ 6465 1
+ 6347 6375
= 6474 6475
spec 6437 6329 6438
spec 6476 6341 6477
refl 6470
law 6479
subst 6473 6469 6343 6478 6480
+ 6466 1
+ 5 6474
= 6482 6483
spec 22 6462 6448
spec 6484 6341 6485
subst 6468 6470 6344 6481 6486
* 1 6455
* 5 6455
+ 6488 6489
* 5 6459
* 17 6459
+ 6491 6492
= 6493 1
+ 6463 6489
+ 6466 6492
= 6496 6482
= 6492 1
* 5 51
* 5 6454
+ 6499 6500
* 17 51
* 17 6458
+ 6502 6503
= 6504 1
+ 5 6500
+ 17 6503
= 6507 25
+ 6346 1
* 17 6509
+ 6349 70
= 6510 6511
* 112 8
+ 148 671
= 6513 6514
all 6515
spec 74 5 1249
spec 6516 6327 6517
spec 6512 225 6518
refl 6506
law 6520
subst 6508 6500 6340 6519 6521
+ 1 6503
= 6504 6523
spec 53 5 1249
refl 6501
law 6526
subst 6524 6499 5 6525 6527
subst 6505 6506 6341 6522 6528
* 17 341
+ 6502 70
= 6530 6531
spec 6516 51 6517
spec 6532 6454 6533
subst 6498 6501 6341 6529 6534
refl 6495
law 6536
subst 6497 6489 6341 6535 6537
+ 1 6492
= 6493 6539
= 6491 1
* 1 6454
+ 52 6542
* 5 6458
+ 6499 6544
= 6545 1
+ 1 6542
+ 5 6544
= 6548 8
* 5 6509
+ 6347 59
= 6550 6551
spec 74 1 1249
spec 73 6327 6553
spec 6552 225 6554
refl 6547
law 6556
subst 6549 6542 6462 6555 6557
+ 1 6544
= 6545 6559
spec 53 1 1249
refl 6543
law 6562
subst 6560 52 1 6561 6563
subst 6546 6547 6463 6558 6564
* 5 341
+ 6499 59
= 6566 6567
spec 73 51 6553
spec 6568 6454 6569
subst 6541 6543 6463 6565 6570
refl 6490
law 6572
subst 6540 6488 6463 6571 6573
subst 6494 6495 6464 6538 6574
* 6457 1
+ 59 70
= 6576 6577
spec 80 1 1249
spec 79 5 6579
spec 6578 6455 6580
subst 6461 6490 6464 6575 6581
subst 6461 6464 6344 6487 6582
* 13 5237
* 6457 5268
= 6585 6576
= 5268 1
+ 6454 51
+ 6458 51
= 6589 1
+ 51 225
+ 6327 6591
+ 6346 341
+ 51 6509
= 6593 6594
+ 6387 8
+ 6387 1
+ 5 6597
= 6596 6598
all 6599
spec 34 6327 1249
spec 6600 51 6601
spec 6595 225 6602
+ 6327 2310
+ 470 51
+ 6346 6605
= 6606 6509
+ 1 470
= 2373 6608
spec 15 225 1249
spec 6609 51 6610
refl 6604
law 6612
subst 6607 2310 6591 6611 6613
+ 6458 1
+ 6346 2373
= 6615 6616
+ 6387 5
+ 6618 1
= 6619 6596
all 6620
spec 23 6327 1249
spec 6621 225 6622
spec 6617 51 6623
subst 6590 6604 6592 6614 6624
subst 6590 6592 6455 6603 6625
s 6454
= 1 6589
+ 6454 0
s 6629
+ 6458 0
s 6631
= 6632 193
add0 6454
law 6634
refl 6630
law 6636
subst 6633 6629 6454 6635 6637
addS 6454 0
law 6639
subst 6590 6630 6627 6638 6640
refl 6588
law 6642
subst 6628 6588 6627 6641 6643
= 5268 193
= 5267 1
* 2296 225
* 6591 470
= 6648 1
+ 225 6327
spec 6609 6327 6610
+ 5980 6327
* 51 470
+ 6653 6346
+ 1 6346
= 6654 6655
spec 56 225 1249
refl 6652
law 6658
subst 6656 5980 225 6657 6659
* 6591 1
* 225 1
+ 55 6662
= 6661 6663
+ 51 5
* 6665 1
+ 55 59
= 6666 6667
all 6668
spec 80 51 1249
spec 6669 127 6670
spec 6664 225 6671
subst 6649 6652 6650 6660 6672
subst 6649 6650 6454 6651 6673
* 1 470
= 5267 6675
= 226 1
= 1 2310
= 2310 1
+ 127 0
s 6680
= 1630 193
add0 127
law 6683
refl 6681
law 6685
subst 6682 6680 127 6684 6686
addS 127 0
law 6688
subst 6679 6681 223 6687 6689
refl 2308
law 6691
subst 6678 2308 223 6690 6692
subst 6677 2308 2296 2316 6693
refl 5236
law 6695
subst 6676 223 2296 6694 6696
subst 6646 6647 6454 6674 6697
refl 5237
law 6699
subst 6645 5236 6454 6698 6700
subst 6587 6627 6588 6644 6701
subst 6587 6588 6455 6626 6702
refl 6584
law 6704
subst 6586 5237 6455 6703 6705
= 6303 5273
spec 5823 1 5824
refl 6299
law 6709
subst 6707 8 13 6708 6710
subst 6453 6584 6456 6706 6711
subst 6453 6456 6344 6583 6712
refl 6300
law 6714
subst 6452 6299 6344 6713 6715
subst 6339 6345 6337 6451 6716
subst 6338 6300 6337 6717 6715
+ 6334 6463
+ 6350 127
+ 6349 6720
+ 17 6721
+ 6722 6466
= 6723 1
+ 6329 6333
+ 6328 6725
+ 1 6726
+ 5 6727
+ 6348 6721
+ 6347 6729
+ 5 6730
+ 17 6731
= 6732 1
+ 5 6726
+ 1 6734
+ 17 6730
+ 5 6736
= 6737 8
= 6736 1
+ 5 6725
+ 6328 6740
+ 17 6729
+ 6347 6742
= 6743 6368
+ 17 6375
+ 6348 25
= 6745 6746
+ 5 113
= 6403 6748
all 6749
spec 34 5 1249
spec 6750 6329 6751
spec 6747 6333 6752
refl 6741
law 6754
subst 6744 6740 6335 6753 6755
+ 17 6368
+ 6347 25
= 6757 6758
spec 6750 6328 6751
spec 6759 6725 6760
subst 6739 6741 6336 6756 6761
refl 6735
law 6763
subst 6738 6734 6336 6762 6764
spec 6750 1 6751
spec 32 6726 6766
subst 6733 6735 6337 6765 6767
+ 6333 6463
+ 5 6769
+ 6721 6466
+ 17 6771
= 6772 25
= 6771 1
+ 6329 6332
+ 6328 6775
+ 1 6776
+ 6330 6777
+ 6348 6720
+ 6347 6779
+ 5 6780
+ 6349 6781
= 6782 1
+ 6330 6776
+ 1 6784
+ 6349 6780
+ 5 6786
= 6787 8
= 6786 1
+ 6330 6775
+ 6328 6790
+ 6349 6779
+ 6347 6792
= 6793 6368
+ 6349 6375
+ 6349 1
+ 6348 6796
= 6795 6797
+ 6388 1
+ 5 6799
= 6391 6800
all 6801
spec 34 6330 1249
spec 6802 6329 6803
spec 6798 6332 6804
refl 6791
law 6806
subst 6794 6790 6725 6805 6807
+ 6349 6368
+ 6347 6796
= 6809 6810
spec 6802 6328 6803
spec 6811 6775 6812
subst 6789 6791 6726 6808 6813
refl 6785
law 6815
subst 6788 6784 6726 6814 6816
+ 6349 8
+ 5 6796
= 6818 6819
spec 6802 1 6803
spec 6820 6776 6821
subst 6783 6785 6727 6817 6822
+ 6332 6463
+ 6330 6824
+ 6720 6466
+ 6349 6826
= 6827 6796
= 6826 1
+ 6329 112
+ 6328 6830
+ 1 6831
+ 6331 6832
+ 6348 127
+ 6347 6834
+ 5 6835
+ 6350 6836
= 6837 1
+ 6331 6831
+ 1 6839
+ 6350 6835
+ 5 6841
= 6842 8
= 6841 1
+ 6331 6830
+ 6328 6845
+ 6350 6834
+ 6347 6847
= 6848 6368
+ 6350 6375
+ 6348 6384
= 6850 6851
* 112 361
+ 6853 8
+ 6853 1
+ 5 6855
= 6854 6856
all 6857
spec 34 6331 1249
spec 6858 6329 6859
spec 6852 112 6860
refl 6846
law 6862
subst 6849 6845 6775 6861 6863
+ 6350 6368
+ 6347 6384
= 6865 6866
spec 6858 6328 6859
spec 6867 6830 6868
subst 6844 6846 6776 6864 6869
refl 6840
law 6871
subst 6843 6839 6776 6870 6872
+ 6350 8
+ 5 6384
= 6874 6875
spec 6858 1 6859
spec 6876 6831 6877
subst 6838 6840 6777 6873 6878
+ 112 6463
+ 6331 6880
+ 127 6466
+ 6350 6882
= 6883 6384
= 6882 1
+ 112 6462
+ 1 6886
+ 127 6465
+ 5 6888
= 6889 8
= 6888 1
+ 112 6329
+ 6328 6892
+ 127 6348
+ 6347 6894
= 6895 6368
spec 2624 6329 2625
refl 6893
law 6898
subst 6896 6892 6830 6897 6899
+ 127 6368
+ 6347 128
= 6901 6902
spec 2636 6328 2637
spec 6903 6329 6904
subst 6891 6893 6831 6900 6905
refl 6887
law 6907
subst 6890 6886 6831 6906 6908
spec 2636 1 2637
spec 2303 6462 6910
subst 6885 6887 6832 6909 6911
refl 6881
law 6913
subst 6884 6880 6832 6912 6914
+ 6720 1
+ 6350 128
= 6916 6917
+ 6853 5
+ 6919 1
= 6920 6854
all 6921
spec 23 6331 1249
spec 6922 112 6923
spec 6918 6463 6924
subst 6829 6881 6833 6915 6925
subst 6829 6833 6777 6879 6926
refl 6825
law 6928
subst 6828 6824 6777 6927 6929
+ 6721 1
+ 6349 6916
= 6931 6932
spec 6393 6332 6394
spec 6933 6463 6934
subst 6774 6825 6778 6930 6935
subst 6774 6778 6727 6823 6936
refl 6770
law 6938
subst 6773 6769 6727 6937 6939
+ 6722 1
+ 17 6931
= 6941 6942
spec 6405 6333 6406
spec 6943 6463 6944
subst 6724 6770 6728 6940 6945
subst 6724 6728 6337 6768 6946
+ 6334 6064
+ 6722 6317
= 6949 6941
= 6317 1
* 6455 1
* 6459 5
= 6953 1
* 6454 1
+ 55 6955
* 6458 5
+ 342 6957
= 6958 1
+ 1 6955
+ 5 6957
= 6961 8
= 6957 1
* 6327 1
+ 6964 6662
* 6346 5
* 470 5
+ 6966 6967
= 6968 1
+ 6328 6662
+ 6347 6967
= 6971 6368
* 470 1
= 6973 6675
spec 66 225 1249
spec 6974 1 6975
refl 6970
law 6977
subst 6972 6662 6329 6976 6978
+ 1 6967
= 6968 6980
= 6966 1
* 127 6329
* 225 6348
= 6984 1
* 1 127
* 6986 225
* 6331 1
* 5 6662
= 6988 6989
spec 86 1 1249
spec 85 127 6991
spec 6990 225 6992
* 127 1
* 6994 225
* 225 5
* 6996 470
= 6997 6675
= 6662 6329
spec 66 127 1249
spec 6999 1 7000
refl 6995
law 7002
subst 6998 6994 6986 7001 7003
= 1 6997
* 6996 1
* 225 59
= 7006 7007
* 6967 1
* 470 59
= 7009 7010
all 7011
spec 86 127 1249
spec 7012 1 7013
spec 7008 225 7014
subst 7005 6995 6983 7015 7003
subst 6985 6995 6987 7004 7016
subst 6985 6987 6328 6993 7017
* 127 6662
* 225 6967
= 7020 6662
refl 7019
law 7022
subst 7021 6662 6329 6976 7023
* 6346 1
* 225 6973
= 7025 7026
spec 7012 225 7013
spec 7027 1 7028
subst 6982 7019 6983 7024 7029
subst 6982 6983 6328 7018 7030
refl 6965
law 7032
subst 6981 6964 6328 7031 7033
subst 6969 6970 6462 6979 7034
* 6458 1
+ 7025 6973
= 7036 7037
* 6618 1
* 6387 1
+ 7040 59
= 7039 7041
all 7042
spec 80 6327 1249
spec 7043 225 7044
spec 7038 1 7045
subst 6963 6965 6462 7035 7046
refl 6960
law 7048
subst 6962 6955 6462 7047 7049
+ 1 6957
= 6958 7051
spec 56 1 1249
refl 6956
law 7054
subst 7052 55 1 7053 7055
subst 6959 6960 6463 7050 7056
* 6459 1
+ 55 7036
= 7058 7059
spec 6669 6454 6670
spec 7060 1 7061
subst 6954 6956 6463 7057 7062
= 6317 64
subst 7064 5237 6455 6703 6320
subst 6951 6952 6463 7063 7065
refl 6948
law 7067
subst 6950 6064 6463 7066 7068
+ 1 6317
= 6325 7070
= 6313 1
= 6313 2623
= 6312 1
= 6312 70
refl 6306
law 7076
subst 7075 5237 6455 6703 7077
subst 7074 6489 6341 6535 7078
refl 6307
law 7080
subst 7073 6306 6341 7079 7081
subst 7072 6371 6334 6409 7082
+ 6307 6064
refl 7084
law 7085
subst 7071 6307 6334 7083 7086
subst 6326 6948 6719 7069 7087
subst 6326 6719 6337 6947 7088
subst 6326 6337 6300 6718 7089
subst 6315 6064 17 6324 7090
subst 6305 6307 470 6311 7091
mp 6301 6302 7092
intro 7093
mp 6298 1249 7094
intro 7095
gen 7096
mp 6292 1249 7097
intro 7098
dne 7099
mp 6289 1249 7100
intro 7101
gen 7102
mp 317 6285 7103
intro 7104
dne 7105
mp 830 6279 7106
intro 7107
intro 7108
intro 7109
gen 7110
gen 7111
gen 7112
gen 7113
gen 7114
mp 840 6272 7115
intro 7116
* 127 112
+ 7118 17
* 936 7119
+ 112 7120
= 7121 1
* 5 112
* 1 7123
* 17 112
* 1 7125
* 112 112
* 17 7127
* 1 7128
+ 17 7125
+ 5 7130
+ 7129 7131
+ 7126 7132
+ 7124 7133
+ 64 7134
* 5 7119
+ 7136 112
* 7137 223
+ 7138 17
= 1 7139
= 7139 1
+ 7129 7130
+ 7126 7142
+ 7124 7143
+ 64 7144
+ 7145 5
* 5 17
* 17 127
* 5 7148
* 112 127
* 5 7150
* 127 127
* 112 7152
* 5 7153
+ 112 7150
+ 7154 7155
+ 7151 7156
+ 7149 7157
+ 7147 7158
+ 7159 17
= 7160 1
+ 7144 5
+ 64 7162
+ 7158 17
+ 7147 7164
+ 7147 1
= 7165 7166
= 7164 1
+ 7143 5
+ 7124 7169
+ 7157 17
+ 7149 7171
+ 7149 1
= 7172 7173
= 7171 1
+ 7142 5
+ 7126 7176
+ 7156 17
+ 7151 7178
+ 7151 1
= 7179 7180
= 7178 1
+ 7130 5
+ 7129 7183
+ 7155 17
+ 7154 7185
+ 7154 1
= 7186 7187
= 7185 1
+ 5 7125
+ 17 7190
+ 112 25
+ 17 113
= 7192 7193
spec 2304 5 2305
spec 7194 7125 7195
+ 7125 5
+ 17 7197
+ 7150 17
+ 112 7199
= 7200 113
+ 7150 1
+ 1 7150
= 7202 7203
spec 15 7125 1249
spec 7204 5 7205
refl 7198
law 7207
subst 7201 7197 7190 7206 7208
+ 7155 1
+ 112 7202
= 7210 7211
spec 2326 7125 2327
spec 7212 5 7213
subst 7189 7198 7191 7209 7214
subst 7189 7191 7131 7196 7215
refl 7184
law 7217
subst 7188 7183 7131 7216 7218
+ 7156 1
+ 7154 7210
= 7220 7221
* 225 225
* 127 7223
* 17 7224
+ 7225 5
+ 7226 1
+ 7225 8
= 7227 7228
all 7229
spec 23 7129 1249
spec 7230 7130 7231
spec 7222 5 7232
subst 7182 7184 7132 7219 7233
refl 7177
law 7235
subst 7181 7176 7132 7234 7236
+ 7157 1
+ 7151 7220
= 7238 7239
* 17 6327
+ 7241 5
+ 7242 1
+ 7241 8
= 7243 7244
all 7245
spec 23 7126 1249
spec 7246 7142 7247
spec 7240 5 7248
subst 7175 7177 7133 7237 7249
refl 7170
law 7251
subst 7174 7169 7133 7250 7252
+ 7158 1
+ 7149 7238
= 7254 7255
* 112 225
* 17 7257
+ 7258 5
+ 7259 1
+ 7258 8
= 7260 7261
all 7262
spec 23 7124 1249
spec 7263 7143 7264
spec 7256 5 7265
subst 7168 7170 7134 7253 7266
refl 7163
law 7268
subst 7167 7162 7134 7267 7269
+ 7159 1
+ 7147 7254
= 7271 7272
+ 7197 1
+ 7125 8
= 7274 7275
all 7276
spec 23 64 1249
spec 7277 7144 7278
spec 7273 5 7279
subst 7161 7163 7135 7270 7280
= 7139 42
= 7138 1
+ 7126 17
+ 64 7284
* 7285 2360
+ 7151 112
+ 7147 7287
* 7288 2296
= 7289 1
+ 64 7124
+ 7291 7143
+ 7147 7149
+ 7293 1
+ 7147 7173
= 7294 7295
spec 7277 7124 7278
spec 7296 7143 7297
* 64 2360
* 7284 2360
+ 7299 7300
* 7147 2296
* 7287 2296
+ 7302 7303
= 7304 1
+ 7291 7300
+ 7293 7303
= 7307 7294
= 7303 1
+ 7126 7129
+ 7310 7130
+ 7151 7154
+ 7312 1
+ 7151 7187
= 7313 7314
spec 7246 7129 7247
spec 7315 7130 7316
* 7126 2360
* 17 2360
+ 7318 7319
* 7151 2296
* 112 2296
+ 7321 7322
= 7323 1
+ 7310 7319
+ 7312 7322
= 7326 7313
= 7322 1
+ 6502 7125
* 112 51
+ 7330 7150
= 7331 7203
spec 53 17 1249
refl 7329
law 7334
subst 7332 6502 17 7333 7335
* 112 341
+ 7330 671
= 7337 7338
* 127 8
* 127 5
+ 7341 6994
= 7340 7342
all 7343
spec 74 17 1249
spec 7344 51 7345
spec 7339 112 7346
subst 7328 7329 7130 7336 7347
refl 7325
law 7349
subst 7327 7319 7130 7348 7350
+ 1 7322
= 7323 7352
= 7321 1
* 7126 51
* 7126 112
+ 7355 7356
* 7151 51
* 7151 127
+ 7358 7359
= 7360 1
+ 7126 7356
+ 7151 7359
= 7363 7180
= 7359 1
* 7125 112
* 1 7366
* 7150 127
* 5 7368
= 7369 59
* 7150 1
* 112 6994
= 7371 7372
* 7341 1
* 127 59
= 7374 7375
all 7376
spec 86 17 1249
spec 7377 112 7378
spec 7373 112 7379
refl 7367
law 7381
subst 7370 7366 7128 7380 7382
* 7151 1
* 5 7371
= 7384 7385
spec 85 7125 6991
spec 7386 112 7387
subst 7365 7367 7129 7383 7388
refl 7362
law 7390
subst 7364 7356 7129 7389 7391
+ 1 7359
= 7360 7393
spec 53 7126 1249
refl 7357
law 7396
subst 7394 7355 7126 7395 7397
subst 7361 7362 7310 7392 7398
* 7151 341
+ 7358 7384
= 7400 7401
* 7241 8
* 7241 5
* 7241 1
+ 7404 7405
= 7403 7406
all 7407
spec 74 7126 1249
spec 7408 51 7409
spec 7402 112 7410
subst 7354 7357 7310 7399 7411
refl 7320
law 7413
subst 7353 7318 7310 7412 7414
subst 7324 7325 7311 7351 7415
* 7287 1
+ 7384 671
= 7417 7418
* 7242 1
+ 7405 59
= 7420 7421
all 7422
spec 80 7126 1249
spec 7423 17 7424
spec 7419 2360 7425
subst 7309 7320 7311 7416 7426
subst 7309 7311 7143 7317 7427
refl 7306
law 7429
subst 7308 7300 7143 7428 7430
+ 1 7303
= 7304 7432
= 7302 1
* 64 51
* 64 112
+ 7435 7436
* 7147 51
* 7147 127
+ 7438 7439
= 7440 1
+ 64 7436
+ 7147 7439
= 7443 7166
* 7147 1
* 5 70
= 7445 7446
spec 85 5 6991
spec 7447 112 7448
refl 7442
law 7450
subst 7444 7436 7124 7449 7451
+ 1 7439
= 7440 7453
spec 53 64 1249
refl 7437
law 7456
subst 7454 7435 64 7455 7457
subst 7441 7442 7291 7452 7458
* 7147 341
+ 7438 7445
= 7460 7461
* 7125 8
* 7125 5
* 7125 1
+ 7464 7465
= 7463 7466
all 7467
spec 74 64 1249
spec 7468 51 7469
spec 7462 112 7470
subst 7434 7437 7291 7459 7471
refl 7301
law 7473
subst 7433 7299 7291 7472 7474
subst 7305 7306 7292 7431 7475
* 7288 1
+ 7445 7417
= 7477 7478
* 7197 1
+ 7465 59
= 7480 7481
all 7482
spec 80 64 1249
spec 7483 7284 7484
spec 7479 2360 7485
subst 7290 7301 7292 7476 7486
subst 7290 7292 7145 7298 7487
* 7285 246
* 7288 223
= 7490 7477
= 223 1
= 1 2308
= 2308 1
= 6681 193
add0 112
law 7496
refl 2393
law 7498
subst 7495 2392 112 7497 7499
addS 112 0
law 7501
subst 7494 2393 246 7500 7502
refl 2388
law 7504
subst 7493 2388 246 7503 7505
subst 7492 2388 2360 2656 7506
refl 7489
law 7508
subst 7491 246 2360 7507 7509
* 1 223
= 7138 7511
= 7137 1
+ 64 7126
+ 7514 17
+ 7147 7151
+ 7516 1
+ 7147 7180
= 7517 7518
spec 7277 7126 7278
spec 7519 17 7520
= 7137 2384
= 7136 1
* 1 7190
* 5 25
+ 7147 59
= 7525 7526
spec 73 5 6553
spec 7527 7125 7528
= 7136 59
= 7119 1
= 7119 42
= 6994 6986
spec 66 112 1249
spec 7533 17 7534
refl 809
law 7536
subst 7532 727 7125 7535 7537
subst 7531 7197 7190 7206 7538
refl 812
law 7540
subst 7530 809 7190 7539 7541
subst 7523 7524 7514 7529 7542
refl 813
law 7544
subst 7522 812 7514 7543 7545
subst 7513 7515 7285 7521 7546
refl 814
law 7548
subst 7512 813 7285 7547 7549
subst 7283 7489 7286 7510 7550
subst 7283 7286 7145 7488 7551
refl 815
law 7553
subst 7282 814 7145 7552 7554
subst 7141 7146 7135 7281 7555
subst 7140 815 7135 7556 7554
+ 7129 7190
+ 7126 7558
+ 7124 7559
+ 64 7560
+ 17 7561
+ 17 7150
+ 7154 7563
+ 7151 7564
+ 7149 7565
+ 7147 7566
+ 112 7567
= 7568 1
+ 17 7560
+ 64 7570
+ 112 7566
+ 7147 7572
= 7573 7166
= 7572 1
+ 17 7559
+ 7124 7576
+ 112 7565
+ 7149 7578
= 7579 7173
= 7578 1
+ 17 7558
+ 7126 7582
+ 112 7564
+ 7151 7584
= 7585 7180
= 7584 1
+ 7129 7191
+ 112 7563
+ 7154 7589
= 7590 7187
refl 7588
law 7592
subst 7591 7191 7131 7196 7593
+ 112 7187
+ 7154 113
= 7595 7596
spec 2304 7129 2305
spec 7597 7190 7598
subst 7587 7588 7132 7594 7599
refl 7583
law 7601
subst 7586 7582 7132 7600 7602
+ 112 7180
+ 7151 113
= 7604 7605
spec 2304 7126 2305
spec 7606 7558 7607
subst 7581 7583 7133 7603 7608
refl 7577
law 7610
subst 7580 7576 7133 7609 7611
+ 112 7173
+ 7149 113
= 7613 7614
spec 2304 7124 2305
spec 7615 7559 7616
subst 7575 7577 7134 7612 7617
refl 7571
law 7619
subst 7574 7570 7134 7618 7620
+ 112 7166
+ 7147 113
= 7622 7623
spec 2304 64 2305
spec 7624 7560 7625
subst 7569 7571 7135 7621 7626
= 7121 113
= 7120 1
* 1 112
+ 1 7630
+ 51 7631
* 7632 7190
* 5 127
+ 5 7634
+ 51 7635
* 7636 7563
= 7637 1
+ 7124 7310
+ 64 7639
+ 7190 7640
+ 7149 7312
+ 7147 7642
+ 7563 7643
= 7644 1
+ 7129 7125
+ 7126 7646
+ 7124 7647
+ 64 7648
+ 5 7649
+ 7154 7150
+ 7151 7651
+ 7149 7652
+ 7147 7653
+ 17 7654
= 7655 1
+ 5 7648
+ 64 7657
+ 17 7653
+ 7147 7659
= 7660 7166
= 7659 1
+ 5 7647
+ 7124 7663
+ 17 7652
+ 7149 7665
= 7666 7173
= 7665 1
+ 5 7646
+ 7126 7669
+ 17 7651
+ 7151 7671
= 7672 7180
+ 17 7187
+ 7154 25
= 7674 7675
spec 6750 7129 6751
spec 7676 7125 7677
refl 7670
law 7679
subst 7673 7669 7558 7678 7680
+ 17 7180
+ 7151 25
= 7682 7683
spec 6750 7126 6751
spec 7684 7646 7685
subst 7668 7670 7559 7681 7686
refl 7664
law 7688
subst 7667 7663 7559 7687 7689
+ 17 7173
+ 7149 25
= 7691 7692
spec 6750 7124 6751
spec 7693 7647 7694
subst 7662 7664 7560 7690 7695
refl 7658
law 7697
subst 7661 7657 7560 7696 7698
+ 17 7166
+ 7147 25
= 7700 7701
spec 6750 64 6751
spec 7702 7648 7703
subst 7656 7658 7561 7699 7704
+ 7125 7640
+ 5 7706
+ 7150 7643
+ 17 7708
= 7709 25
= 7708 1
+ 7125 7639
+ 64 7712
+ 7150 7642
+ 7147 7714
= 7715 7166
= 7714 1
+ 7125 7310
+ 7124 7718
+ 7150 7312
+ 7149 7720
= 7721 7173
= 7720 1
+ 7125 7129
+ 7126 7724
+ 7150 7154
+ 7151 7726
= 7727 7180
spec 7204 7129 7205
refl 7725
law 7730
subst 7728 7724 7646 7729 7731
+ 7150 7180
+ 7151 7202
= 7733 7734
+ 6327 8
+ 6327 1
+ 5 7737
= 7736 7738
all 7739
spec 34 7125 1249
spec 7740 7126 7741
spec 7735 7129 7742
subst 7723 7725 7647 7732 7743
refl 7719
law 7745
subst 7722 7718 7647 7744 7746
+ 7150 7173
+ 7149 7202
= 7748 7749
spec 7740 7124 7741
spec 7750 7310 7751
subst 7717 7719 7648 7747 7752
refl 7713
law 7754
subst 7716 7712 7648 7753 7755
+ 7150 7166
+ 7147 7202
= 7757 7758
spec 7740 64 7741
spec 7759 7639 7760
subst 7711 7713 7649 7756 7761
refl 7707
law 7763
subst 7710 7706 7649 7762 7764
+ 7563 1
+ 17 7202
= 7766 7767
spec 6405 7125 6406
spec 7768 7640 7769
subst 7645 7707 7650 7765 7770
subst 7645 7650 7561 7705 7771
* 51 7190
* 7631 7190
+ 7773 7774
* 51 7563
* 7635 7563
+ 7776 7777
= 7778 1
+ 7190 7774
+ 7563 7777
= 7781 7766
= 7777 1
+ 7124 7129
+ 7514 7784
+ 7149 7154
+ 7516 7786
= 7787 1
+ 7126 7784
+ 64 7789
+ 7151 7786
+ 7147 7791
= 7792 7166
+ 7151 7173
+ 7149 7180
= 7794 7795
+ 7241 1
+ 5 7797
= 7244 7798
all 7799
spec 34 7126 1249
spec 7800 7124 7801
spec 7796 7129 7802
refl 7790
law 7804
subst 7793 7789 7639 7803 7805
spec 7519 7784 7520
subst 7788 7790 7640 7806 7807
* 7630 7190
+ 7524 7809
* 5 7563
* 7634 7563
+ 7811 7812
= 7813 1
+ 7514 7809
+ 7516 7812
= 7816 7517
= 7812 1
* 7630 5
* 7630 7125
+ 7819 7820
* 7634 17
* 7634 7150
+ 7822 7823
= 7824 1
+ 7124 7820
+ 7149 7823
= 7827 7173
= 7823 1
* 112 7125
* 1 7830
* 127 7150
* 5 7832
= 7833 59
= 7832 1
* 727 112
* 7118 127
= 7837 6986
refl 7836
law 7839
subst 7838 727 7125 7535 7840
= 1 7837
* 7118 1
* 127 671
= 7843 7844
all 7008
spec 86 112 1249
spec 7846 17 7847
spec 7845 112 7848
subst 7842 7836 7830 7849 7840
subst 7835 7836 7366 7841 7850
subst 7835 7366 7128 7380 7851
refl 7831
law 7853
subst 7834 7830 7128 7852 7854
* 7634 1
* 5 6994
= 7856 7857
spec 85 112 6991
spec 7858 7125 7859
subst 7829 7831 7129 7855 7860
refl 7826
law 7862
subst 7828 7820 7129 7861 7863
+ 1 7823
= 7824 7865
= 7822 1
* 1 148
* 5 146
= 7869 59
spec 7533 5 7534
refl 7868
law 7872
subst 7870 148 7123 7871 7873
spec 7858 5 7859
subst 7867 7868 7124 7874 7875
refl 7821
law 7877
subst 7866 7819 7124 7876 7878
subst 7825 7826 7784 7864 7879
* 7634 25
+ 7822 7856
= 7881 7882
* 17 225
* 7884 8
* 7884 5
* 7884 1
+ 7886 7887
= 7885 7888
all 7889
spec 74 7630 1249
spec 7890 5 7891
spec 7883 7125 7892
subst 7818 7821 7784 7880 7893
refl 7815
law 7895
subst 7817 7809 7784 7894 7896
+ 1 7812
= 7813 7898
refl 7810
law 7900
subst 7899 7524 7514 7529 7901
subst 7814 7815 7785 7897 7902
* 7635 1
+ 59 7856
= 7904 7905
spec 79 7630 6579
spec 7906 7190 7907
subst 7783 7810 7785 7903 7908
subst 7783 7785 7640 7808 7909
refl 7780
law 7911
subst 7782 7774 7640 7910 7912
+ 1 7777
= 7778 7914
= 7776 1
* 51 7125
+ 342 7917
* 51 7150
+ 3429 7919
= 7920 1
+ 5 7917
+ 17 7919
= 7923 25
spec 56 7125 1249
refl 7922
law 7926
subst 7924 7917 7125 7925 7927
+ 1 7919
= 7920 7929
spec 56 5 1249
refl 7918
law 7932
subst 7930 342 5 7931 7933
subst 7921 7922 7190 7928 7934
* 51 25
+ 3429 55
= 7936 7937
* 51 8
+ 342 55
= 7939 7940
all 7941
spec 74 51 1249
spec 7942 5 7943
spec 7938 7125 7944
subst 7916 7918 7190 7935 7945
refl 7775
law 7947
subst 7915 7773 7190 7946 7948
subst 7779 7780 7641 7913 7949
* 7636 1
+ 55 7904
= 7951 7952
spec 6669 7631 6670
spec 7953 7190 7954
subst 7638 7775 7641 7950 7955
subst 7638 7641 7561 7772 7956
* 7632 809
* 7636 7119
= 7959 7951
refl 7958
law 7961
subst 7960 809 7190 7539 7962
* 1 7119
= 7120 7964
= 936 1
+ 7631 51
+ 7635 51
= 7968 1
+ 51 7630
+ 1 7970
+ 5 341
+ 51 8
= 7972 7973
spec 34 1 1249
spec 33 51 7975
spec 7974 7630 7976
+ 7630 51
+ 1 7978
+ 7634 51
+ 5 7980
= 7981 8
+ 7634 1
+ 1 7634
= 7983 7984
spec 15 7630 1249
spec 7985 51 7986
refl 7979
law 7988
subst 7982 7978 7970 7987 7989
+ 7635 1
+ 5 7983
= 7991 7992
spec 22 7630 6448
spec 7993 51 7994
subst 7969 7979 7971 7990 7995
subst 7969 7971 7632 7977 7996
s 7631
= 1 7968
+ 7631 0
s 8000
+ 7635 0
s 8002
= 8003 193
add0 7631
law 8005
refl 8001
law 8007
subst 8004 8000 7631 8006 8008
addS 7631 0
law 8010
subst 7969 8001 7998 8009 8011
refl 7967
law 8013
subst 7999 7967 7998 8012 8014
= 936 193
= 231 1
* 2360 1
* 2296 5
= 8019 1
+ 55 671
+ 342 7341
= 8022 1
+ 1 671
+ 5 7341
= 8025 8
spec 7533 1 7534
refl 8024
law 8028
subst 8026 671 7630 8027 8029
+ 1 7341
= 8022 8031
refl 8021
law 8033
subst 8032 55 1 7053 8034
subst 8023 8024 7631 8030 8035
* 2296 1
+ 55 6994
= 8037 8038
spec 6669 112 6670
spec 8039 1 8040
subst 8020 8021 7631 8036 8041
= 231 64
refl 251
law 8044
subst 8043 246 2360 7507 8045
subst 8017 8018 7631 8042 8046
refl 808
law 8048
subst 8016 251 7631 8047 8049
subst 7966 7998 7967 8015 8050
subst 7966 7967 7632 7997 8051
refl 810
law 8053
subst 7965 808 7632 8052 8054
subst 7629 7958 7633 7963 8055
subst 7629 7633 7561 7957 8056
refl 811
law 8058
subst 7628 810 7561 8057 8059
subst 7122 7562 7135 7627 8060
subst 7122 7135 815 7557 8061
gen 8062
gen 8063
gen 8064
gen 8065
mp 820 7117 8066
intro 8067
imp 789 5854
all 8069
imp 8070 89
all 8071
imp 8072 89
imp 204 8073
all 8074
spec 8074 1 1249
spec 92 1 1249
mp 92 8076 8077
intro 8078
imp 263 5854
all 8080
imp 8081 89
all 8082
imp 8083 89
imp 219 8084
imp 8074 8085
all 8086
= 7 0
imp 8088 89
all 8089
imp 8090 89
imp 8091 798
all 8092
imp 8093 89
all 8094
imp 8095 89
imp 97 8096
ind 8074
* 6 112
s 8099
* 8100 1
* 279 0
s 8102
= 8101 8103
imp 8104 89
all 8105
imp 8106 89
imp 8091 8107
all 8108
spec 8094 0 1249
spec 181 1 1249
imp 97 186
imp 360 8112
spec 2566 0 2567
spec 8113 1 8114
mp 8091 8115 1249
spec 97 1 1249
mp 97 8116 8117
mp 180 8111 8118
intro 8119
dne 8120
intro 8121
gen 8122
mp 8109 8110 8123
intro 8124
intro 8125
mp 8097 8098 8126
spec 5787 5 5788
mp 102 8128 2543
mp 219 8129 1249
mp 204 1249 8130
= 7 223
imp 8132 89
all 8133
imp 8134 89
* 5268 17
s 8136
= 5864 8137
imp 8138 89
all 8139
imp 8140 89
imp 8135 8141
all 8142
imp 8143 89
all 8144
imp 8145 89
* 754 5
= 8147 6065
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
all 8152
= 113 112
imp 8154 89
all 8155
imp 8156 89
* 860 5
= 8158 6077
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 5845 8165
imp 2452 8166
imp 5266 8167
imp 5263 8168
imp 4811 365
imp 662 8170
all 8171
* 955 5
s 6103
= 8173 8174
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 219 8181
imp 5393 8182
imp 8172 8183
imp 5312 8184
all 8185
= 341 361
imp 8187 89
all 8188
imp 8189 89
imp 742 480
imp 662 8191
all 8192
* 987 5
* 4519 1
s 8195
= 8194 8196
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 219 8203
imp 749 8204
imp 8193 8205
imp 8190 8206
all 8207
all 8208
spec 770 112 1249
spec 8209 17 8210
spec 8186 17 8211
spec 8169 5 8212
mp 738 8213 1249
mp 745 8214 1249
spec 92 17 1249
mp 8157 8215 8216
mp 1008 8217 1249
= 7 226
imp 8219 89
all 8220
imp 8221 89
* 6208 17
s 8223
= 6240 8224
imp 8225 89
all 8226
imp 8227 89
imp 8222 8228
all 8229
imp 8230 89
all 8231
imp 8232 89
= 7 471
imp 8234 89
all 8235
imp 8236 89
* 5536 1
* 5567 17
s 8239
= 8238 8240
imp 8241 89
all 8242
imp 8243 89
imp 8237 8244
all 8245
imp 8246 89
all 8247
imp 8248 89
* 127 8224
+ 8250 17
* 6208 8251
s 8252
= 6240 8253
imp 8254 89
all 8255
imp 8256 89
imp 8222 8257
all 8258
* 17 6065
+ 8260 1
spec 8247 8261 1249
* 987 1
= 8263 5
imp 8264 89
all 8265
imp 8266 89
s 6317
* 5918 8268
* 112 8268
+ 8270 5
* 5268 8271
s 8272
= 1 8253
* 6208 1
s 8275
* 127 8276
+ 8277 1
* 6208 8278
s 8279
* 6210 8276
= 8280 8281
* 5567 1
s 8283
* 5 8284
+ 8285 1
* 5567 8286
s 8287
* 5567 5
s 8289
* 8290 8284
= 8288 8291
all 8292
spec 781 5268 1249
spec 8293 112 8294
spec 8282 5 8295
refl 8273
law 8297
subst 8274 8273 8269 8296 8298
= 1 127
imp 8300 89
* 6210 8224
= 6240 8302
imp 8303 89
all 8304
imp 8305 89
* 5567 225
s 8307
= 8263 8308
imp 8309 89
all 8310
imp 8311 89
* 8308 5
= 8263 8313
imp 8314 89
all 8315
imp 8316 89
imp 8312 8317
= 6160 17
imp 8319 89
all 8320
imp 8321 89
= 6160 69
imp 8323 89
all 8324
imp 8325 89
imp 8322 8326
all 8327
* 193 470
s 8329
spec 682 8330 1249
spec 8328 5918 8331
spec 8318 8268 8332
= 7 225
imp 8334 89
all 8335
imp 8336 89
= 8238 8308
imp 8338 89
all 8339
imp 8340 89
imp 6237 8341
spec 8342 1 1249
spec 210 1 1249
spec 209 127 8344
spec 685 1 1249
spec 684 127 8346
mp 8222 8347 1249
mp 4666 8345 8348
mp 8301 8349 1249
mp 8337 8343 8350
mp 6244 8333 8351
mp 8306 1249 8352
intro 8353
* 5567 112
s 8355
* 8308 8356
= 8238 8357
imp 8358 89
all 8359
imp 8360 89
subst 1123 1 127 1249 1271
* 471 476
s 8363
* 8364 1
= 8365 5
imp 8366 89
all 8367
imp 8368 89
* 8268 5918
= 1 8302
* 6210 1
* 1 6210
= 8372 8373
spec 66 5918 1249
spec 8374 8268 8375
refl 8269
law 8377
subst 8371 8269 8370 8376 8378
* 4489 1
= 8380 8224
imp 8381 89
all 8382
imp 8383 89
= 8365 8356
imp 8385 89
all 8386
imp 8387 89
* 8356 5
= 8365 8389
imp 8390 89
all 8391
imp 8392 89
imp 8388 8393
* 1085 525
s 8395
* 8396 1
= 8397 17
imp 8398 89
all 8399
imp 8400 89
= 8397 69
imp 8402 89
all 8403
imp 8404 89
imp 8401 8405
all 8406
spec 682 4460 1249
spec 8407 8268 8408
spec 8394 5918 8409
* 4460 17
= 8411 8268
spec 8382 17 1249
mp 8412 8413 1249
intro 8414
mp 8384 8410 8415
subst 8369 8370 8269 8379 8416
subst 8361 127 1 8362 8417
mp 8306 1249 8418
intro 8419
mp 8301 8354 8420
intro 8421
dne 8422
subst 8267 8269 8273 8299 8423
intro 8424
gen 8425
mp 8259 8262 8426
intro 8427
mp 8249 1249 8428
intro 8429
gen 8430
mp 8150 1249 8431
intro 8432
dne 8433
mp 8233 1249 8434
intro 8435
gen 8436
mp 8153 8218 8437
intro 8438
dne 8439
mp 8146 1249 8440
intro 8441
gen 8442
mp 8072 8131 8443
intro 8444
dne 8445
intro 8446
intro 8447
gen 8448
mp 8087 8127 8449
mp 8075 8079 8450
intro 8451
intro 8452
gen 8453
gen 8454
mp 807 8068 8455
intro 8456
s 148
* 17 8458
+ 8459 5
* 112 8460
s 8461
= 8462 1
* 17 17
* 5 8464
* 1 8465
* 1 17
+ 8467 7147
+ 8466 8468
+ 51 8469
s 727
* 8471 8458
= 1 8472
= 8472 1
+ 51 7147
+ 51 8467
* 8475 8476
+ 51 7125
+ 51 7123
* 8478 8479
= 8480 1
+ 8466 7147
+ 8476 8482
* 5 7128
+ 8484 7125
+ 8479 8485
= 8486 1
+ 8467 8482
+ 51 8488
+ 7123 8485
+ 51 8490
= 8491 341
+ 8484 1
+ 7123 8493
+ 7123 1
+ 8484 8495
= 8494 8496
+ 7148 8
+ 7148 1
+ 5 8499
= 8498 8500
all 8501
spec 34 8467 1249
spec 8502 8466 8503
spec 8497 7147 8504
refl 8489
law 8506
subst 8492 8488 8469 8505 8507
+ 8479 1
+ 51 8495
= 8509 8510
+ 6665 1
= 8512 7973
all 8513
spec 23 51 1249
spec 8514 8467 8515
spec 8511 8482 8516
subst 8487 8489 8470 8508 8517
* 51 8476
* 7147 8476
+ 8519 8520
* 51 8479
* 7125 8479
+ 8522 8523
= 8524 1
+ 8476 8520
+ 8479 8523
= 8527 8509
= 8523 1
+ 7147 8466
+ 7125 1
+ 1 7125
= 8531 8532
spec 15 7147 1249
spec 8533 8466 8534
* 7147 8467
+ 7438 8536
* 7125 51
* 7125 7123
+ 8538 8539
= 8540 1
+ 7147 8536
+ 7125 8539
= 8543 8531
= 8539 1
* 1 8464
* 5 8546
* 5 7127
* 17 8548
= 8549 1
* 64 8464
spec 7447 8464 7448
* 59 8464
* 69 7127
* 1 7127
= 8554 8555
= 70 8467
spec 66 5 1249
spec 8557 1 8558
refl 8553
law 8560
subst 8556 59 64 8559 8561
= 1 8554
* 148 1
* 112 59
= 8564 8565
all 8566
spec 86 5 1249
spec 8567 1 8568
spec 84 8464 8569
subst 8563 8553 8547 8570 8561
subst 8550 8553 8551 8562 8571
subst 8550 8551 8466 8552 8572
* 17 8467
* 5 8574
* 112 7123
* 17 8576
= 8577 70
= 8576 1
* 8467 17
* 7123 1
* 5 671
= 8581 8582
spec 85 17 6991
spec 8583 17 8584
* 70 17
* 148 112
= 8587 7630
= 671 7630
spec 66 17 1249
spec 8589 1 8590
refl 8586
law 8592
subst 8588 70 8467 8591 8593
= 1 8587
spec 7377 1 7378
spec 8566 17 8596
subst 8595 8586 8574 8597 8593
subst 8579 8586 8580 8594 8598
subst 8579 8580 8546 8585 8599
refl 8575
law 8601
subst 8578 8574 8546 8600 8602
* 17 671
= 7465 8604
spec 8567 17 8568
spec 8605 8467 8606
subst 8545 8575 8547 8603 8607
subst 8545 8547 8466 8573 8608
refl 8542
law 8610
subst 8544 8536 8466 8609 8611
+ 1 8539
= 8540 8613
spec 53 7147 1249
refl 8537
law 8616
subst 8614 7438 7147 8615 8617
subst 8541 8542 8530 8612 8618
* 7125 341
+ 8538 7465
= 8620 8621
* 7150 8
* 7150 5
+ 8624 7371
= 8623 8625
all 8626
spec 74 7147 1249
spec 8627 51 8628
spec 8622 8467 8629
subst 8529 8537 8530 8619 8630
subst 8529 8530 8482 8535 8631
refl 8526
law 8633
subst 8528 8520 8482 8632 8634
+ 1 8523
= 8524 8636
= 8522 1
* 51 51
* 51 8467
+ 8639 8640
* 51 7123
+ 8639 8642
= 8643 1
+ 51 8640
+ 51 8642
= 8646 341
spec 56 8467 1249
refl 8645
law 8649
subst 8647 8640 8467 8648 8650
+ 1 8642
= 8643 8652
spec 56 51 1249
refl 8641
law 8655
subst 8653 8639 51 8654 8656
subst 8644 8645 8476 8651 8657
* 51 341
+ 8639 55
= 8659 8660
spec 7942 51 7943
spec 8661 8467 8662
subst 8638 8641 8476 8658 8663
refl 8521
law 8665
subst 8637 8519 8476 8664 8666
subst 8525 8526 8483 8635 8667
* 8478 1
+ 55 7465
= 8669 8670
spec 6669 7147 6670
spec 8671 8476 8672
subst 8481 8521 8483 8668 8673
subst 8481 8483 8470 8518 8674
* 8475 772
* 8478 8458
= 8677 8669
= 8458 1
+ 8467 51
+ 1 7123
= 8495 8681
spec 15 8467 1249
spec 8682 51 8683
s 8467
+ 7123 51
= 1 8686
= 8686 1
+ 8467 0
s 8689
+ 7123 0
s 8691
= 8692 193
add0 8467
law 8694
refl 8690
law 8696
subst 8693 8689 8467 8695 8697
addS 8467 0
law 8699
subst 8688 8690 8685 8698 8700
refl 8680
law 8702
subst 8687 8680 8685 8701 8703
= 8458 193
refl 772
law 8706
subst 8705 70 8467 8591 8707
subst 8679 8685 8680 8704 8708
subst 8679 8680 8476 8684 8709
refl 8676
law 8711
subst 8678 772 8476 8710 8712
* 1 8458
= 8472 8714
= 8471 1
+ 7147 51
spec 8533 51 8534
s 7147
+ 7125 51
= 1 8720
= 8720 1
+ 7147 0
s 8723
+ 7125 0
s 8725
= 8726 193
add0 7147
law 8728
refl 8724
law 8730
subst 8727 8723 7147 8729 8731
addS 7147 0
law 8733
subst 8722 8724 8719 8732 8734
refl 8717
law 8736
subst 8721 8717 8719 8735 8737
= 8471 193
spec 8589 5 8590
refl 777
law 8741
subst 8739 69 7147 8740 8742
subst 8716 8719 8717 8738 8743
subst 8716 8717 8475 8718 8744
refl 778
law 8746
subst 8715 777 8475 8745 8747
subst 8474 8676 8477 8713 8748
subst 8474 8477 8470 8675 8749
subst 8473 778 8470 8750 8747
+ 8469 51
+ 7123 7125
+ 8484 8753
+ 8754 51
= 8755 1
+ 51 8468
+ 8466 8757
+ 8484 341
+ 51 8493
= 8759 8760
* 17 7153
+ 8762 8
+ 8762 1
+ 5 8764
= 8763 8765
all 8766
spec 34 8466 1249
spec 8767 51 8768
spec 8761 8468 8769
+ 8468 51
+ 8466 8771
+ 8753 51
+ 8484 8773
= 8774 8493
= 8773 1
+ 8467 8475
+ 7123 341
= 8778 8510
spec 8502 51 8503
spec 8779 7147 8780
+ 8467 8717
+ 7123 8720
= 8783 8495
refl 8782
law 8785
subst 8784 8717 8475 8718 8786
+ 8753 1
+ 7123 8531
= 8788 8789
+ 7148 5
+ 8791 1
= 8792 8498
all 8793
spec 23 8467 1249
spec 8794 7147 8795
spec 8790 51 8796
subst 8776 8782 8777 8787 8797
subst 8776 8777 8757 8781 8798
refl 8772
law 8800
subst 8775 8771 8757 8799 8801
+ 8754 1
+ 8484 8788
= 8803 8804
+ 8762 5
+ 8806 1
= 8807 8763
all 8808
spec 23 8466 1249
spec 8809 8468 8810
spec 8805 51 8811
subst 8756 8772 8758 8802 8812
subst 8756 8758 8470 8770 8813
s 8469
= 1 8755
+ 8469 0
s 8817
+ 8754 0
s 8819
= 8820 193
add0 8469
law 8822
refl 8818
law 8824
subst 8821 8817 8469 8823 8825
addS 8469 0
law 8827
subst 8756 8818 8815 8826 8828
refl 8752
law 8830
subst 8816 8752 8815 8829 8831
= 8462 193
= 8461 1
* 1 7147
+ 8835 5
+ 1 8836
* 17 8837
* 5 7125
+ 8839 17
+ 5 8840
* 112 8841
= 8842 1
* 17 8836
+ 70 8844
* 112 8840
+ 148 8846
= 8847 1
+ 8467 8844
+ 7123 8846
= 8850 8495
= 8846 1
* 17 8835
+ 8853 69
* 112 8839
+ 8855 727
= 8856 1
+ 8466 69
+ 8484 727
= 8859 8493
refl 8858
law 8861
subst 8860 69 7147 8740 8862
+ 1 727
= 8856 8864
= 8855 1
* 17 7147
* 1 8867
* 5 7830
= 8869 59
= 7830 1
* 7147 17
spec 8605 17 8606
* 69 17
= 7836 7630
refl 8874
law 8876
subst 8875 69 7147 8740 8877
= 1 7836
* 727 1
* 112 70
= 8880 8881
spec 7377 5 7378
spec 8882 17 8883
subst 8879 8874 8867 8884 8877
subst 8871 8874 8872 8878 8885
subst 8871 8872 8465 8873 8886
refl 8868
law 8888
subst 8870 8867 8465 8887 8889
* 8467 7147
spec 8583 7147 8584
* 70 7147
* 148 7125
= 8894 7126
refl 8893
law 8896
subst 8895 70 8467 8591 8897
= 1 8894
spec 8566 7147 8596
subst 8899 8893 8853 8900 8897
subst 8866 8893 8891 8898 8901
subst 8866 8891 8868 8892 8902
subst 8866 8868 8466 8890 8903
refl 8854
law 8905
subst 8865 8853 8466 8904 8906
subst 8857 8858 8482 8863 8907
+ 8839 1
* 112 8909
+ 8855 671
= 8910 8911
spec 7344 8835 7345
spec 8912 5 8913
subst 8852 8854 8482 8908 8914
refl 8849
law 8916
subst 8851 8844 8482 8915 8917
+ 1 8846
= 8847 8919
refl 8845
law 8921
subst 8920 70 8467 8591 8922
subst 8848 8849 8488 8918 8923
spec 7344 1 7345
spec 6515 8836 8925
subst 8843 8845 8488 8924 8926
subst 8843 8488 8469 8505 8927
= 8461 671
= 8460 1
+ 8836 1
+ 8840 5
= 8932 1
+ 8835 13
+ 8839 8
+ 5 8909
= 8935 8936
* 17 7150
+ 8938 8
+ 8938 1
+ 5 8940
= 8939 8941
all 8942
spec 34 8835 1249
spec 8943 1 8944
spec 8937 5 8945
+ 8835 8
+ 8839 18
= 8948 8909
refl 8947
law 8950
subst 8949 8 13 6708 8951
+ 8840 1
+ 8839 25
= 8953 8954
+ 8938 5
+ 8956 1
= 8957 8939
all 8958
spec 23 8835 1249
spec 8959 5 8960
spec 8955 1 8961
subst 8933 8947 8934 8952 8962
subst 8933 8934 8837 8946 8963
= 8460 13
= 8459 1
* 5 8476
* 17 8479
= 8968 1
+ 5 8835
spec 5823 8835 5824
* 5 8467
+ 6499 8972
* 17 7123
+ 6502 8974
= 8975 1
+ 5 8972
+ 17 8974
= 8978 25
= 8974 1
* 64 17
spec 7447 17 7448
* 59 17
* 69 112
= 8984 7630
refl 8983
law 8986
subst 8985 59 64 8559 8987
= 1 8984
spec 84 17 8569
subst 8989 8983 8972 8990 8987
subst 8980 8983 8981 8988 8991
subst 8980 8981 8835 8982 8992
refl 8977
law 8994
subst 8979 8972 8835 8993 8995
+ 1 8974
= 8975 8997
refl 8973
law 8999
subst 8998 6499 5 6525 9000
subst 8976 8977 8970 8996 9001
spec 6532 8467 6533
subst 8969 8973 8970 9002 9003
subst 8969 8970 8836 8971 9004
= 8459 70
refl 773
law 9007
subst 9006 772 8476 8710 9008
subst 8966 8967 8836 9005 9009
refl 774
law 9011
subst 8965 773 8836 9010 9012
subst 8930 8931 8837 8964 9013
refl 775
law 9015
subst 8929 774 8837 9014 9016
subst 8834 8838 8469 8928 9017
refl 776
law 9019
subst 8833 775 8469 9018 9020
subst 8463 8815 8752 8832 9021
subst 8463 8752 8470 8814 9022
subst 8463 8470 778 8751 9023
gen 9024
gen 9025
gen 9026
mp 782 8457 9027
intro 9028
* 3545 5
* 4460 1
s 9031
= 9030 9032
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
= 58 225
imp 9040 89
all 9041
spec 5265 193 1249
spec 445 1 1249
mp 445 9043 9044
= 113 127
imp 9046 89
all 9047
imp 9048 89
imp 906 186
imp 5108 9050
spec 2566 17 2567
spec 9051 112 9052
+ 193 5
= 9054 17
spec 787 5 1249
+ 6 17
= 9057 1
+ 51 13
+ 168 5
= 1 9060
= 9060 1
+ 2358 5
= 9063 1
+ 51 18
= 9065 341
refl 7973
law 9067
subst 9066 8 13 6708 9068
+ 2358 1
+ 51 25
= 9070 9071
spec 8514 5 8515
spec 9072 1 9073
subst 9064 7973 9059 9069 9074
= 9060 13
= 168 1
+ 5 51
spec 5823 51 5824
= 1 2383
= 2383 1
s 1849
= 2391 193
refl 9082
law 9084
subst 9083 1849 5 1854 9085
addS 5 0
law 9087
subst 9081 9082 6 9086 9088
refl 9078
law 9090
subst 9080 9078 6 9089 9091
subst 9077 9078 6665 9079 9092
refl 7
law 9094
subst 9076 6 6665 9093 9095
subst 9062 8512 9059 9075 9096
subst 9061 7 9059 9097 9095
+ 341 5
spec 8514 1 8515
spec 8513 5 9100
= 9057 42
+ 1 51
spec 15 1 1249
spec 14 51 9104
= 1 9078
= 9078 1
+ 1 0
s 9108
= 9082 193
add0 1
law 9111
refl 9109
law 9113
subst 9110 9108 1 9112 9114
addS 1 0
law 9116
subst 9107 9109 193 9115 9117
refl 9103
law 9119
subst 9106 9103 193 9118 9120
subst 2571 9103 341 9105 9121
refl 9054
law 9123
subst 9102 193 341 9122 9124
subst 9058 9099 9059 9101 9125
subst 9058 9059 7 9098 9126
subst 9058 7 17 1249 9127
mp 9055 9056 9128
intro 9129
mp 789 9053 9130
mp 9049 9131 1249
mp 5845 9045 9132
* 5414 5
s 8380
= 9134 9135
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
* 3545 1
* 3544 3544
* 3544 9144
s 9145
= 9143 9146
imp 9147 89
all 9148
= 341 3544
imp 9150 89
all 9151
imp 9152 89
spec 725 750 1249
= 341 231
imp 9155 89
all 9156
imp 9157 89
imp 662 9158
imp 6012 9159
spec 669 168 1249
spec 9160 225 9161
mp 6008 9162 6043
mp 5312 9163 1249
mp 9153 9154 9164
* 226 476
s 9166
* 9167 5
s 8365
= 9168 9169
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
* 223 17
* 223 5413
* 9177 9178
+ 9179 5
* 5414 9180
= 9181 9135
imp 9182 89
all 9183
imp 9184 89
* 246 3544
* 1517 9186
+ 9187 1
spec 9174 9188 1249
* 3545 9188
* 4460 9187
s 9191
= 9190 9192
spec 9183 9187 1249
= 9181 1
* 3545 9187
+ 9196 9143
* 5414 9179
+ 9198 9134
= 9199 1
+ 9196 9146
* 5413 5413
* 5413 9202
s 9203
+ 9198 9204
= 9205 1
* 859 9187
s 9207
+ 9196 9208
* 4373 9179
s 9210
+ 9198 9211
= 9212 1
+ 3545 859
* 9214 9187
s 9215
+ 5414 4373
* 9217 9179
s 9218
* 1 9179
s 9220
= 9219 9221
= 1 4489
= 4489 1
+ 246 168
* 9225 470
s 9226
+ 223 246
* 9228 361
s 9229
= 9230 1
+ 3544 859
s 9232
= 1 9217
+ 5414 1
+ 5413 1
s 9236
= 9235 9237
spec 11 3544 1249
spec 9238 859 9239
refl 9214
law 9241
subst 9234 9214 9233 9240 9242
= 9230 193
* 9228 1
+ 234 251
= 9245 9246
+ 226 5
* 9248 1
* 226 1
+ 9250 59
= 9249 9251
all 9252
spec 80 246 1249
spec 9253 168 9254
spec 9247 470 9255
refl 9227
law 9257
subst 9244 9226 9232 9256 9258
subst 9231 9233 9214 9243 9259
* 1 361
s 9261
= 4489 9262
+ 246 17
s 9264
= 1 9228
addS 246 17
law 9267
refl 9225
law 9269
subst 9266 9225 9265 9268 9270
= 226 193
+ 223 112
= 1 9273
refl 9264
law 9275
subst 9274 9264 127 1249 9276
refl 223
law 9278
subst 9272 127 9264 9277 9279
subst 6677 9265 9225 9271 9280
refl 4460
law 9282
subst 9263 223 9225 9281 9283
subst 9224 9227 9214 9260 9284
subst 9223 4460 9214 9285 9283
refl 9216
law 9287
subst 9222 9214 4460 9286 9288
+ 9196 9207
s 9290
+ 9198 9210
s 9292
= 9293 193
= 1 9218
* 9217 1
* 5414 1
* 4373 1
+ 9297 9298
= 9296 9299
+ 9167 5
* 9301 1
* 9167 1
+ 9303 59
= 9302 9304
all 9305
spec 80 3545 1249
spec 9306 859 9307
spec 9300 9187 9308
refl 9215
law 9310
subst 9295 9215 9290 9309 9311
refl 9291
law 9313
subst 9294 9290 9215 9312 9314
addS 9196 9207
law 9316
subst 9213 9291 9216 9315 9317
subst 9213 9216 9192 9289 9318
+ 9198 193
= 9205 9320
= 1 9210
= 9210 1
* 168 1517
* 470 9186
* 9324 9325
* 361 9178
* 1 9327
= 9328 9203
* 246 9177
= 1 9330
= 9330 1
* 168 5
* 246 9333
* 246 17
* 223 9335
= 9336 234
refl 9334
law 9338
subst 9337 9333 470 1249 9339
+ 8839 7123
+ 7147 9341
+ 5 9342
= 1 9336
= 9336 1
+ 5 7147
* 2360 9346
* 2296 7130
= 9348 1
+ 9346 9341
+ 7130 1
+ 17 8531
= 9351 9352
spec 6405 7147 6406
spec 9353 9341 9354
* 51 9346
* 112 9346
+ 9356 9357
* 51 7130
* 127 7130
+ 9359 9360
= 9361 1
+ 9346 9357
+ 7130 9360
= 9364 9351
= 9360 1
+ 7123 8839
+ 1 7148
= 8499 9368
spec 15 7123 1249
spec 9369 8839 9370
* 112 7147
+ 148 9372
* 127 7125
+ 146 9374
= 9375 1
+ 7123 9372
+ 7148 9374
= 9378 8499
= 9374 1
* 5 727
* 17 7118
= 9382 70
refl 9381
law 9384
subst 9383 727 7125 7535 9385
* 7123 17
* 7148 1
* 17 6994
= 9388 9389
spec 8567 112 8568
spec 9390 17 9391
* 148 17
* 146 112
= 9394 7630
refl 9393
law 9396
subst 9395 148 7123 7871 9397
= 1 9394
* 146 1
* 127 70
= 9400 9401
spec 7846 5 7847
spec 9402 17 9403
subst 9399 9393 9372 9404 9397
subst 9380 9393 9387 9398 9405
subst 9380 9387 9381 9392 9406
subst 9380 9381 8839 9386 9407
refl 9377
law 9409
subst 9379 9372 8839 9408 9410
+ 1 9374
= 9375 9412
refl 9373
law 9414
subst 9413 148 7123 7871 9415
subst 9376 9377 9367 9411 9416
* 127 25
+ 146 6994
= 9418 9419
* 225 8
+ 6996 6662
= 9421 9422
all 9423
spec 74 112 1249
spec 9424 5 9425
spec 9420 7147 9426
subst 9366 9373 9367 9417 9427
subst 9366 9367 9341 9371 9428
refl 9363
law 9430
subst 9365 9357 9341 9429 9431
+ 1 9360
= 9361 9433
= 9359 1
* 51 7147
+ 342 9436
+ 3429 7917
= 9438 1
+ 5 9436
+ 17 7917
= 9441 25
spec 56 7147 1249
refl 9440
law 9444
subst 9442 9436 7147 9443 9445
+ 1 7917
= 9438 9447
refl 9437
law 9449
subst 9448 342 5 7931 9450
subst 9439 9440 9346 9446 9451
spec 7938 7147 7944
subst 9435 9437 9346 9452 9453
refl 9358
law 9455
subst 9434 9356 9346 9454 9456
subst 9362 9363 9350 9432 9457
spec 8039 9346 8040
subst 9349 9358 9350 9458 9459
subst 9349 9350 9343 9355 9460
* 2360 9333
* 2296 9335
= 9463 8037
= 9335 1
* 2358 5
* 2360 17
= 9467 1
+ 342 69
+ 3429 727
= 9470 1
+ 5 69
+ 17 727
= 9473 25
refl 9472
law 9475
subst 9474 69 7147 8740 9476
= 9470 8864
refl 9469
law 9479
subst 9478 342 5 7931 9480
subst 9471 9472 9346 9477 9481
= 8018 8021
spec 6669 17 6670
spec 9483 5 9484
subst 9468 9469 9346 9482 9485
= 9335 8467
refl 9333
law 9488
subst 9487 168 2358 2404 9489
subst 9465 9466 9346 9486 9490
refl 9462
law 9492
subst 9464 9333 9346 9491 9493
* 1 9335
= 9336 9495
subst 9496 246 2360 7507 9339
subst 9345 9462 9347 9494 9497
subst 9345 9347 9343 9461 9498
subst 9344 9334 9343 9499 9339
+ 5 7123
* 2358 9501
+ 17 7148
* 2360 9503
= 9504 1
+ 7147 8839
+ 9501 9506
+ 7125 8938
+ 9503 9508
= 9509 1
+ 7123 9506
+ 5 9511
+ 7148 9508
+ 17 9513
= 9514 25
= 9513 1
+ 7147 9367
+ 7148 8938
+ 7125 9518
= 9519 8531
refl 9517
law 9521
subst 9520 9367 9341 9371 9522
+ 7148 8531
+ 7125 8499
= 9524 9525
+ 7257 8
+ 7257 1
+ 5 9528
= 9527 9529
all 9530
spec 34 7123 1249
spec 9531 7147 9532
spec 9526 8839 9533
subst 9516 9517 9342 9523 9534
refl 9512
law 9536
subst 9515 9511 9342 9535 9537
+ 9503 1
+ 17 8499
= 9539 9540
spec 6405 7123 6406
spec 9541 9506 9542
subst 9510 9512 9343 9538 9543
* 51 9501
* 17 9501
+ 9545 9546
* 51 9503
* 112 9503
+ 9548 9549
= 9550 1
+ 9501 9546
+ 9503 9549
= 9553 9539
= 9549 1
+ 69 8974
* 112 7148
+ 727 9557
= 9558 1
+ 7147 8974
+ 7125 9557
= 9561 8531
= 9557 1
* 7147 112
spec 8605 112 8606
* 727 127
= 9566 6986
refl 8984
law 9568
subst 9567 69 7147 8740 9569
= 1 9566
spec 8882 112 8883
subst 9571 8984 8974 9572 9569
subst 9563 8984 9564 9570 9573
subst 9563 9564 8839 9565 9574
refl 9560
law 9576
subst 9562 8974 8839 9575 9577
+ 1 9557
= 9558 9579
refl 9556
law 9581
subst 9580 69 7147 8740 9582
subst 9559 9560 9506 9578 9583
* 112 25
+ 727 671
= 9585 9586
spec 7344 5 7345
spec 9587 7123 9588
subst 9555 9556 9506 9584 9589
refl 9552
law 9591
subst 9554 9546 9506 9590 9592
+ 1 9549
= 9550 9594
= 9548 1
+ 342 8642
* 51 7148
+ 3429 9598
= 9599 1
+ 5 8642
+ 17 9598
= 9602 25
spec 56 7123 1249
refl 9601
law 9605
subst 9603 8642 7123 9604 9606
+ 1 9598
= 9599 9608
refl 9597
law 9610
subst 9609 342 5 7931 9611
subst 9600 9601 9501 9607 9612
spec 7938 7123 7944
subst 9596 9597 9501 9613 9614
refl 9547
law 9616
subst 9595 9545 9501 9615 9617
subst 9551 9552 9507 9593 9618
spec 9483 9501 9484
subst 9505 9547 9507 9619 9620
subst 9505 9507 9343 9544 9621
* 2358 1517
* 2360 9177
= 9624 8018
= 9177 1
* 2360 5
* 2296 17
= 9628 1
+ 342 148
+ 3429 146
= 9631 1
+ 5 148
+ 17 146
= 9634 25
refl 9633
law 9636
subst 9635 148 7123 7871 9637
+ 1 146
= 9631 9639
refl 9630
law 9641
subst 9640 342 5 7931 9642
subst 9632 9633 9501 9638 9643
spec 8039 5 8040
subst 9629 9630 9501 9644 9645
= 9177 8467
refl 1517
law 9648
subst 9647 246 2360 7507 9649
subst 9626 9627 9501 9646 9650
refl 9623
law 9652
subst 9625 1517 9501 9651 9653
* 1 9177
= 9330 9655
refl 9324
law 9657
subst 9656 168 2358 2404 9658
subst 9332 9623 9502 9654 9659
subst 9332 9502 9343 9622 9660
subst 9332 9343 9334 9500 9661
subst 9332 9334 3544 9340 9662
subst 9331 9324 3544 9663 9658
* 5413 1
= 9665 9203
= 1 9327
= 9327 1
* 470 246
* 9669 3544
* 361 223
* 9671 5413
* 1 5413
= 9672 9673
* 361 1
= 9675 9261
spec 66 470 1249
spec 9676 246 9677
refl 9670
law 9679
subst 9674 9669 3544 9678 9680
= 1 9672
* 9671 1
* 361 234
= 9683 9684
* 476 5
* 9686 1
* 476 59
= 9687 9688
all 9689
spec 86 470 1249
spec 9690 246 9691
spec 9685 3544 9692
subst 9682 9670 9325 9693 9680
subst 9668 9670 9144 9681 9694
refl 9325
law 9696
subst 9667 9325 9144 9695 9697
refl 9145
law 9699
subst 9666 9144 9325 9698 9700
subst 9329 3544 9324 9664 9701
* 9177 1
* 4373 9703
* 9330 9675
= 9704 9705
* 4419 59
* 476 1
* 231 9708
= 9707 9709
all 9710
* 226 17
* 9712 59
* 542 70
= 9713 9714
all 9715
all 9716
spec 733 168 1249
spec 9717 470 9718
spec 9711 1517 9719
spec 9706 9186 9720
subst 9323 9326 9145 9702 9721
refl 9207
law 9723
subst 9322 9207 9145 9722 9724
refl 9201
law 9726
subst 9321 9145 9207 9725 9727
subst 9206 9209 9192 9319 9728
+ 9198 1
= 9199 9730
refl 9197
law 9732
subst 9731 9143 9146 1249 9733
subst 9200 9201 9192 9729 9734
+ 9179 1
* 5414 9736
+ 9198 9297
= 9737 9738
* 9167 8
+ 9168 9303
= 9740 9741
all 9742
spec 74 3545 1249
spec 9743 9187 9744
spec 9739 1 9745
subst 9195 9197 9192 9735 9746
mp 9193 9194 9747
intro 9748
mp 9185 9189 9749
intro 9750
mp 9176 1249 9751
intro 9752
gen 9753
mp 9149 9165 9754
intro 9755
dne 9756
mp 9142 1249 9757
intro 9758
gen 9759
mp 9042 9133 9760
intro 9761
dne 9762
mp 9039 1249 9763
intro 9764
gen 9765
mp 218 1249 9766
intro 9767
dne 9768
intro 9769
intro 9770
intro 9771
intro 9772
gen 9773
gen 9774
gen 9775
gen 9776
mp 771 9029 9777
intro 9778
* 7118 69
= 9780 1
* 112 83
* 112 69
* 127 9783
= 9784 1
* 112 7446
* 146 148
= 1 9787
spec 9402 70 9403
refl 729
law 9790
subst 9788 729 9786 9789 9791
= 9784 6994
= 9783 1
* 17 148
= 1 9795
= 9795 1
= 9795 70
refl 7446
law 9799
subst 9798 70 8467 8591 9800
subst 9797 8972 8835 8993 9801
subst 9796 7446 8835 9802 9800
* 17 64
= 9372 1
* 1 69
= 9381 59
refl 9806
law 9808
subst 9807 69 7147 8740 9809
* 8467 5
spec 8583 5 8584
* 70 5
= 9393 8467
refl 9813
law 9815
subst 9814 70 8467 8591 9816
= 1 9393
spec 8566 5 8596
subst 9818 9813 9804 9819 9816
subst 9805 9813 9811 9817 9820
subst 9805 9811 9806 9812 9821
subst 9805 9806 8835 9810 9822
= 9783 671
refl 83
law 9825
subst 9824 59 64 8559 9826
subst 9794 9804 8835 9823 9827
subst 9794 8835 7446 9803 9828
refl 9782
law 9830
subst 9793 83 7446 9829 9831
subst 9785 9786 729 9792 9832
spec 7845 59 7848
subst 9781 9782 729 9833 9834
gen 9835
gen 9836
gen 9837
gen 9838
mp 734 9779 9839
intro 9840
spec 716 1 1249
mp 662 9842 1249
* 168 1
* 17 8464
s 9845
= 9844 9846
imp 9847 89
all 9848
imp 9849 89
s 59
* 6 9851
= 9852 720
spec 9848 9851 1249
s 64
* 193 9855
* 1 1
* 1 9857
s 9858
= 9856 9859
subst 1858 5 193 1249 1860
* 6 5
s 9862
* 374 9863
= 9864 1
+ 9857 9858
+ 9857 9866
+ 9857 9867
+ 1 9868
+ 1 9869
+ 1 9870
+ 51 9871
+ 51 9872
* 193 193
* 193 9874
s 9875
* 6 6
* 6 9877
s 9878
= 1 9879
= 9879 1
+ 9872 51
+ 718 719
+ 718 9883
+ 718 9884
+ 5 9885
+ 5 9886
+ 5 9887
+ 51 9888
+ 9889 51
= 9890 1
+ 9871 51
+ 51 9892
+ 9888 51
+ 51 9894
= 9895 341
= 9894 1
+ 51 9870
+ 1 9898
spec 7974 9870 7976
+ 9870 51
+ 1 9901
+ 9887 51
+ 5 9903
= 9904 8
= 9903 1
+ 51 9869
+ 1 9907
spec 7974 9869 7976
+ 9869 51
+ 1 9910
+ 9886 51
+ 5 9912
= 9913 8
= 9912 1
+ 51 9868
+ 1 9916
spec 7974 9868 7976
+ 9868 51
+ 1 9919
+ 9885 51
+ 5 9921
= 9922 8
= 9921 1
+ 51 9867
+ 9857 9925
+ 718 341
+ 718 1
+ 51 9928
= 9927 9929
+ 8464 8
+ 8464 1
+ 5 9932
= 9931 9933
all 9934
spec 34 9857 1249
spec 9935 51 9936
spec 9930 9867 9937
+ 9867 51
+ 9857 9939
+ 9884 51
+ 718 9941
= 9942 9928
= 9941 1
+ 51 9866
+ 9857 9945
spec 9930 9866 9937
+ 9866 51
+ 9857 9948
+ 9883 51
+ 718 9950
= 9951 9928
= 9950 1
+ 51 9858
+ 9857 9954
spec 9930 9858 9937
+ 9858 51
+ 9857 9957
+ 719 51
+ 718 9959
= 9960 9928
+ 719 1
+ 1 719
= 9962 9963
spec 15 9858 1249
spec 9964 51 9965
refl 9958
law 9967
subst 9961 9957 9954 9966 9968
+ 9883 1
+ 718 9962
= 9970 9971
+ 8464 5
+ 9973 1
= 9974 9931
all 9975
spec 23 9857 1249
spec 9976 9858 9977
spec 9972 51 9978
subst 9953 9958 9955 9969 9979
subst 9953 9955 9945 9956 9980
refl 9949
law 9982
subst 9952 9948 9945 9981 9983
+ 9884 1
+ 718 9970
= 9985 9986
spec 9976 9866 9977
spec 9987 51 9988
subst 9944 9949 9946 9984 9989
subst 9944 9946 9925 9947 9990
refl 9940
law 9992
subst 9943 9939 9925 9991 9993
+ 9885 1
+ 718 9985
= 9995 9996
spec 9976 9867 9977
spec 9997 51 9998
subst 9924 9940 9926 9994 9999
subst 9924 9926 9916 9938 10000
refl 9920
law 10002
subst 9923 9919 9916 10001 10003
+ 9886 1
+ 5 9995
= 10005 10006
spec 22 9868 6448
spec 10007 51 10008
subst 9915 9920 9917 10004 10009
subst 9915 9917 9907 9918 10010
refl 9911
law 10012
subst 9914 9910 9907 10011 10013
+ 9887 1
+ 5 10005
= 10015 10016
spec 22 9869 6448
spec 10017 51 10018
subst 9906 9911 9908 10014 10019
subst 9906 9908 9898 9909 10020
refl 9902
law 10022
subst 9905 9901 9898 10021 10023
+ 9888 1
+ 5 10015
= 10025 10026
spec 22 9870 6448
spec 10027 51 10028
subst 9897 9902 9899 10024 10029
subst 9897 9899 9872 9900 10030
refl 9893
law 10032
subst 9896 9892 9872 10031 10033
+ 9889 1
+ 51 10025
= 10035 10036
spec 8514 9871 8515
spec 10037 51 10038
subst 9891 9893 9873 10034 10039
s 9872
= 1 9890
+ 9872 0
s 10043
+ 9889 0
s 10045
= 10046 193
add0 9872
law 10048
refl 10044
law 10050
subst 10047 10043 9872 10049 10051
addS 9872 0
law 10053
subst 9891 10044 10041 10052 10054
refl 9882
law 10056
subst 10042 9882 10041 10055 10057
= 9879 193
= 9878 1
+ 1 9857
+ 1 10061
+ 51 10062
* 341 10063
+ 5 718
+ 5 10065
+ 51 10066
* 6665 10067
= 10068 1
+ 1 9867
+ 10063 10070
+ 5 9884
+ 10067 10072
= 10073 1
+ 10062 10070
+ 51 10075
+ 10066 10072
+ 51 10077
= 10078 341
= 10077 1
+ 10061 10070
+ 1 10081
+ 10065 10072
+ 5 10083
= 10084 8
= 10083 1
+ 9857 10070
+ 1 10087
+ 718 10072
+ 5 10089
= 10090 8
+ 718 8
+ 5 9928
= 10092 10093
spec 9935 1 9936
spec 10094 9867 10095
refl 10088
law 10097
subst 10091 10087 9869 10096 10098
+ 10065 1
= 10100 10093
spec 22 9857 6448
spec 10101 10070 10102
subst 10086 10088 9870 10099 10103
refl 10082
law 10105
subst 10085 10081 9870 10104 10106
+ 10066 1
+ 5 10100
= 10108 10109
spec 22 10061 6448
spec 10110 10070 10111
subst 10080 10082 9871 10107 10112
refl 10076
law 10114
subst 10079 10075 9871 10113 10115
+ 10067 1
+ 51 10108
= 10117 10118
spec 8514 10062 8515
spec 10119 10070 10120
subst 10074 10076 9872 10116 10121
* 51 10063
* 1 10063
+ 10123 10124
* 51 10067
* 5 10067
+ 10126 10127
= 10128 1
+ 10063 10124
+ 10067 10127
= 10131 10117
= 10127 1
* 1 10062
+ 52 10134
* 5 10066
+ 6499 10136
= 10137 1
+ 1 10134
+ 5 10136
= 10140 8
= 10136 1
* 1 10061
+ 9857 10143
* 5 10065
+ 718 10145
= 10146 9928
* 5 8
+ 718 59
= 10148 10149
spec 73 1 6553
spec 10150 9857 10151
refl 10144
law 10153
subst 10147 10143 9866 10152 10154
spec 10150 10061 10151
subst 10142 10144 9867 10155 10156
refl 10139
law 10158
subst 10141 10134 9867 10157 10159
+ 1 10136
= 10137 10161
refl 10135
law 10163
subst 10162 52 1 6561 10164
subst 10138 10139 10070 10160 10165
spec 6568 10062 6569
subst 10133 10135 10070 10166 10167
refl 10130
law 10169
subst 10132 10124 10070 10168 10170
+ 1 10127
= 10128 10172
= 10126 1
* 51 10062
+ 8639 10175
* 51 10066
+ 8639 10177
= 10178 1
+ 51 10175
+ 51 10177
= 10181 341
= 10177 1
* 51 10061
+ 55 10184
* 51 10065
+ 342 10186
= 10187 1
+ 1 10184
+ 5 10186
= 10190 8
= 10186 1
* 51 9857
+ 55 10193
* 51 718
+ 342 10195
= 10196 1
+ 1 10193
+ 5 10195
= 10199 8
spec 56 9857 1249
refl 10198
law 10202
subst 10200 10193 9857 10201 10203
+ 1 10195
= 10196 10205
refl 10194
law 10207
subst 10206 55 1 7053 10208
subst 10197 10198 10061 10204 10209
spec 7942 1 7943
spec 7941 9857 10211
subst 10192 10194 10061 10210 10212
refl 10189
law 10214
subst 10191 10184 10061 10213 10215
+ 1 10186
= 10187 10217
refl 10185
law 10219
subst 10218 55 1 7053 10220
subst 10188 10189 10062 10216 10221
spec 7941 10061 10211
subst 10183 10185 10062 10222 10223
refl 10180
law 10225
subst 10182 10175 10062 10224 10226
+ 1 10177
= 10178 10228
refl 10176
law 10230
subst 10229 8639 51 8654 10231
subst 10179 10180 10063 10227 10232
spec 8661 10062 8662
subst 10174 10176 10063 10233 10234
refl 10125
law 10236
subst 10173 10123 10063 10235 10237
subst 10129 10130 10071 10171 10238
spec 6669 1 6670
spec 6668 10063 10240
subst 10069 10125 10071 10239 10241
subst 10069 10071 9872 10122 10242
* 341 9874
* 6665 9877
= 10245 6666
= 9877 1
* 341 341
* 6665 6665
= 10249 1
+ 341 10061
spec 8513 10061 9100
* 1 341
+ 8659 10253
* 51 6665
* 5 6665
+ 10255 10256
= 10257 1
+ 341 10253
+ 6665 10256
= 10260 8512
= 10256 1
+ 52 9857
+ 6499 718
+ 1 718
= 10264 10265
refl 10263
law 10267
subst 10266 52 1 6561 10268
spec 6568 1 6569
subst 10262 10263 10061 10269 10270
refl 10259
law 10272
subst 10261 10253 10061 10271 10273
+ 1 10256
= 10257 10275
= 10255 1
+ 8639 342
= 10278 1
+ 51 55
+ 51 342
= 10281 341
refl 10280
law 10283
subst 10282 55 1 7053 10284
+ 1 342
= 10278 10286
refl 8660
law 10288
subst 10287 8639 51 8654 10289
subst 10279 10280 341 10285 10290
spec 8661 1 8662
subst 10277 8660 341 10291 10292
refl 10254
law 10294
subst 10276 8659 341 10293 10295
subst 10258 10259 10251 10274 10296
spec 6668 341 10240
subst 10250 10254 10251 10297 10298
subst 10250 10251 10063 10252 10299
* 341 193
* 6665 6
= 10302 6666
refl 10301
law 10304
subst 10303 193 341 9122 10305
* 1 6
= 9877 10307
refl 9874
law 10309
subst 10308 193 341 9122 10310
subst 10247 10301 10248 10306 10311
subst 10247 10248 10063 10300 10312
refl 10244
law 10314
subst 10246 9874 10063 10313 10315
* 1 9877
= 9878 10317
refl 9875
law 10319
subst 10318 193 341 9122 10320
subst 10060 10244 10064 10316 10321
subst 10060 10064 9872 10243 10322
refl 9876
law 10324
subst 10059 9875 9872 10323 10325
subst 9881 10041 9882 10058 10326
subst 9881 9882 9873 10040 10327
subst 9880 9876 9873 10328 10325
+ 51 341
+ 51 10061
* 10330 10331
+ 51 6665
+ 51 10065
* 10333 10334
= 10335 1
+ 1 10070
+ 51 10337
+ 10331 10338
+ 5 10072
+ 51 10340
+ 10334 10341
= 10342 1
+ 10061 10338
+ 51 10344
+ 10065 10341
+ 51 10346
= 10347 341
= 10346 1
+ 9857 10338
+ 1 10350
+ 718 10341
+ 5 10352
= 10353 8
= 10352 1
+ 9857 10337
+ 51 10356
+ 718 10340
+ 51 10358
= 10359 341
= 10358 1
spec 10094 10070 10095
subst 10361 10088 9870 10099 10362
refl 10357
law 10364
subst 10360 10356 9870 10363 10365
spec 9930 10337 9937
subst 10355 10357 9898 10366 10367
refl 10351
law 10369
subst 10354 10350 9898 10368 10370
spec 10101 10338 10102
subst 10349 10351 9899 10371 10372
subst 10349 9899 9872 9900 10373
refl 10345
law 10375
subst 10348 10344 9872 10374 10376
+ 10334 1
+ 51 10100
= 10378 10379
spec 8514 10061 8515
spec 10380 10338 10381
subst 10343 10345 9873 10377 10382
* 51 10331
* 341 10331
+ 10384 10385
* 51 10334
* 6665 10334
+ 10387 10388
= 10389 1
+ 10331 10385
+ 10334 10388
= 10392 10378
= 10388 1
+ 1 9866
+ 10331 10395
+ 5 9883
+ 10334 10397
= 10398 1
+ 10061 10395
+ 51 10400
+ 10065 10397
+ 51 10402
= 10403 341
= 10402 1
+ 9857 10395
+ 1 10406
+ 718 10397
+ 5 10408
= 10409 8
spec 10094 9866 10095
refl 10407
law 10412
subst 10410 10406 10070 10411 10413
spec 10101 10395 10102
subst 10405 10407 10337 10414 10415
refl 10401
law 10417
subst 10404 10400 10337 10416 10418
spec 10380 10395 10381
subst 10399 10401 10338 10419 10420
* 1 10331
+ 10384 10422
* 5 10334
+ 10387 10424
= 10425 1
+ 10331 10422
+ 10334 10424
= 10428 10378
= 10424 1
+ 52 10143
+ 6499 10145
= 10432 1
+ 1 10143
+ 5 10145
= 10435 8
refl 10434
law 10437
subst 10436 10143 9866 10152 10438
+ 1 10145
= 10432 10440
refl 10431
law 10442
subst 10441 52 1 6561 10443
subst 10433 10434 10395 10439 10444
spec 6568 10061 6569
subst 10430 10431 10395 10445 10446
refl 10427
law 10448
subst 10429 10422 10395 10447 10449
+ 1 10424
= 10425 10451
= 10387 1
+ 8639 10184
+ 8639 10186
= 10455 1
+ 51 10184
+ 51 10186
= 10458 341
refl 10457
law 10460
subst 10459 10184 10061 10213 10461
= 10455 10217
refl 10454
law 10464
subst 10463 8639 51 8654 10465
subst 10456 10457 10331 10462 10466
spec 8661 10061 8662
subst 10453 10454 10331 10467 10468
refl 10423
law 10470
subst 10452 10384 10331 10469 10471
subst 10426 10427 10396 10450 10472
spec 6668 10331 10240
subst 10394 10423 10396 10473 10474
subst 10394 10396 10338 10421 10475
refl 10391
law 10477
subst 10393 10385 10338 10476 10478
+ 1 10388
= 10389 10480
refl 10386
law 10482
subst 10481 10384 10331 10469 10483
subst 10390 10391 10339 10479 10484
* 10333 1
+ 55 6666
= 10486 10487
spec 6669 341 6670
spec 10488 10331 10489
subst 10336 10386 10339 10485 10490
subst 10336 10339 9873 10383 10491
* 193 1
s 10493
* 10330 10494
* 10333 9863
= 10496 10486
= 9863 1
+ 10061 51
+ 10065 51
= 10500 1
+ 51 9857
+ 1 10502
spec 7974 9857 7976
+ 9857 51
+ 1 10505
+ 718 51
+ 5 10507
= 10508 8
= 9928 10265
spec 15 9857 1249
spec 10510 51 10511
refl 10506
law 10513
subst 10509 10505 10502 10512 10514
spec 10101 51 10102
subst 10501 10506 10503 10515 10516
subst 10501 10503 10331 10504 10517
s 10061
= 1 10500
+ 10061 0
s 10521
+ 10065 0
s 10523
= 10524 193
add0 10061
law 10526
refl 10522
law 10528
subst 10525 10521 10061 10527 10529
addS 10061 0
law 10531
subst 10501 10522 10519 10530 10532
refl 10499
law 10534
subst 10520 10499 10519 10533 10535
= 9863 193
= 9862 1
* 341 1
* 6665 5
= 10540 1
+ 55 9857
+ 342 718
= 10543 10265
refl 10542
law 10545
subst 10544 55 1 7053 10546
spec 6668 1 10240
subst 10541 10542 10061 10547 10548
= 9862 64
refl 10493
law 10551
subst 10550 193 341 9122 10552
subst 10538 10539 10061 10549 10553
refl 10494
law 10555
subst 10537 10493 10061 10554 10556
subst 10498 10519 10499 10536 10557
subst 10498 10499 10331 10518 10558
refl 10495
law 10560
subst 10497 10494 10331 10559 10561
* 1 9863
= 9864 10563
s 193
= 374 1
+ 341 51
+ 6665 51
= 10568 1
+ 51 9103
+ 51 9078
= 10571 341
refl 10570
law 10573
subst 10572 9103 341 9105 10574
spec 8513 51 9100
subst 10569 10570 10330 10575 10576
s 341
= 1 10568
+ 341 0
s 10580
+ 6665 0
s 10582
= 10583 193
add0 341
law 10585
refl 10581
law 10587
subst 10584 10580 341 10586 10588
addS 341 0
law 10590
subst 10569 10581 10578 10589 10591
refl 10567
law 10593
subst 10579 10567 10578 10592 10594
= 374 193
refl 10565
law 10597
subst 10596 193 341 9122 10598
subst 10566 10578 10567 10595 10599
subst 10566 10567 10330 10577 10600
* 10565 10494
refl 10602
law 10603
subst 10564 10565 10330 10601 10604
subst 9865 10495 10332 10562 10605
subst 9865 10332 9873 10492 10606
subst 9865 9873 9876 10329 10607
subst 9860 193 5 9861 10608
mp 9853 9854 10609
intro 10610
mp 9850 1249 10611
intro 10612
gen 10613
mp 196 9843 10614
intro 10615
dne 10616
intro 10617
gen 10618
mp 726 9841 10619
intro 10620
spec 198 1 1249
= 0 1
imp 10623 89
imp 662 10624
spec 189 0 1249
spec 10625 1 10626
mp 662 10627 1249
subst 1123 1 0 1249 1271
mp 10623 10628 10629
intro 10630
mp 192 10622 10631
intro 10632
gen 10633
mp 717 10621 10634
intro 10635
= 8 246
imp 10637 89
all 10638
imp 10639 89
imp 10640 701
imp 662 10641
all 10642
imp 10643 705
imp 10644 89
imp 10645 89
imp 662 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 713 10651
all 10652
= 8 0
imp 10654 89
all 10655
imp 10656 89
imp 10657 701
imp 662 10658
all 10659
imp 10660 200
imp 10661 89
imp 10662 89
imp 662 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
ind 713
= 59 168
imp 10670 89
all 10671
imp 10672 89
imp 10657 10673
imp 662 10674
all 10675
imp 102 89
imp 10676 10677
imp 10678 89
imp 10679 89
imp 445 10680
imp 10681 89
spec 10666 193 1249
mp 445 1249 9044
= 341 0
imp 10685 89
all 10686
imp 10687 89
spec 181 0 1249
imp 108 662
imp 658 10690
all 10691
spec 125 51 1249
spec 10692 1 10693
spec 10691 0 10694
mp 662 10695 1249
mp 10657 10696 1249
mp 10688 10689 10697
intro 10698
dne 10699
intro 10700
intro 10701
gen 10702
mp 10676 1249 10703
mp 102 10704 2543
intro 10705
mp 10679 10684 10706
intro 10707
mp 10682 10683 10708
intro 10709
mp 10668 10669 10710
= 8 223
imp 10712 89
all 10713
imp 10714 89
imp 10715 701
imp 662 10716
all 10717
imp 906 89
imp 10718 10719
imp 10720 89
imp 10721 89
imp 662 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
* 5 168
= 341 10728
imp 10729 89
all 10730
imp 10731 89
* 17 246
= 59 10733
imp 10734 89
all 10735
imp 10736 89
imp 10640 10737
imp 662 10738
all 10739
= 113 10728
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
imp 10740 10745
imp 10746 89
imp 10747 89
imp 10732 10748
imp 10749 89
spec 10725 10307 1249
= 341 168
imp 10752 89
all 10753
imp 10754 89
spec 669 1 1249
spec 668 6 10756
mp 662 10757 1249
spec 445 5 1249
mp 10755 10758 10759
mp 10732 1249 10760
= 1 168
imp 10762 89
= 70 112
imp 10764 89
all 10765
imp 10766 89
= 70 148
imp 10768 89
all 10769
imp 10770 89
imp 10767 10771
spec 682 1 1249
spec 681 5 10773
spec 10772 168 10774
imp 742 369
imp 662 10776
spec 10777 1 1249
mp 662 10778 1249
spec 684 17 8346
spec 209 168 8344
mp 10640 10781 1249
mp 10763 10782 1249
mp 263 10780 10783
mp 697 10779 10784
mp 701 10775 10785
mp 10737 1249 10786
intro 10787
= 64 10728
spec 10735 5 1249
= 8467 10733
subst 1123 1 168 1249 1271
* 1 246
= 251 10793
spec 66 168 1249
spec 10794 5 10795
subst 10791 168 1 10792 10796
mp 10789 10790 10797
intro 10798
mp 10737 1249 10799
intro 10800
mp 10763 10788 10801
intro 10802
dne 10803
intro 10804
intro 10805
gen 10806
mp 10740 1249 10807
= 8 10728
imp 10809 89
all 10810
imp 10811 89
spec 4914 1 4915
spec 5965 10307 10813
mp 121 10814 1249
spec 692 1 1249
spec 691 6 10816
mp 10755 10817 10759
mp 10812 10815 10818
mp 10744 10808 10819
intro 10820
mp 10747 10761 10821
intro 10822
mp 10750 10751 10823
intro 10824
intro 10825
mp 121 1249 1249
intro 10827
intro 10828
mp 706 1249 10829
intro 10830
dne 10831
mp 121 10826 10832
intro 10833
mp 704 1249 1249
intro 10835
intro 10836
mp 706 1249 10837
intro 10838
dne 10839
mp 704 10834 10840
intro 10841
mp 707 1249 1249
intro 10843
intro 10844
mp 709 1249 10845
intro 10846
dne 10847
mp 707 10842 10848
intro 10849
mp 709 1249 5086
intro 10851
dne 10852
mp 662 10850 10853
intro 10854
mp 710 10855 1249
mp 10727 1249 10856
intro 10857
gen 10858
mp 712 1249 10859
intro 10860
dne 10861
intro 10862
gen 10863
mp 10653 10711 10864
gen 10865
mp 715 10636 10866
intro 10867
+ 6502 1
= 10869 69
imp 10870 89
all 10871
imp 10872 89
= 25 6502
imp 10874 89
all 10875
imp 10876 89
= 113 7330
imp 10878 89
all 10879
imp 10880 89
+ 7330 1
= 10882 5
imp 10883 89
all 10884
imp 10885 89
imp 10886 121
imp 10881 10887
spec 5966 6499 5967
spec 10888 59 10889
= 5 6499
spec 1670 6499 1671
= 1 6502
refl 6499
law 10894
subst 10893 6499 5 6525 10895
mp 10891 10892 10896
mp 10877 10890 10897
= 10882 148
imp 10899 89
all 10900
imp 10901 89
imp 662 10902
imp 8157 10903
= 147 7341
imp 10905 89
all 10906
imp 10907 89
imp 108 10908
imp 2452 10909
all 10910
= 1955 112
imp 10912 89
all 10913
imp 10914 89
* 225 17
+ 10916 1
= 10917 148
imp 10918 89
all 10919
imp 10920 89
imp 108 10921
imp 10915 10922
all 10923
all 10924
spec 157 5 1249
spec 10925 5 10926
spec 10911 51 10927
spec 10904 1 10928
mp 1261 10929 5119
mp 662 10930 1249
mp 10873 10898 10931
intro 10932
gen 10933
gen 10934
mp 693 10868 10935
intro 10936
+ 2383 1
= 10938 9078
imp 10939 89
all 10940
imp 10941 89
= 2324 18
imp 10943 89
all 10944
imp 10945 89
imp 10946 1930
all 10947
spec 166 5 1249
spec 10948 1 10949
spec 164 51 10950
= 169 9078
imp 10952 89
all 10953
imp 10954 89
= 10938 168
imp 10956 89
all 10957
imp 10958 89
+ 2388 1
= 10960 246
imp 10961 89
all 10962
imp 10963 89
= 10960 5
imp 10965 89
all 10966
imp 10967 89
imp 2563 10968
imp 10964 10969
+ 2308 1
= 10971 17
imp 10972 89
all 10973
imp 10974 89
= 10971 5
imp 10976 89
all 10977
imp 10978 89
imp 108 10979
imp 10975 10980
all 10981
spec 125 9078 1249
spec 10982 6 10983
spec 10970 9103 10984
= 9078 6
imp 9081 10968
spec 110 9078 1249
spec 10987 6 10988
refl 6
law 10990
subst 10762 6 6665 9093 10991
subst 9081 6665 6 10992 9079
mp 10986 10989 10993
mp 10959 10985 10994
= 7 9078
imp 10996 89
all 10997
imp 10998 89
= 414 168
imp 11000 89
all 11001
imp 11002 89
imp 186 2563
imp 11003 11004
spec 5180 193 5181
spec 11005 9103 11006
mp 173 11007 1249
= 193 9103
spec 2572 9103 2573
subst 9106 9103 341 9105 9120
subst 2571 341 9103 11011 9122
mp 11009 11010 11012
mp 10999 11008 11013
mp 10955 10995 11014
mp 10942 10951 11015
intro 11016
gen 11017
gen 11018
mp 686 10937 11019
intro 11020
= 6994 727
imp 11022 89
all 11023
imp 11024 89
* 112 64
= 11026 69
spec 11023 64 1249
* 127 7147
= 11029 1
* 671 5
* 7341 17
= 11032 8467
refl 11031
law 11034
subst 11033 671 17 1249 11035
= 1 11032
spec 7846 1 7847
spec 7376 5 11038
subst 11037 11031 11026 11039 11035
subst 11030 11031 69 11036 11040
mp 11027 11028 11041
intro 11042
mp 11025 1249 11043
intro 11044
gen 11045
mp 674 1249 11046
intro 11047
dne 11048
intro 11049
gen 11050
gen 11051
gen 11052
mp 683 11021 11053
intro 11054
+ 8639 1
= 11056 69
imp 11057 89
all 11058
imp 11059 89
= 341 8639
imp 11061 89
all 11062
imp 11063 89
= 11056 5
imp 11065 89
all 11066
imp 11067 89
imp 11068 662
imp 11064 11069
spec 10692 8639 10693
spec 11070 59 11071
= 51 8639
= 51 1
imp 11074 662
spec 110 51 1249
spec 11075 8639 11076
= 1 8639
refl 8639
law 11079
subst 11078 8639 51 8654 11080
mp 11073 11077 11081
mp 11064 11072 11082
= 11056 148
imp 11084 89
all 11085
imp 11086 89
imp 662 11087
imp 844 11088
= 6023 7341
imp 11090 89
all 11091
imp 11092 89
imp 108 11093
imp 738 11094
all 11095
spec 6038 5 6039
spec 11096 51 11097
spec 11089 1 11098
mp 658 11099 1249
mp 662 11100 1249
mp 11060 11083 11101
intro 11102
intro 11103
gen 11104
gen 11105
mp 670 11055 11106
intro 11107
= 0 349
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
imp 347 11113
imp 11114 89
imp 572 371
all 11116
= 0 384
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
imp 382 11122
imp 11123 89
imp 11117 11124
imp 11117 89
= 0 398
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 397 11131
imp 11132 89
imp 11126 11133
imp 11134 89
imp 11125 11135
imp 11136 89
imp 5153 11137
imp 360 11138
all 11139
all 11140
imp 11115 89
imp 11141 11142
imp 11143 89
imp 11144 89
imp 11115 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
spec 651 0 1249
* 51 0
s 11152
= 341 11153
imp 11154 89
all 11155
imp 11156 89
* 1 11153
+ 11158 0
= 0 11159
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
imp 11157 11164
imp 11165 89
* 168 0
s 11167
= 7 11168
imp 11169 89
all 11170
imp 11171 89
* 1 11168
+ 11173 5
= 0 11174
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
imp 11172 11179
imp 11180 89
* 376 0
s 11182
= 375 11183
imp 11184 89
all 11185
imp 11186 89
* 1 11183
+ 11188 6
= 0 11189
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
imp 11187 11194
imp 11195 89
imp 1042 11196
= 7 11183
imp 11198 89
all 11199
imp 11200 89
+ 11188 5
= 0 11202
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
imp 11201 11207
imp 11208 89
imp 1043 11209
imp 11210 89
imp 11197 11211
imp 11212 89
imp 11181 11213
imp 360 11214
all 11215
all 11216
imp 11166 89
imp 11217 11218
imp 11219 89
imp 11220 89
imp 11166 11221
imp 11222 89
spec 11148 0 1249
+ 51 0
= 11225 11153
spec 11155 0 1249
= 11225 1
= 1 11153
= 11153 193
mul0 51
law 11231
refl 11153
law 11233
subst 11230 11152 0 11232 11234
subst 11229 11153 51 11235 11234
add0 51
law 11237
subst 11228 51 11153 11236 11238
mp 11226 11227 11239
intro 11240
mp 11157 1249 11241
* 0 11153
+ 11243 0
= 0 11244
spec 11161 0 1249
= 1 11244
= 11244 1
+ 0 0
add0 0
law 11250
= 11244 9108
= 11243 1
* 0 51
spec 49 51 1249
= 11243 48
refl 11243
law 11257
subst 11256 11153 51 11235 11258
subst 11253 11254 0 11255 11259
refl 11244
law 11261
subst 11252 11243 0 11260 11262
subst 11248 11249 0 11251 11263
subst 11247 11244 0 11264 11262
mp 11245 11246 11265
intro 11266
mp 11163 11242 11267
intro 11268
mp 11166 1249 11269
mp 11217 1249 5193
mp 11166 11271 11269
intro 11272
mp 11220 11270 11273
intro 11274
mp 11223 11224 11275
intro 11276
mp 11150 11151 11277
intro 11278
gen 11279
mp 654 11108 11280
intro 11281
imp 1120 104
imp 3016 11283
all 11284
all 11285
imp 623 11286
all 11287
= 224 343
imp 11289 89
all 11290
imp 11291 89
+ 348 127
= 17 11293
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
imp 11292 11298
imp 11299 89
imp 11300 89
imp 1402 11301
imp 11302 89
imp 11303 89
imp 356 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
imp 1402 427
imp 11313 89
imp 11314 89
imp 356 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
imp 11323 104
imp 11312 11324
all 11325
all 11326
ind 623
imp 1427 191
spec 440 17 1249
spec 11329 1 11330
mp 11323 11331 1249
subst 1123 1 0 11332 1271
spec 11329 5 11330
mp 11312 11334 1249
subst 1669 0 1 11333 11335
intro 11336
intro 11337
gen 11338
gen 11339
mp 11327 11328 11340
= 17 193
imp 2927 11342
imp 3019 1669
imp 11344 89
imp 11343 11345
imp 11346 89
imp 11347 89
imp 1731 11348
imp 11349 89
imp 11350 89
all 11351
imp 629 370
imp 365 11353
all 11354
imp 11355 194
imp 11355 89
imp 11357 104
imp 11358 89
imp 11356 11359
imp 11360 89
imp 11361 89
imp 1791 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 2855 11367
imp 480 577
all 11369
imp 11370 194
imp 11370 89
imp 11372 104
imp 11373 89
imp 11371 11374
imp 11375 89
imp 11376 89
imp 1819 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 3032 11382
all 11383
spec 594 112 1249
spec 11384 17 11385
spec 11368 5 11386
mp 3016 11387 1249
imp 11355 11342
imp 11357 1669
imp 11390 89
imp 11389 11391
imp 11392 89
imp 11393 89
imp 1791 11394
imp 11395 89
imp 11396 89
all 11397
imp 3584 1487
all 11399
all 11400
* 2796 5
s 11402
= 414 11403
imp 11404 89
all 11405
imp 11406 89
* 1 11403
+ 11408 112
= 17 11409
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
imp 11407 11414
imp 11415 89
imp 11416 89
imp 11401 11417
imp 11418 89
imp 11419 89
imp 356 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 3317 194
imp 3319 104
imp 11430 89
imp 11429 11431
imp 11432 89
imp 11433 89
imp 11428 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
imp 2917 11439
imp 475 1487
all 11441
all 11442
imp 11443 509
imp 11444 89
imp 11445 89
imp 356 11446
imp 11447 89
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 524 2113
all 11455
all 11456
imp 11457 557
imp 11458 89
imp 11459 89
imp 356 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 529 577
all 11469
imp 11470 194
imp 11470 89
imp 11472 104
imp 11473 89
imp 11471 11474
imp 11475 89
imp 11476 89
imp 11468 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 11454 11482
all 11483
spec 594 127 1249
spec 11484 112 11485
spec 11440 5 11486
mp 2831 11487 1249
= 112 17
mp 11390 1249 1249
intro 11490
intro 11491
mp 11392 1249 11492
intro 11493
dne 11494
mp 11357 11495 1249
subst 6316 17 1 11496 6323
= 1680 11403
imp 11498 89
all 11499
imp 11500 89
+ 11408 225
= 17 11502
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
imp 11501 11507
imp 11508 89
imp 11509 89
imp 11401 11510
imp 11511 89
imp 11512 89
imp 356 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 11428 1669
imp 11521 11522
= 169 1428
imp 11524 89
all 11525
imp 11526 89
imp 11527 2113
all 11528
all 11529
* 2858 5
s 11531
= 224 11532
imp 11533 89
all 11534
imp 11535 89
* 1 11532
+ 11537 127
= 17 11538
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
imp 11536 11543
imp 11544 89
imp 11545 89
imp 11530 11546
imp 11547 89
imp 11548 89
imp 356 11549
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
all 11555
imp 11556 89
= 414 11532
imp 11558 89
all 11559
imp 11560 89
+ 11537 112
= 17 11562
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
imp 11561 11567
imp 11568 89
imp 11569 89
imp 11530 11570
imp 11571 89
imp 11572 89
imp 356 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 11581 104
imp 11557 11582
all 11583
spec 11584 5 1249
spec 11523 1 11585
mp 1767 11586 1249
mp 1791 11587 1249
subst 1669 1 17 11497 11588
= 112 6
imp 11355 11590
= 112 5
imp 11357 11592
imp 11593 89
imp 11591 11594
mp 11593 1249 1249
intro 11596
intro 11597
mp 11595 1249 11598
intro 11599
dne 11600
mp 11357 11601 1249
subst 5620 5 17 11589 11602
mp 11489 1249 11603
intro 11604
mp 11389 1249 1249
intro 11606
intro 11607
mp 11392 1249 11608
intro 11609
dne 11610
mp 11355 11611 1249
subst 6316 17 193 11612 6323
= 168 193
subst 11614 5 1 11588 10991
subst 9077 193 17 11613 11615
mp 11591 1249 1249
intro 11617
intro 11618
mp 11595 1249 11619
intro 11620
dne 11621
mp 11355 11622 1249
subst 5620 6 17 11616 11623
mp 11489 1249 11624
intro 11625
mp 11357 11605 11626
intro 11627
dne 11628
intro 11629
mp 11393 1249 1249
intro 11631
intro 11632
mp 11395 1249 11633
intro 11634
dne 11635
mp 11393 11630 11636
intro 11637
mp 1791 1249 1249
intro 11639
intro 11640
mp 11395 1249 11641
intro 11642
dne 11643
mp 1791 11638 11644
intro 11645
mp 11396 11646 1249
mp 11489 1249 11647
intro 11648
gen 11649
mp 11398 11488 11650
intro 11651
dne 11652
intro 11653
mp 11347 1249 1249
intro 11655
intro 11656
mp 11349 1249 11657
intro 11658
dne 11659
mp 11347 11654 11660
intro 11661
mp 1731 1249 1249
intro 11663
intro 11664
mp 11349 1249 11665
intro 11666
dne 11667
mp 1731 11662 11668
intro 11669
mp 11350 11670 1249
mp 37 1249 11671
intro 11672
gen 11673
mp 11352 11388 11674
intro 11675
dne 11676
intro 11677
intro 11678
gen 11679
gen 11680
intro 11681
gen 11682
mp 11288 11341 11683
gen 11684
mp 625 11282 11685
intro 11686
imp 11352 89
= 112 193
imp 11355 11689
= 112 1
imp 11357 11691
imp 11692 89
imp 11690 11693
imp 11694 89
imp 11695 89
imp 1791 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
s 9712
= 7 11702
imp 11703 89
all 11704
imp 11705 89
* 1 11702
+ 11707 5
= 112 11708
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
imp 11706 11713
imp 11714 89
imp 11715 89
all 11716
imp 3349 89
all 11718
imp 11719 89
all 11720
spec 468 5 1249
spec 11721 1 11722
spec 466 112 11723
= 127 193
imp 3317 11725
imp 3319 5620
imp 11727 89
imp 11726 11728
imp 11729 89
imp 11730 89
imp 11428 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
spec 11734 1 1249
= 127 349
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
imp 347 11742
imp 11743 89
= 470 285
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
imp 283 11749
imp 11750 89
= 470 384
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
imp 382 11756
imp 11757 89
imp 1145 11758
= 470 398
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
imp 397 11764
imp 11765 89
imp 1147 11766
imp 11767 89
imp 11759 11768
imp 11769 89
imp 11751 11770
imp 1676 11771
all 11772
all 11773
= 169 1682
imp 11775 89
all 11776
imp 11777 89
+ 1687 17
= 127 11779
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
imp 11778 11784
imp 11785 89
imp 11786 89
imp 11774 11787
imp 11788 89
imp 11789 89
imp 11744 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
spec 1789 17 1249
= 341 3430
imp 11797 89
all 11798
imp 11799 89
+ 3435 0
= 112 11801
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
imp 11800 11806
imp 11807 89
* 376 127
s 11809
= 375 11810
imp 11811 89
all 11812
imp 11813 89
* 1 11810
+ 11815 6
= 225 11816
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
imp 11814 11821
imp 11822 89
imp 531 11823
= 7 11810
imp 11825 89
all 11826
imp 11827 89
+ 11815 5
= 225 11829
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
imp 11828 11834
imp 11835 89
imp 533 11836
imp 11837 89
imp 11824 11838
imp 11839 89
imp 1015 11840
imp 524 11841
all 11842
all 11843
imp 11844 11716
imp 11845 89
imp 11846 89
imp 11808 11847
imp 11848 89
spec 11793 5 1249
mp 11808 1249 1249
= 414 2796
imp 11852 89
all 11853
imp 11854 89
* 1049 225
s 11856
= 375 11857
imp 11858 89
all 11859
imp 11860 89
* 1 11857
+ 11862 6
= 470 11863
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
imp 11861 11868
imp 11869 89
imp 2239 11870
= 7 11857
imp 11872 89
all 11873
imp 11874 89
+ 11862 5
= 470 11876
imp 11877 89
all 11878
imp 11879 89
imp 11880 89
imp 11875 11881
imp 11882 89
imp 2241 11883
imp 11884 89
imp 11871 11885
imp 11886 89
imp 4458 11887
imp 11855 11888
* 376 470
s 11890
= 375 11891
imp 11892 89
all 11893
imp 11894 89
* 1 11891
+ 11896 6
= 361 11897
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 11895 11902
imp 11903 89
imp 1434 11904
= 7 11891
imp 11906 89
all 11907
imp 11908 89
+ 11896 5
= 361 11910
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
imp 11909 11915
imp 11916 89
imp 1436 11917
imp 11918 89
imp 11905 11919
imp 11920 89
imp 873 11921
imp 2862 11922
all 11923
spec 11924 5 1249
spec 11889 1 11925
= 2477 1085
imp 11927 89
all 11928
imp 11929 89
imp 4699 2563
imp 4965 11931
spec 5180 470 5181
spec 11932 471 11933
mp 524 11934 1249
spec 102 470 1249
mp 11930 11935 11936
mp 1089 11926 11937
mp 1015 11938 1249
intro 11939
intro 11940
gen 11941
gen 11942
mp 11844 1249 11943
mp 11715 11944 1249
intro 11945
mp 11846 11851 11946
intro 11947
mp 11849 11850 11948
intro 11949
mp 11795 11796 11950
intro 11951
mp 1791 1249 11952
* 1093 17
s 11954
= 375 11955
imp 11956 89
all 11957
imp 11958 89
* 1 11955
+ 11960 6
= 112 11961
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
imp 11959 11966
imp 11967 89
= 224 11955
imp 11969 89
all 11970
imp 11971 89
+ 11960 127
= 112 11973
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
imp 11972 11978
imp 11979 89
* 2804 112
s 11981
= 1680 11982
imp 11983 89
all 11984
imp 11985 89
* 1 11982
+ 11987 225
= 127 11988
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
imp 11986 11993
imp 11994 89
= 7 11982
imp 11996 89
all 11997
imp 11998 89
+ 11987 5
= 127 12000
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 11999 12005
imp 12006 89
imp 12007 5620
imp 11995 12008
* 2866 127
s 12010
= 169 12011
imp 12012 89
all 12013
imp 12014 89
* 1 12011
+ 12016 17
= 225 12017
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
imp 12015 12022
imp 12023 89
= 7 12011
imp 12025 89
all 12026
imp 12027 89
+ 12016 5
= 225 12029
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
imp 12028 12034
imp 12035 89
imp 12036 104
imp 12024 12037
all 12038
imp 4458 104
imp 4446 12040
all 12041
all 12042
= 361 314
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
imp 312 12048
imp 12049 89
= 361 326
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 325 12055
imp 12056 89
imp 12057 104
imp 12050 12058
all 12059
all 12060
all 12061
spec 339 17 1249
spec 12062 5 12063
spec 12043 223 12064
spec 12039 112 12065
spec 12009 193 12066
mp 11980 12067 1249
imp 11355 11968
= 7 11955
imp 12070 89
all 12071
imp 12072 89
+ 11960 5
= 112 12074
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
imp 12073 12079
imp 12080 89
imp 11357 12081
imp 12082 89
imp 12069 12083
= 1680 226
imp 12085 89
all 12086
imp 12087 89
= 4237 471
imp 12089 89
all 12090
imp 12091 89
* 471 112
s 12093
= 7 12094
imp 12095 89
all 12096
imp 12097 89
* 1 12094
+ 12099 5
= 127 12100
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
imp 12098 12105
imp 12106 89
= 375 11982
imp 12108 89
all 12109
imp 12110 89
+ 11987 6
= 127 12112
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
imp 12111 12117
imp 12118 89
imp 3317 12119
imp 3319 12007
imp 12121 89
imp 12120 12122
imp 12123 89
imp 12107 12124
imp 12092 12125
imp 1089 11841
all 12127
spec 12128 127 1249
spec 12126 1 12129
spec 92 223 1249
mp 12088 12130 12131
mp 11715 12132 1249
mp 12069 1249 1249
intro 12134
intro 12135
mp 12084 12133 12136
intro 12137
dne 12138
mp 11355 12139 1249
mp 11968 12068 12140
intro 12141
mp 11690 1249 12142
spec 12009 1 12066
mp 11980 12144 1249
mp 12082 1249 1249
intro 12146
intro 12147
mp 12084 12133 12148
intro 12149
dne 12150
mp 11357 12151 1249
mp 12081 12145 12152
intro 12153
mp 11692 12143 12154
intro 12155
mp 11695 11953 12156
intro 12157
mp 11698 11737 12158
intro 12159
mp 11736 1249 12160
intro 12161
gen 12162
mp 11717 11724 12163
intro 12164
dne 12165
intro 12166
mp 508 1249 1249
intro 12168
intro 12169
mp 510 1249 12170
intro 12171
dne 12172
mp 508 12167 12173
intro 12174
mp 492 1249 1249
intro 12176
intro 12177
mp 510 1249 12178
intro 12179
dne 12180
mp 492 12175 12181
intro 12182
mp 511 1249 1249
intro 12184
intro 12185
mp 513 1249 12186
intro 12187
dne 12188
mp 511 12183 12189
intro 12190
mp 513 1249 4191
intro 12192
dne 12193
mp 356 12191 12194
intro 12195
mp 514 12196 1249
mp 11701 1249 12197
intro 12198
gen 12199
mp 516 1249 12200
intro 12201
dne 12202
mp 11688 1249 12203
intro 12204
gen 12205
mp 519 1249 12206
intro 12207
dne 12208
intro 12209
gen 12210
gen 12211
gen 12212
mp 595 11687 12213
intro 12214
imp 301 89
all 12216
+ 821 5
= 12218 17
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 325 12223
imp 12224 89
imp 12225 89
all 12226
imp 12227 89
* 193 5
spec 457 12229 1249
spec 12228 17 12230
imp 333 89
all 12232
imp 12233 89
spec 12232 1 1249
= 12218 225
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
imp 325 12240
imp 12241 89
imp 12242 333
* 751 1
+ 12244 5
= 12245 470
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
imp 3192 12250
imp 12251 89
imp 12252 3201
all 12253
= 294 361
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
imp 283 12259
imp 12260 89
= 361 285
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
imp 283 12266
imp 12267 89
imp 12261 12268
all 12269
all 12270
spec 462 112 1249
spec 12271 17 12272
spec 12254 5 12273
spec 12243 1 12274
mp 301 12275 1249
mp 292 12235 12276
intro 12277
mp 12234 1249 12278
intro 12279
gen 12280
mp 12217 12231 12281
intro 12282
dne 12283
gen 12284
gen 12285
gen 12286
mp 469 12215 12287
intro 12288
mp 283 1249 1249
intro 12290
intro 12291
mp 300 1249 12292
intro 12293
dne 12294
mp 283 1249 12295
mp 298 1249 1249
intro 12297
intro 12298
mp 300 1249 12299
intro 12300
dne 12301
spec 316 1 1249
= 225 1
+ 5904 17
= 12305 42
= 821 313
spec 66 279 1249
spec 12307 1 12308
refl 294
law 12310
subst 12306 293 284 12309 12311
= 1 12305
subst 12313 294 127 1249 12311
subst 12304 294 285 12312 12314
mp 286 12303 12315
intro 12316
mp 318 1249 12317
intro 12318
gen 12319
mp 297 12302 12320
intro 12321
dne 12322
mp 289 12296 12323
intro 12324
intro 12325
gen 12326
gen 12327
gen 12328
gen 12329
mp 463 12289 12330
intro 12331
= 264 168
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
imp 263 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
imp 456 12342
all 12343
= 7 168
imp 12345 89
all 12346
imp 12347 89
+ 9844 5
= 12349 0
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
imp 12348 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
ind 456
+ 58 0
= 12361 0
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
imp 445 12366
imp 12367 89
spec 12357 0 1249
* 193 0
+ 12370 0
= 12371 0
spec 12363 0 1249
* 6 0
+ 12374 0
= 12375 1
mul0 193
law 12377
add0 12370
law 12379
subst 12376 12370 0 12378 12380
mp 12372 12373 12381
intro 12382
mp 12365 10684 12383
intro 12384
mp 12368 12369 12385
intro 12386
mp 12359 12360 12387
+ 234 5
= 12389 246
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 8135 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
mp 450 1249 1249
intro 12400
intro 12401
mp 452 1249 12402
intro 12403
dne 12404
+ 9250 5
= 12406 223
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
imp 8222 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
= 6 246
imp 12417 89
= 3469 223
imp 12419 89
all 12420
imp 12421 89
+ 234 168
= 12423 246
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
imp 12422 12428
imp 12429 89
spec 12414 6 1249
imp 9077 89
= 1050 5
imp 12433 89
all 12434
imp 12435 89
imp 12432 12436
imp 2563 12437
spec 210 6 1249
spec 12438 246 12439
mp 5125 12440 1249
mp 12418 12441 1249
mp 12422 1249 12442
+ 251 6
= 12444 168
spec 12425 1 1249
+ 231 168
= 12447 1
s 264
+ 231 17
s 12450
= 12451 193
refl 12449
law 12453
subst 12452 264 17 1249 12454
addS 251 5
law 12456
subst 12448 12449 168 12455 12457
mp 12445 12446 12458
intro 12459
mp 12427 12443 12460
intro 12461
mp 12430 12431 12462
intro 12463
mp 12416 1249 12464
intro 12465
+ 234 0
= 12467 246
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
imp 6012 12472
imp 12473 89
spec 12414 0 1249
spec 445 112 1249
mp 6012 1249 12476
* 246 193
+ 12478 0
= 12479 168
spec 12469 193 1249
* 223 6
+ 12482 0
= 12483 1
+ 251 246
+ 231 223
= 12486 1
+ 64 1
+ 64 168
= 12488 12489
= 1 223
subst 10762 6 246 1249 10991
refl 246
law 12493
subst 12491 246 6 12492 12494
+ 58 6
refl 12496
law 12497
subst 12490 6 246 12495 12498
subst 12487 12444 168 12458 12499
mulS 246 1
law 12501
add0 12478
law 12503
subst 12484 12478 12485 12502 12504
subst 12484 12485 168 12500 12505
mp 12480 12481 12506
intro 12507
mp 12471 12477 12508
intro 12509
mp 12474 12475 12510
intro 12511
mp 12416 1249 12512
intro 12513
mp 12418 12466 12514
intro 12515
dne 12516
mp 12416 1249 12517
intro 12518
gen 12519
mp 449 12405 12520
intro 12521
dne 12522
intro 12523
mp 263 1249 1249
intro 12525
intro 12526
mp 452 1249 12527
intro 12528
dne 12529
mp 263 12524 12530
mp 12399 1249 12531
intro 12532
gen 12533
mp 455 1249 12534
intro 12535
dne 12536
intro 12537
gen 12538
mp 12344 12388 12539
gen 12540
mp 458 12332 12541
intro 12542
imp 97 445
spec 175 0 1249
spec 12544 1 12545
mp 97 12546 8117
gen 12547
mp 446 12543 12548
intro 12549
= 5 0
= 17 0
= 224 3430
imp 12553 89
all 12554
imp 12555 89
+ 3435 127
= 112 12557
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
imp 12556 12562
imp 12563 89
imp 3443 11691
imp 12564 12565
= 169 3392
imp 12567 89
all 12568
imp 12569 89
+ 3397 17
= 127 12571
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
imp 12570 12576
imp 12577 89
= 7 3392
imp 12579 89
all 12580
imp 12581 89
+ 3397 5
= 127 12583
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
imp 12582 12588
imp 12589 89
imp 12590 104
imp 12578 12591
all 12592
= 470 314
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
imp 312 12598
imp 12599 89
= 470 326
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
imp 325 12605
imp 12606 89
imp 12607 104
imp 12600 12608
all 12609
all 12610
all 12611
spec 339 5 1249
spec 12612 1 12613
spec 337 0 12614
spec 12593 17 12615
spec 12566 0 12616
mp 426 12617 1249
mp 356 12618 1249
intro 12619
mp 426 1249 1249
intro 12621
intro 12622
mp 428 1249 12623
intro 12624
dne 12625
mp 426 12620 12626
intro 12627
mp 413 1249 1249
intro 12629
intro 12630
mp 428 1249 12631
intro 12632
dne 12633
mp 413 12628 12634
intro 12635
mp 429 1249 1249
intro 12637
intro 12638
mp 431 1249 12639
intro 12640
dne 12641
mp 429 12636 12642
intro 12643
mp 431 1249 4191
intro 12645
dne 12646
mp 356 12644 12647
intro 12648
mp 432 12649 1249
mp 12552 1249 12650
intro 12651
gen 12652
mp 434 1249 12653
intro 12654
dne 12655
mp 12551 1249 12656
intro 12657
gen 12658
mp 437 1249 12659
intro 12660
dne 12661
intro 12662
gen 12663
gen 12664
mp 441 12550 12665
intro 12666
+ 821 17
= 12668 225
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
imp 312 12673
imp 12674 89
+ 6064 112
= 12676 470
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
imp 5885 12681
imp 12682 89
= 7 5237
imp 12684 89
all 12685
imp 12686 89
+ 6064 5
= 12688 470
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
imp 12687 12693
imp 12694 89
imp 12695 1669
imp 12683 12696
+ 6076 17
= 12698 361
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
imp 5272 12703
imp 12704 89
= 7 5268
imp 12706 89
all 12707
imp 12708 89
+ 6076 5
= 12710 361
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
imp 12709 12715
imp 12716 89
imp 12717 104
imp 12705 12718
all 12719
= 252 476
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
imp 250 12725
imp 12726 89
= 264 476
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
imp 263 12732
imp 12733 89
imp 12734 104
imp 12727 12735
all 12736
all 12737
spec 276 127 1249
spec 12738 278 12739
spec 12720 5 12740
spec 12697 1 12741
+ 5242 5
= 470 12743
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
imp 12687 12748
imp 12749 89
imp 12750 12695
+ 6098 5
= 12752 361
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
imp 864 12757
imp 12758 89
imp 873 12759
all 12760
= 476 285
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
imp 283 12766
imp 12767 89
= 294 476
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
imp 283 12773
imp 12774 89
imp 12768 12775
all 12776
all 12777
spec 305 127 1249
spec 12778 112 12779
spec 12761 17 12780
spec 12751 5 12781
mp 321 12782 1249
mp 12675 12742 12783
spec 12751 1 12781
mp 333 12785 1249
mp 12242 12784 12786
intro 12787
intro 12788
gen 12789
gen 12790
gen 12791
gen 12792
gen 12793
mp 340 12667 12794
intro 12795
mp 291 1249 12292
intro 12797
dne 12798
mp 283 1249 12799
spec 12670 1 1249
= 12305 1
subst 12802 285 127 5822 12312
mp 295 12801 12803
intro 12804
mp 12672 1249 12805
intro 12806
gen 12807
mp 288 5812 12808
intro 12809
dne 12810
mp 298 12800 12811
intro 12812
intro 12813
gen 12814
gen 12815
gen 12816
gen 12817
mp 306 12796 12818
intro 12819
imp 236 89
all 12821
= 232 12450
= 2623 2384
= 127 112
imp 12824 12825
= 2313 13
= 225 5
imp 12827 12828
all 12829
spec 46 112 1249
spec 12830 17 12831
spec 12826 231 12832
+ 9712 127
= 12834 1
= 470 1
+ 9250 112
+ 9712 112
= 12837 12838
imp 697 1669
imp 121 12840
spec 214 5 1249
spec 12841 1 12842
= 414 226
imp 12844 89
all 12845
imp 12846 89
= 224 471
imp 12848 89
all 12849
imp 12850 89
+ 542 112
= 12852 470
+ 9250 127
= 12854 470
imp 12855 204
imp 12853 12856
imp 12851 12857
= 1680 1085
imp 12859 89
all 12860
imp 12861 89
+ 1681 127
= 12863 361
* 471 1
+ 12865 225
= 12866 361
imp 12867 204
imp 12864 12868
imp 12862 12869
all 12870
= 4237 2796
imp 12872 89
all 12873
imp 12874 89
+ 1741 225
= 12876 476
* 1085 1
+ 12878 17
= 12879 476
imp 12880 204
imp 12877 12881
imp 12875 12882
all 12883
all 12884
= 224 2858
imp 12886 89
all 12887
imp 12888 89
+ 11402 112
= 12890 525
* 2796 1
+ 12892 17
= 12893 525
imp 12894 204
imp 12891 12895
imp 12889 12896
all 12897
all 12898
all 12899
= 232 1139
= 235 1139
imp 12902 204
imp 12901 12903
imp 230 12904
all 12905
all 12906
all 12907
all 12908
spec 244 225 1249
spec 12909 127 12910
spec 12900 17 12911
spec 12885 112 12912
spec 12871 1 12913
spec 12858 5 12914
mp 12847 12915 1249
mp 236 12916 1249
mp 233 12917 1249
mp 108 12843 12918
= 1680 471
imp 12920 89
all 12921
imp 12922 89
= 12834 470
= 12837 470
imp 12925 697
imp 12924 12926
imp 12923 12927
= 4237 1085
imp 12929 89
all 12930
imp 12931 89
+ 1681 225
= 12933 361
+ 12865 127
= 12935 361
imp 12936 204
imp 12934 12937
imp 12932 12938
all 12939
= 3928 2796
imp 12941 89
all 12942
imp 12943 89
+ 1741 470
= 12945 476
imp 12946 12881
imp 12944 12947
all 12948
all 12949
spec 12900 112 12911
spec 12950 17 12951
spec 12940 5 12952
spec 12928 1 12953
mp 230 12954 1249
mp 233 12955 1249
mp 236 12956 1249
mp 204 12919 12957
subst 1858 5 1 12958 1860
subst 1123 1 5 12959 1271
refl 12450
law 12961
subst 12839 5 1 12960 12962
= 1 12852
refl 235
law 12965
subst 12964 235 225 1249 12966
subst 12836 235 12450 12963 12967
subst 12835 225 12450 12968 1249
mp 12823 12833 12969
mp 11489 1249 12970
intro 12971
gen 12972
mp 12822 1249 12973
intro 12974
dne 12975
mp 37 1249 12976
intro 12977
gen 12978
mp 255 1249 12979
intro 12980
dne 12981
intro 12982
mp 268 1249 1249
intro 12984
intro 12985
mp 270 1249 12986
intro 12987
dne 12988
mp 268 12983 12989
intro 12990
mp 270 1249 12527
intro 12992
dne 12993
mp 263 12991 12994
intro 12995
mp 271 12996 1249
intro 12997
mp 256 1249 1249
intro 12999
intro 13000
mp 258 1249 13001
intro 13002
dne 13003
mp 256 12998 13004
intro 13005
mp 250 1249 1249
intro 13007
intro 13008
mp 258 1249 13009
intro 13010
dne 13011
mp 250 13006 13012
intro 13013
mp 259 13014 1249
intro 13015
intro 13016
gen 13017
gen 13018
gen 13019
gen 13020
mp 277 12820 13021
intro 13022
s 12834
+ 13024 1
= 13025 12834
imp 13026 89
all 13027
imp 13028 89
spec 181 232 1249
+ 12852 1
= 13031 12834
imp 13032 89
all 13033
imp 13034 89
= 13025 12852
imp 13036 89
all 13037
imp 13038 89
+ 12093 225
s 13040
+ 13041 1
* 471 17
+ 13043 127
= 13042 13044
imp 13045 89
all 13046
imp 13047 89
+ 13044 1
= 13049 5
imp 13050 89
all 13051
imp 13052 89
= 13042 5
imp 13054 89
all 13055
imp 13056 89
imp 13053 13057
imp 13048 13058
* 1085 127
+ 13060 470
s 13061
+ 13062 1
= 13063 17
imp 13064 89
all 13065
imp 13066 89
= 13063 5
imp 13068 89
all 13069
imp 13070 89
imp 108 13071
imp 13067 13072
all 13073
s 232
spec 125 13075 1249
spec 13074 235 13076
spec 13059 232 13077
+ 9712 226
+ 13079 1
= 13080 12852
imp 13081 89
all 13082
imp 13083 89
= 13025 13079
imp 13085 89
all 13086
imp 13087 89
+ 12093 471
= 13042 13089
imp 13090 89
all 13091
imp 13092 89
+ 13089 1
= 13094 5
imp 13095 89
all 13096
imp 13097 89
imp 13098 13057
imp 13093 13099
spec 13074 12486 13076
spec 13100 235 13101
+ 9712 223
+ 13103 1
= 13104 13079
imp 13105 89
all 13106
imp 13107 89
= 13025 13103
imp 13109 89
all 13110
imp 13111 89
+ 12093 226
= 13042 13113
imp 13114 89
all 13115
imp 13116 89
+ 13113 1
= 13118 5
imp 13119 89
all 13120
imp 13121 89
imp 13122 13057
imp 13117 13123
+ 231 246
spec 13074 13125 13076
spec 13124 12486 13126
= 13075 13125
= 13024 1
imp 13129 13057
spec 110 13075 1249
spec 13130 13125 13131
= 1 13103
addS 231 112
law 13134
refl 13125
law 13136
subst 13133 13125 13075 13135 13137
mp 13128 13132 13138
mp 13112 13127 13139
+ 9712 1
= 13141 9712
imp 13142 89
all 13143
imp 13144 89
+ 12093 1
= 13146 12093
imp 13147 89
all 13148
imp 13149 89
= 1680 5
imp 13151 89
all 13152
imp 13153 89
+ 12093 5
= 13118 13155
imp 13156 89
all 13157
imp 13158 89
imp 13154 13159
imp 13150 13160
+ 13060 1
= 13162 13060
imp 13163 89
all 13164
imp 13165 89
+ 13060 17
+ 13167 1
+ 13060 5
= 13168 13169
imp 13170 89
all 13171
imp 13172 89
imp 108 13173
imp 13166 13174
all 13175
+ 4042 1
= 13177 112
imp 13178 89
all 13179
imp 13180 89
+ 4042 17
+ 13182 1
= 13183 135
imp 13184 89
all 13185
imp 13186 89
imp 108 13187
imp 13181 13188
all 13189
all 13190
spec 144 231 1249
spec 13191 231 13192
spec 13176 246 13193
spec 13161 223 13194
spec 92 231 1249
mp 13145 13195 13196
mp 230 13197 1249
mp 13108 13140 13198
mp 13088 13102 13199
+ 542 1
= 13201 12852
imp 13202 89
all 13203
imp 13204 89
= 13080 542
imp 13206 89
all 13207
imp 13208 89
= 13094 13043
imp 13210 89
all 13211
imp 13212 89
+ 13043 1
= 13214 5
imp 13215 89
all 13216
imp 13217 89
imp 13218 13098
imp 13213 13219
+ 13060 1085
+ 13221 1
= 13222 17
imp 13223 89
all 13224
imp 13225 89
= 13222 5
imp 13227 89
all 13228
imp 13229 89
imp 108 13230
imp 13226 13231
all 13232
spec 125 12486 1249
spec 13233 234 13234
spec 13220 235 13235
* 226 168
+ 13237 1
= 13238 542
imp 13239 89
all 13240
imp 13241 89
= 13080 13237
imp 13243 89
all 13244
imp 13245 89
* 471 246
= 13094 13247
imp 13248 89
all 13249
imp 13250 89
+ 13247 1
= 13252 5
imp 13253 89
all 13254
imp 13255 89
imp 13256 13098
imp 13251 13257
spec 13233 12482 13234
spec 13258 234 13259
= 12486 12482
= 13079 1
imp 13262 13098
spec 110 12486 1249
spec 13263 12482 13264
= 1 13237
mulS 223 5
law 13267
refl 12482
law 13269
subst 13266 12482 12486 13268 13270
mp 13261 13265 13271
mp 13246 13260 13272
= 13252 1681
imp 13274 89
all 13275
imp 13276 89
imp 2563 13277
imp 12092 13278
= 3928 1085
imp 13280 89
all 13281
imp 13282 89
* 1085 17
+ 13284 1
= 13285 1741
imp 13286 89
all 13287
imp 13288 89
imp 108 13289
imp 13283 13290
all 13291
= 3941 112
imp 13293 89
all 13294
imp 13295 89
* 2796 17
+ 13297 1
= 13298 148
imp 13299 89
all 13300
imp 13301 89
imp 108 13302
imp 13296 13303
all 13304
all 13305
spec 157 223 1249
spec 13306 223 13307
spec 13292 6 13308
spec 13279 1 13309
mp 12088 13310 12131
mp 186 13311 1249
mp 13242 13273 13312
mp 13209 13236 13313
= 235 235
spec 13203 17 1249
mp 13315 13316 12966
intro 13317
mp 13205 13314 13318
mp 13084 13200 13319
mp 13039 13078 13320
= 235 232
= 12852 1
imp 13323 13053
spec 110 235 1249
spec 13324 232 13325
= 1 12834
refl 232
law 13328
subst 13327 232 225 1249 13329
subst 13323 225 232 13330 1249
mp 13322 13326 13331
mp 13035 13321 13332
mp 13029 13030 13333
intro 13334
imp 204 89
spec 221 1 1249
spec 220 5 13337
mp 13336 13338 1249
mp 186 13335 13339
intro 13340
dne 13341
intro 13342
intro 13343
intro 13344
gen 13345
gen 13346
gen 13347
gen 13348
gen 13349
gen 13350
mp 245 13023 13351
intro 13352
imp 1123 89
spec 209 5 8344
imp 705 697
spec 206 5 1249
spec 13356 1 13357
mp 200 13358 1249
mp 204 13355 13359
subst 1123 1 5 1249 1271
mp 104 1672 13361
mp 108 1249 13362
intro 13363
mp 13354 13360 13364
intro 13365
gen 13366
gen 13367
mp 222 13353 13368
intro 13369
spec 5180 1 5181
spec 2565 5 13371
spec 3823 1 3824
mp 108 13373 1249
mp 187 13374 1249
mp 186 13372 13375
mp 204 13376 1249
mp 5162 5163 13377
intro 13378
dne 13379
intro 13380
intro 13381
gen 13382
gen 13383
mp 215 13370 13384
intro 13385
mp 192 10622 1249
= 224 112
imp 13388 89
all 13389
imp 13390 89
spec 13389 1 1249
+ 223 5
= 13393 1
= 1 133
refl 135
law 13396
subst 13395 135 17 1249 13397
subst 6316 17 135 13398 6323
= 13393 128
+ 51 2384
+ 112 193
+ 127 6
= 1 13403
= 13403 1
+ 127 6665
= 13406 1
+ 51 2323
= 13408 341
spec 2624 1 2625
refl 2299
law 13411
subst 13409 113 2384 13410 13412
spec 2632 1 2638
subst 13407 2299 13401 13413 13414
= 13403 128
refl 13402
law 13417
subst 13416 193 341 9122 13418
subst 13405 2298 13401 13415 13419
subst 13404 13402 13401 13420 13418
+ 2360 1
+ 2296 5
= 13423 1
+ 2296 1
= 13425 2631
spec 8514 112 8515
spec 13426 1 13427
subst 13424 2299 13401 13413 13428
= 13393 13
refl 414
law 13431
subst 13430 246 2360 7507 13432
subst 13394 13422 13401 13429 13433
subst 13394 13401 13402 13421 13434
subst 13400 193 5 9861 13435
subst 13394 135 17 13399 13436
mp 2556 13392 13437
intro 13438
mp 13391 1249 13439
intro 13440
gen 13441
mp 196 13387 13442
intro 13443
dne 13444
mp 2559 1249 13445
intro 13446
= 112 113
= 1 2392
refl 1658
law 13450
subst 13449 1658 17 1844 13451
subst 13448 0 1 10629 13452
subst 11691 25 5 1249 13453
mp 37 1249 13454
intro 13455
dne 13456
mp 2559 1249 13457
intro 13458
mp 192 13447 13459
intro 13460
dne 13461
mp 2559 1249 13462
intro 13463
gen 13464
mp 107 1249 13465
intro 13466
dne 13467
intro 13468
intro 13469
gen 13470
gen 13471
mp 211 13386 13472
intro 13473
imp 186 89
= 8 168
imp 13476 89
all 13477
imp 13478 89
imp 13475 13479
all 13480
imp 206 13481
all 13482
imp 97 89
imp 13484 10657
all 13485
ind 206
mp 97 1249 8117
intro 13488
dne 13489
intro 13490
gen 13491
mp 13486 13487 13492
= 25 246
imp 13494 89
all 13495
imp 13496 89
spec 174 17 2604
imp 10719 742
spec 13499 1 1249
= 224 6
imp 13501 89
all 13502
imp 13503 89
imp 906 13504
spec 175 17 1249
spec 13505 1 13506
mp 121 13507 1249
subst 5177 193 5 9861 13508
mp 2559 1249 13509
intro 13510
mp 705 13500 13511
mp 697 13498 13512
subst 10715 193 5 9861 13513
mp 13497 1249 13514
intro 13515
gen 13516
mp 196 13387 13517
intro 13518
dne 13519
mp 13479 1249 13520
intro 13521
spec 97 6 1249
subst 10640 0 1 10629 13523
mp 13479 1249 13524
intro 13525
mp 192 13522 13526
intro 13527
dne 13528
intro 13529
gen 13530
intro 13531
gen 13532
mp 13483 13493 13533
mp 207 13474 13534
intro 13535
= 193 0
imp 13537 89
= 6 193
imp 13539 89
all 13540
imp 13541 89
imp 13538 13542
imp 198 13543
all 13544
= 0 0
imp 13546 89
= 0 193
imp 13548 89
all 13549
imp 13550 89
imp 13547 13551
ind 198
refl 0
law 13554
mp 13546 1249 13555
intro 13556
dne 13557
intro 13558
mp 13552 13553 13559
spec 13540 1 1249
mp 2570 13561 2576
intro 13562
intro 13563
intro 13564
gen 13565
mp 13545 13560 13566
mp 199 13536 13567
intro 13568
mp 186 13372 1249
spec 109 5 1268
subst 1858 5 1 1249 1860
mp 1123 13571 13572
mp 204 13570 13573
mp 5162 5163 13574
intro 13575
intro 13576
gen 13577
gen 13578
mp 190 13569 13579
intro 13580
nz 1
law 13582
+ 5 193
= 13584 1849
+ 1 6
= 13586 9108
= 6 0
imp 13587 13588
+ 1 168
= 13590 13
= 168 5
imp 13591 13592
all 13593
spec 46 193 1249
spec 13594 0 13595
spec 13589 5 13596
+ 17 6
= 13598 1
subst 9062 5 1849 1857 1249
+ 17 6665
= 13601 1
+ 17 341
= 13603 9071
spec 6750 51 6751
spec 13604 1 13605
subst 13602 7973 9059 9069 13606
= 13598 25
refl 13584
law 13609
subst 13608 193 341 9122 13610
subst 13599 7972 9059 13607 13611
subst 13599 9059 7 9098 13612
subst 13599 7 1849 13600 13613
mp 13585 13597 13614
mp 13537 13583 13615
mp 89 1249 13616
intro 13617
gen 13618
mp 179 1249 13619
intro 13620
dne 13621
intro 13622
gen 13623
mp 182 13581 13624
intro 13625
spec 11001 1 1249
+ 246 5
= 13628 193
= 1 135
refl 25
law 13631
subst 13630 25 5 1249 13632
subst 1858 5 25 13633 1860
= 13628 1
+ 51 42
s 25
s 135
= 1 13638
= 13638 1
+ 42 51
+ 5 112
+ 13642 51
= 13643 1
+ 1 2358
spec 7974 17 7976
+ 1 2383
+ 5 2388
= 13648 8
refl 13647
law 13650
subst 13649 2383 2358 2387 13651
+ 13642 1
= 13653 6748
spec 22 17 6448
spec 13654 51 13655
subst 13644 13647 13645 13652 13656
subst 13644 13645 13636 13646 13657
s 42
= 1 13643
+ 42 0
s 13661
+ 13642 0
s 13663
= 13664 193
add0 42
law 13666
refl 13662
law 13668
subst 13665 13661 42 13667 13669
addS 42 0
law 13671
subst 13644 13662 13659 13670 13672
refl 13641
law 13674
subst 13660 13641 13659 13673 13675
= 13638 193
spec 2385 1 2386
refl 13637
law 13679
subst 13677 25 42 13678 13680
subst 13640 13659 13641 13676 13681
subst 13640 13641 13636 13658 13682
subst 13639 13637 13636 13683 13680
+ 2360 5
= 13685 1
+ 51 135
= 13687 341
refl 9071
law 13689
subst 13688 25 42 13678 13690
= 13422 2299
spec 8514 17 8515
spec 13692 1 13693
subst 13686 9071 13636 13691 13694
= 13628 13
refl 169
law 13697
subst 13696 168 2358 2404 13698
subst 13635 9070 13636 13695 13699
subst 13635 13636 13637 13684 13700
subst 13629 25 5 13634 13701
mp 170 13627 13702
intro 13703
mp 11003 1249 13704
intro 13705
gen 13706
mp 107 1249 13707
intro 13708
dne 13709
intro 13710
gen 13711
gen 13712
mp 176 13626 13713
intro 13714
spec 130 1 1249
+ 113 5
= 13717 18
= 2324 113
= 2323 112
imp 13719 13720
= 4614 8
= 4613 5
imp 13722 13723
all 13724
spec 40 113 1249
spec 13725 17 13726
spec 13721 5 13727
+ 2323 17
= 13729 1
+ 1 13642
+ 133 5
= 1 13732
= 13732 1
+ 2286 5
= 13735 1
+ 5 2384
spec 32 112 6766
+ 17 2323
= 13739 25
refl 6748
law 13741
subst 13740 113 2384 13410 13742
+ 2286 1
+ 17 128
= 13744 13745
spec 6405 112 6406
spec 13746 1 13747
subst 13736 6748 13737 13743 13748
subst 13736 13737 13731 13738 13749
= 13732 13
spec 2624 5 2625
refl 159
law 13753
subst 13751 135 13642 13752 13754
subst 13734 13653 13731 13750 13755
subst 13733 159 13731 13756 13754
+ 2384 5
+ 5 127
+ 13759 17
= 13760 1
+ 1 135
+ 5 133
= 13763 8
refl 13762
law 13765
subst 13764 135 13642 13752 13766
+ 13759 1
= 13768 2302
spec 22 112 6448
spec 13769 5 13770
subst 13761 13762 13731 13767 13771
= 13729 42
refl 13717
law 13774
subst 13773 113 2384 13410 13775
subst 13730 13758 13731 13772 13776
subst 13730 13731 159 13757 13777
subst 13730 159 18 1249 13778
mp 13718 13728 13779
mp 114 13716 13780
intro 13781
mp 132 1249 13782
intro 13783
gen 13784
mp 162 1249 13785
intro 13786
dne 13787
intro 13788
gen 13789
gen 13790
gen 13791
mp 167 13715 13792
intro 13793
* 225 112
+ 13795 1
= 13796 146
imp 13797 89
all 13798
imp 13799 89
* 470 127
+ 13801 1
= 13802 13795
imp 13803 89
all 13804
imp 13805 89
+ 7123 6994
+ 13795 13807
= 13808 146
spec 13804 13807 1249
+ 7148 64
+ 13801 13811
= 13812 7630
= 1 2467
refl 826
law 13815
subst 13814 826 127 1249 13816
subst 5819 127 826 13817 5821
* 2467 5
+ 7148 13819
+ 13801 13820
* 2467 1
= 13821 13822
= 1 2323
refl 113
law 13825
subst 13824 113 17 1249 13826
subst 6316 17 113 13827 6323
= 13821 1
+ 7123 7257
+ 6329 13830
+ 64 13831
* 826 113
* 2467 2323
= 1 13834
= 13834 1
+ 5 225
* 13837 2384
+ 17 470
* 13839 13759
= 13840 1
+ 64 7123
+ 6329 7257
+ 13842 13843
+ 7147 7148
* 127 470
+ 6348 13846
+ 13845 13847
= 13848 1
+ 7123 13843
+ 64 13850
+ 7148 13847
+ 7147 13852
= 13853 7166
+ 7148 6375
+ 6348 8499
= 13855 13856
spec 9531 6329 9532
spec 13857 7257 13858
refl 13851
law 13860
subst 13854 13850 13831 13859 13861
+ 13845 1
+ 7147 8499
= 13863 13864
spec 7277 7123 7278
spec 13865 13843 13866
subst 13849 13851 13832 13862 13867
* 5 2384
* 225 2384
+ 13869 13870
* 17 13759
* 470 13759
+ 13872 13873
= 13874 1
+ 13842 13870
+ 13845 13873
= 13877 13863
= 13873 1
+ 6662 13795
+ 6967 13801
= 13881 1
+ 6329 13795
+ 6348 13801
= 13884 6375
spec 6974 112 6975
refl 13883
law 13887
subst 13885 13795 7257 13886 13888
+ 1 13801
= 13881 13890
refl 13880
law 13892
subst 13891 6662 6329 6976 13893
subst 13882 13883 13843 13889 13894
* 470 8
+ 6967 6973
= 13896 13897
* 361 8
* 361 5
+ 13900 9675
= 13899 13901
all 13902
spec 74 225 1249
spec 13903 1 13904
spec 13898 112 13905
subst 13879 13880 13843 13895 13906
refl 13876
law 13908
subst 13878 13870 13843 13907 13909
+ 1 13873
= 13874 13911
= 13872 1
+ 59 7123
+ 69 7148
= 13915 9368
refl 13914
law 13917
subst 13916 59 64 8559 13918
spec 6516 1 6517
spec 72 112 13920
subst 13913 13914 13842 13919 13921
refl 13871
law 13923
subst 13912 13869 13842 13922 13924
subst 13875 13876 13844 13910 13925
* 13839 1
+ 70 6973
= 13927 13928
* 135 1
+ 671 59
= 13930 13931
all 13932
spec 80 5 1249
spec 13933 225 13934
spec 13929 2384 13935
subst 13841 13871 13844 13926 13936
subst 13841 13844 13832 13868 13937
* 13837 113
* 13839 2323
= 13940 13927
refl 13939
law 13942
subst 13941 113 2384 13410 13943
* 1 2323
= 13834 13945
spec 6609 5 6610
refl 13833
law 13948
subst 13946 826 13837 13947 13949
subst 13836 13939 13838 13944 13950
subst 13836 13838 13832 13938 13951
subst 13835 13833 13832 13952 13949
+ 6329 7123
+ 64 13954
+ 7257 13955
+ 6348 7148
+ 7147 13957
+ 13846 13958
= 13959 1
+ 7257 13954
+ 64 13961
+ 13846 13957
+ 7147 13963
= 13964 7166
= 13963 1
+ 7257 7123
+ 6329 13967
+ 13846 7148
+ 6348 13969
= 13970 6375
+ 13846 1
+ 1 13846
= 13972 13973
spec 15 7257 1249
spec 13974 7123 13975
refl 13968
law 13977
subst 13971 13967 13830 13976 13978
+ 13846 6375
+ 6348 13972
= 13980 13981
* 225 361
+ 13983 8
+ 13983 1
+ 5 13985
= 13984 13986
all 13987
spec 34 7257 1249
spec 13988 6329 13989
spec 13982 7123 13990
subst 13966 13968 13831 13979 13991
refl 13962
law 13993
subst 13965 13961 13831 13992 13994
+ 13846 7166
+ 7147 13972
= 13996 13997
spec 13988 64 13989
spec 13998 13954 13999
subst 13960 13962 13832 13995 14000
* 826 1
+ 7123 14002
+ 7257 14003
+ 13846 13820
= 14005 13972
= 13820 1
+ 64 6329
+ 7123 14008
+ 7147 6348
+ 7148 14010
= 14011 1
+ 7123 6329
+ 64 14013
+ 7148 6348
+ 7147 14015
= 14016 7166
spec 9369 6329 9370
refl 14014
law 14019
subst 14017 14013 13954 14018 14020
+ 7148 7166
= 14022 13864
spec 9531 64 9532
spec 14023 6329 14024
subst 14012 14014 13955 14021 14025
= 13820 8499
= 13819 1
* 13837 1
* 13839 5
= 14030 1
+ 59 6662
+ 69 6967
= 14033 1
+ 64 6662
+ 7147 6967
= 14036 7166
refl 14035
law 14038
subst 14037 6662 6329 6976 14039
= 14033 6980
refl 14032
law 14042
subst 14041 59 64 8559 14043
subst 14034 14035 14008 14040 14044
spec 13929 1 13935
subst 14031 14032 14008 14045 14046
= 13819 64
refl 14002
law 14049
subst 14048 826 13837 13947 14050
subst 14028 14029 14008 14047 14051
refl 14003
law 14053
subst 14027 14002 14008 14052 14054
subst 14007 14009 13955 14026 14055
refl 14004
law 14057
subst 14006 14003 13955 14056 14058
+ 1 13820
= 13821 14060
+ 13795 14003
refl 14062
law 14063
subst 14061 13795 7257 13886 14064
subst 13829 14004 13956 14059 14065
subst 13829 13956 13832 14001 14066
subst 13829 13832 13833 13953 14067
subst 13823 113 17 13828 14068
subst 13813 826 127 13818 14069
mp 13809 13810 14070
intro 14071
mp 13806 1249 14072
intro 14073
gen 14074
mp 116 1249 14075
intro 14076
dne 14077
mp 13800 1249 14078
intro 14079
gen 14080
mp 131 1249 14081
intro 14082
dne 14083
intro 14084
intro 14085
gen 14086
gen 14087
gen 14088
gen 14089
mp 158 13794 14090
intro 14091
+ 2288 1
= 14093 133
imp 14094 89
all 14095
imp 14096 89
+ 1156 1
= 14098 2288
imp 14099 89
all 14100
imp 14101 89
+ 2288 8
= 14103 133
spec 14100 8 1249
+ 1156 18
= 14106 2384
= 14106 2468
= 14106 1
+ 5 2293
+ 1 14110
+ 826 113
+ 2467 2323
= 1 14113
= 14113 1
+ 13837 2384
+ 13839 13759
= 14117 1
+ 1 2293
+ 5 14119
spec 32 2293 6766
+ 225 2384
+ 5 14122
+ 470 13759
+ 17 14124
= 14125 25
= 14124 1
+ 1 2288
+ 5 1156
= 14129 8
spec 6609 112 6610
refl 14128
law 14132
subst 14130 2288 2293 14131 14133
+ 361 8
+ 5 2477
= 14135 14136
all 14137
spec 34 225 1249
spec 14138 1 14139
spec 2375 112 14140
subst 14127 14128 14119 14134 14141
refl 14123
law 14143
subst 14126 14122 14119 14142 14144
+ 13839 1
+ 17 2373
= 14146 14147
spec 6405 225 6406
spec 14148 2384 14149
subst 14118 14123 14120 14145 14150
subst 14118 14120 14111 14121 14151
+ 13837 113
+ 13839 2323
= 14154 14146
refl 14153
law 14156
subst 14155 113 2384 13410 14157
+ 1 2323
= 14113 14159
refl 14112
law 14161
subst 14160 826 13837 13947 14162
subst 14115 14153 14116 14158 14163
subst 14115 14116 14111 14152 14164
subst 14114 14112 14111 14165 14162
+ 2293 13
+ 127 470
+ 14168 6457
= 14169 1
+ 1 13837
+ 112 14171
+ 5 13839
+ 127 14173
= 14174 1
+ 112 13837
+ 1 14176
+ 127 13839
+ 5 14178
= 14179 8
+ 127 25
= 14181 13745
spec 2636 5 2637
spec 14182 225 14183
refl 14177
law 14185
subst 14180 14176 14110 14184 14186
spec 2303 13837 6910
subst 14175 14177 14111 14187 14188
+ 225 13
+ 112 14190
+ 470 6457
+ 127 14192
= 14193 128
= 14192 1
+ 1 826
+ 5 2467
= 14197 8
refl 14196
law 14199
subst 14198 826 13837 13947 14200
spec 2375 5 14140
subst 14195 14196 14171 14201 14202
refl 14191
law 14204
subst 14194 14190 14171 14203 14205
+ 14168 1
+ 127 2373
= 14207 14208
+ 826 1
= 14210 2633
all 14211
spec 23 112 1249
spec 14212 225 14213
spec 14209 13 14214
subst 14170 14191 14172 14206 14215
subst 14170 14172 14111 14189 14216
+ 2293 8
+ 14168 18
= 14219 14207
refl 14218
law 14221
subst 14220 8 13 6708 14222
+ 1 18
= 14106 14224
refl 14103
law 14226
subst 14225 2288 2293 14131 14227
subst 14109 14218 14167 14223 14228
subst 14109 14167 14111 14217 14229
subst 14109 14111 14112 14166 14230
subst 14108 113 17 13828 14231
subst 14107 826 127 13818 14232
mp 14104 14105 14233
intro 14234
mp 14102 1249 14235
intro 14236
gen 14237
mp 116 1249 14238
intro 14239
dne 14240
mp 14097 1249 14241
intro 14242
gen 14243
mp 131 1249 14244
intro 14245
dne 14246
intro 14247
intro 14248
gen 14249
gen 14250
gen 14251
gen 14252
mp 145 14092 14253
intro 14254
= 2301 17
spec 10913 8 1249
+ 225 18
= 14258 1
= 14258 13
= 1 4613
subst 14261 2323 112 1249 4748
refl 112
law 14263
subst 8300 112 2323 14262 14264
+ 1 13759
+ 4613 5
= 1 14267
= 14267 1
+ 4918 5
= 14270 1
+ 5 2623
spec 32 127 6766
+ 17 826
= 14274 25
spec 2314 1 2315
refl 2302
law 14277
subst 14275 128 2623 14276 14278
+ 4918 1
+ 17 1955
= 14280 14281
spec 6405 127 6406
spec 14282 1 14283
subst 14271 2302 14272 14279 14284
subst 14271 14272 14266 14273 14285
= 14267 13
spec 2314 5 2315
refl 2324
law 14289
subst 14287 2323 13759 14288 14290
subst 14269 13768 14266 14286 14291
subst 14268 2324 14266 14292 14290
+ 127 13
+ 225 6457
= 14295 1
+ 5 4613
= 14297 8
refl 14159
law 14299
subst 14298 2323 13759 14288 14300
spec 2376 1 2377
spec 2635 5 14302
subst 14296 14159 14266 14301 14303
= 14258 1955
refl 2301
law 14306
subst 14305 8 13 6708 14307
subst 14259 14294 14266 14304 14308
subst 14259 14266 2324 14293 14309
subst 14260 2323 112 14265 14310
subst 14259 113 17 13828 14311
mp 14256 14257 14312
intro 14313
mp 10915 1249 14314
intro 14315
gen 14316
mp 116 1249 14317
intro 14318
dne 14319
mp 1930 1249 14320
intro 14321
gen 14322
mp 116 1249 14323
intro 14324
dne 14325
intro 14326
intro 14327
gen 14328
gen 14329
gen 14330
mp 126 14255 14331
intro 14332
= 1849 1
spec 106 0 1249
= 1658 1
subst 14336 5 1 1249 1854
mp 14334 14335 14337
intro 14338
intro 14339
gen 14340
gen 14341
mp 111 14333 14342
intro 14343
= 9103 193
spec 100 51 1249
subst 1121 193 341 9122 2576
subst 9107 341 193 14347 9105
mp 14345 14346 14348
intro 14349
gen 14350
mp 103 14344 14351
intro 14352
spec 95 1 1249
spec 3 1 1249
mp 3 14354 14355
intro 14356
gen 14357
mp 98 14353 14358
intro 14359
= 9108 1
spec 90 0 1249
mp 14361 14362 9112
intro 14363
gen 14364
mp 93 14360 14365
intro 14366
* 69 193
* 5 193
* 17 14369
= 14368 14370
imp 84 14371
all 14372
* 59 0
* 1 0
* 5 14375
= 14374 14376
ind 84
* 69 0
= 14379 1
* 5 0
* 17 0
= 14382 70
= 1 14381
mul0 1
law 14385
refl 14375
law 14387
subst 14384 14375 0 14386 14388
refl 14381
law 14390
subst 14383 0 14375 14389 14391
= 1 14382
mul0 5
law 14394
subst 14393 14381 0 14395 14391
subst 10623 14381 14376 14392 14396
mul0 59
law 14398
subst 14380 0 14376 14397 14399
mp 14377 14378 14400
* 727 6
= 14402 1
+ 82 69
* 727 5
+ 14405 727
= 14406 1
+ 83 69
+ 9783 727
= 14409 1
+ 59 5
* 17 14411
+ 69 17
* 112 14413
= 14414 671
* 17 6
= 1 14416
mulS 5 1
law 14418
refl 14369
law 14420
subst 14417 14369 14411 14419 14421
refl 14412
law 14423
subst 14415 14411 14369 14422 14424
= 1 14414
+ 69 1
* 112 14427
+ 9783 671
= 14428 14429
spec 7344 59 7345
spec 14430 5 14431
subst 14426 14412 14408 14432 14424
subst 14410 14412 14370 14425 14433
= 14406 8864
refl 14404
law 14436
subst 14435 82 83 1249 14437
subst 14407 14408 14370 14434 14438
mulS 69 1
law 14440
subst 14403 14404 14370 14439 14441
intro 14442
gen 14443
mp 14373 14401 14444
gen 14445
gen 14446
mp 87 14367 14447
intro 14448
* 1185 5
= 14450 1
* 1 18
* 5 1185
= 14453 1
+ 8467 64
+ 7123 7147
= 14456 1
+ 70 64
+ 148 7147
+ 148 1
= 14459 14460
spec 66 1 1249
spec 65 5 14462
refl 14458
law 14464
subst 14461 64 59 14463 14465
+ 1 7147
= 14456 14467
spec 65 17 14462
refl 14455
law 14470
subst 14468 8467 70 14469 14471
subst 14457 14458 77 14466 14472
* 5 113
+ 7123 59
= 14474 14475
spec 73 17 6553
spec 14476 5 14477
subst 14454 14455 77 14473 14478
* 1185 1
* 1 1185
= 14480 14481
spec 66 18 1249
spec 14482 1 14483
subst 14451 14452 77 14479 14484
gen 14485
gen 14486
gen 14487
mp 81 14449 14488
intro 14489
* 17 13584
* 17 193
+ 69 14492
= 14491 14493
imp 72 14494
all 14495
* 5 9108
+ 59 14381
= 14497 14498
ind 72
* 17 1849
= 14501 1
= 69 1
+ 59 0
+ 69 0
= 14505 14427
refl 14504
law 14507
subst 14506 0 14381 14396 14508
= 1 14505
add0 59
law 14511
subst 14510 14504 59 14512 14508
subst 14503 14504 14498 14509 14513
= 14501 70
refl 14497
law 14516
subst 14515 9108 1 9112 14517
subst 14502 59 14498 14514 14518
mp 14499 14500 14519
* 112 13598
= 14521 1
* 17 9
s 18
* 112 14524
= 14525 1
+ 68 17
* 112 18
+ 14528 112
= 14529 1
+ 71 17
+ 727 148
+ 14532 112
= 14533 1
+ 70 17
+ 69 14535
+ 148 112
+ 727 14537
+ 727 1
= 14538 14539
* 112 6
= 1 14541
mulS 17 1
law 14543
refl 14492
law 14545
subst 14542 14492 14535 14544 14546
refl 14536
law 14548
subst 14540 14535 14492 14547 14549
+ 14532 1
+ 727 14460
= 14551 14552
+ 7118 5
+ 14554 1
+ 7118 8
= 14555 14556
all 14557
spec 23 69 1249
spec 14558 70 14559
spec 14553 17 14560
subst 14534 14536 14493 14550 14561
= 14529 2384
refl 14527
law 14564
subst 14563 68 71 1249 14565
subst 14530 14531 14493 14562 14566
mulS 17 8
law 14568
subst 14526 14527 14493 14567 14569
= 14521 671
addS 5 1
law 14572
refl 14491
law 14574
subst 14571 13584 9 14573 14575
subst 14522 14523 14493 14570 14576
intro 14577
gen 14578
mp 14496 14520 14579
gen 14580
gen 14581
mp 75 14490 14582
intro 14583
= 14369 12229
imp 65 14585
all 14586
= 14375 48
ind 65
= 14381 1
* 0 5
= 1 14591
spec 49 1 1249
refl 48
law 14594
subst 14592 48 0 14593 14595
subst 14590 0 48 14596 14386
mp 14588 14589 14597
= 14416 1
= 14413 1
+ 64 5
* 6 17
= 1 14602
spec 62 1 1249
spec 61 5 14604
refl 12229
law 14606
subst 14603 12229 14601 14605 14607
= 14413 42
refl 14411
law 14610
subst 14609 59 64 1249 14611
subst 14600 14601 12229 14608 14612
subst 14599 14411 12229 14613 14419
intro 14614
gen 14615
mp 14587 14598 14616
gen 14617
mp 67 14584 14618
intro 14619
* 6 193
+ 14369 193
= 14621 14622
imp 61 14623
all 14624
+ 14375 0
= 12370 14626
ind 61
= 12374 1
+ 14381 0
= 1 14630
add0 14375
law 14632
refl 14626
law 14634
subst 14631 14626 14375 14633 14635
subst 10623 14375 14626 14636 14389
subst 14629 0 14626 14637 12378
mp 14627 14628 14638
* 168 6
= 14640 1
+ 9333 168
= 14642 1
+ 60 6
+ 69 5
+ 14645 168
= 14646 1
+ 60 5
s 14648
+ 14645 17
s 14650
= 14651 1
+ 14411 1
s 14653
+ 14413 5
s 14655
= 14656 1
+ 14411 193
+ 14413 6
= 14659 13586
refl 14658
law 14661
subst 14660 14411 14369 14422 14662
= 1 14659
addS 14411 1
law 14665
subst 14664 14658 14654 14666 14662
subst 14657 14658 14622 14663 14667
= 14651 193
+ 14645 1
+ 14427 5
= 14670 14671
+ 809 1
+ 14539 5
= 14673 14674
all 14675
spec 29 59 1249
spec 14676 1 14677
spec 14672 5 14678
refl 14649
law 14680
subst 14669 14648 14653 14679 14681
subst 14652 14654 14622 14668 14682
addS 60 5
law 14684
subst 14647 14649 14622 14683 14685
= 14642 13590
subst 14687 58 60 1249 12498
subst 14643 14644 14622 14686 14688
mulS 6 1
law 14690
subst 14641 12496 14622 14689 14691
intro 14692
gen 14693
mp 14625 14639 14694
gen 14695
mp 63 14620 14696
intro 14697
* 51 193
= 14699 193
imp 56 14700
all 14701
= 11152 0
ind 56
mp 14703 14704 11232
* 51 6
= 14706 1
+ 55 51
+ 342 51
= 14709 1
+ 55 0
s 14711
+ 342 0
s 14713
= 14714 1
s 55
= 343 193
refl 14716
law 14718
subst 14717 55 1 1249 14719
= 14714 193
add0 55
law 14722
refl 14712
law 14724
subst 14721 14711 55 14723 14725
subst 14715 14716 193 14720 14726
addS 55 0
law 14728
subst 14710 14712 193 14727 14729
mulS 51 1
law 14731
subst 14707 14708 193 14730 14732
intro 14733
gen 14734
mp 14702 14705 14735
mp 57 14698 14736
intro 14737
= 6499 1
+ 14375 1
+ 14381 5
= 14741 1
= 14741 13
refl 14740
law 14744
subst 14743 14375 0 14386 14745
subst 14742 2 1 14355 14746
mulS 1 0
law 14748
subst 14739 14740 1 14747 14749
gen 14750
mp 54 14738 14751
intro 14752
* 0 193
= 14754 0
imp 49 14755
all 14756
* 0 0
= 14758 0
ind 49
mul0 0
law 14761
mp 14759 14760 14762
* 0 6
= 14764 1
+ 48 0
+ 14591 0
= 14767 1
add0 48
law 14769
subst 14768 48 0 1249 14770
mulS 0 1
law 14772
subst 14765 14766 0 14771 14773
intro 14774
gen 14775
mp 14757 14763 14776
mp 50 14753 14777
intro 14778
= 113 25
imp 14780 11489
= 128 8
= 127 5
imp 14782 14783
all 14784
spec 40 17 1249
spec 14785 5 14786
spec 14781 1 14787
= 135 1
= 13642 1
spec 14 5 9104
subst 14790 13 8 14791 1249
subst 14789 42 8 14792 13678
mp 36 14788 14793
intro 14794
gen 14795
gen 14796
gen 14797
mp 47 14779 14798
intro 14799
+ 17 193
= 14801 13584
imp 14802 37
imp 38 14803
all 14804
= 1849 9108
imp 14806 104
ind 38
subst 14336 9108 1 9112 1249
subst 1669 1849 1 14809 1857
intro 14810
mp 14807 14808 14811
= 13637 9
inj 25 8
law 14814
+ 112 6
= 14816 1
subst 14817 13584 9 14573 1249
= 1 14816
addS 17 1
law 14820
refl 14801
law 14822
subst 14819 14801 13637 14821 14823
subst 13640 14801 9 14818 14824
mp 14813 14815 14825
mp 36 1249 14826
intro 14827
intro 14828
gen 14829
mp 14805 14812 14830
gen 14831
gen 14832
mp 41 14800 14833
intro 14834
+ 112 18
= 14836 1
+ 1185 5
= 14838 1
+ 6457 1
+ 2613 1
= 14841 7193
spec 6405 17 6406
spec 14842 1 14843
= 14838 13
spec 2385 5 2386
refl 19
law 14847
subst 14845 18 6457 14846 14848
subst 14839 14840 31 14844 14849
= 1 14838
+ 1185 1
= 14852 7192
spec 2326 5 2327
spec 14853 1 14854
subst 14851 19 20 14855 14848
subst 14837 19 31 14850 14856
gen 14857
gen 14858
gen 14859
mp 35 14835 14860
intro 14861
+ 17 13
+ 135 17
= 1 14864
spec 2326 1 2327
spec 6404 5 14866
refl 26
law 14868
subst 14865 26 14863 14867 14869
= 14836 113
refl 20
law 14872
subst 14871 8 13 6708 14873
subst 14837 14863 26 14870 14874
subst 14839 20 26 14875 14855
gen 14876
gen 14877
gen 14878
mp 30 14862 14879
intro 14880
+ 18 193
+ 17 13584
= 14882 14883
imp 21 14884
all 14885
+ 8 0
+ 5 9108
= 14887 14888
ind 21
+ 18 0
= 14891 1
= 18 25
refl 9108
law 14894
subst 1850 9108 1 9112 14895
refl 8
law 14897
subst 14893 1 9108 14896 14898
add0 8
law 14900
subst 14892 8 14888 14899 14901
mp 14889 14890 14902
+ 1185 6
= 14904 1
s 19
s 14838
= 14907 1
s 20
s 14836
= 14910 1
+ 17 9
+ 112 14524
= 14913 113
= 1 13598
subst 14915 13584 9 14573 13610
refl 14912
law 14917
subst 14914 9 13584 14916 14918
= 1 14913
addS 17 8
law 14921
subst 14920 14912 14909 14922 14918
subst 14911 14912 14883 14919 14923
= 14907 193
refl 14906
law 14926
subst 14925 19 20 1249 14927
subst 14908 14909 14883 14924 14928
addS 18 1
law 14930
subst 14905 14906 14883 14929 14931
intro 14932
gen 14933
mp 14886 14903 14934
gen 14935
gen 14936
mp 24 14881 14937
intro 14938
= 13584 9054
imp 14 14940
all 14941
= 9108 2
ind 14
= 1 1296
refl 2
law 14946
subst 14945 2 1 14355 14947
subst 14334 1 2 14948 9112
mp 14943 14944 14949
= 14524 1
s 13
= 1 9057
spec 11 1 1249
spec 10 5 14954
subst 14953 9054 14952 14955 9124
= 14524 193
refl 9
law 14958
subst 14957 8 13 1249 14959
subst 14951 14952 9054 14956 14960
subst 13599 9 9054 14961 14573
intro 14962
gen 14963
mp 14942 14950 14964
gen 14965
mp 16 14939 14966
intro 14967
+ 6 193
s 13584
= 14969 14970
imp 10 14971
all 14972
+ 193 0
= 14974 9109
ind 10
+ 6 0
= 14977 1
subst 13539 1 9108 14896 2576
add0 193
law 14980
subst 14978 193 9109 14979 14981
mp 14975 14976 14982
+ 168 6
= 14984 1
s 7
s 9060
= 14987 1
s 9
s 14524
= 14990 193
refl 14989
law 14992
subst 14991 9 13584 14916 14993
= 14987 193
refl 14986
law 14996
subst 14995 7 9 1249 14997
subst 14988 14989 14970 14994 14998
addS 6 1
law 15000
subst 14985 14986 14970 14999 15001
intro 15002
gen 15003
mp 14973 14983 15004
gen 15005
mp 12 14968 15006
intro 15007
+ 0 193
= 15009 193
imp 3 15010
all 15011
= 11249 0
ind 3
mp 15013 15014 11251
+ 0 6
= 15016 1
s 2
s 1296
= 15019 193
refl 15018
law 15021
subst 15020 2 1 1249 15022
addS 0 1
law 15024
subst 15017 15018 193 15023 15025
intro 15026
gen 15027
mp 15012 15015 15028
mp 4 15008 15029"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, ((n1 + n2) = n0))))) :=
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
