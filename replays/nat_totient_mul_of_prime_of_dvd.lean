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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 5 3
= 27 11
imp 28 7
all 29
imp 30 7
+ 1 3
* 1 11
s 33
= 32 34
imp 35 7
all 36
imp 37 7
* 3 34
+ 39 0
= 5 40
imp 41 7
all 42
imp 43 7
imp 44 7
imp 38 45
imp 46 7
s 5
+ 48 3
v n8
v n7
* 50 51
= 49 52
imp 53 7
all 54
imp 55 7
s 11
+ 57 3
* 48 13
s 59
= 58 60
imp 61 7
all 62
imp 63 7
v n4
* 3 60
+ 66 11
= 65 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 64 72
imp 73 7
v n9
* 75 50
= 12 76
imp 77 7
all 78
imp 79 7
imp 17 18
imp 80 81
all 82
s 57
+ 84 3
s 48
* 86 13
s 87
= 85 88
imp 89 7
all 90
imp 91 7
* 3 88
+ 93 57
= 65 94
imp 95 7
all 96
imp 97 7
imp 98 7
imp 92 99
imp 100 7
imp 83 101
imp 83 7
= 58 88
imp 104 7
all 105
imp 106 7
+ 93 11
= 65 108
imp 109 7
all 110
imp 111 7
imp 112 7
imp 107 113
imp 114 7
imp 103 115
imp 116 7
imp 102 117
imp 118 7
imp 74 119
imp 56 120
all 121
all 122
s 65
+ 124 3
v n6
v n5
* 126 127
s 128
* 129 11
s 130
= 125 131
imp 132 7
all 133
imp 134 7
* 3 131
+ 136 65
= 5 137
imp 138 7
all 139
imp 140 7
imp 141 7
imp 135 142
imp 143 7
imp 144 7
imp 123 145
imp 146 7
imp 147 7
imp 47 148
imp 149 7
imp 150 7
all 151
imp 152 7
imp 153 7
all 154
imp 155 7
= 49 51
imp 157 7
all 158
imp 159 7
= 12 50
imp 161 7
all 162
imp 163 7
imp 164 81
all 165
imp 166 101
imp 166 7
imp 168 115
imp 169 7
imp 167 170
imp 171 7
imp 74 172
imp 160 173
all 174
all 175
s 13
+ 177 3
s 127
* 179 11
s 180
= 178 181
imp 182 7
all 183
imp 184 7
* 3 181
+ 186 13
= 5 187
imp 188 7
all 189
imp 190 7
imp 191 7
imp 185 192
imp 193 7
imp 194 7
imp 176 195
imp 196 7
imp 197 7
imp 47 198
imp 199 7
imp 200 7
all 201
imp 202 7
imp 203 7
all 204
imp 205 7
* 13 3
= 11 207
imp 206 208
imp 156 209
all 210
all 211
imp 31 212
imp 26 213
all 214
all 215"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
+ 51 1
* 51 5
s 372
= 371 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 0
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
= 184 0
imp 387 89
all 388
imp 389 89
v n7
= 59 391
imp 392 89
all 393
imp 394 89
= 59 127
imp 396 89
all 397
imp 398 89
= 1 51
imp 399 400
imp 395 401
all 402
s 6
+ 404 1
s 183
* 406 127
s 407
= 405 408
imp 409 89
all 410
imp 411 89
* 1 408
+ 413 6
= 142 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 412 419
imp 420 89
imp 403 421
imp 403 89
= 7 408
imp 424 89
all 425
imp 426 89
+ 413 5
= 142 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 427 433
imp 434 89
imp 423 435
imp 436 89
imp 422 437
imp 438 89
imp 322 439
imp 390 440
all 441
all 442
+ 276 1
= 444 373
imp 445 89
all 446
imp 447 89
+ 378 127
= 17 449
imp 450 89
all 451
imp 452 89
imp 453 89
imp 448 454
imp 455 89
imp 456 89
imp 443 457
imp 458 89
imp 459 89
imp 386 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
imp 468 206
all 469
all 470
= 371 6
imp 472 89
all 473
imp 474 89
all 475
= 294 17
imp 477 89
all 478
imp 479 89
imp 480 89
imp 293 481
imp 482 89
imp 483 89
all 484
imp 485 89
all 486
all 487
imp 331 322
all 489
all 490
all 491
all 492
imp 322 89
all 494
imp 495 89
all 496
all 497
all 498
v n6
s 500
= 184 501
imp 502 89
all 503
imp 504 89
v n8
= 59 506
imp 507 89
all 508
imp 509 89
imp 510 401
all 511
imp 512 421
imp 512 89
imp 514 435
imp 515 89
imp 513 516
imp 517 89
imp 322 518
imp 505 519
all 520
all 521
s 253
* 523 5
s 524
= 444 525
imp 526 89
all 527
imp 528 89
* 1 525
+ 530 127
= 17 531
imp 532 89
all 533
imp 534 89
imp 535 89
imp 529 536
imp 537 89
imp 538 89
imp 522 539
imp 540 89
imp 541 89
imp 386 542
imp 543 89
imp 544 89
all 545
imp 546 89
imp 547 89
all 548
imp 549 89
= 184 391
imp 551 89
all 552
imp 553 89
v n9
= 59 555
imp 556 89
all 557
imp 558 89
imp 559 401
all 560
imp 561 421
imp 561 89
imp 563 435
imp 564 89
imp 562 565
imp 566 89
imp 322 567
imp 554 568
all 569
all 570
* 256 5
s 572
= 444 573
imp 574 89
all 575
imp 576 89
* 1 573
+ 578 127
= 17 579
imp 580 89
all 581
imp 582 89
imp 583 89
imp 577 584
imp 585 89
imp 586 89
imp 571 587
imp 588 89
imp 589 89
imp 386 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
= 59 255
imp 599 89
all 600
imp 601 89
= 59 142
imp 603 89
all 604
imp 605 89
imp 606 400
imp 602 607
all 608
imp 609 209
imp 609 89
imp 611 119
imp 612 89
imp 610 613
imp 614 89
imp 615 89
imp 598 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 550 621
all 622
all 623
all 624
= 254 573
imp 626 89
all 627
imp 628 89
+ 578 142
= 17 630
imp 631 89
all 632
imp 633 89
imp 634 89
imp 629 635
imp 636 89
imp 637 89
imp 571 638
imp 639 89
imp 640 89
imp 386 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 89
all 647
imp 648 89
imp 598 119
imp 649 650
all 651
all 652
all 653
all 654
= 59 500
imp 656 89
all 657
imp 658 89
imp 659 401
all 660
imp 661 421
imp 661 89
imp 663 435
imp 664 89
imp 662 665
imp 666 89
imp 322 667
imp 390 668
all 669
all 670
imp 386 89
imp 671 672
imp 673 89
imp 674 89
imp 386 675
imp 676 89
imp 677 89
all 678
imp 679 89
imp 680 89
all 681
imp 682 89
all 683
= 371 17
imp 685 89
all 686
imp 687 89
= 371 5
imp 689 89
all 690
imp 691 89
= 371 69
imp 693 89
all 694
imp 695 89
imp 692 696
imp 688 697
all 698
all 699
* 127 1
= 701 17
imp 702 89
all 703
imp 704 89
= 701 69
imp 706 89
all 707
imp 708 89
imp 705 709
all 710
all 711
all 712
imp 188 123
all 714
all 715
= 25 69
imp 717 89
all 718
imp 719 89
imp 692 720
all 721
all 722
= 8 127
imp 724 89
all 725
imp 726 89
= 59 17
imp 728 89
all 729
imp 730 89
imp 727 731
imp 692 732
all 733
imp 136 89
imp 734 735
imp 736 89
imp 737 89
imp 692 738
imp 739 89
imp 740 89
all 741
imp 742 89
all 743
all 744
imp 692 212
all 746
* 5 5
* 5 748
s 749
= 58 750
imp 751 89
all 752
imp 753 89
imp 692 754
all 755
* 127 17
* 757 59
* 163 70
= 758 759
all 760
all 761
all 762
all 763
= 371 142
imp 765 89
all 766
imp 767 89
= 8 142
imp 769 89
all 770
imp 771 89
imp 772 602
imp 692 773
all 774
= 25 127
imp 776 89
all 777
imp 778 89
* 183 255
s 780
* 781 5
* 276 255
s 783
* 784 1
s 785
= 782 786
imp 787 89
all 788
imp 789 89
imp 790 89
all 791
imp 792 89
imp 249 793
imp 779 794
imp 775 795
imp 768 796
all 797
all 798
all 799
all 800
s 70
* 5 802
+ 803 1
* 17 804
s 805
s 69
* 807 802
= 806 808
all 809
all 810
all 811
imp 219 399
imp 692 813
all 814
= 7 127
imp 816 89
all 817
imp 818 89
* 6 142
s 820
* 821 1
* 338 17
s 823
= 822 824
imp 825 89
all 826
imp 827 89
imp 819 828
all 829
imp 830 89
all 831
imp 832 89
imp 815 833
imp 688 834
all 835
all 836
s 281
+ 757 5
* 838 839
+ 17 840
* 1 839
+ 842 17
* 843 276
+ 844 5
= 841 845
all 846
all 847
all 848
all 849
* 338 1
= 851 5
imp 852 89
all 853
imp 854 89
+ 255 5
= 856 344
imp 857 89
all 858
imp 859 89
imp 860 89
imp 342 861
imp 862 89
imp 855 863
imp 351 864
all 865
all 866
all 867
all 868
all 869
= 371 127
imp 871 89
all 872
imp 873 89
imp 727 606
imp 692 875
all 876
= 5 344
imp 878 89
all 879
imp 880 89
imp 881 89
imp 342 882
imp 883 89
= 184 255
imp 885 89
all 886
imp 887 89
* 183 500
s 889
= 7 890
imp 891 89
all 892
imp 893 89
* 1 890
+ 895 5
= 391 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 894 901
imp 902 89
= 127 896
imp 904 89
all 905
imp 906 89
imp 907 89
imp 894 908
imp 909 89
imp 903 910
imp 888 911
all 912
all 913
imp 914 89
imp 884 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 727 920
imp 877 921
imp 874 922
all 923
all 924
all 925
all 926
imp 322 772
all 928
all 929
all 930
all 931
= 143 5
imp 933 89
all 934
imp 935 89
* 183 142
s 937
= 7 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 5
= 127 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
imp 903 951
imp 888 952
all 953
all 954
imp 955 89
all 956
imp 957 89
imp 936 958
imp 734 959
imp 692 960
all 961
all 962
all 963
all 964
s 261
= 444 966
imp 967 89
all 968
imp 969 89
* 1 966
+ 971 127
= 17 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 970 977
imp 978 89
= 184 500
imp 980 89
all 981
imp 982 89
* 183 391
s 984
= 7 985
imp 986 89
all 987
imp 988 89
* 1 985
+ 990 5
= 506 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 989 996
imp 997 89
imp 998 322
imp 983 999
all 1000
all 1001
imp 1002 89
imp 979 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
all 1011
all 1012
all 1013
all 1014
* 183 506
s 1016
= 7 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 5
= 555 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 903
imp 888 1031
all 1032
all 1033
= 184 127
imp 1035 89
all 1036
imp 1037 89
= 255 944
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 942 1043
imp 1044 89
imp 1045 903
imp 1038 1046
imp 1034 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
imp 983 519
all 1056
all 1057
imp 979 89
imp 1058 1059
imp 1060 89
imp 1061 89
imp 386 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 606 401
all 1071
imp 1072 89
imp 1073 550
imp 1070 1074
all 1075
all 1076
all 1077
s 276
+ 1079 1
= 1080 525
imp 1081 89
all 1082
imp 1083 89
+ 530 276
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 522 1093
imp 1094 89
imp 1095 89
imp 386 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1072 1104
imp 1070 1105
all 1106
all 1107
all 1108
imp 1070 89
all 1110
imp 1111 89
all 1112
all 1113
s 391
= 184 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 568
all 1120
all 1121
s 256
* 1123 5
s 1124
= 444 1125
imp 1126 89
all 1127
imp 1128 89
* 1 1125
+ 1130 127
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1129 1136
imp 1137 89
imp 1138 89
imp 1122 1139
imp 1140 89
imp 1141 89
imp 386 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 1 6
imp 609 1151
= 1 5
imp 611 1153
imp 1154 89
imp 1152 1155
imp 1156 89
imp 1150 1157
imp 649 1158
all 1159
all 1160
all 1161
all 1162
= 70 5
imp 1164 89
all 1165
imp 1166 89
= 701 5
imp 1168 89
all 1169
imp 1170 89
imp 1167 1171
imp 705 1172
all 1173
all 1174
all 1175
imp 731 400
imp 399 1177
all 1178
imp 606 1177
all 1180
imp 1179 1181
imp 705 1182
all 1183
all 1184
all 1185
imp 231 89
all 1187
imp 1188 89
imp 1189 206
all 1190
imp 731 731
imp 102 1192
all 1193
imp 1194 89
imp 92 1195
imp 1196 89
imp 1197 89
imp 102 1198
imp 1199 89
all 1200
+ 69 1
= 1202 127
imp 1203 89
imp 819 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 692 1212
all 1213
all 1214
= 17 0
= 1 127
imp 1216 1217
+ 701 5
= 1219 142
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 819 1224
imp 1225 89
imp 874 1226
imp 1227 89
imp 1218 1228
imp 1229 89
imp 1206 1230
all 1231
all 1232
all 1233
all 1234
= 5 0
= 1 17
imp 1236 1237
+ 70 5
= 1239 127
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 249 1244
imp 1245 89
imp 688 1246
imp 1247 89
imp 1238 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
all 1253
all 1254
imp 399 731
imp 606 1256
all 1257
imp 1258 89
imp 731 1259
imp 1260 89
imp 1261 89
imp 399 1262
imp 1263 89
imp 606 731
imp 399 1265
all 1266
imp 1267 89
imp 399 1268
imp 1269 89
imp 1270 89
imp 731 1271
imp 1272 89
imp 1264 1273
all 1274
all 1275
all 1276
= 701 18
imp 1278 89
all 1279
imp 1280 89
imp 1281 1171
imp 705 1282
all 1283
all 1284
all 1285
imp 1281 705
imp 1171 1287
all 1288
all 1289
all 1290
+ 17 163
+ 0 701
= 1292 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 1167
all 1301
all 1302
* 255 5
+ 142 1304
* 255 1
+ 127 1306
= 1305 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
+ 127 1304
+ 17 1306
= 1315 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
= 1305 1316
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1323 1330
imp 1314 1331
all 1332
all 1333
all 1334
all 1335
* 142 5
+ 127 1337
* 142 1
+ 17 1339
= 1338 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
+ 17 1337
+ 127 1339
= 1348 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1347 1356
all 1357
all 1358
all 1359
= 1339 127
imp 1361 89
all 1362
imp 1363 89
imp 1347 1323
imp 1364 1365
all 1366
all 1367
all 1368
all 1369
imp 1167 1300
all 1371
all 1372
imp 602 731
imp 606 1374
all 1375
imp 1376 89
imp 606 1377
imp 1378 89
imp 1379 89
imp 399 1380
imp 1381 89
imp 399 1374
all 1383
imp 1384 89
imp 606 1385
imp 1386 89
imp 1387 89
imp 731 1388
imp 1389 89
imp 1382 1390
imp 1314 1391
all 1392
all 1393
all 1394
all 1395
imp 1216 1236
= 7 142
imp 1398 89
all 1399
imp 1400 89
+ 757 1
= 1402 142
imp 1403 89
imp 1401 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 874 1409
imp 1410 89
imp 1397 1411
imp 1412 89
imp 1206 1413
all 1414
all 1415
all 1416
all 1417
imp 1236 206
imp 688 1209
imp 1420 89
imp 1419 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
all 1426
all 1427
= 444 255
imp 1429 89
all 1430
imp 1431 89
* 142 127
+ 1433 17
= 1434 255
imp 1435 89
imp 1432 1436
imp 1437 89
= 7 255
imp 1439 89
all 1440
imp 1441 89
+ 1337 1
= 1443 255
imp 1444 89
imp 1442 1445
imp 1446 89
= 127 5
= 17 1
imp 1449 89
imp 1448 1450
imp 1451 89
imp 1447 1452
imp 1438 1453
all 1454
all 1455
all 1456
all 1457
all 1458
all 1459
imp 1230 1206
imp 1413 1461
imp 874 1462
all 1463
all 1464
all 1465
all 1466
imp 1230 1203
imp 1413 1468
all 1469
all 1470
all 1471
all 1472
+ 142 701
= 1292 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1250 1481
all 1482
all 1483
all 1484
= 127 0
= 5 17
imp 1486 1487
= 184 142
imp 1489 89
all 1490
imp 1491 89
+ 1339 17
= 1493 127
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1492 1498
imp 1499 89
imp 768 1500
imp 1501 89
imp 1488 1502
imp 1503 89
imp 602 1265
all 1505
imp 1506 89
imp 399 1507
imp 1508 89
imp 1509 89
imp 606 1510
imp 1511 89
imp 1390 1512
imp 1504 1513
all 1514
all 1515
all 1516
all 1517
imp 1264 89
all 1519
imp 1520 89
imp 779 1521
all 1522
all 1523
all 1524
all 1521
all 1526
* 757 1
= 1528 163
imp 1529 89
all 1530
imp 1531 89
imp 1167 1532
all 1533
all 1534
all 1535
imp 1216 89
imp 1532 1167
imp 1537 1538
all 1539
all 1540
all 1541
= 701 255
imp 1543 89
all 1544
imp 1545 89
= 701 142
imp 1547 89
all 1548
imp 1549 89
imp 602 606
imp 659 1551
all 1552
imp 1553 89
imp 1550 1554
imp 1555 89
imp 1556 89
imp 1546 1557
imp 1558 89
* 17 255
= 59 1560
imp 1561 89
all 1562
imp 1563 89
* 17 142
= 59 1565
imp 1566 89
all 1567
imp 1568 89
* 17 127
= 59 1570
imp 1571 89
all 1572
imp 1573 89
imp 1569 1574
imp 1564 1575
imp 1559 1576
all 1577
all 1578
all 1579
all 1580
all 1581
imp 119 1167
all 1583
all 1584
= 55 17
imp 1586 89
all 1587
imp 1588 89
= 59 51
imp 1590 89
all 1591
imp 1592 89
imp 731 1593
imp 399 1594
all 1595
imp 1596 89
imp 97 1597
imp 1598 89
imp 1599 89
imp 1589 1600
imp 1601 89
imp 1179 1602
all 1603
all 1604
imp 731 401
all 1606
= 59 757
imp 1608 89
all 1609
imp 1610 89
imp 1611 399
imp 399 1611
imp 1613 89
imp 1612 1614
imp 1615 89
imp 1607 1616
all 1617
all 1618
all 1619
imp 731 607
all 1621
imp 1611 731
imp 731 1611
imp 1624 89
imp 1623 1625
imp 1626 89
imp 1622 1627
all 1628
all 1629
all 1630
imp 1179 1607
all 1632
all 1633
= 59 1433
imp 1635 89
all 1636
imp 1637 89
imp 1638 1177
all 1639
imp 1179 89
imp 1181 1641
imp 1642 89
imp 1640 1643
imp 1643 1640
imp 1645 89
imp 1644 1646
imp 1647 89
all 1648
all 1649
all 1650
* 555 506
= 59 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 401
all 1657
imp 1658 421
imp 1658 89
imp 1660 435
imp 1661 89
imp 1659 1662
imp 1663 89
imp 322 1664
imp 983 1665
all 1666
all 1667
imp 1668 1059
imp 1669 89
imp 1670 89
imp 386 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1070 1679
all 1680
all 1681
imp 1167 1682
all 1683
all 1684
imp 1171 1281
imp 705 1686
all 1687
all 1688
all 1689
+ 127 17
= 59 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 400
imp 399 1696
all 1697
imp 1698 1179
imp 1179 1698
imp 1700 89
imp 1699 1701
imp 1702 89
all 1703
all 1704
imp 983 440
all 1706
all 1707
imp 1708 1059
imp 1709 89
imp 1710 89
imp 386 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 983 568
all 1720
all 1721
imp 1722 1059
imp 1723 89
imp 1724 89
imp 386 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
+ 506 500
= 184 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 568
all 1739
all 1740
+ 255 127
s 1742
+ 1743 1
+ 500 142
s 1745
* 1746 5
s 1747
= 1744 1748
imp 1749 89
all 1750
imp 1751 89
* 1 1748
+ 1753 1742
= 17 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1752 1759
imp 1760 89
imp 1761 89
imp 1741 1762
imp 1763 89
imp 1764 89
imp 386 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1733 1773
all 1774
all 1775
imp 1719 1776
all 1777
all 1778
* 255 391
= 184 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 519
all 1785
all 1786
* 127 142
s 1788
+ 1789 1
* 127 255
s 1791
* 1792 5
s 1793
= 1790 1794
imp 1795 89
all 1796
imp 1797 89
* 1 1794
+ 1799 1788
= 17 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1798 1805
imp 1806 89
imp 1807 89
imp 1787 1808
imp 1809 89
imp 1810 89
imp 386 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
all 1819
imp 1719 1820
all 1821
all 1822
* 506 391
= 184 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 1665
all 1829
all 1830
* 500 127
s 1832
+ 1833 1
* 500 255
s 1835
* 1836 5
s 1837
= 1834 1838
imp 1839 89
all 1840
imp 1841 89
* 1 1838
+ 1843 1832
= 17 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1842 1849
imp 1850 89
imp 1851 89
imp 1831 1852
imp 1853 89
imp 1854 89
imp 386 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
= 254 1838
imp 1864 89
all 1865
imp 1866 89
+ 1843 142
= 17 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 1867 1873
imp 1874 89
imp 1875 89
imp 1831 1876
imp 1877 89
imp 1878 89
imp 386 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
= 184 1652
imp 1888 89
all 1889
imp 1890 89
v n10
* 1892 555
= 59 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 401
all 1898
imp 1899 421
imp 1899 89
imp 1901 435
imp 1902 89
imp 1900 1903
imp 1904 89
imp 322 1905
imp 1891 1906
all 1907
all 1908
+ 256 1
* 391 500
s 1911
* 1912 5
s 1913
= 1910 1914
imp 1915 89
all 1916
imp 1917 89
* 1 1914
+ 1919 255
= 17 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1918 1925
imp 1926 89
imp 1927 89
imp 1909 1928
imp 1929 89
imp 1930 89
imp 386 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
= 444 1914
imp 1940 89
all 1941
imp 1942 89
+ 1919 127
= 17 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1943 1949
imp 1950 89
imp 1951 89
imp 1909 1952
imp 1953 89
imp 1954 89
imp 386 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 1449
imp 1939 1964
= 184 1893
imp 1966 89
all 1967
imp 1968 89
v n11
* 1970 1892
= 59 1971
imp 1972 89
all 1973
imp 1974 89
imp 1975 401
all 1976
imp 1977 421
imp 1977 89
imp 1979 435
imp 1980 89
imp 1978 1981
imp 1982 89
imp 322 1983
imp 1969 1984
all 1985
all 1986
s 1824
* 1988 5
s 1989
= 254 1990
imp 1991 89
all 1992
imp 1993 89
* 1 1990
+ 1995 142
= 17 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1994 2001
imp 2002 89
imp 2003 89
imp 1987 2004
imp 2005 89
imp 2006 89
imp 386 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
= 444 1990
imp 2016 89
all 2017
imp 2018 89
+ 1995 127
= 17 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2019 2025
imp 2026 89
imp 2027 89
imp 1987 2028
imp 2029 89
imp 2030 89
imp 386 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 119
imp 2015 2040
all 2041
v n12
* 2043 1970
= 59 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 401
all 2049
imp 2050 421
imp 2050 89
imp 2052 435
imp 2053 89
imp 2051 2054
imp 2055 89
imp 322 2056
imp 554 2057
all 2058
all 2059
imp 2060 638
imp 2061 89
imp 2062 89
imp 386 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2060 587
imp 2072 89
imp 2073 89
imp 386 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 119
imp 2071 2083
all 2084
all 2085
hyp
spec 654 757 2087
spec 2086 757 2088
spec 2042 5 2089
spec 1965 701 2090
mp 1887 2091 2087
imp 1828 519
all 2093
all 2094
imp 2095 1852
imp 2096 89
imp 2097 89
imp 386 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 1891 568
all 2107
all 2108
imp 2109 1952
imp 2110 89
imp 2111 89
imp 386 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 1963
= 59 1892
imp 2122 89
all 2123
imp 2124 89
imp 2125 401
all 2126
imp 2127 421
imp 2127 89
imp 2129 435
imp 2130 89
imp 2128 2131
imp 2132 89
imp 322 2133
imp 983 2134
all 2135
all 2136
imp 2137 1059
imp 2138 89
imp 2139 89
imp 386 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 983 1984
all 2149
all 2150
imp 2151 1059
imp 2152 89
imp 2153 89
imp 386 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2148 2162
all 2163
= 1306 5
imp 2165 89
all 2166
imp 2167 89
* 2043 506
= 59 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 401
all 2174
imp 2175 421
imp 2175 89
imp 2177 435
imp 2178 89
imp 2176 2179
imp 2180 89
imp 322 2181
imp 983 2182
all 2183
all 2184
imp 2185 1059
imp 2186 89
imp 2187 89
imp 386 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 1070 2196
all 2197
all 2198
imp 2168 2199
spec 1684 127 2087
spec 2200 17 2201
mp 1364 2202 2087
spec 2164 757 2203
spec 2121 701 2204
* 255 506
= 184 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 568
all 2211
all 2212
* 127 500
s 2214
* 2215 5
s 2216
= 1790 2217
imp 2218 89
all 2219
imp 2220 89
* 1 2217
+ 2222 1788
= 17 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2221 2228
imp 2229 89
imp 2230 89
imp 2213 2231
imp 2232 89
imp 2233 89
imp 386 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 554 519
all 2243
all 2244
imp 2245 587
imp 2246 89
imp 2247 89
imp 386 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
= 184 506
imp 2257 89
all 2258
imp 2259 89
imp 2260 568
all 2261
all 2262
* 501 5
s 2264
= 444 2265
imp 2266 89
all 2267
imp 2268 89
* 1 2265
+ 2270 127
= 17 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
imp 2278 89
imp 2263 2279
imp 2280 89
imp 2281 89
imp 386 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
* 255 555
= 184 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 2134
all 2296
all 2297
* 127 391
s 2299
* 2300 5
s 2301
= 1790 2302
imp 2303 89
all 2304
imp 2305 89
* 1 2302
+ 2307 1788
= 17 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2306 2313
imp 2314 89
imp 2315 89
imp 2298 2316
imp 2317 89
imp 2318 89
imp 386 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
all 2327
imp 2290 2328
spec 1822 17 2087
spec 2329 1 2330
mp 2256 2331 2087
spec 2242 127 2332
mp 2106 2205 2333
mp 1863 2092 2334
intro 2335
intro 2336
gen 2337
gen 2338
intro 2339
intro 2340
gen 2341
gen 2342
intro 2343
* 256 391
= 184 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 519
all 2350
all 2351
+ 338 1
* 784 5
s 2354
= 2353 2355
imp 2356 89
all 2357
imp 2358 89
* 1 2355
+ 2360 337
= 17 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2359 2366
imp 2367 89
imp 2368 89
imp 2352 2369
imp 2370 89
imp 2371 89
imp 386 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 1819 2380
all 2381
* 0 500
= 184 2383
imp 2384 89
all 2385
imp 2386 89
imp 2387 440
all 2388
all 2389
* 0 127
s 2391
+ 2392 1
* 0 142
s 2394
* 2395 5
s 2396
= 2393 2397
imp 2398 89
all 2399
imp 2400 89
* 1 2397
+ 2402 2391
= 17 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2401 2408
imp 2409 89
imp 2410 89
imp 2390 2411
imp 2412 89
imp 2413 89
imp 386 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
ind 1819
imp 888 519
all 2424
all 2425
+ 2395 1
* 276 5
s 2428
= 2427 2429
imp 2430 89
all 2431
imp 2432 89
* 1 2429
+ 2434 2394
= 17 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2433 2440
imp 2441 89
imp 2442 89
imp 2426 2443
imp 2444 89
imp 2445 89
imp 386 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
* 0 5
* 0 17
= 1 2456
spec 49 5 2087
refl 2455
law 2459
subst 2457 2455 0 2458 2460
imp 390 519
all 2462
all 2463
imp 2464 457
imp 2465 89
imp 2466 89
imp 386 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
= 1 2455
spec 49 1 2087
refl 48
law 2478
subst 2476 48 0 2477 2479
spec 683 5 2087
subst 2475 0 48 2480 2481
subst 2454 0 2455 2461 2482
mp 2422 2423 2483
imp 888 568
all 2485
all 2486
* 253 255
s 2488
+ 2489 1
= 2490 2429
imp 2491 89
all 2492
imp 2493 89
+ 2434 2488
= 17 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2494 2500
imp 2501 89
imp 2502 89
imp 2487 2503
imp 2504 89
imp 2505 89
imp 386 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
* 1 17
+ 17 2515
* 208 17
* 5 127
+ 127 2518
= 2519 1
+ 2515 17
* 6 127
= 1 2522
= 2522 1
* 371 17
+ 51 5
* 2526 127
= 2527 1
+ 1 127
= 128 2529
spec 15 17 2087
spec 2530 2515 2531
* 51 17
+ 2533 2515
* 51 127
+ 2535 2518
+ 1 2518
= 2536 2537
spec 56 17 2087
refl 2534
law 2540
subst 2538 2533 17 2539 2541
* 2526 1
+ 55 59
= 2543 2544
all 2545
spec 80 51 2087
spec 2546 1 2547
spec 2545 17 2548
subst 2528 2534 2516 2542 2549
subst 2528 2516 2521 2532 2550
* 1 127
= 2522 2552
= 6 1
+ 1 51
spec 15 1 2087
spec 14 51 2556
+ 5 51
= 1 2558
= 2558 1
+ 1 0
s 2561
+ 5 0
s 2563
= 2564 208
add0 1
law 2566
refl 2562
law 2568
subst 2565 2561 1 2567 2569
addS 1 0
law 2571
subst 2560 2562 208 2570 2572
refl 2555
law 2574
subst 2559 2555 208 2573 2575
subst 2554 2555 371 2557 2576
refl 2517
law 2578
subst 2553 208 371 2577 2579
subst 2524 2525 2521 2551 2580
subst 2523 2517 2521 2581 2579
subst 2520 2521 2517 2582 2532
* 500 506
+ 506 2584
= 184 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 568
all 2590
all 2591
* 142 500
+ 500 2593
s 2594
* 2595 5
s 2596
= 444 2597
imp 2598 89
all 2599
imp 2600 89
* 1 2597
+ 2602 127
= 17 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2601 2608
imp 2609 89
imp 2610 89
imp 2592 2611
imp 2612 89
imp 2613 89
imp 386 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
+ 5 64
* 208 5
* 5 17
+ 17 2625
= 2626 1
+ 64 5
* 6 17
= 1 2629
= 2629 1
* 371 5
* 2526 17
= 2633 1
= 25 42
spec 15 5 2087
spec 2635 64 2636
+ 372 64
+ 2533 2625
+ 1 2625
= 2639 2640
spec 56 5 2087
refl 2638
law 2643
subst 2641 372 5 2642 2644
spec 2545 5 2548
subst 2634 2638 2623 2645 2646
subst 2634 2623 2628 2637 2647
= 2629 2515
refl 2624
law 2650
subst 2649 208 371 2577 2651
subst 2631 2632 2628 2648 2652
subst 2630 2624 2628 2653 2651
subst 2627 2628 2624 2654 2637
= 184 2584
imp 2656 89
all 2657
imp 2658 89
imp 2659 568
all 2660
all 2661
s 2593
* 2663 5
s 2664
= 444 2665
imp 2666 89
all 2667
imp 2668 89
* 1 2665
+ 2670 127
= 17 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2669 2676
imp 2677 89
imp 2678 89
imp 2662 2679
imp 2680 89
imp 2681 89
imp 386 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
= 1744 2597
imp 2691 89
all 2692
imp 2693 89
+ 2602 1742
= 17 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2694 2700
imp 2701 89
imp 2702 89
imp 2592 2703
imp 2704 89
imp 2705 89
imp 386 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2690 2714
+ 555 500
= 184 2716
imp 2717 89
all 2718
imp 2719 89
imp 2720 2134
all 2721
all 2722
+ 500 127
s 2724
+ 2725 1
+ 391 142
s 2727
* 2728 5
s 2729
= 2726 2730
imp 2731 89
all 2732
imp 2733 89
* 1 2730
+ 2735 2724
= 17 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2734 2741
imp 2742 89
imp 2743 89
imp 2723 2744
imp 2745 89
imp 2746 89
imp 386 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2148 2755
all 2756
imp 2245 638
imp 2758 89
imp 2759 89
imp 386 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
= 59 1970
imp 2769 89
all 2770
imp 2771 89
imp 2772 401
all 2773
imp 2774 421
imp 2774 89
imp 2776 435
imp 2777 89
imp 2775 2778
imp 2779 89
imp 322 2780
imp 983 2781
all 2782
all 2783
imp 2784 1059
imp 2785 89
imp 2786 89
imp 386 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
+ 1892 500
= 184 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 2781
all 2801
all 2802
+ 506 142
s 2804
* 2805 5
s 2806
= 1744 2807
imp 2808 89
all 2809
imp 2810 89
* 1 2807
+ 2812 1742
= 17 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2811 2818
imp 2819 89
imp 2820 89
imp 2803 2821
imp 2822 89
imp 2823 89
imp 386 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2795 2832
all 2833
all 2834
imp 2290 2835
spec 1778 17 2087
spec 2836 5 2837
mp 2768 2838 2087
spec 2757 2515 2839
spec 2715 64 2840
mp 1819 2841 2087
subst 2622 2623 2624 2655 2842
subst 2514 2516 2517 2583 2843
intro 2844
gen 2845
mp 2382 2484 2846
intro 2847
gen 2848
gen 2849
mp 1823 2344 2850
intro 2851
imp 505 568
all 2853
all 2854
imp 2855 539
imp 2856 89
imp 2857 89
imp 386 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
+ 506 501
= 184 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 568
all 2872
all 2873
+ 500 253
s 2875
* 2876 5
s 2877
= 1744 2878
imp 2879 89
all 2880
imp 2881 89
* 1 2878
+ 2883 1742
= 17 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2882 2889
imp 2890 89
imp 2891 89
imp 2874 2892
imp 2893 89
imp 2894 89
imp 386 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2866 2903
all 2904
imp 1775 2905
all 2906
+ 391 0
= 184 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 519
all 2913
all 2914
+ 142 127
s 2916
+ 2917 1
+ 255 0
s 2919
* 2920 5
s 2921
= 2918 2922
imp 2923 89
all 2924
imp 2925 89
* 1 2922
+ 2927 2916
= 17 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
imp 2926 2933
imp 2934 89
imp 2935 89
imp 2915 2936
imp 2937 89
imp 2938 89
imp 386 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2475 2947
all 2948
ind 1775
+ 506 0
= 184 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 568
all 2956
all 2957
+ 500 0
s 2959
* 2960 5
s 2961
= 1744 2962
imp 2963 89
all 2964
imp 2965 89
* 1 2962
+ 2967 1742
= 17 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2966 2973
imp 2974 89
imp 2975 89
imp 2958 2976
imp 2977 89
imp 2978 89
imp 386 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2464 672
imp 2988 89
imp 2989 89
imp 386 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 390 568
all 2999
all 3000
imp 3001 672
imp 3002 89
imp 3003 89
imp 386 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3001 457
imp 3013 89
imp 3014 89
imp 386 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
= 0 1
imp 3023 3024
imp 3012 3025
imp 390 2134
all 3027
all 3028
= 254 373
imp 3030 89
all 3031
imp 3032 89
+ 378 142
= 17 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3033 3039
imp 3040 89
imp 3041 89
imp 3029 3042
imp 3043 89
imp 3044 89
imp 386 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3029 457
imp 3054 89
imp 3055 89
imp 386 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 119
imp 3053 3065
all 3066
imp 554 2781
all 3068
all 3069
imp 3070 638
imp 3071 89
imp 3072 89
imp 386 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3070 587
imp 3082 89
imp 3083 89
imp 386 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 119
imp 3081 3093
all 3094
all 3095
spec 654 17 2087
spec 3096 0 3097
spec 3067 0 3098
spec 3026 1 3099
spec 683 17 2087
mp 2998 3100 3101
mp 2475 3102 2087
+ 2920 1
= 3104 2429
imp 3105 89
all 3106
imp 3107 89
+ 2434 2919
= 17 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3108 3114
imp 3115 89
imp 3116 89
imp 2487 3117
imp 3118 89
imp 3119 89
imp 386 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
+ 17 0
+ 127 0
= 1 3130
add0 17
law 3132
refl 3129
law 3134
subst 3131 3129 17 3133 3135
= 1 3129
add0 5
law 3138
refl 2563
law 3140
subst 3137 2563 5 3139 3141
subst 2290 5 2563 3142 2087
subst 3128 17 3129 3136 3143
subst 2987 0 1 3103 3144
intro 3145
gen 3146
mp 2949 2950 3147
imp 554 2134
all 3149
all 3150
imp 3151 587
imp 3152 89
imp 3153 89
imp 386 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 2795 89
all 3165
imp 3166 89
spec 1113 127 2087
spec 3167 5 3168
+ 555 1115
= 184 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 2134
all 3175
all 3176
+ 1746 1
+ 391 256
s 3179
* 3180 5
s 3181
= 3178 3182
imp 3183 89
all 3184
imp 3185 89
* 1 3182
+ 3187 1745
= 17 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3186 3193
imp 3194 89
imp 3195 89
imp 3177 3196
imp 3197 89
imp 3198 89
imp 386 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
+ 555 391
= 184 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 2134
all 3213
all 3214
+ 391 255
s 3216
* 3217 5
s 3218
= 2726 3219
imp 3220 89
all 3221
imp 3222 89
* 1 3219
+ 3224 2724
= 17 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3223 3230
imp 3231 89
imp 3232 89
imp 3215 3233
imp 3234 89
imp 3235 89
imp 386 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 659 607
all 3245
imp 3246 89
s 506
+ 1892 3248
= 184 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 2781
all 3254
all 3255
+ 391 127
s 3257
+ 3258 1
s 2867
* 3260 5
s 3261
= 3259 3262
imp 3263 89
all 3264
imp 3265 89
* 1 3262
+ 3267 3257
= 17 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3266 3273
imp 3274 89
imp 3275 89
imp 3256 3276
imp 3277 89
imp 3278 89
imp 386 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3246 209
imp 3247 119
imp 3289 89
imp 3288 3290
imp 1119 2134
all 3292
all 3293
= 254 1125
imp 3295 89
all 3296
imp 3297 89
+ 1130 142
= 17 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3298 3304
imp 3305 89
imp 3306 89
imp 3294 3307
imp 3308 89
imp 3309 89
imp 386 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 2260 2781
all 3319
all 3320
= 254 2265
imp 3322 89
all 3323
imp 3324 89
+ 2270 142
= 17 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3325 3331
imp 3332 89
imp 3333 89
imp 3321 3334
imp 3335 89
imp 3336 89
imp 386 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
= 184 3248
imp 3346 89
all 3347
imp 3348 89
imp 3349 2781
all 3350
all 3351
s 501
* 3353 5
s 3354
= 444 3355
imp 3356 89
all 3357
imp 3358 89
* 1 3355
+ 3360 127
= 17 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3359 3366
imp 3367 89
imp 3368 89
imp 3352 3369
imp 3370 89
imp 3371 89
imp 386 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 602 400
imp 395 3381
all 3382
imp 3383 1151
imp 3383 89
imp 3385 1153
imp 3386 89
imp 3384 3387
imp 3388 89
imp 3380 3389
imp 3345 3390
= 184 555
imp 3392 89
all 3393
imp 3394 89
= 59 2043
imp 3396 89
all 3397
imp 3398 89
imp 3399 401
all 3400
imp 3401 421
imp 3401 89
imp 3403 435
imp 3404 89
imp 3402 3405
imp 3406 89
imp 322 3407
imp 3395 3408
all 3409
all 3410
* 1115 5
s 3412
= 254 3413
imp 3414 89
all 3415
imp 3416 89
* 1 3413
+ 3418 142
= 17 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3417 3424
imp 3425 89
imp 3426 89
imp 3411 3427
imp 3428 89
imp 3429 89
imp 386 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
s 555
= 184 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 3408
all 3444
all 3445
s 1115
* 3447 5
s 3448
= 444 3449
imp 3450 89
all 3451
imp 3452 89
* 1 3449
+ 3454 127
= 17 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3453 3460
imp 3461 89
imp 3462 89
imp 3446 3463
imp 3464 89
imp 3465 89
imp 386 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 659 400
imp 510 3475
all 3476
imp 3477 1151
imp 3477 89
imp 3479 1153
imp 3480 89
imp 3478 3481
imp 3482 89
imp 3474 3483
imp 3438 3484
all 3485
v n13
= 59 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 401
all 3492
imp 3493 421
imp 3493 89
imp 3495 435
imp 3496 89
imp 3494 3497
imp 3498 89
imp 322 3499
imp 554 3500
all 3501
all 3502
imp 3503 638
imp 3504 89
imp 3505 89
imp 386 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 1119 3500
all 3515
all 3516
imp 3517 1139
imp 3518 89
imp 3519 89
imp 386 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 559 607
all 3529
imp 3530 1151
imp 3530 89
imp 3532 1153
imp 3533 89
imp 3531 3534
imp 3535 89
imp 3528 3536
imp 3514 3537
all 3538
all 3539
spec 1162 142 2087
spec 3540 17 3541
spec 3486 1 3542
spec 3391 5 3543
mp 3162 3544 2087
mp 3318 3545 2087
mp 3289 2087 2087
intro 3547
intro 3548
mp 3291 3546 3549
intro 3550
dne 3551
mp 3247 3552 2087
refl 5
law 3554
subst 1237 5 1 3553 3555
imp 888 2781
all 3557
all 3558
+ 2728 1
= 3560 2429
imp 3561 89
all 3562
imp 3563 89
+ 2434 2727
= 17 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3564 3570
imp 3571 89
imp 3572 89
imp 3559 3573
imp 3574 89
imp 3575 89
imp 386 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
s 148
+ 142 183
= 1743 1
+ 17 142
+ 51 3588
+ 255 276
= 1 3590
= 3590 1
+ 51 17
+ 142 3593
+ 51 127
+ 255 3595
= 3596 1
+ 51 148
+ 51 1742
= 3599 371
+ 255 1
+ 1 255
= 3601 3602
spec 15 142 2087
spec 3603 17 3604
refl 3598
law 3606
subst 3600 148 3588 3605 3607
+ 255 371
+ 51 3601
= 3609 3610
+ 500 8
+ 500 1
+ 5 3613
= 3612 3614
all 3615
spec 34 142 2087
spec 3616 51 3617
spec 3611 17 3618
subst 3597 3598 3589 3608 3619
= 3590 3601
= 276 1
+ 17 51
spec 2530 51 2531
+ 127 51
= 1 3625
= 3625 1
s 3129
s 3130
= 3629 208
refl 3628
law 3631
subst 3630 3129 17 3133 3632
addS 17 0
law 3634
subst 3627 3628 183 3633 3635
refl 3623
law 3637
subst 3626 3623 183 3636 3638
subst 3622 3623 3593 3624 3639
refl 3586
law 3641
subst 3621 183 3593 3640 3642
subst 3592 3594 3589 3620 3643
subst 3591 3586 3589 3644 3642
+ 3588 51
+ 127 255
+ 3647 51
= 3648 1
+ 51 142
+ 17 3650
+ 127 371
+ 51 128
= 3652 3653
+ 142 8
+ 5 143
= 3655 3656
all 3657
spec 34 17 2087
spec 3658 51 3659
spec 3654 142 3660
+ 142 51
+ 17 3662
+ 255 51
+ 127 3664
= 3665 128
spec 3603 51 3604
refl 3663
law 3668
subst 3666 3662 3650 3667 3669
+ 3647 1
+ 127 3601
= 3671 3672
+ 142 5
+ 3674 1
= 3675 3655
all 3676
spec 23 17 2087
spec 3677 142 3678
spec 3673 51 3679
subst 3649 3663 3651 3670 3680
subst 3649 3651 3589 3661 3681
s 3588
= 1 3648
+ 3588 0
s 3685
+ 3647 0
s 3687
= 3688 208
add0 3588
law 3690
refl 3686
law 3692
subst 3689 3685 3588 3691 3693
addS 3588 0
law 3695
subst 3649 3686 3683 3694 3696
refl 3646
law 3698
subst 3684 3646 3683 3697 3699
= 1743 208
refl 3585
law 3702
subst 3701 148 3588 3605 3703
subst 3587 3683 3646 3700 3704
subst 3587 3646 3589 3682 3705
subst 3587 3589 3586 3645 3706
+ 1892 506
s 3708
= 184 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 2781
all 3714
all 3715
s 1734
s 3717
* 3718 5
s 3719
= 444 3720
imp 3721 89
all 3722
imp 3723 89
* 1 3720
+ 3725 127
= 17 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3724 3731
imp 3732 89
imp 3733 89
imp 3716 3734
imp 3735 89
imp 3736 89
imp 386 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
refl 128
law 3746
= 59 1745
imp 3748 89
all 3749
imp 3750 89
imp 3751 400
imp 659 3752
all 3753
imp 3754 89
= 184 3708
imp 3756 89
all 3757
imp 3758 89
imp 3759 2781
all 3760
all 3761
* 3717 5
s 3763
= 444 3764
imp 3765 89
all 3766
imp 3767 89
* 1 3764
+ 3769 127
= 17 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3768 3775
imp 3776 89
imp 3777 89
imp 3762 3778
imp 3779 89
imp 3780 89
imp 386 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
= 59 3216
imp 3790 89
all 3791
imp 3792 89
imp 3793 400
imp 395 3794
all 3795
imp 3796 89
imp 3797 3745
imp 3789 3798
imp 983 3408
all 3800
all 3801
imp 3802 1059
imp 3803 89
imp 3804 89
imp 386 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 505 3408
all 3814
all 3815
imp 3816 539
imp 3817 89
imp 3818 89
imp 386 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 514 3827
imp 3813 3828
all 3829
spec 1077 142 2087
spec 3830 148 3831
spec 3799 128 3832
mp 3244 3833 2087
imp 3754 3246
imp 3246 3754
imp 3836 89
imp 3835 3837
+ 391 17
= 59 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 400
imp 395 3844
all 3845
imp 395 1177
all 3847
imp 3846 3848
imp 3848 3846
imp 3850 89
imp 3849 3851
imp 3852 89
spec 1704 142 2087
spec 3853 17 3854
mp 3835 2087 2087
intro 3856
intro 3857
mp 3838 3855 3858
intro 3859
dne 3860
mp 3754 3861 2087
mp 3246 2087 3862
intro 3863
mp 3755 3834 3864
subst 3745 128 128 3747 3865
subst 3584 3585 3586 3707 3866
subst 3287 1 5 3556 3867
mp 3207 2087 3868
intro 3869
mp 3288 2087 2087
intro 3871
intro 3872
mp 3291 3546 3873
intro 3874
dne 3875
mp 3246 3876 2087
subst 1237 5 208 3877 3555
+ 391 253
s 3879
+ 3880 1
= 3881 2429
imp 3882 89
all 3883
imp 3884 89
+ 2434 3879
= 17 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 3885 3891
imp 3892 89
imp 3893 89
imp 3559 3894
imp 3895 89
imp 3896 89
imp 386 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
s 128
+ 127 208
s 3674
= 3908 1
+ 51 2529
+ 142 6
= 1 3911
= 3911 1
+ 142 2526
= 3914 1
+ 51 3674
= 3916 371
+ 1 142
= 143 3918
spec 15 127 2087
spec 3919 1 3920
refl 3653
law 3922
subst 3917 128 2529 3921 3923
+ 142 371
+ 51 143
= 3925 3926
+ 255 8
+ 5 3601
= 3928 3929
all 3930
spec 34 127 2087
spec 3931 51 3932
spec 3927 1 3933
subst 3915 3653 3910 3924 3934
= 3911 143
refl 3907
law 3937
subst 3936 208 371 2577 3938
subst 3913 3652 3910 3935 3939
subst 3912 3907 3910 3940 3938
+ 2529 51
+ 5 142
+ 3943 51
= 3944 1
+ 1 3595
+ 5 371
+ 51 8
= 3947 3948
spec 34 1 2087
spec 33 51 3950
spec 3949 127 3951
+ 1 3625
+ 5 3662
= 3954 8
spec 3919 51 3920
refl 3953
law 3957
subst 3955 3625 3595 3956 3958
+ 3943 1
= 3960 3656
spec 23 1 2087
spec 22 127 3962
spec 3961 51 3963
subst 3945 3953 3946 3959 3964
subst 3945 3946 3910 3952 3965
s 2529
= 1 3944
+ 2529 0
s 3969
+ 3943 0
s 3971
= 3972 208
add0 2529
law 3974
refl 3970
law 3976
subst 3973 3969 2529 3975 3977
addS 2529 0
law 3979
subst 3945 3970 3967 3978 3980
refl 3942
law 3982
subst 3968 3942 3967 3981 3983
= 3908 208
refl 3906
law 3986
subst 3985 128 2529 3921 3987
subst 3909 3967 3942 3984 3988
subst 3909 3942 3910 3966 3989
subst 3909 3910 3907 3941 3990
= 1080 3720
imp 3992 89
all 3993
imp 3994 89
+ 3725 276
= 17 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3995 4001
imp 4002 89
imp 4003 89
imp 3716 4004
imp 4005 89
imp 4006 89
imp 386 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 3796 4015
imp 3789 4016
imp 3816 1093
imp 4018 89
imp 4019 89
imp 386 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 512 4028
imp 3813 4029
all 4030
spec 1108 142 2087
spec 4031 148 4032
spec 4017 128 4033
mp 3244 4034 2087
mp 3836 2087 2087
intro 4036
intro 4037
mp 3838 3855 4038
intro 4039
dne 4040
mp 3246 4041 2087
mp 3754 4035 4042
subst 3745 3906 3907 3991 4043
subst 3905 3585 3586 3707 4044
subst 3287 208 5 3878 4045
mp 3207 2087 4046
intro 4047
mp 3247 3870 4048
intro 4049
dne 4050
intro 4051
imp 3321 2279
imp 4053 89
imp 4054 89
imp 386 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
= 3259 3764
imp 4064 89
all 4065
imp 4066 89
+ 3769 3257
= 17 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 4067 4073
imp 4074 89
imp 4075 89
imp 3762 4076
imp 4077 89
imp 4078 89
imp 386 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4063 4087
spec 4088 1 2087
mp 3162 4089 2087
mp 3244 4052 4090
mp 3207 2087 4091
intro 4092
gen 4093
mp 3164 3169 4094
intro 4095
dne 4096
intro 4097
gen 4098
intro 4099
gen 4100
mp 2907 3148 4101
intro 4102
gen 4103
gen 4104
mp 1779 2852 4105
intro 4106
= 59 2916
imp 4108 89
all 4109
imp 4110 89
imp 4111 400
imp 606 4112
spec 4113 1 2087
mp 399 4114 2087
= 70 142
imp 4116 89
all 4117
imp 4118 89
= 70 3674
imp 4120 89
all 4121
imp 4122 89
imp 1167 4123
imp 4119 4124
spec 1689 1 2087
spec 1688 17 4126
spec 4125 5 4127
mp 399 4128 2087
mp 731 4129 2087
mp 1695 4115 4130
intro 4131
intro 4132
gen 4133
intro 4134
mp 1699 2087 4135
spec 1071 1 2087
mp 399 4137 2087
imp 4123 1167
imp 4119 4139
spec 1285 1 2087
spec 1284 17 4141
spec 4140 5 4142
mp 399 4143 2087
mp 1695 4144 2087
mp 731 4138 4145
intro 4146
intro 4147
gen 4148
intro 4149
mp 1700 4136 4150
intro 4151
gen 4152
gen 4153
mp 1705 4107 4154
intro 4155
= 1339 1691
imp 4157 89
all 4158
imp 4159 89
= 1339 17
imp 4161 89
all 4162
= 1306 2916
imp 4164 89
all 4165
imp 4166 89
* 142 8
= 4168 1691
spec 4165 8 2087
* 255 18
= 4171 1
+ 1337 1339
* 255 17
+ 4174 1304
= 4175 1
= 1305 143
refl 1349
law 4178
subst 4177 1339 17 2087 4179
+ 1 1304
= 4175 4181
refl 4173
law 4183
subst 4182 1337 127 2087 4184
subst 4176 1349 1691 4180 4185
* 255 25
+ 4174 1306
= 4187 4188
* 500 8
* 500 5
* 500 1
+ 4191 4192
= 4190 4193
all 4194
spec 74 142 2087
spec 4195 5 4196
spec 4189 1 4197
subst 4172 4173 1691 4186 4198
mp 4169 4170 4199
intro 4200
mp 4167 2087 4201
intro 4202
gen 4203
mp 4163 2087 4204
intro 4205
dne 4206
mp 4160 2087 4207
intro 4208
gen 4209
mp 704 2087 4210
intro 4211
dne 4212
intro 4213
intro 4214
gen 4215
gen 4216
gen 4217
mp 1690 4156 4218
intro 4219
imp 505 1665
all 4221
all 4222
imp 4223 539
imp 4224 89
imp 4225 89
imp 386 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 550 4234
all 4235
imp 1681 4236
all 4237
= 59 1824
imp 4239 89
all 4240
imp 4241 89
imp 4242 401
all 4243
imp 4244 421
imp 4244 89
imp 4246 435
imp 4247 89
imp 4245 4248
imp 4249 89
imp 322 4250
imp 390 4251
all 4252
all 4253
imp 4254 457
imp 4255 89
imp 4256 89
imp 386 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 468 4265
all 4266
ind 1681
imp 390 1665
all 4269
all 4270
imp 4271 457
imp 4272 89
imp 4273 89
imp 386 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 443 672
imp 4283 89
imp 4284 89
imp 386 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 2475 3024
imp 2998 4294
imp 3001 3042
imp 4296 89
imp 4297 89
imp 386 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 3023 119
imp 4306 4307
all 4308
imp 3151 638
imp 4310 89
imp 4311 89
imp 386 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 3162 119
imp 4320 4321
all 4322
all 4323
spec 654 5 2087
spec 4324 0 4325
spec 4309 0 4326
spec 4295 1 4327
mp 4293 4328 2481
mp 468 4329 2087
spec 683 69 2087
subst 4282 0 1 4330 4331
intro 4332
gen 4333
mp 4267 4268 4334
imp 598 89
all 4336
imp 2148 89
all 4338
imp 4339 89
spec 1113 17 2087
spec 4340 5 4341
imp 1119 1906
all 4343
all 4344
imp 4345 3307
imp 4346 89
imp 4347 89
imp 386 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 554 1906
all 4357
all 4358
imp 4359 587
imp 4360 89
imp 4361 89
imp 386 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 3349 1984
all 4371
all 4372
imp 4373 3369
imp 4374 89
imp 4375 89
imp 386 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 1122 3307
imp 4385 89
imp 4386 89
imp 386 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 2260 2134
all 4396
all 4397
imp 4398 3334
imp 4399 89
imp 4400 89
imp 386 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 3349 2134
all 4410
all 4411
imp 4412 3369
imp 4413 89
imp 4414 89
imp 386 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 659 3381
all 4424
imp 4425 1151
imp 4425 89
imp 4427 1153
imp 4428 89
imp 4426 4429
imp 4430 89
imp 4423 4431
imp 4409 4432
imp 3395 2781
all 4434
all 4435
imp 4436 3427
imp 4437 89
imp 4438 89
imp 386 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 3443 2781
all 4448
all 4449
imp 4450 3463
imp 4451 89
imp 4452 89
imp 386 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 395 3475
all 4462
imp 4463 1151
imp 4463 89
imp 4465 1153
imp 4466 89
imp 4464 4467
imp 4468 89
imp 4461 4469
imp 4447 4470
all 4471
imp 554 3408
all 4473
all 4474
imp 4475 638
imp 4476 89
imp 4477 89
imp 386 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 1119 3408
all 4487
all 4488
imp 4489 1139
imp 4490 89
imp 4491 89
imp 386 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 510 607
all 4501
imp 4502 1151
imp 4502 89
imp 4504 1153
imp 4505 89
imp 4503 4506
imp 4507 89
imp 4500 4508
imp 4486 4509
all 4510
all 4511
spec 1162 127 2087
spec 4512 17 4513
spec 4472 1 4514
spec 4433 5 4515
mp 598 4516 2087
mp 4395 4517 2087
mp 612 2087 2087
intro 4519
intro 4520
mp 614 4518 4521
intro 4522
dne 4523
mp 611 4524 2087
subst 1237 5 1 4525 3555
= 59 1835
imp 4527 89
all 4528
imp 4529 89
imp 4530 607
all 4531
imp 4532 89
imp 2260 1984
all 4534
all 4535
imp 4536 2279
imp 4537 89
imp 4538 89
imp 386 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
= 59 1911
imp 4548 89
all 4549
imp 4550 89
imp 4551 3381
all 4552
imp 4553 89
imp 4554 4384
imp 4547 4555
imp 983 2057
all 4557
all 4558
imp 4559 1059
imp 4560 89
imp 4561 89
imp 386 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 505 2057
all 4571
all 4572
imp 4573 539
imp 4574 89
imp 4575 89
imp 386 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4246 4584
imp 4570 4585
all 4586
spec 1077 1433 2087
spec 4587 17 4588
spec 4556 1 4589
mp 4370 4590 2087
* 255 142
= 1339 4592
imp 4593 89
all 4594
imp 4595 89
= 1306 1835
imp 4597 89
all 4598
imp 4599 89
imp 4551 1177
all 4601
imp 659 1177
all 4603
imp 4602 4604
imp 4600 4605
= 4192 17
imp 4607 89
all 4608
imp 4609 89
imp 1179 3848
imp 4610 4611
all 4612
spec 1185 127 2087
spec 4613 1433 4614
spec 4606 17 4615
= 1788 1433
spec 4594 142 2087
= 1 4592
* 1 255
= 1306 4620
spec 66 142 2087
spec 4621 127 4622
refl 1433
law 4624
subst 4619 1433 1788 4623 4625
mp 4617 4618 4626
intro 4627
mp 4596 4616 4628
mp 4532 4629 2087
mp 609 2087 4630
intro 4631
mp 4533 4591 4632
subst 4384 1 5 4526 4633
mp 4356 2087 4634
intro 4635
mp 610 2087 2087
intro 4637
intro 4638
mp 614 4518 4639
intro 4640
dne 4641
mp 609 4642 2087
subst 1237 5 208 4643 3555
= 1080 3355
imp 4645 89
all 4646
imp 4647 89
+ 3360 276
= 17 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 4648 4654
imp 4655 89
imp 4656 89
imp 4373 4657
imp 4658 89
imp 4659 89
imp 386 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4553 4668
imp 4547 4669
imp 4573 1093
imp 4671 89
imp 4672 89
imp 386 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4244 4681
imp 4570 4682
all 4683
spec 1108 1433 2087
spec 4684 17 4685
spec 4670 1 4686
mp 4370 4687 2087
imp 3246 611
imp 4689 89
imp 4532 4690
imp 4690 4532
imp 4692 89
imp 4691 4693
imp 4604 89
imp 3848 4695
imp 4696 89
imp 4602 4697
imp 4697 4602
imp 4699 89
imp 4698 4700
imp 4701 89
* 506 127
= 59 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 1177
all 4708
imp 510 1177
all 4710
imp 4711 1641
imp 4712 89
imp 4709 4713
imp 4713 4709
imp 4715 89
imp 4714 4716
imp 4717 89
all 4718
spec 1650 142 2087
spec 4719 127 4720
spec 4702 17 4721
mp 4692 2087 2087
intro 4723
intro 4724
mp 4694 4722 4725
intro 4726
dne 4727
= 1306 142
imp 4729 89
all 4730
imp 4731 89
= 4192 255
imp 4733 89
all 4734
imp 4735 89
imp 4604 3848
imp 4736 4737
* 391 1
= 4739 17
imp 4740 89
all 4741
imp 4742 89
imp 1179 4711
imp 4743 4744
all 4745
spec 1185 142 2087
spec 4746 127 4747
spec 4738 17 4748
mp 4732 4749 2087
mp 609 4750 2087
mp 3246 2087 4751
mp 609 4752 2087
intro 4753
mp 4690 4728 4754
mp 4532 4688 4755
subst 4384 208 5 4644 4756
mp 4356 2087 4757
intro 4758
mp 611 4636 4759
intro 4760
dne 4761
intro 4762
imp 4398 2279
imp 4764 89
imp 4765 89
imp 386 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 4547
spec 4775 1 2087
mp 598 4776 2087
mp 4370 4763 4777
mp 4356 2087 4778
intro 4779
gen 4780
mp 4337 4342 4781
intro 4782
dne 4783
intro 4784
gen 4785
intro 4786
gen 4787
mp 4238 4335 4788
intro 4789
gen 4790
gen 4791
mp 1685 4220 4792
intro 4793
= 701 757
imp 4795 89
all 4796
imp 4797 89
= 1339 1433
imp 4799 89
all 4800
imp 4801 89
= 59 4592
imp 4803 89
all 4804
imp 4805 89
imp 4806 1177
all 4807
imp 602 1177
all 4809
imp 4808 4810
imp 4802 4811
= 1306 17
imp 4813 89
all 4814
imp 4815 89
imp 1179 4604
imp 4816 4817
all 4818
spec 1185 17 2087
spec 4819 69 4820
spec 4812 1 4821
= 69 69
spec 4796 5 2087
refl 69
law 4825
mp 4823 4824 4826
intro 4827
mp 4798 4822 4828
mp 1640 4829 2087
mp 1181 2087 4830
= 70 757
imp 4832 89
all 4833
imp 4834 89
= 701 1433
imp 4836 89
all 4837
imp 4838 89
imp 4808 1181
imp 4839 4840
imp 4163 89
imp 1179 4810
imp 4842 4843
all 4844
spec 1185 5 2087
spec 4845 69 4846
spec 4841 1 4847
= 2625 69
spec 4833 17 2087
= 1 757
= 701 2552
spec 66 17 2087
spec 4852 5 4853
subst 4851 69 2625 4854 4826
mp 4849 4850 4855
intro 4856
mp 4835 4848 4857
mp 1640 4858 2087
mp 1179 4831 4859
intro 4860
intro 4861
mp 1644 2087 4862
imp 1638 399
imp 399 1638
imp 4865 89
imp 4864 4866
imp 731 3381
all 4868
imp 731 3475
all 4870
imp 4806 606
imp 606 4806
imp 4873 89
imp 4872 4874
imp 4875 89
imp 4871 4876
imp 395 400
imp 731 4878
all 4879
* 500 17
= 59 4881
imp 4882 89
all 4883
imp 4884 89
imp 4885 731
imp 731 4885
imp 4887 89
imp 4886 4888
imp 4889 89
imp 4880 4890
all 4891
spec 1630 127 2087
spec 4892 17 4893
spec 4877 1 4894
imp 399 3381
all 4896
= 70 127
imp 4898 89
all 4899
imp 4900 89
imp 1181 1179
imp 4901 4902
spec 1185 1 2087
spec 1184 5 4904
spec 4903 127 4905
mp 731 4906 2087
imp 602 401
all 4908
imp 4604 4871
spec 1633 127 2087
spec 4910 5 4911
mp 4909 4912 2087
mp 4897 4907 4913
mp 4869 4895 4914
mp 4864 2087 2087
intro 4916
intro 4917
mp 4867 4915 4918
intro 4919
dne 4920
mp 1638 4921 2087
mp 399 4137 4922
mp 731 4923 2087
intro 4924
intro 4925
gen 4926
intro 4927
mp 1179 2087 2087
intro 4929
intro 4930
mp 1642 2087 4931
intro 4932
dne 4933
mp 1179 4928 4934
intro 4935
mp 1181 2087 2087
intro 4937
intro 4938
mp 1642 2087 4939
intro 4940
dne 4941
mp 1181 4936 4942
intro 4943
mp 1643 4944 2087
intro 4945
mp 1645 4863 4946
intro 4947
gen 4948
gen 4949
gen 4950
mp 1651 4794 4951
intro 4952
mp 731 4138 2087
intro 4954
intro 4955
gen 4956
intro 4957
gen 4958
gen 4959
mp 1634 4953 4960
intro 4961
imp 1574 731
imp 731 1574
imp 4964 89
imp 4963 4965
= 59 1788
imp 4967 89
all 4968
imp 4969 89
imp 4970 399
imp 399 4970
imp 4972 89
imp 4971 4973
imp 4974 89
imp 4869 4975
= 59 161
imp 4977 89
all 4978
imp 4979 89
imp 4980 606
imp 606 4980
imp 4982 89
imp 4981 4983
imp 4984 89
imp 1607 4985
all 4986
spec 1619 5 2087
spec 4987 17 4988
spec 4976 1 4989
mp 1622 4990 2087
mp 4963 2087 2087
intro 4992
intro 4993
mp 4966 4991 4994
intro 4995
dne 4996
subst 1167 69 2625 4854 2087
mp 1574 4997 4998
intro 4999
mp 1623 2087 5000
= 70 163
imp 5002 89
all 5003
imp 5004 89
imp 4901 5005
spec 712 1 2087
spec 711 5 5007
spec 5006 17 5008
mp 731 5009 2087
subst 1167 2625 69 4855 5010
intro 5011
mp 1624 5001 5012
intro 5013
intro 5014
gen 5015
gen 5016
gen 5017
mp 1631 4962 5018
intro 5019
* 17 51
spec 53 17 2087
= 59 163
imp 5023 89
all 5024
imp 5025 89
imp 399 1593
imp 731 5027
all 5028
imp 5029 89
imp 1589 5030
imp 5031 89
imp 5032 89
imp 97 5033
imp 5034 89
= 55 127
imp 5036 89
all 5037
imp 5038 89
imp 606 1593
imp 399 5040
all 5041
imp 5042 89
imp 5039 5043
imp 5044 89
imp 5045 89
imp 1589 5046
imp 5047 89
* 142 51
= 59 5049
imp 5050 89
all 5051
imp 5052 89
imp 1638 5053
imp 4980 5054
imp 5048 5055
= 55 142
imp 5057 89
all 5058
imp 5059 89
imp 602 1593
imp 606 5061
all 5062
imp 5063 89
imp 5060 5064
imp 5065 89
imp 5066 89
imp 5039 5067
imp 5068 89
= 59 5021
imp 5070 89
all 5071
imp 5072 89
imp 1569 5073
imp 1574 5074
imp 5069 5075
all 5076
imp 659 606
imp 602 5078
all 5079
imp 5080 89
imp 1546 5081
imp 5082 89
imp 5083 89
imp 1550 5084
imp 5085 89
imp 1564 1574
imp 1569 5087
imp 5086 5088
all 5089
all 5090
spec 1581 1 2087
spec 1580 5 5092
spec 5091 51 5093
spec 5077 17 5094
spec 5056 1 5095
spec 1604 1 2087
spec 1603 5 5097
mp 1607 5098 2087
mp 5035 5096 5099
= 2515 70
spec 5024 17 2087
= 1 163
spec 4852 1 4853
refl 70
law 5105
subst 5103 70 2515 5104 5106
mp 5101 5102 5107
intro 5108
mp 5026 5100 5109
mp 1611 5110 2087
subst 1167 5021 17 5022 5111
intro 5112
mp 1612 2087 5113
= 70 1337
imp 5115 89
all 5116
imp 5117 89
imp 4119 5118
spec 711 17 5007
spec 5119 5 5120
mp 399 5121 2087
intro 5122
mp 1613 5114 5123
intro 5124
intro 5125
gen 5126
gen 5127
gen 5128
mp 1620 5020 5129
intro 5130
spec 97 5 2087
mp 1589 2087 5132
spec 97 1 2087
mp 97 2087 5134
spec 1584 1 2087
spec 1583 51 5136
mp 400 5137 4954
intro 5138
intro 5139
gen 5140
mp 1596 5135 5141
intro 5142
mp 1599 5133 5143
intro 5144
intro 5145
gen 5146
gen 5147
mp 1605 5131 5148
intro 5149
spec 92 5 2087
subst 1171 5 1 2087 5151
intro 5152
gen 5153
gen 5154
mp 1585 5150 5155
intro 5156
imp 1236 89
= 59 2214
imp 5159 89
all 5160
imp 5161 89
= 59 1791
imp 5163 89
all 5164
imp 5165 89
* 142 391
= 59 5167
imp 5168 89
all 5169
imp 5170 89
= 59 2593
imp 5172 89
all 5173
imp 5174 89
imp 5175 731
imp 5171 5176
all 5177
imp 5178 89
imp 5166 5179
imp 5180 89
imp 5181 89
imp 5162 5182
imp 5183 89
imp 5184 89
all 5185
= 59 2206
imp 5187 89
all 5188
imp 5189 89
imp 5190 1256
all 5191
imp 5192 89
imp 731 5193
imp 5194 89
imp 5195 89
imp 5171 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
* 5 142
spec 1526 5202 2087
spec 5201 2518 5203
= 70 1788
imp 5205 89
all 5206
imp 5207 89
= 701 1791
imp 5209 89
all 5210
imp 5211 89
= 701 2214
imp 5213 89
all 5214
imp 5215 89
mp 5181 2087 2087
intro 5217
intro 5218
mp 5183 2087 5219
intro 5220
dne 5221
mp 5178 2087 2087
intro 5223
intro 5224
mp 5180 5222 5225
intro 5226
dne 5227
spec 5177 17 5228
= 1560 1560
spec 5214 255 2087
refl 1560
law 5232
mp 5230 5231 5233
intro 5234
mp 5216 5229 5235
= 1565 1565
spec 5210 142 2087
refl 1565
law 5239
mp 5237 5238 5240
intro 5241
mp 5212 5236 5242
* 142 255
= 701 5244
imp 5245 89
all 5246
imp 5247 89
= 70 5244
imp 5249 89
all 5250
imp 5251 89
= 1339 5
imp 5253 89
all 5254
imp 5255 89
imp 1171 5256
imp 1364 5257
imp 1167 2168
imp 4816 5259
all 5260
spec 1175 17 2087
spec 5261 5 5262
spec 5258 1788 5263
= 701 2593
imp 5265 89
all 5266
imp 5267 89
= 701 5167
imp 5269 89
all 5270
imp 5271 89
= 59 1780
imp 5273 89
all 5274
imp 5275 89
imp 5276 399
imp 5190 5277
= 70 2593
imp 5279 89
all 5280
imp 5281 89
all 5278
imp 5283 89
imp 5282 5284
= 70 5167
imp 5286 89
all 5287
imp 5288 89
imp 5285 89
imp 5290 89
imp 5289 5291
mp 5290 2087 2087
intro 5293
intro 5294
mp 5292 2087 5295
intro 5296
dne 5297
mp 5283 2087 2087
intro 5299
intro 5300
mp 5285 5298 5301
intro 5302
dne 5303
spec 5278 17 5304
mp 5272 5305 2087
mp 5268 5306 2087
mp 705 5264 5307
* 255 500
= 59 5309
imp 5310 89
all 5311
imp 5312 89
* 4174 1
= 5314 1304
imp 5315 89
all 5316
imp 5317 89
imp 1167 5318
* 4881 1
= 5320 4191
imp 5321 89
all 5322
imp 5323 89
imp 1167 5324
all 5325
spec 1535 127 2087
spec 5326 1 5327
spec 5319 142 5328
imp 395 659
imp 510 5330
= 1306 500
imp 5332 89
all 5333
imp 5334 89
all 5331
imp 5336 89
imp 5335 5337
= 1306 391
imp 5339 89
all 5340
imp 5341 89
imp 5338 89
imp 5343 89
imp 5342 5344
mp 5343 2087 2087
intro 5346
intro 5347
mp 5345 2087 5348
intro 5349
dne 5350
mp 5336 2087 2087
intro 5352
intro 5353
mp 5338 5351 5354
intro 5355
dne 5356
spec 5331 1 5357
* 1337 1
= 5359 5167
imp 5360 89
all 5361
imp 5362 89
imp 1486 89
= 142 0
imp 5365 89
imp 5318 1167
imp 5366 5367
= 255 0
imp 5369 89
imp 5324 1167
imp 5370 5371
all 5372
spec 1541 127 2087
spec 5373 1 5374
spec 5368 500 5375
mp 5364 5376 2087
= 1 1337
refl 701
law 5379
subst 5378 701 5 2087 5380
mp 5289 2087 2087
intro 5382
intro 5383
mp 5292 2087 5384
intro 5385
dne 5386
subst 5190 5 701 5381 5387
mp 5363 5377 5388
mp 395 5358 5389
= 5359 2593
imp 5391 89
all 5392
imp 5393 89
spec 5368 255 5375
mp 5364 5395 2087
mp 5282 2087 2087
intro 5397
intro 5398
mp 5285 5298 5399
intro 5400
dne 5401
subst 5276 5 701 5381 5402
mp 5394 5396 5403
mp 659 5390 5404
mp 602 5329 5405
subst 5313 701 5 2087 5406
mp 5252 5308 5407
mp 5248 2087 5408
intro 5409
gen 5410
mp 1170 5243 5411
intro 5412
dne 5413
mp 5208 2087 5414
intro 5415
gen 5416
mp 5186 5204 5417
intro 5418
dne 5419
mp 1574 2087 5420
intro 5421
= 1 1570
= 2552 0
subst 1237 5 0 2087 3555
spec 49 17 2087
subst 5424 0 5 5425 5426
refl 2625
law 5428
subst 5423 2625 0 5427 5429
spec 102 1 2087
subst 1167 0 2625 5430 5431
mp 1574 2087 5432
intro 5433
mp 5158 5422 5434
intro 5435
dne 5436
intro 5437
intro 5438
intro 5439
gen 5440
gen 5441
gen 5442
gen 5443
gen 5444
mp 1582 5157 5445
intro 5446
spec 703 1 2087
= 142 208
imp 5449 89
all 5450
spec 213 127 2087
mp 5364 5452 2087
= 163 17
* 163 208
= 5455 235
* 161 208
* 127 208
= 5457 5458
= 161 127
imp 5459 5460
* 255 127
* 5462 208
= 5463 236
= 5462 5
imp 5464 5465
all 5466
spec 244 163 2087
spec 5467 17 5468
spec 5461 1 5469
* 161 1
= 5471 701
* 161 255
= 5473 1
* 1433 5
* 4592 17
= 5476 1
spec 4621 17 4622
subst 5477 161 1565 5478 2087
* 5 1788
= 1 5476
* 1788 5
* 5244 17
= 5483 1
* 127 5202
* 142 1560
= 5486 1
* 2518 142
* 1565 1
* 17 1339
= 5489 5490
* 163 1
* 127 59
= 5492 5493
all 5494
spec 86 5 2087
spec 5495 127 5496
spec 5491 142 5497
* 163 142
= 5473 4620
* 1 142
= 1339 5501
spec 66 127 2087
spec 5502 5 5503
refl 5499
law 5505
subst 5500 163 2518 5504 5506
= 1 5473
* 142 70
= 5471 5509
* 1304 1
* 255 59
= 5511 5512
all 5513
spec 86 127 2087
spec 5514 5 5515
spec 5510 142 5516
subst 5508 5499 5485 5517 5506
subst 5487 5499 5488 5507 5518
subst 5487 5488 5480 5498 5519
* 127 1337
* 142 4174
= 5522 1339
spec 4621 5 4622
refl 5521
law 5525
subst 5523 1337 5202 5524 5526
* 5244 1
* 142 1306
= 5528 5529
spec 5514 142 5515
spec 5530 5 5531
subst 5484 5521 5485 5527 5532
subst 5484 5485 5480 5520 5533
= 5476 2515
refl 5475
law 5536
subst 5535 1433 1788 4623 5537
subst 5477 5482 5480 5534 5538
subst 5481 5475 5480 5539 5537
subst 5474 5488 5480 5498 5507
subst 5474 5480 5475 5540 5541
subst 5474 5475 1565 5479 5542
subst 5472 142 208 2087 5543
mp 5456 5470 5544
mp 5454 2087 5545
intro 5546
gen 5547
mp 5451 5453 5548
intro 5549
dne 5550
mp 1164 5448 5551
intro 5552
mp 705 2087 5553
intro 5554
gen 5555
mp 1531 2087 5556
intro 5557
dne 5558
intro 5559
intro 5560
gen 5561
gen 5562
gen 5563
mp 1542 5447 5564
intro 5565
* 1433 1
= 5567 161
imp 5568 89
all 5569
imp 5570 89
spec 5569 1 2087
= 5475 1
* 127 70
* 142 163
= 5575 1339
refl 5574
law 5577
subst 5576 70 5 2087 5578
* 1 1570
= 1 5575
= 5575 1
* 127 2515
* 142 2518
= 5584 1
* 1 757
* 5 1433
= 5587 59
spec 5502 17 5503
refl 5586
law 5590
subst 5588 757 1570 5589 5591
* 2552 17
* 5202 1
* 5 1339
= 5594 5595
spec 86 1 2087
spec 85 127 5597
spec 5596 17 5598
* 701 17
* 1337 127
= 5601 2552
spec 5502 1 5503
refl 5600
law 5604
subst 5602 701 2552 5603 5605
= 1 5601
* 142 59
= 5359 5608
spec 5514 1 5515
spec 5609 17 5610
subst 5607 5600 5583 5611 5605
subst 5585 5600 5593 5606 5612
subst 5585 5593 5586 5599 5613
subst 5585 5586 5580 5592 5614
subst 5576 70 2515 5104 5578
subst 5582 5583 5580 5615 5616
subst 5581 5574 5580 5617 5578
* 1570 1
= 5482 1
* 17 2552
= 5485 1
* 2515 127
* 2518 1
* 5 701
= 5624 5625
spec 85 17 5597
spec 5626 127 5627
* 70 127
= 5499 5501
refl 5629
law 5631
subst 5630 70 2515 5104 5632
= 1 5499
all 5609
spec 86 17 2087
spec 5635 1 5636
spec 5494 127 5637
subst 5634 5629 5621 5638 5632
subst 5622 5629 5623 5633 5639
subst 5622 5623 5580 5628 5640
* 17 701
= 5521 701
refl 5642
law 5644
subst 5643 701 2552 5603 5645
* 1788 1
* 127 1339
= 5647 5648
spec 5635 127 5636
spec 5649 1 5650
subst 5620 5642 5621 5646 5651
subst 5620 5621 5580 5641 5652
= 5475 64
refl 1528
law 5655
subst 5654 757 1570 5589 5656
subst 5573 5619 5580 5653 5657
subst 5573 5580 5574 5618 5658
subst 5573 5574 163 5579 5659
mp 1529 5572 5660
intro 5661
mp 5571 2087 5662
intro 5663
gen 5664
mp 1166 2087 5665
intro 5666
dne 5667
intro 5668
gen 5669
gen 5670
gen 5671
mp 1536 5566 5672
intro 5673
= 25 17
imp 5675 89
all 5676
imp 5677 89
= 128 127
imp 5679 89
all 5680
imp 5681 89
imp 602 1256
all 5683
imp 5684 89
imp 731 5685
imp 5686 89
imp 5687 89
imp 606 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5682 5693
= 25 142
imp 5695 89
all 5696
imp 5697 89
imp 5698 1521
all 5699
spec 1524 5 2087
spec 5700 5 5701
spec 5694 1 5702
spec 107 5 2087
mp 5678 5703 5704
gen 5705
gen 5706
mp 1527 5674 5707
intro 5708
= 25 276
imp 5710 89
all 5711
imp 5712 89
imp 5713 1521
all 5714
all 5715
imp 1524 5716
all 5717
= 25 0
imp 5719 89
all 5720
imp 5721 89
imp 5722 1521
all 5723
all 5724
ind 1524
imp 399 1192
all 5727
imp 5728 89
imp 92 5729
imp 5730 89
imp 5731 89
imp 731 5732
imp 5733 89
spec 1519 1 2087
= 70 17
imp 5736 89
all 5737
imp 5738 89
imp 399 399
imp 731 5740
all 5741
imp 5742 89
imp 5739 5743
imp 5744 89
imp 5745 89
imp 1167 5746
imp 5747 89
spec 1190 5 2087
mp 5722 5749 2087
subst 1237 5 0 5750 3555
spec 1200 1 2087
subst 5748 0 5 5751 5752
mp 5734 5735 5753
intro 5754
intro 5755
gen 5756
gen 5757
mp 5725 5726 5758
imp 1216 1153
= 1219 17
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 819 5765
imp 5766 89
imp 874 5767
imp 5768 89
imp 5760 5769
imp 5770 89
imp 5771 89
all 5772
spec 1254 1 2087
spec 1253 5 5774
imp 1512 89
all 5776
imp 5777 89
imp 1390 89
all 5779
= 25 255
imp 5781 89
all 5782
imp 5783 89
imp 5784 1521
= 25 500
imp 5786 89
all 5787
imp 5788 89
imp 5789 1521
all 5790
spec 5791 1 2087
spec 5785 17 5792
= 7 253
imp 5794 89
all 5795
imp 5796 89
spec 715 1 2087
spec 714 127 5798
= 128 253
imp 5800 89
all 5801
imp 5802 89
imp 936 201
imp 1492 5804
= 444 17
imp 5806 89
all 5807
imp 5808 89
= 444 5
imp 5810 89
all 5811
imp 5812 89
imp 123 5813
imp 5809 5814
all 5815
spec 140 208 2087
spec 5816 17 5817
spec 5805 276 5818
mp 5768 2087 2087
intro 5820
intro 5821
mp 5770 2087 5822
intro 5823
dne 5824
= 0 17
imp 5826 89
= 2 127
imp 5828 89
all 5829
imp 5830 89
imp 3024 89
imp 5832 692
imp 112 5833
spec 225 0 2087
spec 5834 17 5835
spec 112 17 2087
mp 5831 5836 5837
refl 0
law 5839
subst 206 0 17 2087 5840
mp 1216 2087 5841
intro 5842
mp 5827 5838 5843
mp 874 5825 5844
mp 819 2087 2087
intro 5846
intro 5847
mp 5766 5845 5848
intro 5849
dne 5850
mp 819 5819 5851
mp 5803 5852 2087
mp 5797 5799 5853
mp 772 5793 5854
imp 659 1374
all 5856
imp 5857 89
imp 606 5858
imp 5859 89
imp 5860 89
imp 602 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
spec 5864 1 2087
= 17 127
imp 5365 5868
= 371 255
imp 5870 89
all 5871
imp 5872 89
+ 1306 127
= 5874 142
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 1432 5879
imp 5880 89
imp 5873 5881
imp 5882 89
imp 5869 5883
imp 5884 89
imp 659 731
imp 606 5886
all 5887
imp 5888 89
imp 602 5889
imp 5890 89
imp 5891 89
imp 399 5892
imp 5893 89
imp 5894 5863
imp 5885 5895
= 5 142
imp 5369 5897
= 371 500
imp 5899 89
all 5900
imp 5901 89
+ 4192 17
= 5903 255
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
imp 983 5908
imp 5909 89
imp 5902 5910
imp 5911 89
imp 5898 5912
imp 5913 89
imp 395 731
imp 399 5915
all 5916
imp 5917 89
imp 659 5918
imp 5919 89
imp 5920 89
imp 731 5921
imp 5922 89
imp 395 5886
all 5924
imp 5925 89
imp 602 5926
imp 5927 89
imp 5928 89
imp 659 5929
imp 5930 89
imp 5923 5931
imp 5914 5932
all 5933
= 500 0
imp 5935 1487
= 371 391
imp 5937 89
all 5938
imp 5939 89
+ 4739 17
= 5941 127
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 554 5946
imp 5947 89
imp 5940 5948
imp 5949 89
imp 5936 5950
imp 5951 89
imp 510 731
imp 399 5953
all 5954
imp 5955 89
imp 395 5956
imp 5957 89
imp 5958 89
imp 731 5959
imp 5960 89
imp 510 1265
all 5962
imp 5963 89
imp 399 5964
imp 5965 89
imp 5966 89
imp 395 5967
imp 5968 89
imp 5961 5969
imp 5952 5970
all 5971
all 5972
spec 1517 127 2087
spec 5973 17 5974
spec 5934 5 5975
spec 5896 1 5976
mp 1504 5977 2087
mp 1390 5978 2087
mp 1512 5867 5979
intro 5980
mp 5866 2087 5981
intro 5982
gen 5983
mp 5780 5855 5984
intro 5985
dne 5986
mp 5778 2087 5987
intro 5988
gen 5989
mp 5773 5775 5990
intro 5991
dne 5992
mp 1521 2087 5993
intro 5994
subst 5748 0 5 5425 5752
mp 5734 5735 5996
intro 5997
mp 1521 2087 5998
intro 5999
mp 5158 5995 6000
intro 6001
dne 6002
intro 6003
gen 6004
gen 6005
intro 6006
gen 6007
mp 5718 5759 6008
mp 1525 5709 6009
intro 6010
imp 602 5886
all 6012
imp 6013 89
imp 602 6014
imp 6015 89
imp 6016 89
imp 606 6017
imp 6018 89
imp 6019 5863
imp 659 1256
all 6021
imp 6022 89
imp 731 6023
imp 6024 89
imp 6025 89
imp 602 6026
imp 6027 89
imp 399 5886
all 6029
imp 6030 89
imp 602 6031
imp 6032 89
imp 6033 89
imp 731 6034
imp 6035 89
imp 6028 6036
all 6037
spec 1276 17 2087
spec 6038 127 6039
spec 6020 1 6040
+ 142 1306
= 1315 6042
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
+ 142 4191
+ 255 4192
= 6050 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 5894 6019
imp 6058 6059
* 391 5
+ 255 6061
+ 127 4739
= 6062 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 602 5915
all 6071
imp 6072 89
imp 659 6073
imp 6074 89
imp 6075 89
imp 606 6076
imp 6077 89
imp 6078 5923
imp 6070 6079
all 6080
* 506 5
+ 142 6082
* 506 1
+ 127 6084
= 6083 6085
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 606 5953
all 6093
imp 6094 89
imp 395 6095
imp 6096 89
imp 6097 89
imp 399 6098
imp 6099 89
imp 6100 5961
imp 6092 6101
all 6102
all 6103
spec 1395 127 2087
spec 6104 5 6105
spec 6081 17 6106
spec 6060 1 6107
imp 5365 1217
+ 1306 5
= 6110 142
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 1442 6115
imp 6116 89
imp 5873 6117
imp 6118 89
imp 6109 6119
imp 6120 89
+ 17 4191
= 6122 6051
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6121 6129
= 1 142
imp 1236 6131
= 1239 255
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
imp 249 6137
imp 6138 89
imp 688 6139
imp 6140 89
imp 6132 6141
imp 6142 89
+ 500 701
= 1292 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6143 6151
all 6152
spec 1484 17 2087
spec 6153 127 6154
spec 6130 5 6155
mp 1504 6156 2087
mp 6049 6108 6157
mp 1390 6158 2087
mp 1382 6041 6159
intro 6160
intro 6161
gen 6162
gen 6163
gen 6164
gen 6165
mp 1518 6011 6166
intro 6167
imp 1216 206
+ 163 1
= 6170 142
imp 6171 89
imp 1401 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 874 6177
imp 6178 89
imp 6169 6179
imp 6180 89
imp 6181 89
all 6182
= 1202 255
imp 6184 89
imp 819 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 688 6190
imp 6191 89
imp 1419 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
spec 1427 17 2087
spec 6197 5 6198
+ 255 1339
= 1338 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
spec 6205 1 2087
+ 5 70
* 17 0
+ 127 6210
= 6209 6211
spec 1476 0 2087
= 1292 1
+ 163 17
= 6215 1
* 127 0
+ 142 6217
= 1 6218
= 6218 1
add0 127
law 6221
= 6218 143
mul0 17
law 6224
refl 6211
law 6226
subst 6223 6210 0 6225 6227
subst 6220 3130 127 6222 6228
subst 6219 6211 127 6229 6227
= 5 127
imp 1216 6231
+ 701 17
= 6233 142
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 1038 6238
imp 6239 89
imp 874 6240
imp 6241 89
imp 6232 6242
imp 6243 89
imp 1486 1236
= 162 255
imp 6246 89
imp 1442 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 768 6252
imp 6253 89
imp 6245 6254
imp 6255 89
imp 1486 6131
+ 1339 5
= 6258 255
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 1401 6263
imp 6264 89
imp 768 6265
imp 6266 89
imp 6257 6267
imp 6268 89
imp 6269 6171
imp 6256 6270
imp 5365 1236
= 7 500
imp 6273 89
all 6274
imp 6275 89
+ 4174 1
= 6277 500
imp 6278 89
imp 6276 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 5873 6284
imp 6285 89
imp 6272 6286
imp 6287 89
= 1 255
imp 5365 6289
= 6110 500
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 1442 6295
imp 6296 89
imp 5873 6297
imp 6298 89
imp 6290 6299
imp 6300 89
imp 6301 1444
imp 6288 6302
all 6303
= 1402 391
imp 6305 89
imp 1401 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 874 6311
imp 6312 89
imp 1397 6313
imp 6314 89
= 1 500
imp 1216 6316
= 1219 391
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 819 6322
imp 6323 89
imp 874 6324
imp 6325 89
imp 6317 6326
imp 6327 89
= 1202 500
imp 6328 6329
imp 6315 6330
all 6331
all 6332
spec 1472 127 2087
spec 6333 17 6334
spec 6304 1 6335
spec 6271 5 6336
mp 6181 6337 2087
mp 6244 6338 2087
subst 6216 127 6211 6230 6339
+ 2515 5
= 1 6215
= 6215 42
refl 1239
law 6344
subst 6343 70 2515 5104 6345
subst 6342 1239 6341 6346 6345
+ 5 2515
spec 2635 2515 2636
= 1292 25
refl 6209
law 6351
subst 6350 70 2515 5104 6352
subst 6214 6348 6341 6349 6353
subst 6214 6341 1239 6347 6354
subst 6214 1239 6211 6340 6355
mp 6212 6213 6356
intro 6357
mp 1478 6208 6358
intro 6359
mp 6207 2087 6360
intro 6361
gen 6362
mp 6183 6199 6363
intro 6364
dne 6365
intro 6366
gen 6367
gen 6368
gen 6369
mp 1485 6168 6370
intro 6371
imp 1486 1216
+ 1433 1
= 6374 255
imp 6375 89
imp 1442 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 768 6381
imp 6382 89
imp 6373 6383
imp 6384 89
imp 6269 1406
imp 6385 6386
imp 768 6387
imp 6301 1447
imp 6288 6389
imp 5873 6390
all 6391
imp 6329 89
imp 819 6393
imp 6394 89
imp 6328 6395
imp 6315 6396
imp 874 6397
all 6398
all 6399
spec 1466 127 2087
spec 6400 17 6401
spec 6392 5 6402
spec 6388 1 6403
mp 874 6404 5844
mp 1413 6405 2087
mp 1230 6406 2087
mp 1203 2087 2087
intro 6408
intro 6409
mp 1205 6407 6410
intro 6411
dne 6412
mp 1203 2087 6413
intro 6414
= 839 1
mp 1218 2087 2087
intro 6417
intro 6418
mp 1229 2087 6419
intro 6420
dne 6421
mp 1216 6422 2087
spec 3 1 2087
= 839 13
= 757 1
= 757 2515
subst 6427 17 0 2087 4826
subst 6426 2455 0 2458 6428
refl 1202
law 6430
subst 6425 69 0 6429 6431
subst 6416 2 1 6424 6432
subst 6416 1 127 6423 6433
mp 1203 2087 6434
intro 6435
mp 1537 6415 6436
intro 6437
dne 6438
intro 6439
intro 6440
gen 6441
gen 6442
gen 6443
gen 6444
mp 1473 6372 6445
intro 6446
mp 1410 2087 2087
intro 6448
intro 6449
mp 1412 2087 6450
intro 6451
dne 6452
mp 874 6453 2087
= 839 142
imp 6455 89
imp 1492 6456
imp 6457 89
= 1493 255
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 1492 6463
imp 6464 89
imp 1432 6460
imp 6466 89
+ 4592 1
= 6468 500
imp 6469 89
imp 6276 6470
imp 6471 89
= 127 1
imp 1487 89
imp 6473 6474
+ 1433 5
= 6476 255
imp 6477 89
imp 888 6478
imp 6479 89
= 444 500
imp 6481 89
all 6482
imp 6483 89
+ 4592 17
= 6485 500
imp 6486 89
imp 6484 6487
imp 6488 89
+ 1304 1
= 6490 500
imp 6491 89
imp 6276 6492
imp 6493 89
= 142 5
imp 6495 1450
imp 6496 89
imp 6494 6497
imp 6489 6498
= 254 391
imp 6500 89
all 6501
imp 6502 89
+ 1835 127
= 6504 391
imp 6505 89
imp 6503 6506
imp 6507 89
= 7 391
imp 6509 89
all 6510
imp 6511 89
+ 4191 1
= 6513 391
imp 6514 89
imp 6512 6515
imp 6516 89
= 255 5
imp 6473 89
imp 6518 6519
imp 6520 89
imp 6517 6521
imp 6508 6522
all 6523
= 444 506
imp 6525 89
all 6526
imp 6527 89
+ 1911 17
= 6529 506
imp 6530 89
imp 6528 6531
imp 6532 89
= 7 506
imp 6534 89
all 6535
imp 6536 89
+ 6061 1
= 6538 506
imp 6539 89
imp 6537 6540
imp 6541 89
= 500 5
imp 6543 1450
imp 6544 89
imp 6542 6545
imp 6533 6546
all 6547
all 6548
= 444 555
imp 6550 89
all 6551
imp 6552 89
+ 4703 17
= 6554 555
imp 6555 89
imp 6553 6556
imp 6557 89
= 7 555
imp 6559 89
all 6560
imp 6561 89
+ 6082 1
= 6563 555
imp 6564 89
imp 6562 6565
imp 6566 89
imp 6567 1452
imp 6558 6568
all 6569
all 6570
all 6571
= 1434 1892
imp 6573 89
imp 1432 6574
imp 6575 89
= 1443 1892
imp 6577 89
imp 1442 6578
imp 6579 89
imp 6580 1452
imp 6576 6581
all 6582
all 6583
all 6584
all 6585
spec 1459 255 2087
spec 6586 142 6587
spec 6572 127 6588
spec 6549 5 6589
spec 6524 1 6590
spec 6499 17 6591
mp 6480 6592 2087
mp 6467 6593 2087
mp 1487 2087 2087
intro 6595
intro 6596
mp 6475 6594 6597
intro 6598
dne 6599
subst 6472 5 17 6600 2087
intro 6601
mp 1432 2087 2087
mp 6459 6603 2087
intro 6604
mp 6467 6602 6605
mp 1438 2087 6606
intro 6607
gen 6608
mp 6461 2087 6609
intro 6610
dne 6611
intro 6612
mp 6462 2087 2087
intro 6614
intro 6615
mp 6464 2087 6616
intro 6617
dne 6618
mp 6462 6613 6619
intro 6620
mp 1492 2087 2087
intro 6622
intro 6623
mp 6464 2087 6624
intro 6625
dne 6626
mp 1492 6621 6627
intro 6628
imp 1486 5897
imp 768 6465
imp 6631 89
imp 6630 6632
mp 6631 2087 2087
intro 6634
intro 6635
mp 6633 2087 6636
intro 6637
dne 6638
mp 768 6639 2087
mp 6465 6629 6640
intro 6641
mp 1403 2087 2087
intro 6643
intro 6644
mp 1405 2087 6645
intro 6646
dne 6647
mp 1403 6642 6648
intro 6649
mp 1401 2087 2087
intro 6651
intro 6652
mp 1405 2087 6653
intro 6654
dne 6655
mp 1401 6650 6656
intro 6657
mp 1406 6658 2087
mp 6458 2087 6659
intro 6660
gen 6661
mp 1408 6454 6662
intro 6663
dne 6664
intro 6665
intro 6666
intro 6667
gen 6668
gen 6669
gen 6670
gen 6671
mp 1467 6447 6672
intro 6673
= 255 208
imp 6675 89
all 6676
spec 746 142 2087
= 371 276
imp 6679 89
all 6680
imp 6681 89
= 371 253
imp 6683 89
all 6684
imp 6685 89
= 254 5
imp 6687 89
all 6688
imp 6689 89
imp 6690 692
imp 6686 6691
imp 123 692
imp 688 6693
all 6694
spec 140 51 2087
spec 6695 183 6696
spec 6692 142 6697
imp 112 475
spec 190 0 2087
spec 6699 17 6700
mp 5831 6701 5837
mp 6682 6698 6702
intro 6603
intro 6704
mp 1437 2087 6705
intro 6706
dne 6707
mp 1432 6703 6708
mp 5873 6678 6709
= 142 17
imp 1448 89
imp 6711 6712
imp 6713 89
= 254 6
imp 6715 89
all 6716
imp 6717 89
* 208 142
+ 6719 127
= 6720 500
imp 6721 89
imp 6718 6722
imp 6723 89
+ 2517 5
= 6725 500
imp 6726 89
imp 188 6727
imp 6728 89
= 128 255
imp 6730 89
all 6731
imp 6732 89
= 3601 127
imp 6734 89
all 6735
imp 6736 89
= 3613 5
imp 6738 89
all 6739
imp 6740 89
= 8 500
imp 6742 89
all 6743
imp 6744 89
= 255 1
imp 6745 6746
imp 6741 6747
spec 229 142 2087
spec 6748 17 6749
= 444 183
imp 6751 89
all 6752
imp 6753 89
+ 2522 17
= 6755 391
+ 58 142
= 6757 391
imp 6758 772
imp 6756 6759
imp 6754 6760
= 254 276
imp 6762 89
all 6763
imp 6764 89
* 183 5
+ 6766 127
= 6767 506
* 183 1
+ 6769 255
= 6770 506
imp 6771 219
imp 6768 6772
imp 6765 6773
all 6774
= 1910 253
imp 6776 89
all 6777
imp 6778 89
+ 2428 142
= 6780 555
= 282 555
imp 6782 219
imp 6781 6783
imp 6779 6784
all 6785
all 6786
= 262 1892
= 265 1892
imp 6789 219
imp 6788 6790
imp 260 6791
all 6792
all 6793
all 6794
= 262 1970
= 265 1970
imp 6797 219
imp 6796 6798
imp 260 6799
all 6800
all 6801
all 6802
all 6803
spec 274 500 2087
spec 6804 1 6805
spec 6795 5 6806
spec 6787 127 6807
spec 6775 17 6808
spec 6761 142 6809
mp 188 6810 2087
mp 6726 6811 2087
mp 6721 6812 2087
mp 6737 6750 6813
= 1910 183
imp 6815 89
all 6816
imp 6817 89
* 6 255
+ 6819 142
= 6820 391
+ 58 17
= 6822 391
imp 6823 6745
imp 6821 6824
imp 6818 6825
+ 501 1
= 6827 276
imp 6828 89
all 6829
imp 6830 89
+ 6766 255
= 6832 506
+ 6769 127
= 6834 506
imp 6835 219
imp 6833 6836
imp 6831 6837
all 6838
+ 1115 1
= 6840 253
imp 6841 89
all 6842
imp 6843 89
+ 2428 500
= 6845 555
imp 6846 6783
imp 6844 6847
all 6848
all 6849
spec 6795 127 6806
spec 6850 5 6851
spec 6839 142 6852
spec 6826 17 6853
mp 6718 6854 2087
mp 6721 6855 2087
mp 6726 6856 2087
mp 6733 6814 6857
mp 6711 2087 6858
+ 6719 5
= 6720 6860
= 3918 42
imp 6862 6711
= 3602 13
imp 6864 6518
all 6865
spec 46 127 2087
spec 6866 5 6867
spec 6863 6719 6868
= 6820 1
= 391 1
= 6755 6822
refl 142
law 6873
subst 6289 142 17 6858 6874
refl 6725
law 6876
subst 6872 17 142 6875 6877
= 1 6755
subst 6879 6725 500 2087 6877
subst 6871 6725 6860 6878 6880
subst 6870 500 6860 6881 2087
mp 6861 6869 6882
mp 1448 6859 6883
intro 6884
intro 6885
mp 6726 2087 2087
intro 6887
intro 6888
mp 6728 2087 6889
intro 6890
dne 6891
mp 6726 6886 6892
intro 6893
mp 188 2087 2087
intro 6895
intro 6896
mp 6728 2087 6897
intro 6898
dne 6899
mp 188 6894 6900
intro 6901
+ 2552 17
= 6903 391
imp 6904 89
imp 5813 6905
imp 6906 89
subst 6907 255 208 2087 2087
mp 6729 6902 6908
intro 6909
mp 6721 2087 2087
intro 6911
intro 6912
mp 6723 2087 6913
intro 6914
dne 6915
mp 6721 6910 6916
intro 6917
mp 6718 2087 2087
intro 6919
intro 6920
mp 6723 2087 6921
intro 6922
dne 6923
mp 6718 6918 6924
intro 6925
= 1910 5
imp 6927 89
all 6928
imp 6929 89
+ 4620 142
= 6931 391
imp 6932 89
imp 6930 6933
imp 6934 89
subst 6935 255 208 2087 2087
mp 6724 6926 6936
mp 6714 2087 6937
intro 6938
gen 6939
mp 6677 6710 6940
intro 6941
dne 6942
intro 6943
intro 6944
gen 6945
gen 6946
gen 6947
gen 6948
gen 6949
gen 6950
mp 1460 6674 6951
intro 6952
= 1202 142
imp 6954 89
imp 819 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 692 6963
spec 1214 5 2087
spec 6964 1 6965
spec 5834 1 5835
spec 112 1 2087
mp 112 6967 6968
subst 206 0 1 2087 5840
mp 206 2087 6970
intro 6971
mp 5832 6969 6972
mp 692 6966 6973
imp 6183 89
imp 1486 206
imp 1447 89
all 6977
imp 6978 89
imp 768 6979
imp 6980 89
imp 6976 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
spec 6984 5 2087
imp 1406 6385
imp 1447 6288
all 6989
imp 6395 6315
all 6991
all 6992
spec 1417 127 2087
spec 6993 17 6994
spec 6990 5 6995
spec 6988 1 6996
mp 1206 6997 2087
mp 1413 6987 6998
intro 6999
mp 6986 2087 7000
intro 7001
gen 7002
mp 1208 2087 7003
intro 7004
dne 7005
mp 6975 2087 7006
intro 7007
gen 7008
mp 1211 6974 7009
intro 7010
dne 7011
mp 1426 2087 7012
intro 7013
= 0 0
imp 206 7015
* 5 0
+ 7017 1
= 7018 17
imp 7019 89
imp 249 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 692 7025
imp 7026 89
imp 7016 7027
imp 7028 89
spec 1424 0 2087
intro 5840
mp 7016 2087 7031
imp 692 5832
spec 204 0 2087
spec 7033 1 7034
mp 692 7035 2087
refl 1
law 7037
subst 1153 1 0 2087 7038
mp 3024 7036 7039
intro 7040
dne 7041
intro 7042
mp 7026 7032 7043
intro 7044
mp 7029 7030 7045
intro 7046
mp 1426 2087 7047
intro 7048
mp 207 7014 7049
intro 7050
dne 7051
gen 7052
gen 7053
mp 1428 6953 7054
intro 7055
spec 7033 17 7034
= 371 183
imp 7058 89
all 7059
imp 7060 89
imp 201 692
imp 7061 7062
spec 6695 208 6696
spec 7063 17 7064
spec 6699 1 6700
mp 112 7066 6968
mp 475 7065 7067
mp 1205 2087 5848
intro 7069
dne 7070
mp 819 7068 7071
mp 874 7057 7072
refl 17
law 7074
subst 1217 17 0 2087 7075
mp 5826 7073 7076
intro 7077
dne 7078
intro 7079
mp 1397 2087 7080
spec 1407 1 2087
mp 1206 7082 2087
intro 7083
intro 7084
mp 1410 7081 7085
intro 7086
intro 7087
gen 7088
gen 7089
gen 7090
gen 7091
mp 1418 7056 7092
intro 7093
+ 127 69
+ 0 70
= 7095 7096
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
spec 1302 1 2087
spec 1301 5 7104
+ 142 69
= 7106 7096
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
+ 142 70
= 7095 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
+ 142 163
+ 255 701
= 7122 7123
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
+ 255 163
+ 17 701
= 7131 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
= 7122 7132
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7139 7146
imp 7130 7147
+ 255 1337
= 7149 1349
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
= 7149 1340
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 1347 7163
imp 7156 7164
all 7165
spec 1335 1 2087
spec 1334 5 7167
spec 7166 17 7168
spec 7148 0 7169
+ 127 70
= 7106 7171
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
= 1292 7123
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7139 7185
spec 1359 1 2087
spec 1358 17 7187
spec 7186 5 7188
= 70 255
imp 7190 89
all 7191
imp 7192 89
+ 255 4191
+ 17 4192
= 7194 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 7139
imp 7193 7203
= 701 500
imp 7205 89
all 7206
imp 7207 89
+ 127 6061
+ 17 4739
= 7209 7210
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 1347
imp 7208 7218
all 7219
spec 1369 1 2087
spec 1368 127 7221
spec 7220 17 7222
spec 7204 5 7223
mp 1379 2087 2087
intro 7225
intro 7226
mp 1381 2087 7227
intro 7228
dne 7229
mp 606 2087 2087
intro 7231
intro 7232
mp 1378 7230 7233
intro 7234
dne 7235
mp 606 7224 7236
mp 1314 7237 2087
mp 7178 7189 7238
mp 7121 7170 7239
spec 1372 1 2087
spec 1371 17 7241
mp 399 2087 2087
intro 7243
intro 7244
mp 1381 2087 7245
intro 7246
dne 7247
mp 399 7242 7248
mp 7113 7240 7249
mp 7103 7105 7250
mp 731 2087 7251
mp 606 2087 7236
imp 659 399
imp 602 7254
all 7255
imp 7256 89
imp 7193 7257
imp 7258 89
imp 7259 89
imp 4119 7260
mp 7259 2087 2087
intro 7262
intro 7263
mp 7261 2087 7264
intro 7265
dne 7266
mp 7256 2087 2087
intro 7268
intro 7269
mp 7258 7267 7270
intro 7271
dne 7272
spec 7255 1 7273
+ 255 69
= 7275 7096
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
spec 1301 127 7104
= 7275 7114
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
+ 500 163
= 7291 7123
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
= 7291 7132
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7139 7305
imp 7298 7306
+ 391 1337
= 7308 1349
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
= 7308 1340
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 1347 7322
imp 7315 7323
all 7324
spec 1334 127 7167
spec 7325 17 7326
spec 7307 0 7327
+ 255 70
= 7106 7329
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
spec 7186 127 7188
= 70 500
imp 7338 89
all 7339
imp 7340 89
= 6062 7210
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 7139
imp 7341 7349
= 701 391
imp 7351 89
all 7352
imp 7353 89
+ 127 6082
+ 17 6084
= 7355 7356
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 1347
imp 7354 7364
all 7365
spec 1368 142 7221
spec 7366 17 7367
spec 7350 127 7368
mp 602 7369 2087
+ 142 4192
= 7194 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
+ 500 6061
= 7379 7210
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
+ 17 6061
+ 500 4739
= 7387 7388
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7386 7395
+ 17 6082
= 7397 6085
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7363 7404
all 7405
spec 1359 142 2087
spec 7406 127 7407
spec 7396 17 7408
mp 7378 7409 2087
mp 6058 7370 7410
mp 7336 7337 7411
mp 7290 7328 7412
mp 399 7242 2087
mp 7113 7413 7414
mp 7282 7283 7415
mp 606 7274 7416
mp 602 7417 2087
intro 7418
intro 7419
gen 7420
mp 1384 7253 7421
intro 7422
mp 1387 7252 7423
intro 7424
intro 7425
intro 7426
gen 7427
gen 7428
gen 7429
gen 7430
mp 1396 7094 7431
intro 7432
+ 0 1339
= 1338 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
+ 17 6217
= 7442 1293
imp 7443 89
all 7444
imp 7445 89
spec 7439 0 2087
+ 5 6210
= 7448 7096
spec 7444 1 2087
= 7442 1
= 163 1
+ 0 163
= 1 7453
= 7453 1
+ 0 2515
spec 3 2515 2087
= 7453 2
refl 7096
law 7459
subst 7458 70 2515 5104 7460
subst 7455 7456 2515 7457 7461
subst 7454 7096 2515 7462 7460
subst 7452 2515 7096 7463 5104
subst 5103 70 5 2087 5106
subst 1449 70 7096 7464 7465
= 7442 25
refl 7448
law 7468
subst 7467 6210 0 6225 7469
subst 7451 2563 5 3139 7470
subst 7451 5 7096 7466 7471
mp 7449 7450 7472
intro 7473
mp 7446 7447 7474
intro 7475
mp 7441 2087 7476
intro 7477
gen 7478
mp 1166 2087 7479
intro 7480
dne 7481
intro 7482
gen 7483
gen 7484
mp 1373 7433 7485
intro 7486
+ 127 4192
= 6050 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
+ 142 4739
= 6062 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
+ 500 6082
+ 255 6084
= 7504 7505
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
* 391 757
+ 255 7513
= 7514 7496
imp 7515 89
all 7516
imp 7517 89
spec 7510 69 2087
* 500 69
+ 142 7520
* 500 70
+ 127 7522
= 7521 7523
spec 7516 70 2087
= 7514 1
* 4881 5
+ 142 7527
* 391 127
* 7529 17
+ 255 7530
= 7531 1
+ 255 4881
= 7533 1
= 6050 1
+ 127 5320
* 7529 5
+ 142 7537
= 7538 1
* 17 500
* 1 7540
+ 7541 127
* 391 163
+ 142 7543
= 1 7544
= 7544 1
+ 127 7541
spec 3919 7541 3920
= 7544 143
= 7543 1
* 500 2515
* 391 2518
= 7552 1
* 1 4881
* 5 7529
= 7555 59
* 1 391
= 4739 7557
spec 66 500 2087
spec 7558 17 7559
refl 7554
law 7561
subst 7556 4881 7540 7560 7562
* 1 500
* 7564 17
* 5 391
* 7566 1
* 5 4739
= 7567 7568
spec 85 500 5597
spec 7569 17 7570
* 4192 17
* 6061 127
= 7573 2552
spec 7558 1 7559
refl 7572
law 7576
subst 7574 4192 7564 7575 7577
= 1 7573
* 6061 1
* 391 59
= 7580 7581
* 6082 1
* 506 59
= 7583 7584
all 7585
spec 86 500 2087
spec 7586 1 7587
spec 7582 17 7588
subst 7579 7572 7551 7589 7577
subst 7553 7572 7565 7578 7590
subst 7553 7565 7554 7571 7591
subst 7553 7554 7541 7563 7592
= 7543 4739
refl 7522
law 7595
subst 7594 70 2515 5104 7596
subst 7550 7551 7541 7593 7597
refl 7523
law 7599
subst 7549 7522 7541 7598 7600
subst 7546 7547 7542 7548 7601
subst 7545 7523 7542 7602 7600
= 7538 143
= 7537 1
* 7540 1
* 2299 5
= 7607 1
* 17 7564
* 127 7566
= 7610 1
* 2515 500
spec 5626 500 5627
* 70 500
* 163 391
= 7615 7557
refl 7614
law 7617
subst 7616 70 2515 5104 7618
= 1 7615
spec 5494 500 5637
subst 7620 7614 7609 7621 7618
subst 7611 7614 7612 7619 7622
subst 7611 7612 7541 7613 7623
* 17 4192
* 127 6061
= 7626 701
refl 7625
law 7628
subst 7627 4192 7564 7575 7629
* 2299 1
* 127 4739
= 7631 7632
spec 5635 500 5636
spec 7633 1 7634
subst 7608 7625 7609 7630 7635
subst 7608 7609 7541 7624 7636
= 7537 64
refl 5320
law 7639
subst 7638 4881 7540 7560 7640
subst 7605 7606 7541 7637 7641
refl 7536
law 7643
subst 7604 5320 7541 7642 7644
subst 7539 7547 7542 7548 7645
subst 7539 7542 7523 7603 7646
+ 142 64
= 6050 7648
= 1 7529
refl 4881
law 7651
subst 7650 4881 255 2087 7652
refl 1307
law 7654
subst 7649 255 4881 7653 7655
subst 7535 7536 7523 7647 7656
subst 7534 1307 7523 7657 2087
+ 255 2515
= 7531 7659
refl 7528
law 7661
subst 7660 4881 255 2087 7662
subst 7532 1305 7523 7658 7663
* 5 7540
+ 7665 142
= 1 7531
+ 142 7665
spec 3603 7665 3604
= 7531 3601
= 7530 1
* 7540 5
* 2299 17
= 7673 1
* 5 500
* 17 7675
* 17 391
* 127 7677
= 7678 1
* 2625 500
= 5619 5642
spec 5495 17 5496
spec 7681 500 7682
* 69 500
* 757 391
= 7685 7557
refl 7684
law 7687
subst 7686 69 2625 4854 7688
= 1 7685
= 1528 5574
spec 5635 5 5636
spec 7691 500 7692
subst 7690 7684 7676 7693 7688
subst 7679 7684 7680 7689 7694
subst 7679 7680 7665 7683 7695
* 17 4191
* 391 17
* 127 7698
= 7699 701
spec 7558 5 7559
refl 7697
law 7702
subst 7700 4191 7675 7701 7703
spec 7633 5 7634
subst 7674 7697 7676 7704 7705
subst 7674 7676 7665 7696 7706
= 7530 2515
refl 7527
law 7709
subst 7708 4881 7540 7560 7710
subst 7671 7672 7665 7707 7711
subst 7670 7527 7665 7712 7662
subst 7532 7668 7666 7669 7713
subst 7667 7528 7666 7714 7662
= 7514 3601
= 7513 1
* 500 2625
* 391 1570
= 7719 1
* 5 4881
* 17 7529
= 7722 70
refl 7721
law 7724
subst 7723 4881 7540 7560 7725
* 7675 17
* 7677 1
* 17 4739
= 7728 7729
spec 5495 500 5496
spec 7730 17 7731
* 4191 17
* 7698 127
= 7734 2552
refl 7733
law 7736
subst 7735 4191 7675 7701 7737
= 1 7734
* 7698 1
* 391 70
= 7740 7741
spec 7586 5 7587
spec 7742 17 7743
subst 7739 7733 7718 7744 7737
subst 7720 7733 7727 7738 7745
subst 7720 7727 7721 7732 7746
subst 7720 7721 7665 7726 7747
= 7513 4739
refl 7520
law 7750
subst 7749 69 2625 4854 7751
subst 7717 7718 7665 7748 7752
refl 7521
law 7754
subst 7716 7520 7665 7753 7755
subst 7526 7668 7666 7669 7756
subst 7526 7666 7528 7715 7757
subst 7526 7528 7523 7664 7758
mp 7524 7525 7759
intro 7760
mp 7518 7519 7761
intro 7762
mp 7512 2087 7763
intro 7764
gen 7765
mp 1310 2087 7766
intro 7767
dne 7768
mp 7503 2087 7769
intro 7770
gen 7771
mp 1313 2087 7772
intro 7773
dne 7774
mp 7495 2087 7775
intro 7776
gen 7777
mp 1363 2087 7778
intro 7779
dne 7780
intro 7781
intro 7782
gen 7783
gen 7784
gen 7785
gen 7786
mp 1370 7487 7787
intro 7788
spec 6056 1 2087
= 1340 1338
spec 6044 5 2087
+ 142 4174
= 1 7793
refl 1338
law 7795
subst 7794 1338 1340 2087 7796
mp 7791 7792 7797
intro 7798
mp 6046 7790 7799
intro 7800
mp 6058 2087 7801
intro 7802
gen 7803
mp 1343 2087 7804
intro 7805
dne 7806
mp 6049 2087 7807
intro 7808
gen 7809
mp 1346 2087 7810
intro 7811
dne 7812
intro 7813
gen 7814
gen 7815
gen 7816
mp 1360 7789 7817
intro 7818
= 7194 7488
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
= 7379 7496
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
+ 391 6082
= 7834 7505
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
* 555 5
+ 506 7842
* 555 1
+ 500 7844
= 7843 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
* 506 148
+ 391 7853
= 7854 7505
imp 7855 89
all 7856
imp 7857 89
spec 7850 150 2087
* 391 150
+ 500 7860
* 391 25
+ 142 7862
= 7861 7863
spec 7856 25 2087
= 7854 1
+ 500 7529
+ 7867 6061
* 506 142
+ 391 7869
* 506 17
+ 7870 7871
= 7872 1
+ 255 7698
+ 7874 6061
+ 500 4703
+ 7876 7871
= 7877 1
+ 6062 7698
+ 500 7871
+ 7880 4703
= 7881 1
+ 7496 7698
+ 255 6082
+ 7884 4703
= 7885 1
+ 7677 142
+ 7557 7887
* 506 150
+ 255 7889
= 1 7890
= 7890 1
+ 7557 7677
+ 142 7893
* 5 506
* 127 506
+ 7895 7896
+ 255 7897
= 7898 1
+ 142 7677
+ 7557 7900
+ 255 7896
+ 7895 7902
+ 7895 1
= 7903 7904
spec 3603 7677 3604
refl 7901
law 7907
subst 7905 7900 7887 7906 7908
+ 255 7904
+ 7895 3601
= 7910 7911
spec 3616 7557 3617
spec 7912 7677 7913
subst 7899 7901 7888 7909 7914
= 7890 3601
= 7889 1
* 391 42
+ 5 127
* 506 7919
= 7920 1
+ 4739 7698
+ 6082 4703
= 7923 1
+ 7557 7698
+ 7895 4703
= 7926 7904
* 1 506
= 6084 7928
spec 66 391 2087
spec 7929 17 7930
refl 7925
law 7932
subst 7927 7698 7677 7931 7933
+ 1 4703
= 7923 7935
spec 7929 1 7930
refl 7922
law 7938
subst 7936 4739 7557 7937 7939
subst 7924 7925 7893 7934 7940
* 506 8
+ 6082 6084
= 7942 7943
* 555 8
+ 7842 7844
= 7945 7946
all 7947
spec 74 391 2087
spec 7948 1 7949
spec 7944 17 7950
subst 7921 7922 7893 7941 7951
= 7889 6084
spec 2530 1 2531
refl 7862
law 7955
subst 7953 25 42 7954 7956
subst 7917 7918 7893 7952 7957
refl 7863
law 7959
subst 7916 7862 7893 7958 7960
subst 7892 7894 7888 7915 7961
subst 7891 7863 7888 7962 7960
+ 7557 142
+ 7964 7677
+ 7895 255
+ 7966 7896
= 7967 1
+ 7966 1
= 7969 7911
* 17 555
+ 7971 5
+ 7972 1
+ 7971 8
= 7973 7974
all 7975
spec 23 7557 2087
spec 7976 142 7977
spec 7970 7677 7978
subst 7968 7901 7888 7909 7979
+ 7964 7698
+ 7966 4703
= 7982 7969
refl 7981
law 7984
subst 7983 7698 7677 7931 7985
= 7885 7935
= 7884 1
+ 142 7557
spec 3603 7557 3604
= 7884 3601
refl 7496
law 7992
subst 7991 4739 7557 7937 7993
subst 7988 7989 7964 7990 7994
refl 7883
law 7996
subst 7987 7496 7964 7995 7997
subst 7886 7981 7965 7986 7998
subst 7886 7965 7888 7980 7999
subst 7886 7888 7863 7963 8000
= 7881 7935
refl 7879
law 8003
subst 8002 6062 7496 2087 8004
subst 7882 7883 7863 8001 8005
+ 7677 255
+ 7566 8007
= 1 7881
+ 7566 255
+ 8010 7677
* 17 506
+ 8012 500
+ 8013 7896
= 8014 1
+ 255 7677
+ 7566 8016
+ 500 7896
+ 8012 8018
+ 8012 1
= 8019 8020
+ 1 500
= 3613 8022
spec 15 255 2087
spec 8023 7677 8024
refl 8017
law 8026
subst 8021 8016 8007 8025 8027
+ 8013 1
+ 8012 3613
= 8029 8030
* 127 555
+ 8032 5
+ 8033 1
+ 8032 8
= 8034 8035
all 8036
spec 23 7566 2087
spec 8037 255 8038
spec 8031 7677 8039
subst 8015 8017 8008 8028 8040
+ 8010 7698
+ 8013 4703
= 8043 8029
refl 8042
law 8045
subst 8044 7698 7677 7931 8046
= 7880 1
+ 255 7566
spec 8023 7566 8024
= 7880 3613
spec 7929 5 7930
refl 6062
law 8053
subst 8051 6061 7566 8052 8054
subst 8048 8049 8010 8050 8055
subst 8002 6062 8010 8056 8004
subst 7882 8042 8011 8047 8057
subst 7882 8011 8008 8041 8058
subst 8009 7879 8008 8059 8004
+ 8007 7566
+ 7896 500
+ 8062 8012
= 8063 1
+ 7677 8010
+ 7896 8020
+ 7896 1
+ 8012 8067
= 8066 8068
* 142 555
+ 8070 8
+ 8070 1
+ 5 8072
= 8071 8073
all 8074
spec 34 7677 2087
spec 8075 7566 8076
spec 8069 255 8077
+ 7677 8049
+ 500 8012
+ 7896 8080
= 8081 8067
refl 8079
law 8083
subst 8082 8049 8010 8050 8084
+ 8062 1
+ 7896 3613
= 8086 8087
+ 8070 5
+ 8089 1
= 8090 8071
all 8091
spec 23 7677 2087
spec 8092 255 8093
spec 8088 7566 8094
subst 8064 8079 8065 8085 8095
subst 8064 8065 8008 8078 8096
+ 8007 6061
+ 8062 7871
= 8099 8086
refl 8098
law 8101
subst 8100 6061 7566 8052 8102
+ 1 7871
= 7877 8104
= 7876 1
= 7876 3613
refl 7874
law 8108
subst 8107 7698 7677 7931 8109
subst 8106 8016 8007 8025 8110
refl 7875
law 8112
subst 8105 7874 8007 8111 8113
subst 7878 8098 8061 8103 8114
subst 7878 8061 8008 8097 8115
subst 7878 8008 7879 8060 8116
subst 7878 7879 7863 8006 8117
= 7872 8104
refl 7868
law 8120
subst 8119 7867 7874 2087 8121
subst 7873 7875 7863 8118 8122
+ 2299 500
+ 7566 8124
= 1 7872
+ 8124 7566
* 142 506
+ 8128 391
+ 8129 8012
= 8130 1
+ 7566 500
+ 2299 8132
+ 8128 8020
+ 8128 1
+ 8012 8135
= 8134 8136
+ 2291 8
+ 2291 1
+ 5 8139
= 8138 8140
all 8141
spec 34 2299 2087
spec 8142 7566 8143
spec 8137 500 8144
+ 500 7566
+ 2299 8146
+ 391 8012
+ 8128 8148
= 8149 8135
+ 391 1
+ 1 391
= 8151 8152
spec 15 500 2087
spec 8153 7566 8154
refl 8147
law 8156
subst 8150 8146 8132 8155 8157
+ 8129 1
+ 8128 8151
= 8159 8160
+ 2291 5
+ 8162 1
= 8163 8138
all 8164
spec 23 2299 2087
spec 8165 500 8166
spec 8161 7566 8167
subst 8131 8147 8133 8158 8168
subst 8131 8133 8125 8145 8169
+ 8124 6061
+ 8129 7871
= 8172 8159
refl 8171
law 8174
subst 8173 6061 7566 8052 8175
= 7870 1
+ 500 2299
spec 8153 2299 8154
= 7870 8151
spec 7929 127 7930
refl 7867
law 8182
subst 8180 7529 2299 8181 8183
subst 8177 8178 8124 8179 8184
subst 8119 7867 8124 8185 8121
subst 7873 8171 8127 8176 8186
subst 7873 8127 8125 8170 8187
subst 8126 7868 8125 8188 8121
+ 7566 2299
+ 500 8190
+ 8012 8128
+ 391 8192
= 8193 1
+ 7566 8178
+ 391 8128
+ 8012 8196
= 8197 8020
refl 8195
law 8199
subst 8198 8178 8124 8179 8200
+ 391 8020
+ 8012 8151
= 8202 8203
+ 506 8
+ 506 1
+ 5 8206
= 8205 8207
all 8208
spec 34 500 2087
spec 8209 7566 8210
spec 8204 2299 8211
subst 8194 8195 8125 8201 8212
= 7854 8151
= 7853 1
* 391 7919
* 506 3588
= 8217 1
+ 6061 7529
+ 7871 7869
= 8220 1
+ 7566 7529
+ 8012 7869
= 8223 8020
refl 8222
law 8225
subst 8224 7529 2299 8181 8226
+ 1 7869
= 8220 8228
refl 8219
law 8230
subst 8229 6061 7566 8052 8231
subst 8221 8222 8190 8227 8232
* 506 25
+ 7871 6084
= 8234 8235
spec 7948 5 7949
spec 8236 127 8237
subst 8218 8219 8190 8233 8238
= 7853 6084
spec 3919 5 3920
refl 7860
law 8242
subst 8240 150 7919 8241 8243
subst 8215 8216 8190 8239 8244
refl 7861
law 8246
subst 8214 7860 8190 8245 8247
subst 7866 8191 8125 8213 8248
subst 7866 8125 7868 8189 8249
subst 7866 7868 7863 8123 8250
mp 7864 7865 8251
intro 8252
mp 7858 7859 8253
intro 8254
mp 7852 2087 8255
intro 8256
gen 8257
mp 7499 2087 8258
intro 8259
dne 8260
mp 7841 2087 8261
intro 8262
gen 8263
mp 7502 2087 8264
intro 8265
dne 8266
mp 7833 2087 8267
intro 8268
gen 8269
mp 1310 2087 8270
intro 8271
dne 8272
mp 7826 2087 8273
intro 8274
gen 8275
mp 1313 2087 8276
intro 8277
dne 8278
intro 8279
intro 8280
gen 8281
gen 8282
gen 8283
gen 8284
mp 1336 7819 8285
intro 8286
+ 127 161
= 1339 8288
imp 8289 89
all 8290
imp 8291 89
= 1339 161
imp 8293 89
all 8294
imp 8295 89
= 1306 3674
imp 8297 89
all 8298
imp 8299 89
imp 8300 4732
imp 2168 8301
= 4192 5
imp 8303 89
all 8304
imp 8305 89
= 4192 18
imp 8307 89
all 8308
imp 8309 89
imp 8310 4610
imp 8306 8311
all 8312
spec 1290 127 2087
spec 8313 17 8314
spec 8302 163 8315
= 163 163
spec 8294 5 2087
refl 163
law 8319
mp 8317 8318 8320
intro 8321
mp 8296 8316 8322
= 701 1292
spec 8290 1 2087
= 1337 1
= 1 8288
refl 1292
law 8328
subst 8327 1292 1293 2087 8329
+ 0 1337
= 1 8331
= 8331 1
+ 0 2552
spec 3 2552 2087
= 8331 2
refl 1293
law 8337
subst 8336 701 2552 5603 8338
subst 8333 8334 2552 8335 8339
subst 8332 1293 2552 8340 8338
subst 8326 2552 1293 8341 5603
subst 8326 1293 1292 8330 8342
mp 8324 8325 8343
intro 8344
mp 8292 8323 8345
mp 1364 2087 8346
intro 8347
gen 8348
mp 1296 2087 8349
intro 8350
dne 8351
mp 705 2087 8352
intro 8353
gen 8354
mp 1299 2087 8355
intro 8356
dne 8357
intro 8358
gen 8359
gen 8360
mp 1303 8287 8361
intro 8362
+ 5 17
= 701 8364
imp 8365 89
all 8366
imp 8367 89
= 1339 18
imp 8369 89
all 8370
imp 8371 89
imp 8372 5256
imp 4842 8373
= 1306 18
imp 8375 89
all 8376
imp 8377 89
imp 8378 2168
imp 4816 8379
all 8380
spec 1285 17 2087
spec 8381 1 8382
spec 8374 5 8383
mp 1171 8384 2087
spec 2635 1 2636
subst 5256 8 13 8386 2087
mp 8368 8385 8387
intro 8388
intro 8389
gen 8390
gen 8391
gen 8392
mp 1291 8363 8393
intro 8394
= 1306 127
imp 8396 89
all 8397
imp 8398 89
+ 2916 1
= 8400 142
imp 8401 89
all 8402
imp 8403 89
spec 102 142 2087
subst 8306 0 17 7076 8405
intro 8406
= 128 0
imp 8408 89
all 8409
imp 8410 89
spec 1190 17 2087
+ 127 142
+ 8413 1
+ 0 142
= 8414 8415
imp 8416 89
all 8417
imp 8418 89
+ 0 5
= 3675 8420
imp 8421 89
all 8422
imp 8423 89
= 143 0
imp 8425 89
all 8426
imp 8427 89
imp 8424 8428
+ 856 1
= 8430 18
imp 8431 89
all 8432
imp 8433 89
= 3601 17
imp 8435 89
all 8436
imp 8437 89
imp 8434 8438
all 8439
spec 181 17 2087
spec 8440 0 8441
spec 8429 127 8442
= 8400 8415
imp 8444 89
all 8445
imp 8446 89
= 8414 2916
imp 8448 89
all 8449
imp 8450 89
+ 142 255
+ 8452 1
+ 255 142
= 8453 8454
imp 8455 89
all 8456
imp 8457 89
+ 8454 1
= 8459 5
imp 8460 89
all 8461
imp 8462 89
= 8453 5
imp 8464 89
all 8465
imp 8466 89
imp 8463 8467
imp 8458 8468
+ 0 127
+ 255 500
+ 8471 1
= 8472 17
imp 8473 89
all 8474
imp 8475 89
= 8472 5
imp 8477 89
all 8478
imp 8479 89
imp 123 8480
imp 8476 8481
all 8482
+ 17 127
spec 140 8484 2087
spec 8483 1691 8485
spec 8469 8470 8486
= 8484 1691
= 8413 1
imp 8489 8467
spec 125 8484 2087
spec 8490 1691 8491
= 1 2916
spec 3919 17 3920
refl 1691
law 8495
subst 8493 1691 8484 8494 8496
mp 8488 8492 8497
mp 8451 8487 8498
= 143 8415
imp 8500 89
all 8501
imp 8502 89
= 8459 255
imp 8504 89
all 8505
imp 8506 89
= 3601 5
imp 8508 89
all 8509
imp 8510 89
imp 8511 8463
imp 8507 8512
+ 500 255
+ 8514 1
= 8515 17
imp 8516 89
all 8517
imp 8518 89
= 8515 5
imp 8520 89
all 8521
imp 8522 89
imp 123 8523
imp 8519 8524
all 8525
spec 140 1691 2087
spec 8526 127 8527
spec 8513 8470 8528
mp 8404 8529 2087
= 127 8470
= 142 1
imp 8532 8511
spec 125 127 2087
spec 8533 8470 8534
= 1 8415
spec 3 127 2087
refl 8470
law 8538
subst 8536 8470 127 8537 8539
mp 8531 8535 8540
mp 8503 8530 8541
mp 8447 8499 8542
mp 8419 8443 8543
mp 8411 8412 8544
mp 1216 8407 8545
intro 8546
= 6490 142
imp 8548 89
all 8549
imp 8550 89
= 8400 1304
imp 8552 89
all 8553
imp 8554 89
= 8459 4881
imp 8556 89
all 8557
imp 8558 89
+ 4881 1
= 8560 5
imp 8561 89
all 8562
imp 8563 89
imp 8564 8463
imp 8559 8565
spec 8526 1339 8527
spec 8566 127 8567
= 1691 1339
= 2916 1
imp 8570 8463
spec 125 1691 2087
spec 8571 1339 8572
= 1 1304
refl 1339
law 8575
subst 8574 1339 1691 2087 8576
mp 8569 8573 8577
mp 8555 8568 8578
= 6277 142
imp 8580 89
all 8581
imp 8582 89
= 6490 4174
imp 8584 89
all 8585
imp 8586 89
= 8560 1832
imp 8588 89
all 8589
imp 8590 89
+ 1832 1
= 8592 5
imp 8593 89
all 8594
imp 8595 89
imp 8596 8564
imp 8591 8597
+ 7529 1
= 8599 17
imp 8600 89
all 8601
imp 8602 89
= 8599 5
imp 8604 89
all 8605
imp 8606 89
imp 123 8607
imp 8603 8608
all 8609
spec 140 1339 2087
spec 8610 1337 8611
spec 8598 127 8612
= 3601 255
imp 8614 89
all 8615
imp 8616 89
= 3613 500
imp 8618 89
all 8619
imp 8620 89
= 8560 4191
imp 8622 89
all 8623
imp 8624 89
imp 123 8625
imp 8621 8626
= 8151 391
imp 8628 89
all 8629
imp 8630 89
+ 7698 1
= 8632 6061
imp 8633 89
all 8634
imp 8635 89
imp 123 8636
imp 8631 8637
all 8638
= 8206 127
imp 8640 89
all 8641
imp 8642 89
+ 7871 1
= 8644 163
imp 8645 89
all 8646
imp 8647 89
imp 123 8648
imp 8643 8649
all 8650
all 8651
spec 172 142 2087
spec 8652 142 8653
spec 8639 1 8654
spec 8627 5 8655
spec 107 142 2087
mp 8617 8656 8657
imp 735 727
spec 221 5 2087
spec 8659 1 8660
mp 215 8661 2087
mp 219 8658 8662
mp 8587 8613 8663
= 1337 127
= 4174 1
imp 8666 8596
spec 125 1337 2087
spec 8667 127 8668
mp 8665 8669 2087
mp 8583 8664 8670
mp 8551 8579 8671
mp 8404 8547 8672
mp 8399 2087 8673
intro 8674
= 4192 142
imp 8676 89
all 8677
imp 8678 89
spec 8677 1 2087
= 6042 2916
+ 1 4191
= 8682 3918
= 4191 142
imp 8683 8684
+ 1 7698
= 8686 13
= 7698 5
imp 8687 8688
all 8689
spec 46 1306 2087
spec 8690 127 8691
spec 8685 142 8692
= 7194 1
+ 1832 4191
= 8695 1
* 500 150
= 8697 1
= 8697 4192
refl 4187
law 8700
subst 8699 25 5 2087 8701
subst 8698 1304 2916 2087 8702
= 1 8697
* 500 128
+ 1832 4192
= 8705 8706
* 391 8
+ 6061 4739
= 8708 8709
all 8710
spec 74 255 2087
spec 8711 17 8712
spec 8707 1 8713
subst 8704 4187 4188 8714 8701
subst 8696 4187 2916 8703 8715
= 7194 8682
= 1 1832
refl 4174
law 8719
subst 8718 4174 142 2087 8720
refl 6042
law 8722
subst 8717 142 4174 8721 8723
subst 8694 4188 2916 8716 8724
mp 8681 8693 8725
mp 8396 8680 8726
intro 8727
mp 8679 2087 8728
intro 8729
gen 8730
mp 122 2087 8731
intro 8732
dne 8733
mp 8399 2087 8734
intro 8735
mp 215 8675 8736
intro 8737
dne 8738
mp 8399 2087 8739
intro 8740
gen 8741
mp 4159 2087 8742
intro 8743
dne 8744
mp 4842 2087 8745
intro 8746
gen 8747
mp 704 2087 8748
intro 8749
dne 8750
intro 8751
intro 8752
gen 8753
gen 8754
gen 8755
mp 1286 8395 8756
intro 8757
mp 1261 2087 2087
intro 8759
intro 8760
mp 1263 2087 8761
intro 8762
dne 8763
mp 731 2087 2087
intro 8765
intro 8766
mp 1260 8764 8767
intro 8768
dne 8769
mp 731 2087 8770
mp 1263 2087 7245
intro 8772
dne 8773
mp 399 2087 8774
imp 606 399
imp 602 8776
all 8777
imp 8778 89
imp 4901 8779
imp 8780 89
imp 8781 89
imp 4119 8782
mp 8781 2087 2087
intro 8784
intro 8785
mp 8783 2087 8786
intro 8787
dne 8788
mp 8778 2087 2087
intro 8790
intro 8791
mp 8780 8789 8792
intro 8793
dne 8794
spec 8777 1 8795
mp 606 8796 2087
mp 399 8797 2087
intro 8798
intro 8799
gen 8800
mp 1267 8775 8801
intro 8802
mp 1270 8771 8803
intro 8804
intro 8805
gen 8806
gen 8807
gen 8808
mp 1277 8758 8809
intro 8810
imp 1230 89
all 8812
imp 8813 89
imp 6269 89
all 8815
imp 8816 89
spec 8815 1 2087
imp 1406 6269
imp 1447 6301
all 8820
imp 6395 6328
all 8822
all 8823
spec 1234 127 2087
spec 8824 17 8825
spec 8821 5 8826
spec 8819 1 8827
mp 1206 8828 2087
mp 1230 8818 8829
intro 8830
mp 8817 2087 8831
intro 8832
gen 8833
mp 1208 2087 8834
intro 8835
dne 8836
mp 8814 2087 8837
intro 8838
gen 8839
mp 1211 6974 8840
intro 8841
dne 8842
mp 1253 2087 8843
intro 8844
= 5 5
imp 206 8846
+ 59 17
= 8848 17
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
imp 201 8853
imp 8854 89
imp 692 8855
imp 8856 89
imp 8847 8857
imp 8858 89
spec 1251 5 2087
intro 3555
mp 8847 2087 8861
mp 8856 8862 7043
intro 8863
mp 8859 8860 8864
intro 8865
mp 1253 2087 8866
intro 8867
mp 207 8845 8868
intro 8869
dne 8870
gen 8871
gen 8872
mp 1255 8811 8873
intro 8874
mp 1218 2087 7080
mp 819 2087 7071
spec 1221 5 2087
mp 1205 2087 6410
intro 8879
dne 8880
mp 1203 8878 8881
intro 8882
mp 1223 8877 8883
intro 8884
intro 8885
mp 1227 8876 8886
intro 8887
intro 8888
gen 8889
gen 8890
gen 8891
gen 8892
mp 1235 8875 8893
intro 8894
spec 746 1 2087
mp 692 8896 2087
imp 6177 89
all 8898
imp 8899 89
imp 6190 89
all 8901
imp 8902 89
subst 1237 5 208 2087 3555
= 7 183
imp 8905 89
all 8906
imp 8907 89
+ 6769 5
= 8909 142
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
imp 8908 8914
imp 8915 89
imp 8916 89
all 8917
spec 487 1 2087
spec 486 17 8919
+ 2428 1
= 8921 255
imp 8922 89
imp 5797 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
= 7 256
imp 8932 89
all 8933
imp 8934 89
+ 261 1
= 8936 500
imp 8937 89
imp 8935 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
spec 8944 1 2087
imp 280 8911
imp 8948 89
spec 8926 5 2087
mp 280 2087 2087
mp 8910 8951 2087
intro 8952
mp 8949 8950 8953
intro 8954
mp 8928 8947 8955
intro 8956
mp 8946 2087 8957
intro 8958
gen 8959
mp 8912 2087 8960
intro 8961
dne 8962
intro 8963
mp 8913 2087 2087
intro 8965
intro 8966
mp 8915 2087 8967
intro 8968
dne 8969
mp 8913 8964 8970
intro 8971
mp 8908 2087 2087
intro 8973
intro 8974
mp 8915 2087 8975
intro 8976
dne 8977
mp 8908 8972 8978
intro 8979
mp 8916 8980 2087
mp 8931 2087 8981
intro 8982
gen 8983
mp 8918 8920 8984
intro 8985
dne 8986
subst 8903 208 5 8904 8987
mp 8900 2087 8988
intro 8989
gen 8990
mp 211 8897 8991
intro 8992
dne 8993
intro 8994
gen 8995
gen 8996
mp 1215 8895 8997
intro 8998
mp 102 2087 5431
spec 92 1 2087
mp 92 2087 9001
intro 2087
intro 9003
gen 9004
mp 1194 9002 9005
intro 9006
mp 1197 9000 9007
intro 9008
gen 9009
mp 1201 8999 9010
intro 9011
spec 229 1 2087
spec 228 0 9013
mp 1189 9014 2087
mp 112 9015 6968
intro 9016
gen 9017
mp 1191 9012 9018
intro 9019
imp 2168 1167
imp 7193 9021
spec 1175 1 2087
spec 1174 127 9023
spec 9022 17 9024
mp 606 9025 2087
mp 1364 9026 2087
mp 399 4137 9027
mp 731 9028 2087
intro 9029
intro 9030
gen 9031
intro 9032
intro 9033
gen 9034
gen 9035
gen 9036
mp 1186 9020 9037
intro 9038
= 5608 17
spec 8397 59 2087
* 255 69
= 9042 1
* 4174 5
= 9044 1
= 9044 64
refl 5359
law 9047
subst 9046 1337 127 2087 9048
subst 9045 701 17 2087 9049
= 1 9044
* 255 70
= 5314 9052
* 4191 1
* 500 59
= 9054 9055
all 9056
spec 86 142 2087
spec 9057 5 9058
spec 9053 1 9059
subst 9051 5359 5608 9060 9048
subst 9043 5359 17 9050 9061
mp 9040 9041 9062
intro 9063
mp 8399 2087 9064
intro 9065
gen 9066
mp 704 2087 9067
intro 9068
dne 9069
mp 4842 2087 9070
intro 9071
gen 9072
mp 704 2087 9073
intro 9074
dne 9075
intro 9076
intro 9077
gen 9078
gen 9079
gen 9080
mp 1176 9039 9081
intro 9082
+ 523 1
= 9084 1125
imp 9085 89
all 9086
imp 9087 89
+ 1130 253
= 17 9089
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
imp 9088 9094
imp 9095 89
imp 9096 89
imp 1122 9097
imp 9098 89
imp 9099 89
imp 386 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
= 254 3355
imp 9109 89
all 9110
imp 9111 89
+ 3360 142
= 17 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
imp 9112 9118
imp 9119 89
imp 9120 89
imp 4412 9121
imp 9122 89
imp 9123 89
imp 386 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 4423 119
imp 9132 9133
= 254 3449
imp 9135 89
all 9136
imp 9137 89
+ 3454 142
= 17 9139
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 9138 9144
imp 9145 89
imp 9146 89
imp 4450 9147
imp 9148 89
imp 9149 89
imp 386 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 4461 119
imp 9158 9159
all 9160
imp 4475 587
imp 9162 89
imp 9163 89
imp 386 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9172 119
imp 4486 9173
all 9174
all 9175
spec 654 127 2087
spec 9176 183 9177
spec 9161 1 9178
spec 9134 6 9179
mp 1150 9180 2087
imp 4412 4657
imp 9182 89
imp 9183 89
imp 386 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
imp 4425 9192
imp 4774 9193
imp 505 2781
all 9195
all 9196
imp 9197 1093
imp 9198 89
imp 9199 89
imp 386 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 403 9208
imp 2795 9209
all 9210
spec 1108 127 2087
spec 9211 17 9212
spec 9194 5 9213
mp 649 9214 2087
mp 609 9215 2087
mp 9108 9181 9216
intro 9217
mp 1152 2087 9218
spec 9134 5 9179
mp 1150 9220 2087
imp 4427 4423
imp 4774 9222
imp 9197 539
imp 9224 89
imp 9225 89
imp 386 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 423 9234
imp 2795 9235
all 9236
spec 1077 127 2087
spec 9237 17 9238
spec 9223 5 9239
mp 649 9240 2087
mp 611 9241 2087
mp 4395 9221 9242
intro 9243
mp 1154 9219 9244
intro 9245
intro 9246
intro 9247
gen 9248
gen 9249
gen 9250
gen 9251
mp 1163 9083 9252
intro 9253
imp 550 89
all 9255
imp 9256 89
imp 1112 9257
all 9258
imp 468 89
all 9260
imp 9261 89
ind 1112
spec 9260 0 2087
spec 683 1 2087
mp 683 9264 9265
intro 9266
mp 9262 9263 9267
imp 1150 89
all 9269
imp 9270 89
spec 9269 1 2087
imp 611 1150
imp 598 9273
imp 505 2134
all 9275
all 9276
imp 9277 539
imp 9278 89
imp 9279 89
imp 386 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 663 9288
imp 2148 9289
all 9290
spec 1077 17 2087
spec 9291 5 9292
spec 9274 1 9293
mp 1070 9294 2087
mp 1073 9295 2087
mp 550 9272 9296
intro 9297
mp 9271 2087 9298
intro 9299
spec 9269 208 2087
= 1080 1125
imp 9302 89
all 9303
imp 9304 89
+ 1130 276
= 17 9306
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 9305 9311
imp 9312 89
imp 9313 89
imp 1122 9314
imp 9315 89
imp 9316 89
imp 386 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 609 9325
imp 598 9326
imp 9277 1093
imp 9328 89
imp 9329 89
imp 386 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 661 9338
imp 2148 9339
all 9340
spec 1108 17 2087
spec 9341 5 9342
spec 9327 1 9343
mp 1070 9344 2087
mp 1072 9345 2087
mp 1104 9301 9346
intro 9347
mp 9271 2087 9348
intro 9349
mp 1073 9300 9350
intro 9351
dne 9352
mp 9271 2087 9353
intro 9354
gen 9355
mp 1111 2087 9356
intro 9357
dne 9358
intro 9359
gen 9360
mp 9259 9268 9361
gen 9362
mp 1114 9254 9363
intro 9364
+ 1123 1
= 9366 3355
imp 9367 89
all 9368
imp 9369 89
+ 3360 256
= 17 9371
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
imp 9370 9376
imp 9377 89
imp 9378 89
imp 4412 9379
imp 9380 89
imp 9381 89
imp 386 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
= 7 781
imp 9391 89
all 9392
imp 9393 89
* 1 781
+ 9395 5
= 500 9396
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
imp 9394 9401
imp 9402 89
imp 9403 322
imp 3349 9404
all 9405
all 9406
imp 9407 89
imp 9378 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
all 9414
imp 903 322
imp 3443 9416
all 9417
all 9418
imp 9419 89
imp 3462 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
= 555 991
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
imp 989 9433
imp 9434 89
imp 9435 322
imp 983 9436
all 9437
all 9438
imp 9439 89
imp 979 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
all 9448
all 9449
spec 1014 5 2087
spec 9450 1 9451
spec 1012 276 9452
spec 9428 183 9453
+ 3353 1
= 9455 3449
imp 9456 89
all 9457
imp 9458 89
+ 3454 501
= 17 9460
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
imp 9459 9465
imp 9466 89
imp 9467 89
imp 4450 9468
imp 9469 89
imp 9470 89
imp 386 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
s 1892
= 184 9480
imp 9481 89
all 9482
imp 9483 89
imp 9484 3408
all 9485
all 9486
+ 3447 1
s 3248
* 9489 5
s 9490
= 9488 9491
imp 9492 89
all 9493
imp 9494 89
* 1 9491
+ 9496 1115
= 17 9497
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 9495 9502
imp 9503 89
imp 9504 89
imp 9487 9505
imp 9506 89
imp 9507 89
imp 386 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 510 4878
all 9517
imp 9518 9378
imp 9518 89
= 1910 3355
imp 9521 89
all 9522
imp 9523 89
+ 3360 255
= 17 9525
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 9524 9530
imp 9531 89
imp 9520 9532
imp 9533 89
imp 9519 9534
imp 9535 89
= 127 379
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 377 9541
imp 9542 89
= 255 315
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 313 9548
imp 9549 89
= 255 414
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
imp 412 9555
imp 9556 89
imp 2774 9557
= 255 428
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 427 9563
imp 9564 89
imp 2776 9565
imp 9566 89
imp 9558 9567
imp 9568 89
imp 9550 9569
imp 3443 9570
all 9571
all 9572
= 127 9460
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
imp 9459 9578
imp 9579 89
imp 9580 89
imp 9573 9581
imp 9582 89
imp 9583 89
imp 9543 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
spec 9514 5 2087
spec 9587 1 2087
s 2535
= 371 9592
imp 9593 89
all 9594
imp 9595 89
* 1 9592
+ 9597 0
= 142 9598
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 9596 9603
imp 9604 89
= 371 501
imp 9606 89
all 9607
imp 9608 89
= 371 1115
imp 9610 89
all 9611
imp 9612 89
* 51 142
s 9614
= 7 9615
imp 9616 89
all 9617
imp 9618 89
* 1 9615
+ 9620 5
= 255 9621
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 9619 9626
imp 9627 89
s 2533
= 7 9629
imp 9630 89
all 9631
imp 9632 89
* 1 9629
+ 9634 5
= 127 9635
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
imp 9633 9640
imp 9641 89
imp 9628 9642
imp 9613 9643
spec 9406 0 2087
spec 9644 0 9645
spec 475 255 2087
mp 9609 9646 9647
mp 9605 9648 2087
mp 386 2087 9649
= 5 391
imp 9651 89
* 406 255
s 9653
= 405 9654
imp 9655 89
all 9656
imp 9657 89
* 1 9654
+ 9659 6
= 500 9660
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
imp 9658 9665
imp 9666 89
+ 406 1
= 9668 3248
imp 9669 89
all 9670
imp 9671 89
= 1080 3439
imp 9673 89
all 9674
imp 9675 89
* 1079 500
s 9677
= 7 9678
imp 9679 89
all 9680
imp 9681 89
* 1 9678
+ 9683 5
= 391 9684
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 9682 9689
imp 9690 89
* 1079 142
s 9692
= 7 9693
imp 9694 89
all 9695
imp 9696 89
* 1 9693
+ 9698 5
= 255 9699
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
imp 9697 9704
imp 9705 89
imp 9691 9706
imp 9676 9707
imp 998 9403
imp 9484 9709
all 9710
spec 9711 6 2087
spec 9708 208 9712
= 1080 6
imp 9714 89
all 9715
imp 9716 89
imp 5813 9717
spec 190 6 2087
spec 9718 391 9719
mp 2260 9720 2087
mp 9672 9713 9721
imp 2127 9667
= 7 9654
imp 9724 89
all 9725
imp 9726 89
+ 9659 5
= 500 9728
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
imp 9727 9733
imp 9734 89
imp 2129 9735
imp 9736 89
imp 9723 9737
* 276 500
s 9739
= 7 9740
imp 9741 89
all 9742
imp 9743 89
* 1 9740
+ 9745 5
= 391 9746
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
imp 9744 9751
imp 9752 89
imp 2772 607
all 9754
= 405 9678
imp 9756 89
all 9757
imp 9758 89
+ 9683 6
= 391 9760
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
imp 9759 9765
imp 9766 89
imp 9755 9767
imp 9755 89
imp 9769 9691
imp 9770 89
imp 9768 9771
imp 9772 89
imp 9753 9773
imp 6553 9774
= 184 1892
imp 9776 89
all 9777
imp 9778 89
* 406 391
s 9780
= 405 9781
imp 9782 89
all 9783
imp 9784 89
* 1 9781
+ 9786 6
= 506 9787
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9785 9792
imp 9793 89
imp 3401 9794
= 7 9781
imp 9796 89
all 9797
imp 9798 89
+ 9786 5
= 506 9800
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
imp 9799 9805
imp 9806 89
imp 3403 9807
imp 9808 89
imp 9795 9809
imp 9810 89
imp 998 9811
imp 9779 9812
all 9813
spec 9814 5 2087
spec 9775 1 9815
mp 2260 9816 2087
all 9711
s 1970
= 184 9819
imp 9820 89
all 9821
imp 9822 89
imp 9823 1031
all 9824
all 9825
= 444 3439
imp 9827 89
all 9828
imp 9829 89
imp 363 9753
imp 9830 9831
imp 9826 9832
s 2043
= 184 9834
imp 9835 89
all 9836
imp 9837 89
* 183 555
s 9839
= 7 9840
imp 9841 89
all 9842
imp 9843 89
* 1 9840
+ 9845 5
= 1892 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9844 9851
imp 9852 89
imp 9853 998
imp 9838 9854
all 9855
all 9856
imp 9403 998
imp 9484 9858
imp 9857 9859
all 9860
* 183 1892
s 9862
= 7 9863
imp 9864 89
all 9865
imp 9866 89
* 1 9863
+ 9868 5
= 1970 9869
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
imp 9867 9874
imp 9875 89
imp 9876 1030
imp 888 9877
all 9878
all 9879
imp 903 1030
imp 1038 9881
imp 9880 9882
all 9883
all 9884
* 183 1970
s 9886
= 7 9887
imp 9888 89
all 9889
imp 9890 89
* 1 9887
+ 9892 5
= 2043 9893
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
imp 9891 9898
imp 9899 89
= 1892 896
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
imp 894 9905
imp 9906 89
imp 9900 9907
imp 888 9908
all 9909
all 9910
= 506 944
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 942 9916
imp 9917 89
imp 9918 9853
imp 1038 9919
imp 9911 9920
all 9921
all 9922
all 9923
* 183 2043
s 9925
= 7 9926
imp 9927 89
all 9928
imp 9929 89
* 1 9926
+ 9931 5
= 3487 9932
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
imp 9930 9937
imp 9938 89
imp 9939 903
imp 888 9940
all 9941
all 9942
imp 1045 9876
imp 1038 9944
imp 9943 9945
all 9946
all 9947
all 9948
all 9949
v n14
= 9951 1023
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
imp 1021 9956
imp 9957 89
imp 9958 903
imp 888 9959
all 9960
all 9961
= 2043 896
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
imp 894 9967
imp 9968 89
imp 1045 9969
imp 1038 9970
imp 9962 9971
all 9972
all 9973
all 9974
all 9975
all 9976
spec 1054 255 2087
spec 9977 142 9978
spec 9950 127 9979
spec 9924 17 9980
spec 9885 1115 9981
spec 9861 5 9982
spec 9833 1 9983
mp 9818 9984 2087
mp 3349 9985 2087
mp 322 9986 2087
mp 9403 9817 9987
mp 9723 2087 2087
intro 9989
intro 9990
mp 9738 9988 9991
intro 9992
dne 9993
mp 2127 9994 2087
mp 9667 9722 9995
intro 9996
mp 2128 2087 9997
spec 9708 1 9712
mp 9672 9999 9721
mp 9736 2087 2087
intro 10001
intro 10002
mp 9738 9988 10003
intro 10004
dne 10005
mp 2129 10006 2087
mp 9735 10000 10007
intro 10008
mp 2130 9998 10009
intro 10010
intro 10011
= 25 506
imp 10013 89
all 10014
imp 10015 89
imp 1450 5813
imp 136 10017
spec 225 5 2087
spec 10018 391 10019
= 444 6
imp 10021 89
all 10022
imp 10023 89
imp 10024 136
spec 715 5 2087
spec 10025 391 10026
mp 3349 10027 2087
mp 10016 10020 10028
mp 9652 10029 2087
mp 2260 10012 10030
mp 2133 2087 10031
intro 10032
imp 2772 1177
all 10034
* 404 142
s 10036
= 9668 10037
imp 10038 89
all 10039
imp 10040 89
* 1 10037
+ 10042 183
= 255 10043
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 10041 10048
imp 10049 89
imp 10035 10050
imp 10035 89
= 184 10037
imp 10053 89
all 10054
imp 10055 89
+ 10042 17
= 255 10057
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 10056 10062
imp 10063 89
imp 10052 10064
imp 10065 89
imp 10051 10066
imp 10067 89
subst 1237 5 391 2087 3555
imp 2125 400
imp 2772 10070
all 10071
s 3439
* 10073 142
s 10074
= 405 10075
imp 10076 89
all 10077
imp 10078 89
* 1 10075
+ 10080 6
= 255 10081
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 10079 10086
imp 10087 89
imp 10072 10088
imp 10072 89
= 7 10075
imp 10091 89
all 10092
imp 10093 89
+ 10080 5
= 255 10095
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 10094 10100
imp 10101 89
imp 10090 10102
imp 10103 89
imp 10089 10104
imp 10105 89
* 3248 127
s 10107
= 7 10108
imp 10109 89
all 10110
imp 10111 89
* 1 10108
+ 10113 5
= 142 10114
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
imp 10112 10119
imp 10120 89
= 6840 10108
imp 10122 89
all 10123
imp 10124 89
+ 10113 391
= 142 10126
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
imp 10125 10131
imp 10132 89
+ 3248 1
* 3439 142
s 10135
= 10134 10136
imp 10137 89
all 10138
imp 10139 89
* 1 10136
+ 10141 506
= 255 10142
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
imp 10140 10147
imp 10148 89
= 7 10136
imp 10150 89
all 10151
imp 10152 89
+ 10141 5
= 255 10154
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
imp 10153 10159
imp 10160 89
imp 10161 6871
imp 10149 10162
* 9480 255
s 10164
= 184 10165
imp 10166 89
all 10167
imp 10168 89
* 1 10165
+ 10170 17
= 500 10171
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
imp 10169 10176
imp 10177 89
= 7 10165
imp 10179 89
all 10180
imp 10181 89
+ 10170 5
= 500 10183
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
imp 10182 10188
imp 10189 89
imp 10190 119
imp 10178 10191
all 10192
= 184 9740
imp 10194 89
all 10195
imp 10196 89
+ 9745 17
= 391 10198
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
imp 10197 10203
imp 10204 89
imp 9753 119
imp 10205 10206
all 10207
all 10208
= 506 344
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 342 10214
imp 10215 89
= 506 356
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 355 10221
imp 10222 89
imp 10223 119
imp 10216 10224
all 10225
all 10226
all 10227
spec 369 127 2087
spec 10228 17 10229
spec 10209 391 10230
spec 10193 500 10231
spec 10163 1 10232
* 3248 255
s 10234
= 6840 10235
imp 10236 89
all 10237
imp 10238 89
* 1 10235
+ 10240 391
= 500 10241
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
imp 10239 10246
imp 10247 89
= 10134 3248
imp 10249 89
all 10250
imp 10251 89
+ 3439 1
= 10253 3439
imp 10254 89
all 10255
imp 10256 89
* 3439 500
s 10258
= 7 10259
imp 10260 89
all 10261
imp 10262 89
* 1 10259
+ 10264 5
= 391 10265
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
imp 10263 10270
imp 10271 89
imp 10272 10161
imp 10257 10273
spec 9711 391 2087
spec 10274 500 10275
spec 107 1115 2087
mp 10252 10276 10277
mp 10248 10278 2087
mp 10133 10233 10279
= 184 821
imp 10281 89
all 10282
imp 10283 89
* 1 821
+ 10285 17
= 255 10286
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 10284 10291
imp 10292 89
subst 10293 5 391 2087 2087
mp 10121 10280 10294
subst 10106 500 1 10295 2087
subst 10068 391 5 10069 10296
mp 2133 2087 10297
intro 10298
mp 9652 10033 10299
intro 10300
dne 10301
intro 10302
intro 10303
gen 10304
gen 10305
mp 4412 2087 10306
mp 9378 10307 2087
intro 10308
mp 9381 9650 10309
intro 10310
mp 9384 9591 10311
intro 10312
mp 9589 9590 10313
intro 10314
intro 10315
mp 9519 2087 9003
mp 9518 2087 2087
intro 10318
dne 10319
intro 10320
mp 9533 10317 10321
intro 10322
mp 9536 10316 10323
intro 10324
mp 9407 2087 2087
intro 10326
intro 10327
mp 9409 2087 10328
intro 10329
dne 10330
mp 9407 10325 10331
intro 10332
mp 9378 2087 2087
intro 10334
intro 10335
mp 9409 2087 10336
intro 10337
dne 10338
mp 9378 10333 10339
intro 10340
mp 9410 10341 2087
mp 9516 2087 10342
intro 10343
gen 10344
mp 9412 2087 10345
intro 10346
dne 10347
mp 9479 2087 10348
intro 10349
gen 10350
mp 9415 9454 10351
intro 10352
dne 10353
intro 10354
mp 979 2087 2087
intro 10356
intro 10357
mp 1060 2087 10358
intro 10359
dne 10360
mp 979 10355 10361
intro 10362
mp 1058 2087 2087
intro 10364
intro 10365
mp 1060 2087 10366
intro 10367
dne 10368
mp 1058 10363 10369
intro 10370
mp 1061 2087 2087
intro 10372
intro 10373
mp 1063 2087 10374
intro 10375
dne 10376
mp 1061 10371 10377
intro 10378
mp 386 2087 2087
intro 10380
intro 10381
mp 1063 2087 10382
intro 10383
dne 10384
mp 386 10379 10385
intro 10386
mp 1064 10387 2087
mp 9390 2087 10388
intro 10389
gen 10390
mp 1066 2087 10391
intro 10392
dne 10393
mp 9108 2087 10394
intro 10395
gen 10396
mp 1069 2087 10397
intro 10398
dne 10399
intro 10400
intro 10401
gen 10402
gen 10403
gen 10404
mp 1109 9365 10405
intro 10406
imp 9532 89
imp 4412 10408
imp 10409 89
imp 10410 89
imp 386 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 9532 9408
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
all 10425
spec 9428 17 9453
= 6827 3449
imp 10428 89
all 10429
imp 10430 89
+ 3454 500
= 17 10432
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 10431 10437
imp 10438 89
imp 10439 89
imp 4450 10440
imp 10441 89
imp 10442 89
imp 386 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
= 6840 9491
imp 10452 89
all 10453
imp 10454 89
+ 9496 391
= 17 10456
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
imp 10455 10461
imp 10462 89
imp 10463 89
imp 9487 10464
imp 10465 89
imp 10466 89
imp 386 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
= 127 10432
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
imp 10431 10480
imp 10481 89
imp 10482 89
imp 9573 10483
imp 10484 89
imp 10485 89
imp 9543 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
spec 10473 5 2087
spec 10489 1 2087
mp 9532 10307 2087
intro 10494
mp 10410 9650 10495
intro 10496
mp 10413 10493 10497
intro 10498
mp 10491 10492 10499
intro 10500
intro 10501
mp 9519 2087 10321
mp 9533 10503 9003
intro 10504
mp 9536 10502 10505
intro 10506
mp 10420 2087 10328
intro 10508
dne 10509
mp 9407 10507 10510
intro 10511
mp 9532 2087 2087
intro 10513
intro 10514
mp 10420 2087 10515
intro 10516
dne 10517
mp 9532 10512 10518
intro 10519
mp 10421 10520 2087
mp 10475 2087 10521
intro 10522
gen 10523
mp 10423 2087 10524
intro 10525
dne 10526
mp 10451 2087 10527
intro 10528
gen 10529
mp 10426 10427 10530
intro 10531
dne 10532
intro 10533
mp 979 10534 10361
intro 10535
mp 1058 10536 10369
intro 10537
mp 1061 10538 10377
intro 10539
mp 386 10540 10385
intro 10541
mp 1064 10542 2087
mp 10419 2087 10543
intro 10544
gen 10545
mp 1066 2087 10546
intro 10547
dne 10548
mp 4395 2087 10549
intro 10550
gen 10551
mp 1069 2087 10552
intro 10553
dne 10554
intro 10555
intro 10556
gen 10557
gen 10558
gen 10559
mp 1078 10407 10560
intro 10561
* 276 391
s 10563
= 7 10564
imp 10565 89
all 10566
imp 10567 89
* 1 10564
+ 10569 5
= 506 10570
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
imp 10568 10575
imp 10576 89
imp 10577 89
all 10578
imp 1030 89
all 10580
imp 10581 89
= 1892 315
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 313 10587
imp 10588 89
imp 10589 89
all 10590
imp 10591 89
all 10592
spec 498 500 2087
spec 10593 255 10594
spec 10582 5 10595
= 184 10564
imp 10597 89
all 10598
imp 10599 89
+ 10569 17
= 506 10601
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
imp 10600 10606
imp 10607 89
* 253 506
s 10609
= 7 10610
imp 10611 89
all 10612
imp 10613 89
* 1 10610
+ 10615 5
= 555 10616
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
imp 10614 10621
imp 10622 89
= 184 784
imp 10624 89
all 10625
imp 10626 89
* 1 784
+ 10628 17
= 500 10629
imp 10630 89
all 10631
imp 10632 89
imp 10633 89
imp 10627 10634
imp 10635 89
= 7 784
imp 10637 89
all 10638
imp 10639 89
+ 10628 5
= 500 10641
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
imp 10640 10646
imp 10647 89
* 253 500
s 10649
= 184 10650
imp 10651 89
all 10652
imp 10653 89
* 1 10650
+ 10655 17
= 391 10656
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
imp 10654 10661
imp 10662 89
= 7 10650
imp 10664 89
all 10665
imp 10666 89
+ 10655 5
= 391 10668
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
imp 10667 10673
imp 10674 89
imp 10675 119
imp 10663 10676
s 2345
= 184 10678
imp 10679 89
all 10680
imp 10681 89
* 1 10678
+ 10683 17
= 506 10684
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 10682 10689
imp 10690 89
= 7 10678
imp 10692 89
all 10693
imp 10694 89
+ 10683 5
= 506 10696
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 10695 10701
imp 10702 89
imp 10703 119
imp 10691 10704
all 10705
* 276 506
s 10707
= 184 10708
imp 10709 89
all 10710
imp 10711 89
* 1 10708
+ 10713 17
= 555 10714
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
imp 10712 10719
imp 10720 89
= 7 10708
imp 10722 89
all 10723
imp 10724 89
+ 10713 5
= 555 10726
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
imp 10725 10731
imp 10732 89
imp 10733 119
imp 10721 10734
all 10735
all 10736
= 1892 344
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
imp 342 10742
imp 10743 89
= 1892 356
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
imp 355 10749
imp 10750 89
imp 10751 119
imp 10744 10752
all 10753
all 10754
all 10755
spec 369 255 2087
spec 10756 142 10757
spec 10737 17 10758
spec 10706 1 10759
spec 10677 5 10760
= 444 142
imp 10762 89
all 10763
imp 10764 89
= 254 255
imp 10766 89
all 10767
imp 10768 89
imp 10623 10675
imp 10769 10770
imp 983 9854
all 10772
spec 10773 17 2087
spec 10771 1 10774
mp 10765 10775 2087
mp 10577 10776 2087
mp 10648 10761 10777
mp 10636 10778 2087
subst 10623 1 5 10779 2087
mp 10608 2087 10780
intro 10781
gen 10782
mp 10579 10596 10783
intro 10784
dne 10785
intro 10786
intro 10787
intro 10788
gen 10789
gen 10790
gen 10791
gen 10792
gen 10793
gen 10794
gen 10795
mp 1055 10562 10796
intro 10797
imp 772 731
imp 692 10799
all 10800
+ 255 17
+ 10802 1
= 10803 5
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
imp 10801 10808
imp 10809 89
imp 10810 89
imp 692 10811
imp 10812 89
imp 10813 89
all 10814
+ 2724 1
= 10816 5
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
imp 734 10821
imp 10822 89
imp 10823 89
imp 692 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
spec 744 128 2087
spec 10829 5 10830
imp 1030 322
imp 554 10832
all 10833
all 10834
imp 10835 89
imp 637 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 998 951
imp 983 10845
all 10846
all 10847
imp 10848 89
all 10849
= 8 255
imp 10851 89
all 10852
imp 10853 89
imp 10854 731
imp 692 10855
all 10856
imp 1030 951
imp 554 10858
all 10859
all 10860
imp 10861 89
all 10862
imp 10863 89
imp 6741 10864
imp 10857 10865
imp 692 10866
= 8151 5
imp 10868 89
all 10869
imp 10870 89
imp 9853 951
imp 888 10872
all 10873
all 10874
imp 10875 89
all 10876
imp 10877 89
imp 10871 10878
imp 734 10879
imp 692 10880
all 10881
= 8206 5
imp 10883 89
all 10884
imp 10885 89
= 1970 896
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
imp 894 10891
imp 10892 89
imp 10893 951
imp 888 10894
all 10895
all 10896
imp 10897 89
all 10898
imp 10899 89
imp 10886 10900
imp 734 10901
imp 692 10902
all 10903
all 10904
spec 964 142 2087
spec 10905 127 10906
spec 10882 17 10907
spec 10867 1 10908
mp 692 10909 2087
mp 10801 10910 2087
= 3601 10802
imp 10912 89
all 10913
imp 10914 89
= 3613 2724
imp 10916 89
all 10917
imp 10918 89
imp 10820 6741
imp 10919 10920
= 8151 17
imp 10922 89
all 10923
imp 10924 89
imp 123 10871
imp 10925 10926
all 10927
spec 140 142 2087
spec 10928 3674 10929
spec 10921 1 10930
= 3674 3674
spec 10913 5 2087
refl 3674
law 10934
mp 10932 10933 10935
intro 10936
mp 10915 10931 10937
mp 10807 10938 2087
mp 8511 10911 10939
= 1910 2265
imp 10941 89
all 10942
imp 10943 89
+ 2270 255
= 17 10945
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
imp 10944 10950
imp 10951 89
imp 9853 322
imp 2260 10953
all 10954
all 10955
imp 10956 89
imp 10952 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
* 256 127
s 10966
= 254 10967
imp 10968 89
all 10969
imp 10970 89
* 1 10967
+ 10972 142
= 5 10973
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
imp 10971 10978
imp 10979 89
= 142 9396
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
imp 9394 10985
imp 10986 89
= 127 9396
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
imp 9394 10992
imp 10993 89
imp 10987 10994
imp 554 10995
all 10996
all 10997
imp 10998 89
imp 10980 10999
imp 11000 89
imp 11001 89
all 11002
imp 10854 399
imp 692 11004
all 11005
imp 6745 606
imp 692 11007
all 11008
* 501 142
s 11010
= 184 11011
imp 11012 89
all 11013
imp 11014 89
* 1 11011
+ 11016 17
= 5 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11015 11022
imp 11023 89
= 255 896
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
imp 894 11029
imp 11030 89
imp 11031 910
imp 2260 11032
all 11033
all 11034
imp 11035 89
imp 11024 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 727 11041
imp 11009 11042
imp 874 11043
imp 727 602
imp 692 11045
all 11046
= 5 10629
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
imp 10627 11052
imp 11053 89
= 500 991
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 989 11059
imp 11060 89
= 127 991
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
imp 989 11066
imp 11067 89
imp 11061 11068
imp 888 11069
all 11070
all 11071
imp 11072 89
imp 11054 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
imp 772 11078
imp 11047 11079
imp 768 11080
all 11081
spec 926 1 2087
spec 925 5 11083
spec 11082 127 11084
spec 11044 17 11085
mp 688 11086 2087
mp 11006 11087 2087
= 10816 17
imp 11089 89
all 11090
imp 11091 89
= 128 2724
imp 11093 89
all 11094
imp 11095 89
= 143 2727
imp 11097 89
all 11098
imp 11099 89
+ 2727 1
= 11101 5
imp 11102 89
all 11103
imp 11104 89
imp 11105 936
imp 11100 11106
imp 123 8511
imp 8438 11108
all 11109
spec 140 17 2087
spec 11110 10802 11111
spec 11107 5 11112
+ 17 255
= 11114 10802
spec 11094 255 2087
spec 2530 255 2531
mp 11115 11116 11117
intro 11118
mp 11096 11113 11119
mp 11092 11120 2087
mp 132 11088 11121
= 6827 3413
imp 11123 89
all 11124
imp 11125 89
+ 3418 500
= 17 11127
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 11126 11132
imp 11133 89
imp 9876 322
imp 3395 11135
all 11136
all 11137
imp 11138 89
imp 11134 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
spec 11145 1 2087
imp 1030 10994
imp 554 11149
all 11150
all 11151
imp 11152 89
imp 10980 11153
imp 11154 89
spec 10960 17 2087
mp 10980 2087 2087
= 255 9746
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
imp 9744 11162
imp 11163 89
= 142 9746
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
imp 9744 11169
imp 11170 89
imp 11164 11171
imp 6528 11172
= 255 991
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
imp 989 11178
imp 11179 89
imp 11061 11180
imp 3395 11181
all 11182
spec 11183 5 2087
spec 11173 1 11184
mp 554 11185 2087
* 276 555
s 11187
= 7 11188
imp 11189 89
all 11190
imp 11191 89
* 1 11188
+ 11193 5
= 1892 11194
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
imp 11192 11199
imp 11200 89
imp 11201 11164
imp 6528 11202
imp 9876 11061
imp 3395 11204
all 11205
spec 11206 5 2087
spec 11203 1 11207
mp 554 11208 2087
mp 1030 11209 2087
mp 10987 11186 11210
intro 11211
intro 11212
gen 11213
gen 11214
mp 11152 11157 11215
intro 11216
mp 11155 11156 11217
intro 11218
mp 10962 11148 11219
intro 11220
intro 11221
mp 10998 2087 2087
intro 11223
intro 11224
mp 11000 2087 11225
intro 11226
dne 11227
mp 10998 11222 11228
intro 11229
intro 11157
intro 11231
mp 11000 2087 11232
intro 11233
dne 11234
mp 10980 11230 11235
intro 11236
mp 11001 11237 2087
mp 11147 2087 11238
intro 11239
gen 11240
mp 11003 11122 11241
intro 11242
dne 11243
mp 10965 2087 11244
intro 11245
gen 11246
mp 10850 10940 11247
intro 11248
dne 11249
intro 11250
mp 10807 2087 2087
intro 11252
intro 11253
mp 10809 2087 11254
intro 11255
dne 11256
mp 10807 11251 11257
intro 11258
mp 10801 2087 2087
intro 11260
intro 11261
mp 10809 2087 11262
intro 11263
dne 11264
mp 10801 11259 11265
intro 11266
mp 10810 2087 2087
intro 11268
intro 11269
mp 10812 2087 11270
intro 11271
dne 11272
mp 10810 11267 11273
intro 11274
mp 692 2087 2087
intro 11276
intro 11277
mp 10812 2087 11278
intro 11279
dne 11280
mp 692 11275 11281
intro 11282
mp 10813 11283 2087
mp 10844 2087 11284
intro 11285
gen 11286
mp 10815 10831 11287
intro 11288
dne 11289
gen 11290
gen 11291
gen 11292
gen 11293
mp 1015 10798 11294
intro 11295
imp 998 10994
imp 1492 11297
all 11298
all 11299
imp 11300 89
all 11301
imp 11302 89
imp 727 11303
all 11304
spec 11304 5 2087
mp 5678 11306 5704
intro 11307
= 184 253
imp 11309 89
all 11310
imp 11311 89
imp 11312 11297
all 11313
all 11314
imp 11315 89
all 11316
imp 11317 89
imp 819 11318
imp 11304 11319
all 11320
= 2 17
imp 11322 89
all 11323
imp 11324 89
imp 390 952
all 11326
all 11327
imp 11328 89
all 11329
imp 11330 89
imp 11325 11331
ind 11304
= 0 315
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
imp 313 11338
imp 11339 89
imp 9403 11340
imp 390 11341
all 11342
all 11343
spec 11329 0 2087
= 184 17
imp 11346 89
all 11347
imp 11348 89
spec 196 5 2087
= 444 0
imp 11351 89
all 11352
imp 11353 89
imp 112 5813
imp 11354 11355
= 254 17
imp 11357 89
all 11358
imp 11359 89
imp 123 6690
imp 11360 11361
all 11362
spec 140 6 2087
spec 11363 0 11364
spec 11356 5 11365
mp 390 11366 2087
spec 112 5 2087
mp 11325 11367 11368
mp 11349 11350 11369
intro 11370
dne 11371
intro 11372
intro 11373
gen 11374
gen 11375
mp 11344 11345 11376
intro 11377
intro 11378
mp 11332 11333 11379
mp 727 2087 2087
= 184 256
imp 11382 89
all 11383
imp 11384 89
imp 1030 910
imp 11385 11386
all 11387
all 11388
imp 11389 89
all 11390
imp 11391 89
imp 9753 89
all 11393
imp 998 89
all 11395
imp 11396 89
= 555 315
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
imp 313 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
all 11407
spec 498 255 2087
spec 11408 142 11409
spec 11397 5 11410
imp 9853 11068
imp 505 11412
all 11413
all 11414
imp 11415 89
all 11416
imp 11417 89
= 184 2489
imp 11419 89
all 11420
imp 11421 89
* 1 2489
+ 11423 17
= 5 11424
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
imp 11422 11429
imp 11430 89
imp 11180 11068
imp 983 11432
all 11433
all 11434
imp 11435 89
imp 11431 11436
imp 11437 89
imp 11438 89
all 11439
imp 10854 659
imp 692 11441
all 11442
* 256 500
s 11444
= 184 11445
imp 11446 89
all 11447
imp 11448 89
* 1 11445
+ 11450 17
= 5 11451
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
imp 11449 11456
imp 11457 89
= 500 1023
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
imp 1021 11463
imp 11464 89
= 127 1023
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 1021 11470
imp 11471 89
imp 11465 11472
imp 554 11473
all 11474
all 11475
imp 11476 89
imp 11458 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 10854 11482
imp 11443 11483
imp 5873 11484
imp 727 395
imp 692 11486
all 11487
= 5 10601
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
imp 10600 11493
imp 11494 89
= 391 9846
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
imp 9844 11500
imp 11501 89
= 127 9846
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
imp 9844 11507
imp 11508 89
imp 11502 11509
imp 888 11510
all 11511
all 11512
imp 11513 89
imp 11495 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 6745 11519
imp 11488 11520
imp 5902 11521
all 11522
= 506 896
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
imp 894 11528
imp 11529 89
imp 11530 910
imp 888 11531
all 11532
all 11533
imp 11534 89
imp 884 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 727 11540
imp 877 11541
imp 874 11542
all 11543
all 11544
spec 926 5 2087
spec 11545 127 11546
spec 11523 17 11547
spec 11485 1 11548
mp 768 11549 2087
= 8 391
imp 11551 89
all 11552
imp 11553 89
imp 11554 659
imp 692 11555
spec 11556 1 2087
mp 692 11557 2087
= 143 500
imp 11559 89
all 11560
imp 11561 89
imp 8511 123
imp 5784 11563
spec 140 1 2087
spec 139 127 11565
spec 11564 255 11566
mp 772 11567 2087
mp 11562 11568 2087
mp 6745 11558 11569
intro 11570
intro 11571
gen 11572
mp 775 11550 11573
= 8151 142
imp 11575 89
all 11576
imp 11577 89
imp 10886 123
imp 10016 11579
spec 139 500 11565
spec 11580 127 11581
* 253 391
s 11583
= 7 11584
imp 11585 89
all 11586
imp 11587 89
* 1 11584
+ 11589 5
= 506 11590
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 11588 11595
imp 11596 89
= 8 506
imp 11598 89
all 11599
imp 11600 89
imp 11597 11601
= 8 555
imp 11603 89
all 11604
imp 11605 89
imp 1030 11606
all 11607
= 8 1892
imp 11609 89
all 11610
imp 11611 89
imp 10589 11612
all 11613
all 11614
spec 931 500 2087
spec 11615 255 11616
spec 11608 17 11617
spec 11602 1 11618
mp 9753 11619 2087
mp 11554 11582 11620
mp 11578 11621 2087
mp 772 11574 11622
imp 9876 11472
imp 1119 11624
all 11625
all 11626
imp 11627 89
all 11628
imp 11629 89
spec 11628 1 2087
= 5 255
imp 11632 89
= 444 391
imp 11634 89
all 11635
imp 11636 89
= 500 10726
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
imp 10725 11642
imp 11643 89
= 142 10726
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
imp 10725 11649
imp 11650 89
imp 11644 11651
imp 11637 11652
= 255 9846
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 9844 11658
imp 11659 89
imp 11502 11660
imp 2260 11661
all 11662
spec 11663 5 2087
spec 11653 1 11664
mp 983 11665 2087
* 276 1892
s 11667
= 7 11668
imp 11669 89
all 11670
imp 11671 89
* 1 11668
+ 11673 5
= 1970 11674
imp 11675 89
all 11676
imp 11677 89
imp 11678 89
imp 11672 11679
imp 11680 89
imp 11681 11644
imp 11637 11682
imp 9900 11502
imp 2260 11684
all 11685
spec 11686 5 2087
spec 11683 1 11687
mp 983 11688 2087
mp 9853 11689 2087
mp 11180 11666 11690
intro 11691
spec 10018 255 10019
spec 10025 255 10026
mp 505 11694 2087
mp 5789 11693 11695
mp 11633 11696 2087
mp 983 11692 11697
mp 11068 2087 11698
intro 11699
* 6 506
s 11701
= 184 11702
imp 11703 89
all 11704
imp 11705 89
* 1 11702
+ 11707 17
= 142 11708
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
imp 11706 11713
imp 11714 89
subst 1237 5 255 2087 3555
* 501 555
s 11717
= 7 11718
imp 11719 89
all 11720
imp 11721 89
* 1 11718
+ 11723 5
= 1892 11724
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
imp 11722 11729
imp 11730 89
* 1115 506
s 11732
= 7 11733
imp 11734 89
all 11735
imp 11736 89
* 1 11733
+ 11738 5
= 142 11739
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
imp 11737 11744
imp 11745 89
= 254 11718
imp 11747 89
all 11748
imp 11749 89
+ 11723 142
= 1892 11751
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
imp 11750 11756
imp 11757 89
* 1115 1892
s 11759
= 1910 11760
imp 11761 89
all 11762
imp 11763 89
* 1 11760
+ 11765 255
= 1970 11766
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
imp 11764 11771
imp 11772 89
= 7 11760
imp 11774 89
all 11775
imp 11776 89
+ 11765 5
= 1970 11778
imp 11779 89
all 11780
imp 11781 89
imp 11782 89
imp 11777 11783
imp 11784 89
imp 11785 8532
imp 11773 11786
* 3248 1970
s 11788
= 184 11789
imp 11790 89
all 11791
imp 11792 89
* 1 11789
+ 11794 17
= 2043 11795
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
imp 11793 11800
imp 11801 89
= 7 11789
imp 11803 89
all 11804
imp 11805 89
+ 11794 5
= 2043 11807
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
imp 11806 11812
imp 11813 89
imp 11814 119
imp 11802 11815
all 11816
* 276 2043
s 11818
= 184 11819
imp 11820 89
all 11821
imp 11822 89
* 1 11819
+ 11824 17
= 3487 11825
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
imp 11823 11830
imp 11831 89
= 7 11819
imp 11833 89
all 11834
imp 11835 89
+ 11824 5
= 3487 11837
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
imp 11836 11842
imp 11843 89
imp 11844 119
imp 11832 11845
all 11846
all 11847
= 9951 344
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
imp 342 11853
imp 11854 89
= 9951 356
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
imp 355 11860
imp 11861 89
imp 11862 119
imp 11855 11863
all 11864
all 11865
all 11866
spec 369 555 2087
spec 11867 506 11868
spec 11848 255 11869
spec 11817 127 11870
spec 11787 1 11871
mp 11758 11872 2087
mp 11731 11873 2087
subst 11746 127 1 11874 2087
intro 11875
* 6 1892
s 11877
= 184 11878
imp 11879 89
all 11880
imp 11881 89
* 1 11878
+ 11883 17
= 1970 11884
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
imp 11882 11889
imp 11890 89
refl 255
law 11892
subst 6316 255 5 11716 11893
subst 11891 5 255 11894 2087
mp 11731 11876 11895
subst 11715 255 5 11716 11896
mp 11068 2087 11897
intro 11898
mp 11633 11700 11899
intro 11900
dne 11901
intro 11902
intro 11903
gen 11904
gen 11905
mp 11415 11631 11906
intro 11907
intro 11908
mp 11435 2087 2087
intro 11910
intro 11911
mp 11437 2087 11912
intro 11913
dne 11914
mp 11435 11909 11915
intro 11916
mp 11431 2087 2087
intro 11918
intro 11919
mp 11437 2087 11920
intro 11921
dne 11922
mp 11431 11917 11923
intro 11924
mp 11438 11925 2087
mp 11630 2087 11926
intro 11927
gen 11928
mp 11440 11623 11929
intro 11930
dne 11931
mp 11418 2087 11932
intro 11933
gen 11934
mp 11394 11411 11935
intro 11936
dne 11937
mp 11392 2087 11938
intro 11939
gen 11940
mp 11302 11381 11941
intro 11942
dne 11943
intro 11944
= 25 183
imp 11946 89
all 11947
imp 11948 89
imp 201 123
imp 11949 11950
spec 139 208 11565
spec 11951 17 11952
spec 117 1 2087
mp 117 11953 11954
mp 819 11955 2087
mp 727 11945 11956
intro 11957
intro 11958
gen 11959
mp 11321 11380 11960
mp 11305 11308 11961
intro 11962
intro 11963
intro 11964
gen 11965
gen 11966
gen 11967
gen 11968
mp 965 11296 11969
intro 11970
mp 319 2087 2087
intro 11972
intro 11973
mp 321 2087 11974
intro 11975
dne 11976
+ 5 314
= 11978 142
spec 5782 314 2087
* 5 338
+ 17 11981
= 11982 1
subst 6289 142 315 2087 6874
spec 2635 314 2636
subst 11983 315 142 11984 11985
mp 11979 11980 11986
intro 11987
mp 5784 2087 11988
intro 11989
gen 11990
mp 318 11977 11991
intro 11992
dne 11993
intro 11994
gen 11995
gen 11996
gen 11997
gen 11998
mp 932 11971 11999
intro 12000
s 6819
* 12002 1
* 2489 17
s 12004
= 12003 12005
imp 12006 89
all 12007
imp 12008 89
imp 1401 12009
all 12010
imp 12011 89
all 12012
imp 219 602
imp 692 12014
all 12015
* 6 500
s 12017
* 12018 1
* 9740 17
s 12020
= 12019 12021
imp 12022 89
all 12023
imp 12024 89
imp 819 12025
all 12026
imp 12027 89
all 12028
imp 12029 89
imp 12016 12030
imp 768 12031
spec 836 17 2087
spec 12032 5 12033
mp 874 12034 2087
mp 877 12035 2087
= 444 2489
imp 12037 89
all 12038
imp 12039 89
+ 11423 127
= 5 12041
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
imp 12040 12046
imp 12047 89
imp 998 11068
imp 983 12049
all 12050
all 12051
imp 12052 89
imp 12048 12053
imp 12054 89
imp 12055 89
all 12056
imp 12057 89
* 338 5
s 12059
* 337 255
+ 12061 17
* 12060 12062
+ 255 12063
= 12064 344
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
imp 342 12069
imp 12070 89
* 11445 127
s 12072
* 11444 391
+ 12074 142
* 12073 12075
+ 391 12076
= 12077 896
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
imp 894 12082
imp 12083 89
imp 903 12084
imp 888 12085
all 12086
all 12087
imp 12088 89
imp 12071 12089
imp 12090 89
s 323
* 308 142
+ 12093 5
* 12092 12094
+ 142 12095
spec 12056 12096 2087
= 25 337
imp 12098 89
all 12099
imp 12100 89
imp 136 10024
spec 190 5 2087
spec 12102 308 12103
= 143 337
imp 12105 89
all 12106
imp 12107 89
imp 8511 136
imp 6733 12109
= 143 17
imp 12111 89
all 12112
imp 12113 89
imp 123 936
imp 12114 12115
all 12116
spec 140 5 2087
spec 12117 127 12118
spec 12110 308 12119
mp 5698 12120 2087
+ 9614 1
= 12122 337
imp 12123 89
all 12124
imp 12125 89
= 143 9614
imp 12127 89
all 12128
imp 12129 89
* 51 255
= 3601 12131
imp 12132 89
all 12133
imp 12134 89
+ 12131 1
= 12136 5
imp 12137 89
all 12138
imp 12139 89
imp 12140 8511
imp 12135 12141
= 3613 17
imp 12143 89
all 12144
imp 12145 89
imp 123 6741
imp 12146 12147
all 12148
spec 140 127 2087
spec 12149 2535 12150
spec 12142 308 12151
= 127 2535
spec 8533 2535 8534
= 1 9614
spec 56 127 2087
refl 2535
law 12157
subst 12155 2535 127 12156 12158
mp 12153 12154 12159
mp 12130 12152 12160
= 143 142
imp 12162 89
all 12163
imp 12164 89
= 12136 261
imp 12166 89
all 12167
imp 12168 89
imp 8511 12169
imp 6686 12170
= 371 256
imp 12172 89
all 12173
imp 12174 89
+ 2533 1
= 12176 572
imp 12177 89
all 12178
imp 12179 89
imp 123 12180
imp 12175 12181
all 12182
= 12176 163
imp 12184 89
all 12185
imp 12186 89
imp 123 12187
imp 874 12188
all 12189
all 12190
spec 172 51 2087
spec 12191 183 12192
spec 12183 127 12193
spec 12171 127 12194
spec 475 17 2087
mp 6682 12195 12196
spec 107 127 2087
mp 12165 12197 12198
mp 12126 12161 12199
mp 12108 12121 12200
mp 12101 12104 12201
mp 342 2087 12202
* 1 12094
+ 12204 142
* 12205 309
+ 12206 5
= 12096 12207
spec 12066 12205 2087
s 851
* 12210 12062
+ 255 12211
* 1 12062
+ 12213 255
* 12214 338
+ 12215 17
= 12212 12216
* 2489 1
s 12218
* 2488 500
+ 12220 5
* 12219 12221
+ 500 12222
* 1 12221
+ 12224 500
* 12225 2489
+ 12226 5
= 12223 12227
all 12228
* 11445 1
s 12230
* 11444 17
+ 12232 5
* 12231 12233
+ 17 12234
* 1 12233
+ 12236 17
* 12237 11445
+ 12238 5
= 12235 12239
all 12240
all 12241
spec 849 308 2087
spec 12242 142 12243
spec 12229 5 12244
spec 12217 1 12245
mp 12208 12209 12246
intro 12247
mp 12068 12203 12248
intro 12249
mp 12071 2087 12250
* 890 1
= 12252 12076
imp 12253 89
all 12254
imp 12255 89
* 10564 1
= 12257 5
imp 12258 89
all 12259
imp 12260 89
+ 506 5
= 12262 10601
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
imp 10600 12267
imp 12268 89
imp 12261 12269
imp 10608 12270
+ 12220 127
* 12005 12272
= 184 10610
imp 12274 89
all 12275
imp 12276 89
+ 10615 17
= 555 12278
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
imp 12277 12283
imp 12284 89
* 10610 1
= 12286 5
imp 12287 89
all 12288
imp 12289 89
+ 555 5
= 12291 12278
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
imp 12277 12296
imp 12297 89
imp 12290 12298
imp 12285 12299
all 12300
= 184 11188
imp 12302 89
all 12303
imp 12304 89
+ 11193 17
= 1892 12306
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
imp 12305 12311
imp 12312 89
* 11188 1
= 12314 5
imp 12315 89
all 12316
imp 12317 89
+ 1892 5
= 12319 12306
imp 12320 89
all 12321
imp 12322 89
imp 12323 89
imp 12305 12324
imp 12325 89
imp 12318 12326
imp 12313 12327
all 12328
all 12329
= 1970 344
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
imp 342 12335
imp 12336 89
+ 1970 5
= 12338 344
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 342 12343
imp 12344 89
imp 855 12345
imp 12337 12346
all 12347
all 12348
all 12349
spec 869 500 2087
spec 12350 255 12351
spec 12330 5 12352
spec 12301 1 12353
spec 12271 12273 12354
mp 903 12355 2087
= 12252 12073
imp 12357 89
all 12358
imp 12359 89
* 501 391
s 12361
* 12362 142
s 12363
= 12257 12364
imp 12365 89
all 12366
imp 12367 89
* 12364 5
= 12257 12369
imp 12370 89
all 12371
imp 12372 89
imp 12368 12373
= 12286 17
imp 12375 89
all 12376
imp 12377 89
= 12286 69
imp 12379 89
all 12380
imp 12381 89
imp 12378 12382
all 12383
spec 712 12002 2087
spec 12384 12005 12385
spec 12374 12272 12386
* 6 391
s 12388
* 12389 1
= 12390 12364
imp 12391 89
all 12392
imp 12393 89
imp 6276 12394
spec 12395 5 2087
mp 888 12396 2087
mp 12360 12387 12397
mp 12256 12356 12398
intro 12399
intro 12400
gen 12401
gen 12402
mp 12088 12251 12403
intro 12404
mp 12091 12097 12405
intro 12406
mp 12058 2087 12407
intro 12408
gen 12409
mp 12013 12036 12410
intro 12411
dne 12412
intro 12413
intro 12414
intro 12415
gen 12416
gen 12417
gen 12418
gen 12419
mp 927 12001 12420
intro 12421
mp 342 2087 2087
intro 12423
intro 12424
mp 350 2087 12425
intro 12426
dne 12427
mp 342 2087 12428
mp 348 2087 2087
intro 12430
intro 12431
mp 350 2087 12432
intro 12433
dne 12434
+ 500 17
= 12436 12041
imp 12437 89
all 12438
imp 12439 89
= 12218 17
imp 12441 89
all 12442
+ 11450 142
= 3257 12444
imp 12445 89
all 12446
imp 12447 89
* 8 2489
+ 12449 127
= 12436 12450
spec 12446 8 2087
* 18 11445
+ 12453 142
= 2529 12454
* 5 2489
+ 12456 127
= 1 391
refl 500
law 12459
subst 12458 500 12457 2087 12460
* 17 11445
+ 12462 142
+ 12463 1
= 12464 12454
* 11445 5
= 1 12466
refl 12218
law 12468
subst 12467 12218 17 2087 12469
subst 1217 17 12218 12470 7075
+ 12463 12466
= 12472 1
* 1 5244
* 5 5244
* 5 255
+ 12476 127
+ 12475 12477
+ 5 12478
+ 4620 12479
+ 12474 12480
+ 1 12481
= 1 12454
= 12454 1
+ 12475 12476
+ 5 12485
+ 4620 12486
+ 12474 12487
+ 1 12488
+ 12489 127
* 5 5309
* 17 5309
+ 12492 7540
+ 17 12493
+ 7675 12494
+ 12491 12495
+ 5 12496
+ 12497 142
= 12498 1
+ 12488 127
+ 1 12500
+ 12496 142
+ 5 12502
= 12503 8
= 12502 1
+ 12487 127
+ 12474 12506
+ 12495 142
+ 12491 12508
+ 12491 1
= 12509 12510
= 12508 1
+ 12486 127
+ 4620 12513
+ 12494 142
+ 7675 12515
+ 7675 1
= 12516 12517
= 12515 1
+ 12485 127
+ 5 12520
+ 12493 142
+ 17 12522
= 12523 25
+ 12493 1
+ 7540 1
+ 12492 12526
= 12525 12527
* 500 391
* 127 12529
+ 12530 5
+ 12531 1
+ 12530 8
= 12532 12533
all 12534
spec 23 12475 2087
spec 12535 12476 12536
spec 12528 127 12537
refl 12521
law 12539
subst 12524 12520 12478 12538 12540
+ 12494 1
+ 17 12525
= 12542 12543
+ 127 8
= 174 12545
all 12546
spec 23 5 2087
spec 12547 12485 12548
spec 12544 127 12549
subst 12519 12521 12479 12541 12550
refl 12514
law 12552
subst 12518 12513 12479 12551 12553
+ 12495 1
+ 7675 12542
= 12555 12556
+ 7677 5
+ 12558 1
+ 7677 8
= 12559 12560
all 12561
spec 23 4620 2087
spec 12562 12486 12563
spec 12557 127 12564
subst 12512 12514 12480 12554 12565
refl 12507
law 12567
subst 12511 12506 12480 12566 12568
+ 12496 1
+ 12491 12555
= 12570 12571
* 17 12529
+ 12573 5
+ 12574 1
+ 12573 8
= 12575 12576
all 12577
spec 23 12474 2087
spec 12578 12487 12579
spec 12572 127 12580
subst 12505 12507 12481 12569 12581
refl 12501
law 12583
subst 12504 12500 12481 12582 12584
+ 12497 1
+ 5 12570
= 12586 12587
spec 22 12488 3962
spec 12588 127 12589
subst 12499 12501 12482 12585 12590
= 12454 3918
= 12453 1
+ 5244 255
+ 51 12594
* 13 12595
+ 5309 500
+ 51 12597
* 8364 12598
= 12599 1
+ 12474 4620
+ 1 12601
+ 12602 12486
+ 12491 7675
+ 5 12604
+ 12605 12494
= 12606 1
+ 12601 12486
+ 1 12608
+ 12604 12494
+ 5 12610
= 12611 8
+ 12604 1
+ 12491 12517
= 12613 12614
spec 12578 4620 12579
spec 12615 12486 12616
refl 12609
law 12618
subst 12612 12608 12488 12617 12619
+ 12605 1
+ 5 12613
= 12621 12622
spec 22 12601 3962
spec 12623 12486 12624
subst 12607 12609 12489 12620 12625
* 1 12595
* 5 12595
+ 12627 12628
* 5 12598
* 17 12598
+ 12630 12631
= 12632 1
+ 12602 12628
+ 12605 12631
= 12635 12621
= 12631 1
* 5 51
* 5 12594
+ 12638 12639
* 17 12597
+ 5021 12641
= 12642 1
+ 5 12639
+ 17 12641
= 12645 25
+ 5309 1
* 17 12647
+ 12492 70
= 12648 12649
* 127 8
+ 163 701
= 12651 12652
all 12653
spec 74 5 2087
spec 12654 5244 12655
spec 12650 255 12656
refl 12644
law 12658
subst 12646 12639 12485 12657 12659
+ 1 12641
= 12642 12661
spec 53 5 2087
refl 12640
law 12664
subst 12662 12638 5 12663 12665
subst 12643 12644 12486 12660 12666
* 17 371
+ 5021 70
= 12668 12669
spec 12654 51 12655
spec 12670 12594 12671
subst 12637 12640 12486 12667 12672
refl 12634
law 12674
subst 12636 12628 12486 12673 12675
+ 1 12631
= 12632 12677
= 12630 1
* 1 12594
+ 52 12680
* 5 12597
+ 12638 12682
= 12683 1
+ 1 12680
+ 5 12682
= 12686 8
* 5 12647
+ 12491 59
= 12688 12689
spec 74 1 2087
spec 73 5244 12691
spec 12690 255 12692
refl 12685
law 12694
subst 12687 12680 12601 12693 12695
+ 1 12682
= 12683 12697
spec 53 1 2087
refl 12681
law 12700
subst 12698 52 1 12699 12701
subst 12684 12685 12602 12696 12702
* 5 371
+ 12638 59
= 12704 12705
spec 73 51 12691
spec 12706 12594 12707
subst 12679 12681 12602 12703 12708
refl 12629
law 12710
subst 12678 12627 12602 12709 12711
subst 12633 12634 12603 12676 12712
* 8364 1
+ 59 70
= 12714 12715
spec 80 1 2087
spec 79 5 12717
spec 12716 12595 12718
subst 12600 12629 12603 12713 12719
subst 12600 12603 12489 12626 12720
* 13 2489
* 8364 11445
= 12723 12714
= 11445 1
+ 12594 51
+ 12597 51
= 12727 1
+ 51 255
+ 5244 12729
+ 5309 371
+ 51 12647
= 12731 12732
+ 12529 8
+ 12529 1
+ 5 12735
= 12734 12736
all 12737
spec 34 5244 2087
spec 12738 51 12739
spec 12733 255 12740
+ 5244 3664
+ 500 51
+ 5309 12743
= 12744 12647
spec 8023 51 8024
refl 12742
law 12747
subst 12745 3664 12729 12746 12748
+ 12597 1
+ 5309 3613
= 12750 12751
+ 12529 5
+ 12753 1
= 12754 12734
all 12755
spec 23 5244 2087
spec 12756 255 12757
spec 12752 51 12758
subst 12728 12742 12730 12749 12759
subst 12728 12730 12595 12741 12760
s 12594
= 1 12727
+ 12594 0
s 12764
+ 12597 0
s 12766
= 12767 208
add0 12594
law 12769
refl 12765
law 12771
subst 12768 12764 12594 12770 12772
addS 12594 0
law 12774
subst 12728 12765 12762 12773 12775
refl 12726
law 12777
subst 12763 12726 12762 12776 12778
= 11445 208
= 11444 1
* 3650 255
* 12729 500
= 12783 1
+ 255 5244
spec 8023 5244 8024
+ 12131 5244
* 51 500
+ 12788 5309
+ 1 5309
= 12789 12790
spec 56 255 2087
refl 12787
law 12793
subst 12791 12131 255 12792 12794
* 12729 1
+ 55 1306
= 12796 12797
spec 2546 142 2547
spec 12798 255 12799
subst 12784 12787 12785 12795 12800
subst 12784 12785 12594 12786 12801
= 11444 7564
= 256 1
= 1 3664
= 3664 1
+ 142 0
s 12807
= 2920 208
add0 142
law 12810
refl 12808
law 12812
subst 12809 12807 142 12811 12813
addS 142 0
law 12815
subst 12806 12808 253 12814 12816
refl 3662
law 12818
subst 12805 3662 253 12817 12819
subst 12804 3662 3650 3667 12820
refl 2488
law 12822
subst 12803 253 3650 12821 12823
subst 12781 12782 12594 12802 12824
refl 2489
law 12826
subst 12780 2488 12594 12825 12827
subst 12725 12762 12726 12779 12828
subst 12725 12726 12595 12761 12829
refl 12722
law 12831
subst 12724 2489 12595 12830 12832
= 12453 11450
refl 12449
law 12835
subst 12834 8 13 8386 12836
subst 12593 12722 12596 12833 12837
subst 12593 12596 12489 12721 12838
refl 12450
law 12840
subst 12592 12449 12489 12839 12841
subst 12484 12490 12482 12591 12842
subst 12483 12450 12482 12843 12841
+ 12479 12602
+ 7540 142
+ 12492 12846
+ 17 12847
+ 12848 12605
= 12849 1
+ 4620 12478
+ 12474 12851
+ 1 12852
+ 5 12853
+ 7675 12847
+ 12491 12855
+ 5 12856
+ 17 12857
= 12858 1
+ 5 12852
+ 1 12860
+ 17 12856
+ 5 12862
= 12863 8
= 12862 1
+ 5 12851
+ 12474 12866
+ 17 12855
+ 12491 12868
= 12869 12510
+ 17 12517
+ 7675 25
= 12871 12872
+ 5 128
= 12545 12874
all 12875
spec 34 5 2087
spec 12876 4620 12877
spec 12873 12478 12878
refl 12867
law 12880
subst 12870 12866 12480 12879 12881
+ 17 12510
+ 12491 25
= 12883 12884
spec 12876 12474 12877
spec 12885 12851 12886
subst 12865 12867 12481 12882 12887
refl 12861
law 12889
subst 12864 12860 12481 12888 12890
spec 12876 1 12877
spec 32 12852 12892
subst 12859 12861 12482 12891 12893
+ 12478 12602
+ 5 12895
+ 12847 12605
+ 17 12897
= 12898 25
= 12897 1
+ 4620 12477
+ 12474 12901
+ 1 12902
+ 12475 12903
+ 7675 12846
+ 12491 12905
+ 5 12906
+ 12492 12907
= 12908 1
+ 12475 12902
+ 1 12910
+ 12492 12906
+ 5 12912
= 12913 8
= 12912 1
+ 12475 12901
+ 12474 12916
+ 12492 12905
+ 12491 12918
= 12919 12510
+ 12492 12517
+ 12492 1
+ 7675 12922
= 12921 12923
+ 12530 1
+ 5 12925
= 12533 12926
all 12927
spec 34 12475 2087
spec 12928 4620 12929
spec 12924 12477 12930
refl 12917
law 12932
subst 12920 12916 12851 12931 12933
+ 12492 12510
+ 12491 12922
= 12935 12936
spec 12928 12474 12929
spec 12937 12901 12938
subst 12915 12917 12852 12934 12939
refl 12911
law 12941
subst 12914 12910 12852 12940 12942
+ 12492 8
+ 5 12922
= 12944 12945
spec 12928 1 12929
spec 12946 12902 12947
subst 12909 12911 12853 12943 12948
+ 12477 12602
+ 12475 12950
+ 12846 12605
+ 12492 12952
= 12953 12922
= 12952 1
+ 4620 127
+ 12474 12956
+ 1 12957
+ 12476 12958
+ 7675 142
+ 12491 12960
+ 5 12961
+ 7540 12962
= 12963 1
+ 12476 12957
+ 1 12965
+ 7540 12961
+ 5 12967
= 12968 8
= 12967 1
+ 12476 12956
+ 12474 12971
+ 7540 12960
+ 12491 12973
= 12974 12510
+ 7540 12517
+ 7675 12526
= 12976 12977
+ 2299 8
+ 2299 1
+ 5 12980
= 12979 12981
all 12982
spec 34 12476 2087
spec 12983 4620 12984
spec 12978 127 12985
refl 12972
law 12987
subst 12975 12971 12901 12986 12988
+ 7540 12510
+ 12491 12526
= 12990 12991
spec 12983 12474 12984
spec 12992 12956 12993
subst 12970 12972 12902 12989 12994
refl 12966
law 12996
subst 12969 12965 12902 12995 12997
+ 7540 8
+ 5 12526
= 12999 13000
spec 12983 1 12984
spec 13001 12957 13002
subst 12964 12966 12903 12998 13003
+ 127 12602
+ 12476 13005
+ 142 12605
+ 7540 13007
= 13008 12526
= 13007 1
+ 127 12601
+ 1 13011
+ 142 12604
+ 5 13013
= 13014 8
= 13013 1
+ 127 4620
+ 12474 13017
+ 142 7675
+ 12491 13019
= 13020 12510
spec 3919 4620 3920
refl 13018
law 13023
subst 13021 13017 12956 13022 13024
+ 142 12510
+ 12491 143
= 13026 13027
spec 3931 12474 3932
spec 13028 4620 13029
subst 13016 13018 12957 13025 13030
refl 13012
law 13032
subst 13015 13011 12957 13031 13033
spec 3931 1 3932
spec 3657 12601 13035
subst 13010 13012 12958 13034 13036
refl 13006
law 13038
subst 13009 13005 12958 13037 13039
+ 12846 1
+ 7540 143
= 13041 13042
+ 2299 5
+ 13044 1
= 13045 12979
all 13046
spec 23 12476 2087
spec 13047 127 13048
spec 13043 12602 13049
subst 12955 13006 12959 13040 13050
subst 12955 12959 12903 13004 13051
refl 12951
law 13053
subst 12954 12950 12903 13052 13054
+ 12847 1
+ 12492 13041
= 13056 13057
spec 12535 12477 12536
spec 13058 12602 13059
subst 12900 12951 12904 13055 13060
subst 12900 12904 12853 12949 13061
refl 12896
law 13063
subst 12899 12895 12853 13062 13064
+ 12848 1
+ 17 13056
= 13066 13067
spec 12547 12478 12548
spec 13068 12602 13069
subst 12850 12896 12854 13065 13070
subst 12850 12854 12482 12894 13071
+ 12479 12218
+ 12848 12466
= 13074 13066
= 12466 1
* 12595 1
* 12598 5
= 13078 1
* 12594 1
+ 55 13080
* 12597 5
+ 372 13082
= 13083 1
+ 1 13080
+ 5 13082
= 13086 8
= 13082 1
+ 5528 1306
* 5309 5
+ 13090 4191
= 13091 1
+ 12474 1306
+ 12491 4191
= 13094 12510
= 4192 7564
spec 66 255 2087
spec 13096 1 13097
refl 13093
law 13099
subst 13095 1306 4620 13098 13100
= 13091 8682
= 13090 1
* 142 4620
* 255 7675
= 13105 1
* 5501 255
* 12476 1
* 5 1306
= 13108 13109
spec 85 142 5597
spec 13110 255 13111
* 1339 255
* 1304 500
= 13114 7564
spec 4621 1 4622
refl 13113
law 13117
subst 13115 1339 5501 13116 13118
= 1 13114
spec 9057 1 9058
spec 5513 255 13121
subst 13120 13113 13104 13122 13118
subst 13106 13113 13107 13119 13123
subst 13106 13107 12474 13112 13124
* 255 4191
= 13126 1306
refl 5529
law 13128
subst 13127 1306 4620 13098 13129
* 5309 1
* 255 4192
= 13131 13132
spec 9057 255 9058
spec 13133 1 13134
subst 13103 5529 13104 13130 13135
subst 13103 13104 12474 13125 13136
refl 13089
law 13138
subst 13102 5528 12474 13137 13139
subst 13092 13093 12601 13101 13140
* 12597 1
+ 13131 4192
= 13142 13143
* 12753 1
* 12529 1
+ 13146 59
= 13145 13147
all 13148
spec 80 5244 2087
spec 13149 255 13150
spec 13144 1 13151
subst 13088 13089 12601 13141 13152
refl 13085
law 13154
subst 13087 13080 12601 13153 13155
+ 1 13082
= 13083 13157
spec 56 1 2087
refl 13081
law 13160
subst 13158 55 1 13159 13161
subst 13084 13085 12602 13156 13162
* 12598 1
+ 55 13142
= 13164 13165
spec 2546 12594 2547
spec 13166 1 13167
subst 13079 13081 12602 13163 13168
= 12466 64
subst 13170 2489 12595 12830 12469
subst 13076 13077 12602 13169 13171
refl 13073
law 13173
subst 13075 12218 12602 13172 13174
+ 1 12466
= 12472 13176
= 12463 1
= 12463 3918
= 12462 1
= 12462 70
refl 12456
law 13182
subst 13181 2489 12595 12830 13183
subst 13180 12628 12486 12673 13184
refl 12457
law 13186
subst 13179 12456 12486 13185 13187
subst 13178 12513 12479 12551 13188
+ 12457 12218
refl 13190
law 13191
subst 13177 12457 12479 13189 13192
subst 12473 13073 12845 13175 13193
subst 12473 12845 12482 13072 13194
subst 12473 12482 12450 12844 13195
subst 12465 12218 17 12471 13196
subst 12455 12457 500 12461 13197
mp 12451 12452 13198
intro 13199
mp 12448 2087 13200
intro 13201
gen 13202
mp 12443 2087 13203
intro 13204
dne 13205
mp 12440 2087 13206
intro 13207
gen 13208
mp 347 12435 13209
intro 13210
dne 13211
mp 860 12429 13212
intro 13213
intro 13214
intro 13215
gen 13216
gen 13217
gen 13218
gen 13219
gen 13220
mp 870 12422 13221
intro 13222
* 966 1434
+ 127 13224
= 13225 1
* 1 2518
* 127 127
* 17 13228
* 1 13229
+ 17 1570
+ 5 13231
+ 13230 13232
+ 5580 13233
+ 13227 13234
+ 64 13235
* 5 1434
+ 13237 127
* 13238 253
+ 13239 17
= 1 13240
= 13240 1
+ 13230 13231
+ 5580 13243
+ 13227 13244
+ 64 13245
+ 13246 5
* 5 1565
* 142 142
* 127 13249
* 5 13250
+ 127 1788
+ 13251 13252
+ 5480 13253
+ 13248 13254
+ 2625 13255
+ 13256 17
= 13257 1
+ 13245 5
+ 64 13259
+ 13255 17
+ 2625 13261
+ 2625 1
= 13262 13263
= 13261 1
+ 13244 5
+ 13227 13266
+ 13254 17
+ 13248 13268
+ 13248 1
= 13269 13270
= 13268 1
+ 13243 5
+ 5580 13273
+ 13253 17
+ 5480 13275
+ 5480 1
= 13276 13277
= 13275 1
+ 13231 5
+ 13230 13280
+ 13252 17
+ 13251 13282
+ 13251 1
= 13283 13284
= 13282 1
+ 5 1570
+ 17 13287
+ 127 25
+ 17 128
= 13289 13290
spec 3658 5 3659
spec 13291 1570 13292
+ 1570 5
+ 17 13294
+ 1788 17
+ 127 13296
= 13297 128
+ 1788 1
+ 1 1788
= 13299 13300
spec 15 1570 2087
spec 13301 5 13302
refl 13295
law 13304
subst 13298 13294 13287 13303 13305
+ 13252 1
+ 127 13299
= 13307 13308
spec 3677 1570 3678
spec 13309 5 13310
subst 13286 13295 13288 13306 13311
subst 13286 13288 13232 13293 13312
refl 13281
law 13314
subst 13285 13280 13232 13313 13315
+ 13253 1
+ 13251 13307
= 13317 13318
* 255 255
* 142 13320
* 17 13321
+ 13322 5
+ 13323 1
+ 13322 8
= 13324 13325
all 13326
spec 23 13230 2087
spec 13327 13231 13328
spec 13319 5 13329
subst 13279 13281 13233 13316 13330
refl 13274
law 13332
subst 13278 13273 13233 13331 13333
+ 13254 1
+ 5480 13317
= 13335 13336
* 17 5244
+ 13338 5
+ 13339 1
+ 13338 8
= 13340 13341
all 13342
spec 23 5580 2087
spec 13343 13243 13344
spec 13337 5 13345
subst 13272 13274 13234 13334 13346
refl 13267
law 13348
subst 13271 13266 13234 13347 13349
+ 13255 1
+ 13248 13335
= 13351 13352
* 17 1791
+ 13354 5
+ 13355 1
+ 13354 8
= 13356 13357
all 13358
spec 23 13227 2087
spec 13359 13244 13360
spec 13353 5 13361
subst 13265 13267 13235 13350 13362
refl 13260
law 13364
subst 13264 13259 13235 13363 13365
+ 13256 1
+ 2625 13351
= 13367 13368
+ 13294 1
+ 1570 8
= 13370 13371
all 13372
spec 23 64 2087
spec 13373 13245 13374
spec 13369 5 13375
subst 13258 13260 13236 13366 13376
= 13240 42
= 13239 1
+ 5580 17
+ 64 13380
* 13381 3595
+ 5480 127
+ 2625 13383
* 13384 3650
= 13385 1
+ 64 13227
+ 13387 13244
+ 2625 13248
+ 13389 1
+ 2625 13270
= 13390 13391
spec 13373 13227 13374
spec 13392 13244 13393
* 64 3595
* 13380 3595
+ 13395 13396
* 2625 3650
* 13383 3650
+ 13398 13399
= 13400 1
+ 13387 13396
+ 13389 13399
= 13403 13390
= 13399 1
+ 5580 13230
+ 13406 13231
+ 5480 13251
+ 13408 1
+ 5480 13284
= 13409 13410
spec 13343 13230 13344
spec 13411 13231 13412
* 5580 3595
* 17 3595
+ 13414 13415
* 5480 3650
* 127 3650
+ 13417 13418
= 13419 1
+ 13406 13415
+ 13408 13418
= 13422 13409
= 13418 1
+ 5021 1570
* 127 51
+ 13426 1788
= 13427 13300
refl 13425
law 13429
subst 13428 5021 17 5022 13430
* 127 371
+ 13426 701
= 13432 13433
= 4168 4173
all 13435
spec 74 17 2087
spec 13436 51 13437
spec 13434 127 13438
subst 13424 13425 13231 13431 13439
refl 13421
law 13441
subst 13423 13415 13231 13440 13442
+ 1 13418
= 13419 13444
= 13417 1
* 5580 51
* 5580 127
+ 13447 13448
* 5480 51
* 5480 142
+ 13450 13451
= 13452 1
+ 5580 13448
+ 5480 13451
= 13455 13277
= 13451 1
* 1570 127
* 1 13458
* 1788 142
* 5 13460
= 13461 59
spec 5649 127 5650
refl 13459
law 13464
subst 13462 13458 13229 13463 13465
* 5480 1
* 5 5647
= 13467 13468
spec 85 1570 5597
spec 13469 127 13470
subst 13457 13459 13230 13466 13471
refl 13454
law 13473
subst 13456 13448 13230 13472 13474
+ 1 13451
= 13452 13476
spec 53 5580 2087
refl 13449
law 13479
subst 13477 13447 5580 13478 13480
subst 13453 13454 13406 13475 13481
* 5480 371
+ 13450 13467
= 13483 13484
* 13338 8
* 13338 5
* 13338 1
+ 13487 13488
= 13486 13489
all 13490
spec 74 5580 2087
spec 13491 51 13492
spec 13485 127 13493
subst 13446 13449 13406 13482 13494
refl 13416
law 13496
subst 13445 13414 13406 13495 13497
subst 13420 13421 13407 13443 13498
* 13383 1
+ 13467 701
= 13500 13501
* 13339 1
+ 13488 59
= 13503 13504
all 13505
spec 80 5580 2087
spec 13506 17 13507
spec 13502 3595 13508
subst 13405 13416 13407 13499 13509
subst 13405 13407 13244 13413 13510
refl 13402
law 13512
subst 13404 13396 13244 13511 13513
+ 1 13399
= 13400 13515
= 13398 1
* 64 51
* 64 127
+ 13518 13519
* 2625 51
* 2625 142
+ 13521 13522
= 13523 1
+ 64 13519
+ 2625 13522
= 13526 13263
* 2625 1
* 5 70
= 13528 13529
spec 85 5 5597
spec 13530 127 13531
refl 13525
law 13533
subst 13527 13519 13227 13532 13534
+ 1 13522
= 13523 13536
spec 53 64 2087
refl 13520
law 13539
subst 13537 13518 64 13538 13540
subst 13524 13525 13387 13535 13541
* 2625 371
+ 13521 13528
= 13543 13544
* 1570 8
* 1570 5
+ 13547 5619
= 13546 13548
all 13549
spec 74 64 2087
spec 13550 51 13551
spec 13545 127 13552
subst 13517 13520 13387 13542 13553
refl 13397
law 13555
subst 13516 13395 13387 13554 13556
subst 13401 13402 13388 13514 13557
* 13384 1
+ 13528 13500
= 13559 13560
* 13294 1
+ 5619 59
= 13562 13563
all 13564
spec 80 64 2087
spec 13565 13380 13566
spec 13561 3595 13567
subst 13386 13397 13388 13558 13568
subst 13386 13388 13246 13394 13569
* 13381 276
* 13384 253
= 13572 13559
= 253 1
= 1 3662
= 3662 1
= 12808 208
refl 3629
law 13578
subst 13577 3130 127 6222 13579
addS 127 0
law 13581
subst 13576 3629 276 13580 13582
refl 3625
law 13584
subst 13575 3625 276 13583 13585
subst 13574 3625 3595 3956 13586
refl 13571
law 13588
subst 13573 276 3595 13587 13589
* 1 253
= 13239 13591
= 13238 1
+ 64 5580
+ 13594 17
+ 2625 5480
+ 13596 1
+ 2625 13277
= 13597 13598
spec 13373 5580 13374
spec 13599 17 13600
= 13238 2529
= 13237 1
* 1 13287
* 5 25
+ 2625 59
= 13605 13606
spec 73 5 12691
spec 13607 1570 13608
= 13237 59
= 1434 1
= 1434 42
refl 839
law 13613
subst 13612 757 1570 5589 13614
subst 13611 13294 13287 13303 13615
refl 842
law 13617
subst 13610 839 13287 13616 13618
subst 13603 13604 13594 13609 13619
refl 843
law 13621
subst 13602 842 13594 13620 13622
subst 13593 13595 13381 13601 13623
refl 844
law 13625
subst 13592 843 13381 13624 13626
subst 13379 13571 13382 13590 13627
subst 13379 13382 13246 13570 13628
refl 845
law 13630
subst 13378 844 13246 13629 13631
subst 13242 13247 13236 13377 13632
subst 13241 845 13236 13633 13631
+ 13230 13287
+ 5580 13635
+ 13227 13636
+ 64 13637
+ 17 13638
+ 17 1788
+ 13251 13640
+ 5480 13641
+ 13248 13642
+ 2625 13643
+ 127 13644
= 13645 1
+ 17 13637
+ 64 13647
+ 127 13643
+ 2625 13649
= 13650 13263
= 13649 1
+ 17 13636
+ 13227 13653
+ 127 13642
+ 13248 13655
= 13656 13270
= 13655 1
+ 17 13635
+ 5580 13659
+ 127 13641
+ 5480 13661
= 13662 13277
= 13661 1
+ 13230 13288
+ 127 13640
+ 13251 13666
= 13667 13284
refl 13665
law 13669
subst 13668 13288 13232 13293 13670
+ 127 13284
+ 13251 128
= 13672 13673
spec 3658 13230 3659
spec 13674 13287 13675
subst 13664 13665 13233 13671 13676
refl 13660
law 13678
subst 13663 13659 13233 13677 13679
+ 127 13277
+ 5480 128
= 13681 13682
spec 3658 5580 3659
spec 13683 13635 13684
subst 13658 13660 13234 13680 13685
refl 13654
law 13687
subst 13657 13653 13234 13686 13688
+ 127 13270
+ 13248 128
= 13690 13691
spec 3658 13227 3659
spec 13692 13636 13693
subst 13652 13654 13235 13689 13694
refl 13648
law 13696
subst 13651 13647 13235 13695 13697
+ 127 13263
+ 2625 128
= 13699 13700
spec 3658 64 3659
spec 13701 13637 13702
subst 13646 13648 13236 13698 13703
= 13225 128
= 13224 1
+ 1 2552
+ 51 13707
* 13708 13287
+ 5 5202
+ 51 13710
* 13711 13640
= 13712 1
+ 13227 13406
+ 64 13714
+ 13287 13715
+ 13248 13408
+ 2625 13717
+ 13640 13718
= 13719 1
+ 13230 1570
+ 5580 13721
+ 13227 13722
+ 64 13723
+ 5 13724
+ 13251 1788
+ 5480 13726
+ 13248 13727
+ 2625 13728
+ 17 13729
= 13730 1
+ 5 13723
+ 64 13732
+ 17 13728
+ 2625 13734
= 13735 13263
= 13734 1
+ 5 13722
+ 13227 13738
+ 17 13727
+ 13248 13740
= 13741 13270
= 13740 1
+ 5 13721
+ 5580 13744
+ 17 13726
+ 5480 13746
= 13747 13277
+ 17 13284
+ 13251 25
= 13749 13750
spec 12876 13230 12877
spec 13751 1570 13752
refl 13745
law 13754
subst 13748 13744 13635 13753 13755
+ 17 13277
+ 5480 25
= 13757 13758
spec 12876 5580 12877
spec 13759 13721 13760
subst 13743 13745 13636 13756 13761
refl 13739
law 13763
subst 13742 13738 13636 13762 13764
+ 17 13270
+ 13248 25
= 13766 13767
spec 12876 13227 12877
spec 13768 13722 13769
subst 13737 13739 13637 13765 13770
refl 13733
law 13772
subst 13736 13732 13637 13771 13773
+ 17 13263
+ 2625 25
= 13775 13776
spec 12876 64 12877
spec 13777 13723 13778
subst 13731 13733 13638 13774 13779
+ 1570 13715
+ 5 13781
+ 1788 13718
+ 17 13783
= 13784 25
= 13783 1
+ 1570 13714
+ 64 13787
+ 1788 13717
+ 2625 13789
= 13790 13263
= 13789 1
+ 1570 13406
+ 13227 13793
+ 1788 13408
+ 13248 13795
= 13796 13270
= 13795 1
+ 1570 13230
+ 5580 13799
+ 1788 13251
+ 5480 13801
= 13802 13277
spec 13301 13230 13302
refl 13800
law 13805
subst 13803 13799 13721 13804 13806
+ 1788 13277
+ 5480 13299
= 13808 13809
+ 5244 8
+ 5244 1
+ 5 13812
= 13811 13813
all 13814
spec 34 1570 2087
spec 13815 5580 13816
spec 13810 13230 13817
subst 13798 13800 13722 13807 13818
refl 13794
law 13820
subst 13797 13793 13722 13819 13821
+ 1788 13270
+ 13248 13299
= 13823 13824
spec 13815 13227 13816
spec 13825 13406 13826
subst 13792 13794 13723 13822 13827
refl 13788
law 13829
subst 13791 13787 13723 13828 13830
+ 1788 13263
+ 2625 13299
= 13832 13833
spec 13815 64 13816
spec 13834 13714 13835
subst 13786 13788 13724 13831 13836
refl 13782
law 13838
subst 13785 13781 13724 13837 13839
+ 13640 1
+ 17 13299
= 13841 13842
spec 12547 1570 12548
spec 13843 13715 13844
subst 13720 13782 13725 13840 13845
subst 13720 13725 13638 13780 13846
* 51 13287
* 13707 13287
+ 13848 13849
* 51 13640
* 13710 13640
+ 13851 13852
= 13853 1
+ 13287 13849
+ 13640 13852
= 13856 13841
= 13852 1
+ 13227 13230
+ 13594 13859
+ 13248 13251
+ 13596 13861
= 13862 1
+ 5580 13859
+ 64 13864
+ 5480 13861
+ 2625 13866
= 13867 13263
+ 5480 13270
+ 13248 13277
= 13869 13870
+ 13338 1
+ 5 13872
= 13341 13873
all 13874
spec 34 5580 2087
spec 13875 13227 13876
spec 13871 13230 13877
refl 13865
law 13879
subst 13868 13864 13714 13878 13880
spec 13599 13859 13600
subst 13863 13865 13715 13881 13882
* 2552 13287
+ 13604 13884
* 5 13640
* 5202 13640
+ 13886 13887
= 13888 1
+ 13594 13884
+ 13596 13887
= 13891 13597
= 13887 1
* 2552 5
* 2552 1570
+ 13894 13895
* 5202 17
* 5202 1788
+ 13897 13898
= 13899 1
+ 13227 13895
+ 13248 13898
= 13902 13270
= 13898 1
* 127 1570
* 1 13905
* 142 1788
* 5 13907
= 13908 59
= 13907 1
* 757 127
* 1433 142
= 13912 5501
refl 13911
law 13914
subst 13913 757 1570 5589 13915
= 1 13912
* 142 701
= 5567 13918
spec 5514 17 5515
spec 13919 127 13920
subst 13917 13911 13905 13921 13915
subst 13910 13911 13458 13916 13922
subst 13910 13458 13229 13463 13923
refl 13906
law 13925
subst 13909 13905 13229 13924 13926
spec 5596 1570 5598
subst 13904 13906 13230 13927 13928
refl 13901
law 13930
subst 13903 13895 13230 13929 13931
+ 1 13898
= 13899 13933
= 13897 1
* 1 163
* 5 161
= 13937 59
refl 13936
law 13939
subst 13938 163 2518 5504 13940
spec 5596 5 5598
subst 13935 13936 13227 13941 13942
refl 13896
law 13944
subst 13934 13894 13227 13943 13945
subst 13900 13901 13859 13932 13946
* 5202 25
+ 13897 5594
= 13948 13949
* 1560 8
* 1560 5
* 1560 1
+ 13952 13953
= 13951 13954
all 13955
spec 74 2552 2087
spec 13956 5 13957
spec 13950 1570 13958
subst 13893 13896 13859 13947 13959
refl 13890
law 13961
subst 13892 13884 13859 13960 13962
+ 1 13887
= 13888 13964
refl 13885
law 13966
subst 13965 13604 13594 13609 13967
subst 13889 13890 13860 13963 13968
* 13710 1
+ 59 5594
= 13970 13971
spec 79 2552 12717
spec 13972 13287 13973
subst 13858 13885 13860 13969 13974
subst 13858 13860 13715 13883 13975
refl 13855
law 13977
subst 13857 13849 13715 13976 13978
+ 1 13852
= 13853 13980
= 13851 1
* 51 1570
+ 372 13983
* 51 1788
+ 2533 13985
= 13986 1
+ 5 13983
+ 17 13985
= 13989 25
spec 56 1570 2087
refl 13988
law 13992
subst 13990 13983 1570 13991 13993
+ 1 13985
= 13986 13995
refl 13984
law 13997
subst 13996 372 5 2642 13998
subst 13987 13988 13287 13994 13999
* 51 25
+ 2533 55
= 14001 14002
* 51 8
+ 372 55
= 14004 14005
all 14006
spec 74 51 2087
spec 14007 5 14008
spec 14003 1570 14009
subst 13982 13984 13287 14000 14010
refl 13850
law 14012
subst 13981 13848 13287 14011 14013
subst 13854 13855 13716 13979 14014
* 13711 1
+ 55 13970
= 14016 14017
spec 2546 13707 2547
spec 14018 13287 14019
subst 13713 13850 13716 14015 14020
subst 13713 13716 13638 13847 14021
* 13708 839
* 13711 1434
= 14024 14016
refl 14023
law 14026
subst 14025 839 13287 13616 14027
* 1 1434
= 13224 14029
= 966 1
+ 13707 51
+ 13710 51
= 14033 1
+ 51 2552
+ 1 14035
spec 3949 2552 3951
+ 2552 51
+ 1 14038
+ 5202 51
+ 5 14040
= 14041 8
+ 5202 1
+ 1 5202
= 14043 14044
spec 15 2552 2087
spec 14045 51 14046
refl 14039
law 14048
subst 14042 14038 14035 14047 14049
+ 13710 1
+ 5 14043
= 14051 14052
spec 22 2552 3962
spec 14053 51 14054
subst 14034 14039 14036 14050 14055
subst 14034 14036 13708 14037 14056
s 13707
= 1 14033
+ 13707 0
s 14060
+ 13710 0
s 14062
= 14063 208
add0 13707
law 14065
refl 14061
law 14067
subst 14064 14060 13707 14066 14068
addS 13707 0
law 14070
subst 14034 14061 14058 14069 14071
refl 14032
law 14073
subst 14059 14032 14058 14072 14074
= 966 208
= 261 1
* 3595 1
* 3650 5
= 14079 1
+ 55 701
+ 372 1337
= 14082 1
+ 1 701
+ 5 1337
= 14085 8
refl 14084
law 14087
subst 14086 701 2552 5603 14088
+ 1 1337
= 14082 14090
refl 14081
law 14092
subst 14091 55 1 13159 14093
subst 14083 14084 13707 14089 14094
* 3650 1
+ 55 1339
= 14096 14097
spec 2546 127 2547
spec 14098 1 14099
subst 14080 14081 13707 14095 14100
= 261 64
refl 281
law 14103
subst 14102 276 3595 13587 14104
subst 14077 14078 13707 14101 14105
refl 838
law 14107
subst 14076 281 13707 14106 14108
subst 14031 14058 14032 14075 14109
subst 14031 14032 13708 14057 14110
refl 840
law 14112
subst 14030 838 13708 14111 14113
subst 13706 14023 13709 14028 14114
subst 13706 13709 13638 14022 14115
refl 841
law 14117
subst 13705 840 13638 14116 14118
subst 13226 13639 13236 13704 14119
subst 13226 13236 845 13634 14120
gen 14121
gen 14122
gen 14123
gen 14124
mp 850 13223 14125
intro 14126
imp 819 12009
all 14128
imp 14129 89
all 14130
imp 14131 89
imp 219 14132
all 14133
spec 14133 1 2087
spec 107 1 2087
mp 107 14135 14136
intro 14137
imp 293 12009
all 14139
imp 14140 89
all 14141
imp 14142 89
imp 249 14143
imp 14133 14144
all 14145
= 7 0
imp 14147 89
all 14148
imp 14149 89
imp 14150 828
all 14151
imp 14152 89
all 14153
imp 14154 89
imp 112 14155
ind 14133
s 2522
* 14158 1
* 309 0
s 14160
= 14159 14161
imp 14162 89
all 14163
imp 14164 89
imp 14150 14165
all 14166
spec 14153 0 2087
spec 196 1 2087
imp 112 201
imp 390 14170
spec 5816 0 5817
spec 14171 1 14172
mp 14150 14173 2087
mp 112 14174 6968
mp 195 14169 14175
intro 14176
dne 14177
intro 14178
gen 14179
mp 14167 14168 14180
intro 14181
intro 14182
mp 14156 14157 14183
spec 11951 5 11952
mp 117 14185 11954
mp 249 14186 2087
mp 219 2087 14187
* 11445 17
s 14189
= 12019 14190
imp 14191 89
all 14192
imp 14193 89
imp 5797 14194
all 14195
imp 14196 89
all 14197
imp 14198 89
= 2354 12219
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
all 14204
* 890 5
= 14206 12231
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
imp 1401 14213
imp 12165 14214
imp 11443 14215
imp 5873 14216
imp 6745 395
imp 692 14218
all 14219
* 985 5
s 12257
= 14221 14222
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
imp 249 14229
imp 5784 14230
imp 14220 14231
imp 5902 14232
all 14233
imp 772 510
imp 692 14235
all 14236
* 1017 5
* 10708 1
s 14239
= 14238 14240
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
all 14245
imp 14246 89
imp 249 14247
imp 779 14248
imp 14237 14249
imp 5940 14250
all 14251
all 14252
spec 800 127 2087
spec 14253 17 14254
spec 14234 17 14255
spec 14217 5 14256
mp 768 14257 2087
mp 775 14258 2087
spec 107 17 2087
mp 5682 14259 14260
mp 1038 14261 2087
* 12362 17
s 14263
= 12390 14264
imp 14265 89
all 14266
imp 14267 89
imp 8935 14268
all 14269
imp 14270 89
all 14271
imp 14272 89
= 7 501
imp 14274 89
all 14275
imp 14276 89
* 11702 1
* 11733 17
s 14279
= 14278 14280
imp 14281 89
all 14282
imp 14283 89
imp 14277 14284
all 14285
imp 14286 89
all 14287
imp 14288 89
* 142 14264
+ 14290 17
* 12362 14291
s 14292
= 12390 14293
imp 14294 89
all 14295
imp 14296 89
imp 8935 14297
all 14298
* 17 12219
+ 14300 1
spec 14287 14301 2087
* 1017 1
= 14303 5
imp 14304 89
all 14305
imp 14306 89
s 12466
* 12073 14308
* 127 14308
+ 14310 5
* 11445 14311
s 14312
= 1 14293
* 12362 1
s 14315
* 142 14316
+ 14317 1
* 12362 14318
s 14319
* 12364 14316
= 14320 14321
* 11733 1
s 14323
* 5 14324
+ 14325 1
* 11733 14326
s 14327
* 11733 5
s 14329
* 14330 14324
= 14328 14331
all 14332
spec 811 11445 2087
spec 14333 127 14334
spec 14322 5 14335
refl 14313
law 14337
subst 14314 14313 14309 14336 14338
imp 6131 89
* 12364 14264
= 12390 14341
imp 14342 89
all 14343
imp 14344 89
* 11733 255
s 14346
= 14303 14347
imp 14348 89
all 14349
imp 14350 89
* 14347 5
= 14303 14352
imp 14353 89
all 14354
imp 14355 89
imp 14351 14356
= 12314 17
imp 14358 89
all 14359
imp 14360 89
= 12314 69
imp 14362 89
all 14363
imp 14364 89
imp 14361 14365
all 14366
* 208 500
s 14368
spec 712 14369 2087
spec 14367 12073 14370
spec 14357 14308 14371
= 14278 14347
imp 14373 89
all 14374
imp 14375 89
imp 6276 14376
spec 14377 1 2087
spec 225 1 2087
spec 224 142 14379
spec 714 142 5798
mp 8935 14381 2087
mp 10854 14380 14382
mp 14340 14383 2087
mp 1442 14378 14384
mp 12394 14372 14385
mp 14345 2087 14386
intro 14387
* 11733 127
s 14389
* 14347 14390
= 14278 14391
imp 14392 89
all 14393
imp 14394 89
subst 1153 1 142 2087 7038
* 501 506
s 14397
* 14398 1
= 14399 5
imp 14400 89
all 14401
imp 14402 89
* 14308 12073
= 1 14341
* 12364 1
* 1 12364
= 14406 14407
spec 66 12073 2087
spec 14408 14308 14409
refl 14309
law 14411
subst 14405 14309 14404 14410 14412
* 10678 1
= 14414 14264
imp 14415 89
all 14416
imp 14417 89
= 14399 14390
imp 14419 89
all 14420
imp 14421 89
* 14390 5
= 14399 14423
imp 14424 89
all 14425
imp 14426 89
imp 14422 14427
* 1115 555
s 14429
* 14430 1
= 14431 17
imp 14432 89
all 14433
imp 14434 89
= 14431 69
imp 14436 89
all 14437
imp 14438 89
imp 14435 14439
all 14440
spec 712 10650 2087
spec 14441 14308 14442
spec 14428 12073 14443
* 10650 17
= 14445 14308
spec 14416 17 2087
mp 14446 14447 2087
intro 14448
mp 14418 14444 14449
subst 14403 14404 14309 14413 14450
subst 14395 142 1 14396 14451
mp 14345 2087 14452
intro 14453
mp 14340 14388 14454
intro 14455
dne 14456
subst 14307 14309 14313 14339 14457
intro 14458
gen 14459
mp 14299 14302 14460
intro 14461
mp 14289 2087 14462
intro 14463
gen 14464
mp 14202 2087 14465
intro 14466
dne 14467
mp 14273 2087 14468
intro 14469
gen 14470
mp 14205 14262 14471
intro 14472
dne 14473
mp 14199 2087 14474
intro 14475
gen 14476
mp 14131 14188 14477
intro 14478
dne 14479
intro 14480
intro 14481
gen 14482
mp 14146 14184 14483
mp 14134 14138 14484
intro 14485
intro 14486
gen 14487
gen 14488
mp 837 14127 14489
intro 14490
s 163
* 17 14492
+ 14493 5
* 127 14494
s 14495
= 14496 1
* 17 17
* 5 14498
* 1 14499
+ 2515 2625
+ 14500 14501
+ 51 14502
s 757
* 14504 14492
= 1 14505
= 14505 1
+ 51 2625
+ 51 2515
* 14508 14509
+ 51 1570
+ 51 2518
* 14511 14512
= 14513 1
+ 14500 2625
+ 14509 14515
* 5 13229
+ 14517 1570
+ 14512 14518
= 14519 1
+ 2515 14515
+ 51 14521
+ 2518 14518
+ 51 14523
= 14524 371
+ 14517 1
+ 2518 14526
+ 2518 1
+ 14517 14528
= 14527 14529
+ 1565 8
+ 1565 1
+ 5 14532
= 14531 14533
all 14534
spec 34 2515 2087
spec 14535 14500 14536
spec 14530 2625 14537
refl 14522
law 14539
subst 14525 14521 14502 14538 14540
+ 14512 1
+ 51 14528
= 14542 14543
+ 2526 1
= 14545 3948
all 14546
spec 23 51 2087
spec 14547 2515 14548
spec 14544 14515 14549
subst 14520 14522 14503 14541 14550
* 51 14509
* 2625 14509
+ 14552 14553
* 51 14512
* 1570 14512
+ 14555 14556
= 14557 1
+ 14509 14553
+ 14512 14556
= 14560 14542
= 14556 1
+ 2625 14500
+ 1570 1
+ 1 1570
= 14564 14565
spec 15 2625 2087
spec 14566 14500 14567
* 2625 2515
+ 13521 14569
* 1570 51
* 1570 2518
+ 14571 14572
= 14573 1
+ 2625 14569
+ 1570 14572
= 14576 14564
= 14572 1
* 1 14498
* 5 14579
* 5 13228
* 17 14581
= 14582 1
* 64 14498
spec 13530 14498 13531
* 59 14498
* 69 13228
* 1 13228
= 14587 14588
= 70 2515
spec 66 5 2087
spec 14590 1 14591
refl 14586
law 14593
subst 14589 59 64 14592 14594
= 1 14587
spec 5495 1 5496
spec 84 14498 14597
subst 14596 14586 14580 14598 14594
subst 14583 14586 14584 14595 14599
subst 14583 14584 14500 14585 14600
* 17 2515
* 5 14602
* 127 2518
* 17 14604
= 14605 70
= 14604 1
* 2515 17
spec 5626 17 5627
* 70 17
* 163 127
= 14611 2552
refl 14610
law 14613
subst 14612 70 2515 5104 14614
= 1 14611
spec 5494 17 5637
subst 14616 14610 14602 14617 14614
subst 14607 14610 14608 14615 14618
subst 14607 14608 14579 14609 14619
refl 14603
law 14621
subst 14606 14602 14579 14620 14622
spec 7681 2515 7682
subst 14578 14603 14580 14623 14624
subst 14578 14580 14500 14601 14625
refl 14575
law 14627
subst 14577 14569 14500 14626 14628
+ 1 14572
= 14573 14630
spec 53 2625 2087
refl 14570
law 14633
subst 14631 13521 2625 14632 14634
subst 14574 14575 14563 14629 14635
* 1570 371
+ 14571 5619
= 14637 14638
* 1788 8
+ 5482 5647
= 14640 14641
all 14642
spec 74 2625 2087
spec 14643 51 14644
spec 14639 2515 14645
subst 14562 14570 14563 14636 14646
subst 14562 14563 14515 14568 14647
refl 14559
law 14649
subst 14561 14553 14515 14648 14650
+ 1 14556
= 14557 14652
= 14555 1
* 51 51
* 51 2515
+ 14655 14656
* 51 2518
+ 14655 14658
= 14659 1
+ 51 14656
+ 51 14658
= 14662 371
spec 56 2515 2087
refl 14661
law 14665
subst 14663 14656 2515 14664 14666
+ 1 14658
= 14659 14668
spec 56 51 2087
refl 14657
law 14671
subst 14669 14655 51 14670 14672
subst 14660 14661 14509 14667 14673
* 51 371
+ 14655 55
= 14675 14676
spec 14007 51 14008
spec 14677 2515 14678
subst 14654 14657 14509 14674 14679
refl 14554
law 14681
subst 14653 14552 14509 14680 14682
subst 14558 14559 14516 14651 14683
* 14511 1
+ 55 5619
= 14685 14686
spec 2546 2625 2547
spec 14687 14509 14688
subst 14514 14554 14516 14684 14689
subst 14514 14516 14503 14551 14690
* 14508 802
* 14511 14492
= 14693 14685
= 14492 1
+ 2515 51
= 14528 2537
spec 15 2515 2087
spec 14697 51 14698
s 2515
+ 2518 51
= 1 14701
= 14701 1
+ 2515 0
s 14704
+ 2518 0
s 14706
= 14707 208
add0 2515
law 14709
refl 14705
law 14711
subst 14708 14704 2515 14710 14712
addS 2515 0
law 14714
subst 14703 14705 14700 14713 14715
refl 14696
law 14717
subst 14702 14696 14700 14716 14718
= 14492 208
refl 802
law 14721
subst 14720 70 2515 5104 14722
subst 14695 14700 14696 14719 14723
subst 14695 14696 14509 14699 14724
refl 14692
law 14726
subst 14694 802 14509 14725 14727
* 1 14492
= 14505 14729
= 14504 1
+ 2625 51
spec 14566 51 14567
s 2625
+ 1570 51
= 1 14735
= 14735 1
+ 2625 0
s 14738
+ 1570 0
s 14740
= 14741 208
add0 2625
law 14743
refl 14739
law 14745
subst 14742 14738 2625 14744 14746
addS 2625 0
law 14748
subst 14737 14739 14734 14747 14749
refl 14732
law 14751
subst 14736 14732 14734 14750 14752
= 14504 208
refl 807
law 14755
subst 14754 69 2625 4854 14756
subst 14731 14734 14732 14753 14757
subst 14731 14732 14508 14733 14758
refl 808
law 14760
subst 14730 807 14508 14759 14761
subst 14507 14692 14510 14728 14762
subst 14507 14510 14503 14691 14763
subst 14506 808 14503 14764 14761
+ 14502 51
+ 2518 1570
+ 14517 14767
+ 14768 51
= 14769 1
+ 51 14501
+ 14500 14771
+ 14517 371
+ 51 14526
= 14773 14774
* 17 13250
+ 14776 8
+ 14776 1
+ 5 14778
= 14777 14779
all 14780
spec 34 14500 2087
spec 14781 51 14782
spec 14775 14501 14783
+ 14501 51
+ 14500 14785
+ 14767 51
+ 14517 14787
= 14788 14526
= 14787 1
+ 2515 14508
+ 2518 371
= 14792 14543
spec 14535 51 14536
spec 14793 2625 14794
+ 2515 14732
+ 2518 14735
= 14797 14528
refl 14796
law 14799
subst 14798 14732 14508 14733 14800
+ 14767 1
+ 2518 14564
= 14802 14803
+ 1565 5
+ 14805 1
= 14806 14531
all 14807
spec 23 2515 2087
spec 14808 2625 14809
spec 14804 51 14810
subst 14790 14796 14791 14801 14811
subst 14790 14791 14771 14795 14812
refl 14786
law 14814
subst 14789 14785 14771 14813 14815
+ 14768 1
+ 14517 14802
= 14817 14818
+ 14776 5
+ 14820 1
= 14821 14777
all 14822
spec 23 14500 2087
spec 14823 14501 14824
spec 14819 51 14825
subst 14770 14786 14772 14816 14826
subst 14770 14772 14503 14784 14827
s 14502
= 1 14769
+ 14502 0
s 14831
+ 14768 0
s 14833
= 14834 208
add0 14502
law 14836
refl 14832
law 14838
subst 14835 14831 14502 14837 14839
addS 14502 0
law 14841
subst 14770 14832 14829 14840 14842
refl 14766
law 14844
subst 14830 14766 14829 14843 14845
= 14496 208
= 14495 1
* 1 2625
+ 14849 5
+ 1 14850
* 17 14851
* 5 1570
+ 14853 17
+ 5 14854
* 127 14855
= 14856 1
* 17 14850
+ 70 14858
* 127 14854
+ 163 14860
= 14861 1
+ 2515 14858
+ 2518 14860
= 14864 14528
= 14860 1
* 17 14849
+ 14867 69
* 127 14853
+ 14869 757
= 14870 1
+ 14500 69
+ 14517 757
= 14873 14526
refl 14872
law 14875
subst 14874 69 2625 4854 14876
+ 1 757
= 14870 14878
= 14869 1
* 17 2625
* 1 14881
* 5 13905
= 14883 59
= 13905 1
* 2625 17
spec 7681 17 7682
* 69 17
= 13911 2552
refl 14888
law 14890
subst 14889 69 2625 4854 14891
= 1 13911
spec 7691 17 7692
subst 14893 14888 14881 14894 14891
subst 14885 14888 14886 14892 14895
subst 14885 14886 14499 14887 14896
refl 14882
law 14898
subst 14884 14881 14499 14897 14899
* 2515 2625
spec 5626 2625 5627
* 70 2625
* 163 1570
= 14904 5580
refl 14903
law 14906
subst 14905 70 2515 5104 14907
= 1 14904
spec 5494 2625 5637
subst 14909 14903 14867 14910 14907
subst 14880 14903 14901 14908 14911
subst 14880 14901 14882 14902 14912
subst 14880 14882 14500 14900 14913
refl 14868
law 14915
subst 14879 14867 14500 14914 14916
subst 14871 14872 14515 14877 14917
+ 14853 1
* 127 14919
+ 14869 701
= 14920 14921
spec 13436 14849 13437
spec 14922 5 14923
subst 14866 14868 14515 14918 14924
refl 14863
law 14926
subst 14865 14858 14515 14925 14927
+ 1 14860
= 14861 14929
refl 14859
law 14931
subst 14930 70 2515 5104 14932
subst 14862 14863 14521 14928 14933
spec 13436 1 13437
spec 12653 14850 14935
subst 14857 14859 14521 14934 14936
subst 14857 14521 14502 14538 14937
= 14495 701
= 14494 1
+ 14850 1
+ 14854 5
= 14942 1
+ 14849 13
+ 14853 8
+ 5 14919
= 14945 14946
* 17 1788
+ 14948 8
+ 14948 1
+ 5 14950
= 14949 14951
all 14952
spec 34 14849 2087
spec 14953 1 14954
spec 14947 5 14955
+ 14849 8
+ 14853 18
= 14958 14919
refl 14957
law 14960
subst 14959 8 13 8386 14961
+ 14854 1
+ 14853 25
= 14963 14964
+ 14948 5
+ 14966 1
= 14967 14949
all 14968
spec 23 14849 2087
spec 14969 5 14970
spec 14965 1 14971
subst 14943 14957 14944 14962 14972
subst 14943 14944 14851 14956 14973
= 14494 13
= 14493 1
* 5 14509
* 17 14512
= 14978 1
+ 5 14849
spec 2635 14849 2636
* 5 2515
+ 12638 14982
* 17 2518
+ 5021 14984
= 14985 1
+ 5 14982
+ 17 14984
= 14988 25
= 14984 1
* 64 17
spec 13530 17 13531
* 59 17
* 69 127
= 14994 2552
refl 14993
law 14996
subst 14995 59 64 14592 14997
= 1 14994
spec 84 17 14597
subst 14999 14993 14982 15000 14997
subst 14990 14993 14991 14998 15001
subst 14990 14991 14849 14992 15002
refl 14987
law 15004
subst 14989 14982 14849 15003 15005
+ 1 14984
= 14985 15007
refl 14983
law 15009
subst 15008 12638 5 12663 15010
subst 14986 14987 14980 15006 15011
spec 12670 2515 12671
subst 14979 14983 14980 15012 15013
subst 14979 14980 14850 14981 15014
= 14493 70
refl 803
law 15017
subst 15016 802 14509 14725 15018
subst 14976 14977 14850 15015 15019
refl 804
law 15021
subst 14975 803 14850 15020 15022
subst 14940 14941 14851 14974 15023
refl 805
law 15025
subst 14939 804 14851 15024 15026
subst 14848 14852 14502 14938 15027
refl 806
law 15029
subst 14847 805 14502 15028 15030
subst 14497 14829 14766 14846 15031
subst 14497 14766 14503 14828 15032
subst 14497 14503 808 14765 15033
gen 15034
gen 15035
gen 15036
mp 812 14491 15037
intro 15038
* 9740 5
* 10650 1
s 15041
= 15040 15042
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
= 58 255
imp 15050 89
all 15051
spec 11442 208 2087
spec 475 1 2087
mp 475 15053 15054
= 128 142
imp 15056 89
all 15057
imp 15058 89
spec 5805 127 5818
+ 208 5
= 15061 17
spec 817 5 2087
+ 6 17
= 15064 1
+ 51 13
+ 183 5
= 1 15067
= 15067 1
+ 3593 5
= 15070 1
+ 51 18
= 15072 371
refl 3948
law 15074
subst 15073 8 13 8386 15075
+ 3593 1
+ 51 25
= 15077 15078
spec 14547 5 14548
spec 15079 1 15080
subst 15071 3948 15066 15076 15081
= 15067 13
= 183 1
spec 2635 51 2636
= 1 3623
= 3623 1
= 3628 208
refl 2564
law 15089
subst 15088 2563 5 3139 15090
addS 5 0
law 15092
subst 15087 2564 6 15091 15093
refl 2558
law 15095
subst 15086 2558 6 15094 15096
subst 15084 2558 2526 15085 15097
refl 7
law 15099
subst 15083 6 2526 15098 15100
subst 15069 14545 15066 15082 15101
subst 15068 7 15066 15102 15100
+ 371 5
spec 14547 1 14548
spec 14546 5 15105
= 15064 42
refl 15061
law 15108
subst 15107 208 371 2577 15109
subst 15065 15104 15066 15106 15110
subst 15065 15066 7 15103 15111
subst 15065 7 17 2087 15112
mp 15062 15063 15113
intro 15114
mp 819 15060 15115
mp 15059 15116 2087
mp 1401 15055 15117
* 11584 5
s 14414
= 15119 15120
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
* 9740 1
* 9739 9739
* 9739 15129
s 15130
= 15128 15131
imp 15132 89
all 15133
= 371 9739
imp 15135 89
all 15136
imp 15137 89
spec 755 780 2087
= 371 261
imp 15140 89
all 15141
imp 15142 89
imp 692 15143
imp 6686 15144
spec 699 183 2087
spec 15145 255 15146
mp 6682 15147 12196
mp 5902 15148 2087
mp 15138 15139 15149
* 256 506
s 15151
* 15152 5
s 14399
= 15153 15154
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
* 253 17
* 253 11583
* 15162 15163
+ 15164 5
* 11584 15165
= 15166 15120
imp 15167 89
all 15168
imp 15169 89
* 276 9739
* 2428 15171
+ 15172 1
spec 15159 15173 2087
* 9740 15173
* 10650 15172
s 15176
= 15175 15177
spec 15168 15172 2087
= 15166 1
* 9740 15172
+ 15181 15128
* 11584 15164
+ 15183 15119
= 15184 1
+ 15181 15131
* 11583 11583
* 11583 15187
s 15188
+ 15183 15189
= 15190 1
* 889 15172
s 15192
+ 15181 15193
* 10563 15164
s 15195
+ 15183 15196
= 15197 1
+ 9740 889
* 15199 15172
s 15200
+ 11584 10563
* 15202 15164
s 15203
* 1 15164
s 15205
= 15204 15206
= 1 10678
= 10678 1
+ 276 183
* 15210 500
s 15211
+ 253 276
* 15213 391
s 15214
= 15215 1
+ 9739 889
s 15217
= 1 15202
+ 11584 1
+ 11583 1
s 15221
= 15220 15222
spec 11 9739 2087
spec 15223 889 15224
refl 15199
law 15226
subst 15219 15199 15218 15225 15227
= 15215 208
* 15213 1
+ 264 281
= 15230 15231
+ 256 5
* 15233 1
* 256 1
+ 15235 59
= 15234 15236
all 15237
spec 80 276 2087
spec 15238 183 15239
spec 15232 500 15240
refl 15212
law 15242
subst 15229 15211 15217 15241 15243
subst 15216 15218 15199 15228 15244
s 7557
= 10678 15246
+ 276 17
s 15248
= 1 15213
addS 276 17
law 15251
refl 15210
law 15253
subst 15250 15210 15249 15252 15254
= 256 208
+ 253 127
= 1 15257
refl 15248
law 15259
subst 15258 15248 142 2087 15260
refl 253
law 15262
subst 15256 142 15248 15261 15263
subst 12804 15249 15210 15255 15264
refl 10650
law 15266
subst 15247 253 15210 15265 15267
subst 15209 15212 15199 15245 15268
subst 15208 10650 15199 15269 15267
refl 15201
law 15271
subst 15207 15199 10650 15270 15272
+ 15181 15192
s 15274
+ 15183 15195
s 15276
= 15277 208
= 1 15203
* 15202 1
* 11584 1
* 10563 1
+ 15281 15282
= 15280 15283
+ 15152 5
* 15285 1
* 15152 1
+ 15287 59
= 15286 15288
all 15289
spec 80 9740 2087
spec 15290 889 15291
spec 15284 15172 15292
refl 15200
law 15294
subst 15279 15200 15274 15293 15295
refl 15275
law 15297
subst 15278 15274 15200 15296 15298
addS 15181 15192
law 15300
subst 15198 15275 15201 15299 15301
subst 15198 15201 15177 15273 15302
+ 15183 208
= 15190 15304
= 1 15195
= 15195 1
* 183 2428
* 500 15171
* 15308 15309
* 391 15163
* 1 15311
= 15312 15188
* 276 15162
= 1 15314
= 15314 1
* 276 6766
* 276 17
* 253 15318
= 15319 264
refl 15317
law 15321
subst 15320 6766 500 2087 15322
+ 14853 2518
+ 2625 15324
+ 5 15325
= 1 15319
= 15319 1
+ 5 2625
* 3595 15329
* 3650 13231
= 15331 1
+ 15329 15324
+ 13231 1
+ 17 14564
= 15334 15335
spec 12547 2625 12548
spec 15336 15324 15337
* 51 15329
* 127 15329
+ 15339 15340
* 51 13231
* 142 13231
+ 15342 15343
= 15344 1
+ 15329 15340
+ 13231 15343
= 15347 15334
= 15343 1
+ 2518 14853
+ 1 1565
= 14532 15351
spec 15 2518 2087
spec 15352 14853 15353
* 127 2625
+ 163 15355
* 142 1570
+ 161 15357
= 15358 1
+ 2518 15355
+ 1565 15357
= 15361 14532
= 15357 1
* 5 757
* 17 1433
= 15365 70
refl 15364
law 15367
subst 15366 757 1570 5589 15368
* 2518 17
spec 5491 17 5497
* 163 17
* 161 127
= 15373 2552
refl 15372
law 15375
subst 15374 163 2518 5504 15376
= 1 15373
spec 5510 17 5516
subst 15378 15372 15355 15379 15376
subst 15363 15372 15370 15377 15380
subst 15363 15370 15364 15371 15381
subst 15363 15364 14853 15369 15382
refl 15360
law 15384
subst 15362 15355 14853 15383 15385
+ 1 15357
= 15358 15387
refl 15356
law 15389
subst 15388 163 2518 5504 15390
subst 15359 15360 15350 15386 15391
* 142 25
+ 161 1339
= 15393 15394
* 255 8
+ 1304 1306
= 15396 15397
all 15398
spec 74 127 2087
spec 15399 5 15400
spec 15395 2625 15401
subst 15349 15356 15350 15392 15402
subst 15349 15350 15324 15354 15403
refl 15346
law 15405
subst 15348 15340 15324 15404 15406
+ 1 15343
= 15344 15408
= 15342 1
* 51 2625
+ 372 15411
+ 2533 13983
= 15413 1
+ 5 15411
+ 17 13983
= 15416 25
spec 56 2625 2087
refl 15415
law 15419
subst 15417 15411 2625 15418 15420
+ 1 13983
= 15413 15422
refl 15412
law 15424
subst 15423 372 5 2642 15425
subst 15414 15415 15329 15421 15426
spec 14003 2625 14009
subst 15410 15412 15329 15427 15428
refl 15341
law 15430
subst 15409 15339 15329 15429 15431
subst 15345 15346 15333 15407 15432
spec 14098 15329 14099
subst 15332 15341 15333 15433 15434
subst 15332 15333 15326 15338 15435
* 3595 6766
* 3650 15318
= 15438 14096
= 15318 1
* 3593 5
* 3595 17
= 15442 1
+ 372 69
+ 2533 757
= 15445 1
+ 5 69
+ 17 757
= 15448 25
refl 15447
law 15450
subst 15449 69 2625 4854 15451
= 15445 14878
refl 15444
law 15454
subst 15453 372 5 2642 15455
subst 15446 15447 15329 15452 15456
= 14078 14081
spec 2546 17 2547
spec 15458 5 15459
subst 15443 15444 15329 15457 15460
= 15318 2515
refl 6766
law 15463
subst 15462 183 3593 3640 15464
subst 15440 15441 15329 15461 15465
refl 15437
law 15467
subst 15439 6766 15329 15466 15468
* 1 15318
= 15319 15470
subst 15471 276 3595 13587 15322
subst 15328 15437 15330 15469 15472
subst 15328 15330 15326 15436 15473
subst 15327 15317 15326 15474 15322
+ 5 2518
* 3593 15476
+ 17 1565
* 3595 15478
= 15479 1
+ 2625 14853
+ 15476 15481
+ 1570 14948
+ 15478 15483
= 15484 1
+ 2518 15481
+ 5 15486
+ 1565 15483
+ 17 15488
= 15489 25
= 15488 1
+ 2625 15350
+ 1565 14948
+ 1570 15493
= 15494 14564
refl 15492
law 15496
subst 15495 15350 15324 15354 15497
+ 1565 14564
+ 1570 14532
= 15499 15500
+ 1791 8
+ 1791 1
+ 5 15503
= 15502 15504
all 15505
spec 34 2518 2087
spec 15506 2625 15507
spec 15501 14853 15508
subst 15491 15492 15325 15498 15509
refl 15487
law 15511
subst 15490 15486 15325 15510 15512
+ 15478 1
+ 17 14532
= 15514 15515
spec 12547 2518 12548
spec 15516 15481 15517
subst 15485 15487 15326 15513 15518
* 51 15476
* 17 15476
+ 15520 15521
* 51 15478
* 127 15478
+ 15523 15524
= 15525 1
+ 15476 15521
+ 15478 15524
= 15528 15514
= 15524 1
+ 69 14984
* 127 1565
+ 757 15532
= 15533 1
+ 2625 14984
+ 1570 15532
= 15536 14564
= 15532 1
* 2625 127
spec 7681 127 7682
* 757 142
= 15541 5501
refl 14994
law 15543
subst 15542 69 2625 4854 15544
= 1 15541
spec 7691 127 7692
subst 15546 14994 14984 15547 15544
subst 15538 14994 15539 15545 15548
subst 15538 15539 14853 15540 15549
refl 15535
law 15551
subst 15537 14984 14853 15550 15552
+ 1 15532
= 15533 15554
refl 15531
law 15556
subst 15555 69 2625 4854 15557
subst 15534 15535 15481 15553 15558
* 127 25
+ 757 701
= 15560 15561
spec 13436 5 13437
spec 15562 2518 15563
subst 15530 15531 15481 15559 15564
refl 15527
law 15566
subst 15529 15521 15481 15565 15567
+ 1 15524
= 15525 15569
= 15523 1
+ 372 14658
* 51 1565
+ 2533 15573
= 15574 1
+ 5 14658
+ 17 15573
= 15577 25
spec 56 2518 2087
refl 15576
law 15580
subst 15578 14658 2518 15579 15581
+ 1 15573
= 15574 15583
refl 15572
law 15585
subst 15584 372 5 2642 15586
subst 15575 15576 15476 15582 15587
spec 14003 2518 14009
subst 15571 15572 15476 15588 15589
refl 15522
law 15591
subst 15570 15520 15476 15590 15592
subst 15526 15527 15482 15568 15593
spec 15458 15476 15459
subst 15480 15522 15482 15594 15595
subst 15480 15482 15326 15519 15596
* 3593 2428
* 3595 15162
= 15599 14078
= 15162 1
* 3595 5
* 3650 17
= 15603 1
+ 372 163
+ 2533 161
= 15606 1
+ 5 163
+ 17 161
= 15609 25
refl 15608
law 15611
subst 15610 163 2518 5504 15612
+ 1 161
= 15606 15614
refl 15605
law 15616
subst 15615 372 5 2642 15617
subst 15607 15608 15476 15613 15618
spec 14098 5 14099
subst 15604 15605 15476 15619 15620
= 15162 2515
refl 2428
law 15623
subst 15622 276 3595 13587 15624
subst 15601 15602 15476 15621 15625
refl 15598
law 15627
subst 15600 2428 15476 15626 15628
* 1 15162
= 15314 15630
refl 15308
law 15632
subst 15631 183 3593 3640 15633
subst 15316 15598 15477 15629 15634
subst 15316 15477 15326 15597 15635
subst 15316 15326 15317 15475 15636
subst 15316 15317 9739 15323 15637
subst 15315 15308 9739 15638 15633
* 11583 1
= 15640 15188
= 1 15311
= 15311 1
* 500 276
* 15644 9739
* 391 253
* 15646 11583
* 1 11583
= 15647 15648
spec 7558 276 7559
refl 15645
law 15651
subst 15649 15644 9739 15650 15652
= 1 15647
* 15646 1
* 391 264
= 15655 15656
spec 7586 276 7587
spec 15657 9739 15658
subst 15654 15645 15309 15659 15652
subst 15643 15645 15129 15653 15660
refl 15309
law 15662
subst 15642 15309 15129 15661 15663
refl 15130
law 15665
subst 15641 15129 15309 15664 15666
subst 15313 9739 15308 15639 15667
* 15162 1
* 10563 15669
* 15314 4739
= 15670 15671
* 10609 59
* 261 6084
= 15673 15674
all 15675
* 256 17
* 15677 59
* 572 70
= 15678 15679
all 15680
all 15681
spec 763 183 2087
spec 15682 500 15683
spec 15676 2428 15684
spec 15672 15171 15685
subst 15307 15310 15130 15668 15686
refl 15192
law 15688
subst 15306 15192 15130 15687 15689
refl 15186
law 15691
subst 15305 15130 15192 15690 15692
subst 15191 15194 15177 15303 15693
+ 15183 1
= 15184 15695
refl 15182
law 15697
subst 15696 15128 15131 2087 15698
subst 15185 15186 15177 15694 15699
+ 15164 1
* 11584 15701
+ 15183 15281
= 15702 15703
* 15152 8
+ 15153 15287
= 15705 15706
all 15707
spec 74 9740 2087
spec 15708 15172 15709
spec 15704 1 15710
subst 15180 15182 15177 15700 15711
mp 15178 15179 15712
intro 15713
mp 15170 15174 15714
intro 15715
mp 15161 2087 15716
intro 15717
gen 15718
mp 15134 15150 15719
intro 15720
dne 15721
mp 15127 2087 15722
intro 15723
gen 15724
mp 15052 15118 15725
intro 15726
dne 15727
mp 15049 2087 15728
intro 15729
gen 15730
mp 248 2087 15731
intro 15732
dne 15733
intro 15734
intro 15735
intro 15736
intro 15737
gen 15738
gen 15739
gen 15740
gen 15741
mp 801 15039 15742
intro 15743
* 1433 69
= 15745 1
* 127 83
* 127 69
* 142 15748
= 15749 1
* 127 13529
* 161 163
= 1 15752
spec 5510 70 5516
refl 759
law 15755
subst 15753 759 15751 15754 15756
= 15749 1339
= 15748 1
* 17 163
= 1 15760
= 15760 1
= 15760 70
refl 13529
law 15764
subst 15763 70 2515 5104 15765
subst 15762 14982 14849 15003 15766
subst 15761 13529 14849 15767 15765
* 17 64
= 15355 1
* 1 69
= 15364 59
refl 15771
law 15773
subst 15772 69 2625 4854 15774
* 2515 5
spec 5626 5 5627
* 70 5
= 15372 2515
refl 15778
law 15780
subst 15779 70 2515 5104 15781
= 1 15372
spec 5494 5 5637
subst 15783 15778 15769 15784 15781
subst 15770 15778 15776 15782 15785
subst 15770 15776 15771 15777 15786
subst 15770 15771 14849 15775 15787
= 15748 701
refl 83
law 15790
subst 15789 59 64 14592 15791
subst 15759 15769 14849 15788 15792
subst 15759 14849 13529 15768 15793
refl 15747
law 15795
subst 15758 83 13529 15794 15796
subst 15750 15751 759 15757 15797
spec 13919 59 13920
subst 15746 15747 759 15798 15799
gen 15800
gen 15801
gen 15802
gen 15803
mp 764 15744 15804
intro 15805
* 17 14498
s 15807
= 6769 15808
imp 15809 89
all 15810
imp 15811 89
s 59
* 6 15813
= 15814 750
spec 15810 15813 2087
s 64
* 208 15817
* 1 1
* 1 15819
s 15820
= 15818 15821
* 6 5
s 15823
* 404 15824
= 15825 1
+ 15819 15820
+ 15819 15827
+ 15819 15828
+ 1 15829
+ 1 15830
+ 1 15831
+ 51 15832
+ 51 15833
* 208 208
* 208 15835
s 15836
* 6 6
* 6 15838
s 15839
= 1 15840
= 15840 1
+ 15833 51
+ 748 749
+ 748 15844
+ 748 15845
+ 5 15846
+ 5 15847
+ 5 15848
+ 51 15849
+ 15850 51
= 15851 1
+ 15832 51
+ 51 15853
+ 15849 51
+ 51 15855
= 15856 371
= 15855 1
+ 51 15831
+ 1 15859
spec 3949 15831 3951
+ 15831 51
+ 1 15862
+ 15848 51
+ 5 15864
= 15865 8
= 15864 1
+ 51 15830
+ 1 15868
spec 3949 15830 3951
+ 15830 51
+ 1 15871
+ 15847 51
+ 5 15873
= 15874 8
= 15873 1
+ 51 15829
+ 1 15877
spec 3949 15829 3951
+ 15829 51
+ 1 15880
+ 15846 51
+ 5 15882
= 15883 8
= 15882 1
+ 51 15828
+ 15819 15886
+ 748 371
+ 748 1
+ 51 15889
= 15888 15890
+ 14498 8
+ 14498 1
+ 5 15893
= 15892 15894
all 15895
spec 34 15819 2087
spec 15896 51 15897
spec 15891 15828 15898
+ 15828 51
+ 15819 15900
+ 15845 51
+ 748 15902
= 15903 15889
= 15902 1
+ 51 15827
+ 15819 15906
spec 15891 15827 15898
+ 15827 51
+ 15819 15909
+ 15844 51
+ 748 15911
= 15912 15889
= 15911 1
+ 51 15820
+ 15819 15915
spec 15891 15820 15898
+ 15820 51
+ 15819 15918
+ 749 51
+ 748 15920
= 15921 15889
+ 749 1
+ 1 749
= 15923 15924
spec 15 15820 2087
spec 15925 51 15926
refl 15919
law 15928
subst 15922 15918 15915 15927 15929
+ 15844 1
+ 748 15923
= 15931 15932
+ 14498 5
+ 15934 1
= 15935 15892
all 15936
spec 23 15819 2087
spec 15937 15820 15938
spec 15933 51 15939
subst 15914 15919 15916 15930 15940
subst 15914 15916 15906 15917 15941
refl 15910
law 15943
subst 15913 15909 15906 15942 15944
+ 15845 1
+ 748 15931
= 15946 15947
spec 15937 15827 15938
spec 15948 51 15949
subst 15905 15910 15907 15945 15950
subst 15905 15907 15886 15908 15951
refl 15901
law 15953
subst 15904 15900 15886 15952 15954
+ 15846 1
+ 748 15946
= 15956 15957
spec 15937 15828 15938
spec 15958 51 15959
subst 15885 15901 15887 15955 15960
subst 15885 15887 15877 15899 15961
refl 15881
law 15963
subst 15884 15880 15877 15962 15964
+ 15847 1
+ 5 15956
= 15966 15967
spec 22 15829 3962
spec 15968 51 15969
subst 15876 15881 15878 15965 15970
subst 15876 15878 15868 15879 15971
refl 15872
law 15973
subst 15875 15871 15868 15972 15974
+ 15848 1
+ 5 15966
= 15976 15977
spec 22 15830 3962
spec 15978 51 15979
subst 15867 15872 15869 15975 15980
subst 15867 15869 15859 15870 15981
refl 15863
law 15983
subst 15866 15862 15859 15982 15984
+ 15849 1
+ 5 15976
= 15986 15987
spec 22 15831 3962
spec 15988 51 15989
subst 15858 15863 15860 15985 15990
subst 15858 15860 15833 15861 15991
refl 15854
law 15993
subst 15857 15853 15833 15992 15994
+ 15850 1
+ 51 15986
= 15996 15997
spec 14547 15832 14548
spec 15998 51 15999
subst 15852 15854 15834 15995 16000
s 15833
= 1 15851
+ 15833 0
s 16004
+ 15850 0
s 16006
= 16007 208
add0 15833
law 16009
refl 16005
law 16011
subst 16008 16004 15833 16010 16012
addS 15833 0
law 16014
subst 15852 16005 16002 16013 16015
refl 15843
law 16017
subst 16003 15843 16002 16016 16018
= 15840 208
= 15839 1
+ 1 15819
+ 1 16022
+ 51 16023
* 371 16024
+ 5 748
+ 5 16026
+ 51 16027
* 2526 16028
= 16029 1
+ 1 15828
+ 16024 16031
+ 5 15845
+ 16028 16033
= 16034 1
+ 16023 16031
+ 51 16036
+ 16027 16033
+ 51 16038
= 16039 371
= 16038 1
+ 16022 16031
+ 1 16042
+ 16026 16033
+ 5 16044
= 16045 8
= 16044 1
+ 15819 16031
+ 1 16048
+ 748 16033
+ 5 16050
= 16051 8
+ 748 8
+ 5 15889
= 16053 16054
spec 15896 1 15897
spec 16055 15828 16056
refl 16049
law 16058
subst 16052 16048 15830 16057 16059
+ 16026 1
= 16061 16054
spec 22 15819 3962
spec 16062 16031 16063
subst 16047 16049 15831 16060 16064
refl 16043
law 16066
subst 16046 16042 15831 16065 16067
+ 16027 1
+ 5 16061
= 16069 16070
spec 22 16022 3962
spec 16071 16031 16072
subst 16041 16043 15832 16068 16073
refl 16037
law 16075
subst 16040 16036 15832 16074 16076
+ 16028 1
+ 51 16069
= 16078 16079
spec 14547 16023 14548
spec 16080 16031 16081
subst 16035 16037 15833 16077 16082
* 51 16024
* 1 16024
+ 16084 16085
* 51 16028
* 5 16028
+ 16087 16088
= 16089 1
+ 16024 16085
+ 16028 16088
= 16092 16078
= 16088 1
* 1 16023
+ 52 16095
* 5 16027
+ 12638 16097
= 16098 1
+ 1 16095
+ 5 16097
= 16101 8
= 16097 1
* 1 16022
+ 15819 16104
* 5 16026
+ 748 16106
= 16107 15889
* 5 8
+ 748 59
= 16109 16110
spec 73 1 12691
spec 16111 15819 16112
refl 16105
law 16114
subst 16108 16104 15827 16113 16115
spec 16111 16022 16112
subst 16103 16105 15828 16116 16117
refl 16100
law 16119
subst 16102 16095 15828 16118 16120
+ 1 16097
= 16098 16122
refl 16096
law 16124
subst 16123 52 1 12699 16125
subst 16099 16100 16031 16121 16126
spec 12706 16023 12707
subst 16094 16096 16031 16127 16128
refl 16091
law 16130
subst 16093 16085 16031 16129 16131
+ 1 16088
= 16089 16133
= 16087 1
* 51 16023
+ 14655 16136
* 51 16027
+ 14655 16138
= 16139 1
+ 51 16136
+ 51 16138
= 16142 371
= 16138 1
* 51 16022
+ 55 16145
* 51 16026
+ 372 16147
= 16148 1
+ 1 16145
+ 5 16147
= 16151 8
= 16147 1
* 51 15819
+ 55 16154
* 51 748
+ 372 16156
= 16157 1
+ 1 16154
+ 5 16156
= 16160 8
spec 56 15819 2087
refl 16159
law 16163
subst 16161 16154 15819 16162 16164
+ 1 16156
= 16157 16166
refl 16155
law 16168
subst 16167 55 1 13159 16169
subst 16158 16159 16022 16165 16170
spec 14007 1 14008
spec 14006 15819 16172
subst 16153 16155 16022 16171 16173
refl 16150
law 16175
subst 16152 16145 16022 16174 16176
+ 1 16147
= 16148 16178
refl 16146
law 16180
subst 16179 55 1 13159 16181
subst 16149 16150 16023 16177 16182
spec 14006 16022 16172
subst 16144 16146 16023 16183 16184
refl 16141
law 16186
subst 16143 16136 16023 16185 16187
+ 1 16138
= 16139 16189
refl 16137
law 16191
subst 16190 14655 51 14670 16192
subst 16140 16141 16024 16188 16193
spec 14677 16023 14678
subst 16135 16137 16024 16194 16195
refl 16086
law 16197
subst 16134 16084 16024 16196 16198
subst 16090 16091 16032 16132 16199
spec 2545 16024 2548
subst 16030 16086 16032 16200 16201
subst 16030 16032 15833 16083 16202
* 371 15835
* 2526 15838
= 16205 2543
= 15838 1
* 371 371
* 2526 2526
= 16209 1
+ 371 16022
spec 14546 16022 15105
* 1 371
+ 14675 16213
* 51 2526
* 5 2526
+ 16215 16216
= 16217 1
+ 371 16213
+ 2526 16216
= 16220 14545
= 16216 1
+ 52 15819
+ 12638 748
+ 1 748
= 16224 16225
refl 16223
law 16227
subst 16226 52 1 12699 16228
spec 12706 1 12707
subst 16222 16223 16022 16229 16230
refl 16219
law 16232
subst 16221 16213 16022 16231 16233
+ 1 16216
= 16217 16235
= 16215 1
+ 14655 372
= 16238 1
+ 51 55
+ 51 372
= 16241 371
refl 16240
law 16243
subst 16242 55 1 13159 16244
+ 1 372
= 16238 16246
refl 14676
law 16248
subst 16247 14655 51 14670 16249
subst 16239 16240 371 16245 16250
spec 14677 1 14678
subst 16237 14676 371 16251 16252
refl 16214
law 16254
subst 16236 14675 371 16253 16255
subst 16218 16219 16211 16234 16256
spec 2545 371 2548
subst 16210 16214 16211 16257 16258
subst 16210 16211 16024 16212 16259
* 371 208
* 2526 6
= 16262 2543
refl 16261
law 16264
subst 16263 208 371 2577 16265
* 1 6
= 15838 16267
refl 15835
law 16269
subst 16268 208 371 2577 16270
subst 16207 16261 16208 16266 16271
subst 16207 16208 16024 16260 16272
refl 16204
law 16274
subst 16206 15835 16024 16273 16275
* 1 15838
= 15839 16277
refl 15836
law 16279
subst 16278 208 371 2577 16280
subst 16021 16204 16025 16276 16281
subst 16021 16025 15833 16203 16282
refl 15837
law 16284
subst 16020 15836 15833 16283 16285
subst 15842 16002 15843 16019 16286
subst 15842 15843 15834 16001 16287
subst 15841 15837 15834 16288 16285
+ 51 371
+ 51 16022
* 16290 16291
+ 51 2526
+ 51 16026
* 16293 16294
= 16295 1
+ 1 16031
+ 51 16297
+ 16291 16298
+ 5 16033
+ 51 16300
+ 16294 16301
= 16302 1
+ 16022 16298
+ 51 16304
+ 16026 16301
+ 51 16306
= 16307 371
= 16306 1
+ 15819 16298
+ 1 16310
+ 748 16301
+ 5 16312
= 16313 8
= 16312 1
+ 15819 16297
+ 51 16316
+ 748 16300
+ 51 16318
= 16319 371
= 16318 1
spec 16055 16031 16056
subst 16321 16049 15831 16060 16322
refl 16317
law 16324
subst 16320 16316 15831 16323 16325
spec 15891 16297 15898
subst 16315 16317 15859 16326 16327
refl 16311
law 16329
subst 16314 16310 15859 16328 16330
spec 16062 16298 16063
subst 16309 16311 15860 16331 16332
subst 16309 15860 15833 15861 16333
refl 16305
law 16335
subst 16308 16304 15833 16334 16336
+ 16294 1
+ 51 16061
= 16338 16339
spec 14547 16022 14548
spec 16340 16298 16341
subst 16303 16305 15834 16337 16342
* 51 16291
* 371 16291
+ 16344 16345
* 51 16294
* 2526 16294
+ 16347 16348
= 16349 1
+ 16291 16345
+ 16294 16348
= 16352 16338
= 16348 1
+ 1 15827
+ 16291 16355
+ 5 15844
+ 16294 16357
= 16358 1
+ 16022 16355
+ 51 16360
+ 16026 16357
+ 51 16362
= 16363 371
= 16362 1
+ 15819 16355
+ 1 16366
+ 748 16357
+ 5 16368
= 16369 8
spec 16055 15827 16056
refl 16367
law 16372
subst 16370 16366 16031 16371 16373
spec 16062 16355 16063
subst 16365 16367 16297 16374 16375
refl 16361
law 16377
subst 16364 16360 16297 16376 16378
spec 16340 16355 16341
subst 16359 16361 16298 16379 16380
* 1 16291
+ 16344 16382
* 5 16294
+ 16347 16384
= 16385 1
+ 16291 16382
+ 16294 16384
= 16388 16338
= 16384 1
+ 52 16104
+ 12638 16106
= 16392 1
+ 1 16104
+ 5 16106
= 16395 8
refl 16394
law 16397
subst 16396 16104 15827 16113 16398
+ 1 16106
= 16392 16400
refl 16391
law 16402
subst 16401 52 1 12699 16403
subst 16393 16394 16355 16399 16404
spec 12706 16022 12707
subst 16390 16391 16355 16405 16406
refl 16387
law 16408
subst 16389 16382 16355 16407 16409
+ 1 16384
= 16385 16411
= 16347 1
+ 14655 16145
+ 14655 16147
= 16415 1
+ 51 16145
+ 51 16147
= 16418 371
refl 16417
law 16420
subst 16419 16145 16022 16174 16421
= 16415 16178
refl 16414
law 16424
subst 16423 14655 51 14670 16425
subst 16416 16417 16291 16422 16426
spec 14677 16022 14678
subst 16413 16414 16291 16427 16428
refl 16383
law 16430
subst 16412 16344 16291 16429 16431
subst 16386 16387 16356 16410 16432
spec 2545 16291 2548
subst 16354 16383 16356 16433 16434
subst 16354 16356 16298 16381 16435
refl 16351
law 16437
subst 16353 16345 16298 16436 16438
+ 1 16348
= 16349 16440
refl 16346
law 16442
subst 16441 16344 16291 16429 16443
subst 16350 16351 16299 16439 16444
* 16293 1
+ 55 2543
= 16446 16447
spec 2546 371 2547
spec 16448 16291 16449
subst 16296 16346 16299 16445 16450
subst 16296 16299 15834 16343 16451
* 208 1
s 16453
* 16290 16454
* 16293 15824
= 16456 16446
= 15824 1
+ 16022 51
+ 16026 51
= 16460 1
+ 51 15819
+ 1 16462
spec 3949 15819 3951
+ 15819 51
+ 1 16465
+ 748 51
+ 5 16467
= 16468 8
= 15889 16225
spec 15 15819 2087
spec 16470 51 16471
refl 16466
law 16473
subst 16469 16465 16462 16472 16474
spec 16062 51 16063
subst 16461 16466 16463 16475 16476
subst 16461 16463 16291 16464 16477
s 16022
= 1 16460
+ 16022 0
s 16481
+ 16026 0
s 16483
= 16484 208
add0 16022
law 16486
refl 16482
law 16488
subst 16485 16481 16022 16487 16489
addS 16022 0
law 16491
subst 16461 16482 16479 16490 16492
refl 16459
law 16494
subst 16480 16459 16479 16493 16495
= 15824 208
= 15823 1
* 371 1
* 2526 5
= 16500 1
+ 55 15819
+ 372 748
= 16503 16225
refl 16502
law 16505
subst 16504 55 1 13159 16506
spec 2545 1 2548
subst 16501 16502 16022 16507 16508
= 15823 64
refl 16453
law 16511
subst 16510 208 371 2577 16512
subst 16498 16499 16022 16509 16513
refl 16454
law 16515
subst 16497 16453 16022 16514 16516
subst 16458 16479 16459 16496 16517
subst 16458 16459 16291 16478 16518
refl 16455
law 16520
subst 16457 16454 16291 16519 16521
* 1 15824
= 15825 16523
s 208
= 404 1
+ 371 51
+ 2526 51
= 16528 1
+ 51 2555
+ 51 2558
= 16531 371
refl 16530
law 16533
subst 16532 2555 371 2557 16534
spec 14546 51 15105
subst 16529 16530 16290 16535 16536
s 371
= 1 16528
+ 371 0
s 16540
+ 2526 0
s 16542
= 16543 208
add0 371
law 16545
refl 16541
law 16547
subst 16544 16540 371 16546 16548
addS 371 0
law 16550
subst 16529 16541 16538 16549 16551
refl 16527
law 16553
subst 16539 16527 16538 16552 16554
= 404 208
refl 16525
law 16557
subst 16556 208 371 2577 16558
subst 16526 16538 16527 16555 16559
subst 16526 16527 16290 16537 16560
* 16525 16454
refl 16562
law 16563
subst 16524 16525 16290 16561 16564
subst 15826 16455 16292 16522 16565
subst 15826 16292 15834 16452 16566
subst 15826 15834 15837 16289 16567
subst 15822 208 5 8904 16568
mp 15815 15816 16569
intro 16570
mp 15812 2087 16571
intro 16572
gen 16573
mp 211 8897 16574
intro 16575
dne 16576
intro 16577
gen 16578
mp 756 15806 16579
intro 16580
spec 213 1 2087
mp 207 16582 7041
intro 16583
gen 16584
mp 747 16581 16585
intro 16586
= 8 276
imp 16588 89
all 16589
imp 16590 89
imp 16591 731
imp 692 16592
all 16593
imp 16594 735
imp 16595 89
imp 16596 89
imp 692 16597
imp 16598 89
imp 16599 89
all 16600
imp 16601 89
imp 743 16602
all 16603
imp 1189 731
imp 692 16605
all 16606
imp 16607 215
imp 16608 89
imp 16609 89
imp 692 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
ind 743
= 59 183
imp 16617 89
all 16618
imp 16619 89
imp 1189 16620
imp 692 16621
all 16622
imp 117 89
imp 16623 16624
imp 16625 89
imp 16626 89
imp 475 16627
imp 16628 89
spec 16613 208 2087
mp 475 2087 15054
= 371 0
imp 16632 89
all 16633
imp 16634 89
spec 196 0 2087
spec 6695 1 6696
spec 6694 0 16637
mp 692 16638 2087
mp 1189 16639 2087
mp 16635 16636 16640
intro 16641
dne 16642
intro 16643
intro 16644
gen 16645
mp 16623 2087 16646
mp 117 16647 11954
intro 16648
mp 16626 16631 16649
intro 16650
mp 16629 16630 16651
intro 16652
mp 16615 16616 16653
= 8 253
imp 16655 89
all 16656
imp 16657 89
imp 16658 731
imp 692 16659
all 16660
imp 936 89
imp 16661 16662
imp 16663 89
imp 16664 89
imp 692 16665
imp 16666 89
imp 16667 89
all 16668
imp 16669 89
* 5 183
= 371 16671
imp 16672 89
all 16673
imp 16674 89
* 17 276
= 59 16676
imp 16677 89
all 16678
imp 16679 89
imp 16591 16680
imp 692 16681
all 16682
= 128 16671
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
imp 16683 16688
imp 16689 89
imp 16690 89
imp 16675 16691
imp 16692 89
spec 16668 16267 2087
spec 699 1 2087
spec 698 6 16695
mp 692 16696 2087
spec 475 5 2087
mp 7061 16697 16698
mp 16675 2087 16699
= 1 183
imp 16701 89
spec 5006 183 5008
imp 772 399
imp 692 16704
spec 16705 1 2087
mp 692 16706 2087
spec 714 17 5798
spec 224 183 14379
mp 16591 16709 2087
mp 16702 16710 2087
mp 293 16708 16711
mp 727 16707 16712
mp 731 16703 16713
mp 16680 2087 16714
intro 16715
= 64 16671
spec 16678 5 2087
= 2515 16676
subst 1153 1 183 2087 7038
* 1 276
= 281 16721
spec 66 183 2087
spec 16722 5 16723
subst 16719 183 1 16720 16724
mp 16717 16718 16725
intro 16726
mp 16680 2087 16727
intro 16728
mp 16702 16716 16729
intro 16730
dne 16731
intro 16732
intro 16733
gen 16734
mp 16683 2087 16735
= 8 16671
imp 16737 89
all 16738
imp 16739 89
spec 11110 1 11111
spec 12116 16267 16741
mp 136 16742 2087
spec 722 1 2087
spec 721 6 16744
mp 7061 16745 16698
mp 16740 16743 16746
mp 16687 16736 16747
intro 16748
mp 16690 16700 16749
intro 16750
mp 16693 16694 16751
intro 16752
intro 16753
mp 136 2087 2087
intro 16755
intro 16756
mp 736 2087 16757
intro 16758
dne 16759
mp 136 16754 16760
intro 16761
mp 734 2087 2087
intro 16763
intro 16764
mp 736 2087 16765
intro 16766
dne 16767
mp 734 16762 16768
intro 16769
mp 737 2087 2087
intro 16771
intro 16772
mp 739 2087 16773
intro 16774
dne 16775
mp 737 16770 16776
intro 16777
mp 739 2087 11278
intro 16779
dne 16780
mp 692 16778 16781
intro 16782
mp 740 16783 2087
mp 16670 2087 16784
intro 16785
gen 16786
mp 742 2087 16787
intro 16788
dne 16789
intro 16790
gen 16791
mp 16604 16654 16792
gen 16793
mp 745 16587 16794
intro 16795
+ 5021 1
= 16797 69
imp 16798 89
all 16799
imp 16800 89
= 25 5021
imp 16802 89
all 16803
imp 16804 89
= 128 13426
imp 16806 89
all 16807
imp 16808 89
+ 13426 1
= 16810 5
imp 16811 89
all 16812
imp 16813 89
imp 16814 136
imp 16809 16815
spec 12117 12638 12118
spec 16816 59 16817
= 5 12638
imp 1449 136
spec 125 5 2087
spec 16820 12638 16821
= 1 5021
refl 12638
law 16824
subst 16823 12638 5 12663 16825
mp 16819 16822 16826
mp 16805 16818 16827
= 16810 163
imp 16829 89
all 16830
imp 16831 89
imp 692 16832
imp 5682 16833
= 162 1337
imp 16835 89
all 16836
imp 16837 89
imp 123 16838
imp 12165 16839
all 16840
= 6277 163
imp 16842 89
all 16843
imp 16844 89
imp 123 16845
imp 6737 16846
all 16847
all 16848
spec 172 5 2087
spec 16849 5 16850
spec 16841 51 16851
spec 16834 1 16852
mp 5678 16853 5704
mp 692 16854 2087
mp 16801 16828 16855
intro 16856
gen 16857
gen 16858
mp 723 16796 16859
intro 16860
+ 3623 1
= 16862 2558
imp 16863 89
all 16864
imp 16865 89
= 3675 18
imp 16867 89
all 16868
imp 16869 89
imp 16870 12114
all 16871
spec 181 5 2087
spec 16872 1 16873
spec 179 51 16874
= 184 2558
imp 16876 89
all 16877
imp 16878 89
= 16862 183
imp 16880 89
all 16881
imp 16882 89
+ 3625 1
= 16884 276
imp 16885 89
all 16886
imp 16887 89
= 16884 5
imp 16889 89
all 16890
imp 16891 89
imp 5813 16892
imp 16888 16893
+ 3662 1
= 16895 17
imp 16896 89
all 16897
imp 16898 89
= 16895 5
imp 16900 89
all 16901
imp 16902 89
imp 123 16903
imp 16899 16904
all 16905
spec 140 2558 2087
spec 16906 6 16907
spec 16894 2555 16908
= 2558 6
imp 15087 16892
spec 125 2558 2087
spec 16911 6 16912
refl 6
law 16914
subst 16701 6 2526 15098 16915
subst 15087 2526 6 16916 15085
mp 16910 16913 16917
mp 16883 16909 16918
= 7 2558
imp 16920 89
all 16921
imp 16922 89
imp 201 5813
imp 6754 16924
spec 11363 208 11364
spec 16925 2555 16926
mp 188 16927 2087
= 208 2555
imp 2554 201
spec 125 208 2087
spec 16930 2555 16931
subst 2559 2555 371 2557 2575
subst 2554 371 2555 16933 2577
mp 16929 16932 16934
mp 16923 16928 16935
mp 16879 16919 16936
mp 16866 16875 16937
intro 16938
gen 16939
gen 16940
mp 716 16861 16941
intro 16942
= 1339 757
imp 16944 89
all 16945
imp 16946 89
* 127 64
= 16948 69
spec 16945 64 2087
* 142 2625
= 16951 1
* 701 5
* 1337 17
= 16954 2515
refl 16953
law 16956
subst 16955 701 17 2087 16957
= 1 16954
spec 5609 5 5610
subst 16959 16953 16948 16960 16957
subst 16952 16953 69 16958 16961
mp 16949 16950 16962
intro 16963
mp 16947 2087 16964
intro 16965
gen 16966
mp 704 2087 16967
intro 16968
dne 16969
intro 16970
gen 16971
gen 16972
gen 16973
mp 713 16943 16974
intro 16975
+ 14655 1
= 16977 69
imp 16978 89
all 16979
imp 16980 89
= 371 14655
imp 16982 89
all 16983
imp 16984 89
= 16977 5
imp 16986 89
all 16987
imp 16988 89
imp 16989 692
imp 16985 16990
spec 6695 14655 6696
spec 16991 59 16992
= 51 14655
= 51 1
imp 16995 692
spec 125 51 2087
spec 16996 14655 16997
= 1 14655
refl 14655
law 17000
subst 16999 14655 51 14670 17001
mp 16994 16998 17002
mp 16985 16993 17003
= 16977 163
imp 17005 89
all 17006
imp 17007 89
imp 692 17008
imp 874 17009
= 12176 1337
imp 17011 89
all 17012
imp 17013 89
imp 123 17014
imp 768 17015
all 17016
spec 12191 5 12192
spec 17017 51 17018
spec 17010 1 17019
mp 688 17020 2087
mp 692 17021 2087
mp 16981 17004 17022
intro 17023
intro 17024
gen 17025
gen 17026
mp 700 16976 17027
intro 17028
= 0 379
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
imp 377 17034
imp 17035 89
= 0 414
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
imp 412 17041
imp 17042 89
imp 4909 17043
imp 4909 89
= 0 428
imp 17046 89
all 17047
imp 17048 89
imp 17049 89
imp 427 17050
imp 17051 89
imp 17045 17052
imp 17053 89
imp 17044 17054
imp 17055 89
imp 11340 17056
imp 390 17057
all 17058
all 17059
imp 17036 89
imp 17060 17061
imp 17062 89
imp 17063 89
imp 17036 17064
imp 17065 89
imp 17066 89
all 17067
imp 17068 89
spec 681 0 2087
* 51 0
s 17071
= 371 17072
imp 17073 89
all 17074
imp 17075 89
* 1 17072
+ 17077 0
= 0 17078
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
imp 17076 17083
imp 17084 89
* 183 0
s 17086
= 7 17087
imp 17088 89
all 17089
imp 17090 89
* 1 17087
+ 17092 5
= 0 17093
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
imp 17091 17098
imp 17099 89
* 406 0
s 17101
= 405 17102
imp 17103 89
all 17104
imp 17105 89
* 1 17102
+ 17107 6
= 0 17108
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
imp 17106 17113
imp 17114 89
imp 1072 17115
= 7 17102
imp 17117 89
all 17118
imp 17119 89
+ 17107 5
= 0 17121
imp 17122 89
all 17123
imp 17124 89
imp 17125 89
imp 17120 17126
imp 17127 89
imp 1073 17128
imp 17129 89
imp 17116 17130
imp 17131 89
imp 17100 17132
imp 390 17133
all 17134
all 17135
imp 17085 89
imp 17136 17137
imp 17138 89
imp 17139 89
imp 17085 17140
imp 17141 89
spec 17067 0 2087
+ 51 0
= 17144 17072
spec 17074 0 2087
= 17144 1
= 1 17072
= 17072 208
mul0 51
law 17150
refl 17072
law 17152
subst 17149 17071 0 17151 17153
subst 17148 17072 51 17154 17153
add0 51
law 17156
subst 17147 51 17072 17155 17157
mp 17145 17146 17158
intro 17159
mp 17076 2087 17160
* 0 17072
+ 17162 0
= 0 17163
spec 17080 0 2087
= 1 17163
= 17163 1
+ 0 0
add0 0
law 17169
= 17163 2561
= 17162 1
* 0 51
spec 49 51 2087
= 17162 48
refl 17162
law 17176
subst 17175 17072 51 17154 17177
subst 17172 17173 0 17174 17178
refl 17163
law 17180
subst 17171 17162 0 17179 17181
subst 17167 17168 0 17170 17182
subst 17166 17163 0 17183 17181
mp 17164 17165 17184
intro 17185
mp 17082 17161 17186
intro 17187
mp 17085 2087 17188
mp 17136 2087 11376
mp 17085 17190 17188
intro 17191
mp 17139 17189 17192
intro 17193
mp 17142 17143 17194
intro 17195
mp 17069 17070 17196
intro 17197
gen 17198
mp 684 17029 17199
intro 17200
imp 1150 119
imp 4395 17202
all 17203
all 17204
imp 653 17205
all 17206
imp 2464 3042
imp 17208 89
imp 17209 89
imp 386 17210
imp 17211 89
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
all 17216
imp 17217 89
imp 2475 119
imp 17218 17219
all 17220
all 17221
ind 653
imp 3023 206
spec 470 17 2087
spec 17224 1 17225
mp 2475 17226 2087
subst 1153 1 0 17227 7038
spec 17224 5 17225
mp 17218 17229 2087
subst 1449 0 1 17228 17230
intro 17231
intro 17232
gen 17233
gen 17234
mp 17222 17223 17235
= 17 208
imp 4425 17237
imp 4427 1449
imp 17239 89
imp 17238 17240
imp 17241 89
imp 17242 89
imp 4774 17243
imp 17244 89
imp 17245 89
all 17246
= 444 3413
imp 17248 89
all 17249
imp 17250 89
+ 3418 127
= 17 17252
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
imp 17251 17257
imp 17258 89
imp 17259 89
imp 4436 17260
imp 17261 89
imp 17262 89
imp 386 17263
imp 17264 89
imp 17265 89
all 17266
imp 17267 89
imp 17268 89
all 17269
imp 17270 89
imp 4463 209
imp 4465 119
imp 17273 89
imp 17272 17274
imp 17275 89
imp 17276 89
imp 17271 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 4423 17282
imp 4502 209
imp 4504 119
imp 17285 89
imp 17284 17286
imp 17287 89
imp 17288 89
imp 9172 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
imp 9234 17294
all 17295
spec 624 127 2087
spec 17296 17 17297
spec 17283 5 17298
mp 4395 17299 2087
imp 4463 17237
imp 4465 1449
imp 17302 89
imp 17301 17303
imp 17304 89
imp 17305 89
imp 17271 17306
imp 17307 89
imp 17308 89
all 17309
imp 9779 3408
all 17311
all 17312
* 3248 5
s 17314
= 444 17315
imp 17316 89
all 17317
imp 17318 89
* 1 17315
+ 17320 127
= 17 17321
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
imp 17319 17326
imp 17327 89
imp 17328 89
imp 17313 17329
imp 17330 89
imp 17331 89
imp 386 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 17337 89
all 17338
imp 17339 89
imp 9518 209
imp 9520 119
imp 17342 89
imp 17341 17343
imp 17344 89
imp 17345 89
imp 17340 17346
imp 17347 89
imp 17348 89
all 17349
imp 17350 89
imp 4461 17351
imp 3503 587
imp 17353 89
imp 17354 89
imp 386 17355
imp 17356 89
imp 17357 89
all 17358
imp 17359 89
imp 17360 89
all 17361
imp 17362 89
imp 3530 209
imp 3532 119
imp 17365 89
imp 17364 17366
imp 17367 89
imp 17368 89
imp 17363 17369
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
imp 3827 17374
all 17375
spec 624 142 2087
spec 17376 127 17377
spec 17352 5 17378
mp 9132 17379 2087
= 127 17
mp 17302 2087 2087
intro 17382
intro 17383
mp 17304 2087 17384
intro 17385
dne 17386
mp 4465 17387 2087
subst 1217 17 1 17388 7075
= 1910 17315
imp 17390 89
all 17391
imp 17392 89
+ 17320 255
= 17 17394
imp 17395 89
all 17396
imp 17397 89
imp 17398 89
imp 17393 17399
imp 17400 89
imp 17401 89
imp 17313 17402
imp 17403 89
imp 17404 89
imp 386 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
imp 17410 89
all 17411
imp 17412 89
imp 17340 1449
imp 17413 17414
= 184 1970
imp 17416 89
all 17417
imp 17418 89
imp 17419 3500
all 17420
all 17421
* 3439 5
s 17423
= 254 17424
imp 17425 89
all 17426
imp 17427 89
* 1 17424
+ 17429 142
= 17 17430
imp 17431 89
all 17432
imp 17433 89
imp 17434 89
imp 17428 17435
imp 17436 89
imp 17437 89
imp 17422 17438
imp 17439 89
imp 17440 89
imp 386 17441
imp 17442 89
imp 17443 89
all 17444
imp 17445 89
imp 17446 89
all 17447
imp 17448 89
= 444 17424
imp 17450 89
all 17451
imp 17452 89
+ 17429 127
= 17 17454
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
imp 17453 17459
imp 17460 89
imp 17461 89
imp 17422 17462
imp 17463 89
imp 17464 89
imp 386 17465
imp 17466 89
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
all 17471
imp 17472 89
imp 17473 119
imp 17449 17474
all 17475
spec 17476 5 2087
spec 17415 1 17477
mp 4447 17478 2087
mp 17271 17479 2087
subst 1449 1 17 17389 17480
= 127 6
imp 4463 17482
imp 4465 1448
imp 17484 89
imp 17483 17485
mp 17484 2087 2087
intro 17487
intro 17488
mp 17486 2087 17489
intro 17490
dne 17491
mp 4465 17492 2087
subst 8532 5 17 17481 17493
mp 17381 2087 17494
intro 17495
mp 17301 2087 2087
intro 17497
intro 17498
mp 17304 2087 17499
intro 17500
dne 17501
mp 4463 17502 2087
subst 1217 17 208 17503 7075
= 183 208
subst 17505 5 1 17480 16915
subst 15084 208 17 17504 17506
mp 17483 2087 2087
intro 17508
intro 17509
mp 17486 2087 17510
intro 17511
dne 17512
mp 4463 17513 2087
subst 8532 6 17 17507 17514
mp 17381 2087 17515
intro 17516
mp 4465 17496 17517
intro 17518
dne 17519
intro 17520
mp 17305 2087 2087
intro 17522
intro 17523
mp 17307 2087 17524
intro 17525
dne 17526
mp 17305 17521 17527
intro 17528
mp 17271 2087 2087
intro 17530
intro 17531
mp 17307 2087 17532
intro 17533
dne 17534
mp 17271 17529 17535
intro 17536
mp 17308 17537 2087
mp 17381 2087 17538
intro 17539
gen 17540
mp 17310 17380 17541
intro 17542
dne 17543
intro 17544
mp 17242 2087 2087
intro 17546
intro 17547
mp 17244 2087 17548
intro 17549
dne 17550
mp 17242 17545 17551
intro 17552
mp 4774 2087 2087
intro 17554
intro 17555
mp 17244 2087 17556
intro 17557
dne 17558
mp 4774 17553 17559
intro 17560
mp 17245 17561 2087
mp 37 2087 17562
intro 17563
gen 17564
mp 17247 17300 17565
intro 17566
dne 17567
intro 17568
intro 17569
gen 17570
gen 17571
intro 17572
gen 17573
mp 17207 17236 17574
gen 17575
mp 655 17201 17576
intro 17577
imp 17247 89
= 127 208
imp 4463 17580
imp 4465 6473
imp 17582 89
imp 17581 17583
imp 17584 89
imp 17585 89
imp 17271 17586
imp 17587 89
imp 17588 89
all 17589
imp 17590 89
s 15677
= 7 17592
imp 17593 89
all 17594
imp 17595 89
* 1 17592
+ 17597 5
= 127 17598
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
imp 17596 17603
imp 17604 89
imp 17605 89
all 17606
imp 9550 89
all 17608
imp 17609 89
all 17610
spec 498 5 2087
spec 17611 1 17612
spec 496 127 17613
imp 9518 5449
imp 9520 8532
imp 17616 89
imp 17615 17617
imp 17618 89
imp 17619 89
imp 17340 17620
imp 17621 89
imp 17622 89
all 17623
imp 17624 89
spec 17623 1 2087
= 142 379
imp 17627 89
all 17628
imp 17629 89
imp 17630 89
imp 377 17631
imp 17632 89
= 500 315
imp 17634 89
all 17635
imp 17636 89
imp 17637 89
imp 313 17638
imp 17639 89
= 500 414
imp 17641 89
all 17642
imp 17643 89
imp 17644 89
imp 412 17645
imp 17646 89
imp 2127 17647
= 500 428
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
imp 427 17653
imp 17654 89
imp 2129 17655
imp 17656 89
imp 17648 17657
imp 17658 89
imp 17640 17659
imp 2260 17660
all 17661
all 17662
= 184 2265
imp 17664 89
all 17665
imp 17666 89
+ 2270 17
= 142 17668
imp 17669 89
all 17670
imp 17671 89
imp 17672 89
imp 17667 17673
imp 17674 89
imp 17675 89
imp 17663 17676
imp 17677 89
imp 17678 89
imp 17633 17679
imp 17680 89
imp 17681 89
all 17682
imp 17683 89
spec 17269 17 2087
= 371 9629
imp 17686 89
all 17687
imp 17688 89
+ 9634 0
= 127 17690
imp 17691 89
all 17692
imp 17693 89
imp 17694 89
imp 17689 17695
imp 17696 89
* 406 142
s 17698
= 405 17699
imp 17700 89
all 17701
imp 17702 89
* 1 17699
+ 17704 6
= 255 17705
imp 17706 89
all 17707
imp 17708 89
imp 17709 89
imp 17703 17710
imp 17711 89
imp 561 17712
= 7 17699
imp 17714 89
all 17715
imp 17716 89
+ 17704 5
= 255 17718
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
imp 17717 17723
imp 17724 89
imp 563 17725
imp 17726 89
imp 17713 17727
imp 17728 89
imp 1045 17729
imp 554 17730
all 17731
all 17732
imp 17733 17606
imp 17734 89
imp 17735 89
imp 17697 17736
imp 17737 89
spec 17682 5 2087
mp 17697 2087 2087
= 444 3248
imp 17741 89
all 17742
imp 17743 89
imp 2125 607
all 17745
* 1079 255
s 17747
= 405 17748
imp 17749 89
all 17750
imp 17751 89
* 1 17748
+ 17753 6
= 500 17754
imp 17755 89
all 17756
imp 17757 89
imp 17758 89
imp 17752 17759
imp 17760 89
imp 17746 17761
imp 17746 89
= 7 17748
imp 17764 89
all 17765
imp 17766 89
+ 17753 5
= 500 17768
imp 17769 89
all 17770
imp 17771 89
imp 17772 89
imp 17767 17773
imp 17774 89
imp 17763 17775
imp 17776 89
imp 17762 17777
imp 17778 89
imp 10648 17779
imp 17744 17780
* 406 500
s 17782
= 405 17783
imp 17784 89
all 17785
imp 17786 89
* 1 17783
+ 17788 6
= 391 17789
imp 17790 89
all 17791
imp 17792 89
imp 17793 89
imp 17787 17794
imp 17795 89
imp 2774 17796
= 7 17783
imp 17798 89
all 17799
imp 17800 89
+ 17788 5
= 391 17802
imp 17803 89
all 17804
imp 17805 89
imp 17806 89
imp 17801 17807
imp 17808 89
imp 2776 17809
imp 17810 89
imp 17797 17811
imp 17812 89
imp 903 17813
imp 3443 17814
all 17815
spec 17816 5 2087
spec 17781 1 17817
= 8151 1115
imp 17819 89
all 17820
imp 17821 89
imp 10886 5813
imp 6528 17823
spec 11363 500 11364
spec 17824 501 17825
mp 554 17826 2087
spec 117 500 2087
mp 17822 17827 17828
mp 1119 17818 17829
mp 1045 17830 2087
intro 17831
intro 17832
gen 17833
gen 17834
mp 17733 2087 17835
mp 17605 17836 2087
intro 17837
mp 17735 17740 17838
intro 17839
mp 17738 17739 17840
intro 17841
mp 17684 17685 17842
intro 17843
mp 17271 2087 17844
* 1123 17
s 17846
= 405 17847
imp 17848 89
all 17849
imp 17850 89
* 1 17847
+ 17852 6
= 127 17853
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
imp 17851 17858
imp 17859 89
= 254 17847
imp 17861 89
all 17862
imp 17863 89
+ 17852 142
= 127 17865
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
imp 17864 17870
imp 17871 89
* 3353 127
s 17873
= 1910 17874
imp 17875 89
all 17876
imp 17877 89
* 1 17874
+ 17879 255
= 142 17880
imp 17881 89
all 17882
imp 17883 89
imp 17884 89
imp 17878 17885
imp 17886 89
= 7 17874
imp 17888 89
all 17889
imp 17890 89
+ 17879 5
= 142 17892
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
imp 17891 17897
imp 17898 89
imp 17899 8532
imp 17887 17900
* 3447 142
s 17902
= 184 17903
imp 17904 89
all 17905
imp 17906 89
* 1 17903
+ 17908 17
= 255 17909
imp 17910 89
all 17911
imp 17912 89
imp 17913 89
imp 17907 17914
imp 17915 89
= 7 17903
imp 17917 89
all 17918
imp 17919 89
+ 17908 5
= 255 17921
imp 17922 89
all 17923
imp 17924 89
imp 17925 89
imp 17920 17926
imp 17927 89
imp 17928 119
imp 17916 17929
all 17930
imp 10648 119
imp 10636 17932
all 17933
all 17934
= 391 344
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
imp 342 17940
imp 17941 89
= 391 356
imp 17943 89
all 17944
imp 17945 89
imp 17946 89
imp 355 17947
imp 17948 89
imp 17949 119
imp 17942 17950
all 17951
all 17952
all 17953
spec 369 17 2087
spec 17954 5 17955
spec 17935 253 17956
spec 17931 127 17957
spec 17901 208 17958
mp 17872 17959 2087
imp 4463 17860
= 7 17847
imp 17962 89
all 17963
imp 17964 89
+ 17852 5
= 127 17966
imp 17967 89
all 17968
imp 17969 89
imp 17970 89
imp 17965 17971
imp 17972 89
imp 4465 17973
imp 17974 89
imp 17961 17975
= 1910 256
imp 17977 89
all 17978
imp 17979 89
= 6827 501
imp 17981 89
all 17982
imp 17983 89
* 501 127
s 17985
= 7 17986
imp 17987 89
all 17988
imp 17989 89
* 1 17986
+ 17991 5
= 142 17992
imp 17993 89
all 17994
imp 17995 89
imp 17996 89
imp 17990 17997
imp 17998 89
= 405 17874
imp 18000 89
all 18001
imp 18002 89
+ 17879 6
= 142 18004
imp 18005 89
all 18006
imp 18007 89
imp 18008 89
imp 18003 18009
imp 18010 89
imp 9518 18011
imp 9520 17899
imp 18013 89
imp 18012 18014
imp 18015 89
imp 17999 18016
imp 17984 18017
imp 1119 17730
all 18019
spec 18020 142 2087
spec 18018 1 18021
spec 107 253 2087
mp 17980 18022 18023
mp 17605 18024 2087
mp 17961 2087 2087
intro 18026
intro 18027
mp 17976 18025 18028
intro 18029
dne 18030
mp 4463 18031 2087
mp 17860 17960 18032
intro 18033
mp 17581 2087 18034
spec 17901 1 17958
mp 17872 18036 2087
mp 17974 2087 2087
intro 18038
intro 18039
mp 17976 18025 18040
intro 18041
dne 18042
mp 4465 18043 2087
mp 17973 18037 18044
intro 18045
mp 17582 18035 18046
intro 18047
mp 17585 17845 18048
intro 18049
mp 17588 17626 18050
intro 18051
mp 17625 2087 18052
intro 18053
gen 18054
mp 17607 17614 18055
intro 18056
dne 18057
intro 18058
mp 538 2087 2087
intro 18060
intro 18061
mp 540 2087 18062
intro 18063
dne 18064
mp 538 18059 18065
intro 18066
mp 522 2087 2087
intro 18068
intro 18069
mp 540 2087 18070
intro 18071
dne 18072
mp 522 18067 18073
intro 18074
mp 541 2087 2087
intro 18076
intro 18077
mp 543 2087 18078
intro 18079
dne 18080
mp 541 18075 18081
intro 18082
mp 543 2087 10382
intro 18084
dne 18085
mp 386 18083 18086
intro 18087
mp 544 18088 2087
mp 17591 2087 18089
intro 18090
gen 18091
mp 546 2087 18092
intro 18093
dne 18094
mp 17579 2087 18095
intro 18096
gen 18097
mp 549 2087 18098
intro 18099
dne 18100
intro 18101
gen 18102
gen 18103
gen 18104
mp 625 17578 18105
intro 18106
imp 331 89
all 18108
+ 851 5
= 18110 17
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
imp 355 18115
imp 18116 89
imp 18117 89
all 18118
imp 18119 89
spec 487 2624 2087
spec 18120 17 18121
imp 363 89
all 18123
imp 18124 89
spec 18123 1 2087
= 18110 255
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
imp 355 18131
imp 18132 89
imp 18133 363
* 781 1
+ 18135 5
= 18136 500
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
imp 9394 18141
imp 18142 89
imp 18143 9403
all 18144
= 324 391
imp 18146 89
all 18147
imp 18148 89
imp 18149 89
imp 313 18150
imp 18151 89
= 391 315
imp 18153 89
all 18154
imp 18155 89
imp 18156 89
imp 313 18157
imp 18158 89
imp 18152 18159
all 18160
all 18161
spec 492 127 2087
spec 18162 17 18163
spec 18145 5 18164
spec 18134 1 18165
mp 331 18166 2087
mp 322 18126 18167
intro 18168
mp 18125 2087 18169
intro 18170
gen 18171
mp 18109 18122 18172
intro 18173
dne 18174
gen 18175
gen 18176
gen 18177
mp 499 18107 18178
intro 18179
mp 313 2087 2087
intro 18181
intro 18182
mp 330 2087 18183
intro 18184
dne 18185
mp 313 2087 18186
mp 328 2087 2087
intro 18188
intro 18189
mp 330 2087 18190
intro 18191
dne 18192
spec 346 1 2087
+ 12059 17
= 18195 42
= 851 343
spec 66 309 2087
spec 18197 1 18198
refl 324
law 18200
subst 18196 323 314 18199 18201
= 1 18195
subst 18203 324 142 2087 18201
subst 6746 324 315 18202 18204
mp 316 18194 18205
intro 18206
mp 348 2087 18207
intro 18208
gen 18209
mp 327 18193 18210
intro 18211
dne 18212
mp 319 18187 18213
intro 18214
intro 18215
gen 18216
gen 18217
gen 18218
gen 18219
mp 493 18180 18220
intro 18221
= 294 183
imp 18223 89
all 18224
imp 18225 89
imp 18226 89
imp 293 18227
imp 18228 89
imp 18229 89
all 18230
imp 18231 89
imp 486 18232
all 18233
= 8909 0
imp 18235 89
all 18236
imp 18237 89
imp 18238 89
imp 8908 18239
imp 18240 89
imp 18241 89
all 18242
imp 18243 89
ind 486
+ 58 0
= 18246 0
imp 18247 89
all 18248
imp 18249 89
imp 18250 89
imp 475 18251
imp 18252 89
spec 18242 0 2087
* 208 0
+ 18255 0
= 18256 0
spec 18248 0 2087
* 6 0
+ 18259 0
= 18260 1
mul0 208
law 18262
add0 18255
law 18264
subst 18261 18255 0 18263 18265
mp 18257 18258 18266
intro 18267
mp 18250 16631 18268
intro 18269
mp 18253 18254 18270
intro 18271
mp 18244 18245 18272
+ 264 5
= 18274 276
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
imp 5797 18279
imp 18280 89
imp 18281 89
all 18282
imp 18283 89
mp 480 2087 2087
intro 18285
intro 18286
mp 482 2087 18287
intro 18288
dne 18289
+ 15235 5
= 18291 253
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
imp 8935 18296
imp 18297 89
imp 18298 89
all 18299
imp 18300 89
= 6 276
imp 18302 89
= 9668 253
imp 18304 89
all 18305
imp 18306 89
+ 264 183
= 18308 276
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
imp 18307 18313
imp 18314 89
spec 18299 6 2087
imp 15084 89
= 1080 5
imp 18318 89
all 18319
imp 18320 89
imp 18317 18321
imp 5813 18322
spec 225 6 2087
spec 18323 276 18324
mp 11312 18325 2087
mp 18303 18326 2087
mp 18307 2087 18327
+ 281 6
= 18329 183
spec 18310 1 2087
+ 261 183
= 18332 1
s 294
+ 261 17
s 18335
= 18336 208
refl 18334
law 18338
subst 18337 294 17 2087 18339
addS 281 5
law 18341
subst 18333 18334 183 18340 18342
mp 18330 18331 18343
intro 18344
mp 18312 18328 18345
intro 18346
mp 18315 18316 18347
intro 18348
mp 18301 2087 18349
intro 18350
+ 264 0
= 18352 276
imp 18353 89
all 18354
imp 18355 89
imp 18356 89
imp 6686 18357
imp 18358 89
spec 18299 0 2087
spec 475 127 2087
mp 6686 2087 18361
* 276 208
+ 18363 0
= 18364 183
spec 18354 208 2087
* 253 6
+ 18367 0
= 18368 1
+ 281 276
+ 261 253
= 18371 1
+ 64 1
+ 64 183
= 18373 18374
= 1 253
subst 16701 6 276 2087 16915
refl 276
law 18378
subst 18376 276 6 18377 18379
+ 58 6
refl 18381
law 18382
subst 18375 6 276 18380 18383
subst 18372 18329 183 18343 18384
mulS 276 1
law 18386
add0 18363
law 18388
subst 18369 18363 18370 18387 18389
subst 18369 18370 183 18385 18390
mp 18365 18366 18391
intro 18392
mp 18356 18362 18393
intro 18394
mp 18359 18360 18395
intro 18396
mp 18301 2087 18397
intro 18398
mp 18303 18351 18399
intro 18400
dne 18401
mp 18301 2087 18402
intro 18403
gen 18404
mp 479 18290 18405
intro 18406
dne 18407
intro 18408
mp 293 2087 2087
intro 18410
intro 18411
mp 482 2087 18412
intro 18413
dne 18414
mp 293 18409 18415
mp 18284 2087 18416
intro 18417
gen 18418
mp 485 2087 18419
intro 18420
dne 18421
intro 18422
gen 18423
mp 18234 18273 18424
gen 18425
mp 488 18222 18426
intro 18427
gen 7067
mp 476 18428 18429
intro 18430
= 254 9629
imp 18432 89
all 18433
imp 18434 89
+ 9634 142
= 127 18436
imp 18437 89
all 18438
imp 18439 89
imp 18440 89
imp 18435 18441
imp 18442 89
imp 9642 6473
imp 18443 18444
= 184 9592
imp 18446 89
all 18447
imp 18448 89
+ 9597 17
= 142 18450
imp 18451 89
all 18452
imp 18453 89
imp 18454 89
imp 18449 18455
imp 18456 89
= 7 9592
imp 18458 89
all 18459
imp 18460 89
+ 9597 5
= 142 18462
imp 18463 89
all 18464
imp 18465 89
imp 18466 89
imp 18461 18467
imp 18468 89
imp 18469 119
imp 18457 18470
all 18471
= 500 344
imp 18473 89
all 18474
imp 18475 89
imp 18476 89
imp 342 18477
imp 18478 89
= 500 356
imp 18480 89
all 18481
imp 18482 89
imp 18483 89
imp 355 18484
imp 18485 89
imp 18486 119
imp 18479 18487
all 18488
all 18489
all 18490
spec 369 5 2087
spec 18491 1 18492
spec 367 0 18493
spec 18472 17 18494
spec 18445 0 18495
mp 456 18496 2087
mp 386 18497 2087
intro 18498
mp 456 2087 2087
intro 18500
intro 18501
mp 458 2087 18502
intro 18503
dne 18504
mp 456 18499 18505
intro 18506
mp 443 2087 2087
intro 18508
intro 18509
mp 458 2087 18510
intro 18511
dne 18512
mp 443 18507 18513
intro 18514
mp 459 2087 2087
intro 18516
intro 18517
mp 461 2087 18518
intro 18519
dne 18520
mp 459 18515 18521
intro 18522
mp 461 2087 10382
intro 18524
dne 18525
mp 386 18523 18526
intro 18527
mp 462 18528 2087
mp 1216 2087 18529
intro 18530
gen 18531
mp 464 2087 18532
intro 18533
dne 18534
mp 1236 2087 18535
intro 18536
gen 18537
mp 467 2087 18538
intro 18539
dne 18540
intro 18541
gen 18542
gen 18543
mp 471 18431 18544
intro 18545
+ 851 17
= 18547 255
imp 18548 89
all 18549
imp 18550 89
imp 18551 89
imp 342 18552
imp 18553 89
+ 12218 127
= 18555 500
imp 18556 89
all 18557
imp 18558 89
imp 18559 89
imp 12040 18560
imp 18561 89
= 7 2489
imp 18563 89
all 18564
imp 18565 89
+ 12218 5
= 18567 500
imp 18568 89
all 18569
imp 18570 89
imp 18571 89
imp 18566 18572
imp 18573 89
imp 18574 1449
imp 18562 18575
+ 12230 17
= 18577 391
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
imp 11449 18582
imp 18583 89
= 7 11445
imp 18585 89
all 18586
imp 18587 89
+ 12230 5
= 18589 391
imp 18590 89
all 18591
imp 18592 89
imp 18593 89
imp 18588 18594
imp 18595 89
imp 18596 119
imp 18584 18597
all 18598
= 282 506
imp 18600 89
all 18601
imp 18602 89
imp 18603 89
imp 280 18604
imp 18605 89
= 294 506
imp 18607 89
all 18608
imp 18609 89
imp 18610 89
imp 293 18611
imp 18612 89
imp 18613 119
imp 18606 18614
all 18615
all 18616
spec 306 142 2087
spec 18617 308 18618
spec 18599 5 18619
spec 18576 1 18620
+ 11423 5
= 500 18622
imp 18623 89
all 18624
imp 18625 89
imp 18626 89
imp 18566 18627
imp 18628 89
imp 18629 18574
+ 12252 5
= 18631 391
imp 18632 89
all 18633
imp 18634 89
imp 18635 89
imp 894 18636
imp 18637 89
imp 903 18638
all 18639
= 506 315
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
imp 313 18645
imp 18646 89
= 324 506
imp 18648 89
all 18649
imp 18650 89
imp 18651 89
imp 313 18652
imp 18653 89
imp 18647 18654
all 18655
all 18656
spec 335 142 2087
spec 18657 127 18658
spec 18640 17 18659
spec 18630 5 18660
mp 351 18661 2087
mp 18554 18621 18662
spec 18630 1 18660
mp 363 18664 2087
mp 18133 18663 18665
intro 18666
intro 18667
gen 18668
gen 18669
gen 18670
gen 18671
gen 18672
mp 370 18546 18673
intro 18674
mp 321 2087 18183
intro 18676
dne 18677
mp 313 2087 18678
spec 18549 1 2087
= 18195 1
subst 18681 315 142 11984 18202
mp 325 18680 18682
intro 18683
mp 18551 2087 18684
intro 18685
gen 18686
mp 318 11977 18687
intro 18688
dne 18689
mp 328 18679 18690
intro 18691
intro 18692
gen 18693
gen 18694
gen 18695
gen 18696
mp 336 18675 18697
intro 18698
imp 266 89
all 18700
= 262 18335
= 3918 2529
= 142 127
imp 18703 18704
spec 6866 17 6867
spec 18705 261 18706
+ 15677 142
= 18708 1
= 500 1
+ 15235 127
+ 15677 127
= 18711 18712
imp 727 1449
imp 136 18714
spec 229 5 2087
spec 18715 1 18716
= 444 256
imp 18718 89
all 18719
imp 18720 89
= 254 501
imp 18722 89
all 18723
imp 18724 89
+ 572 127
= 18726 500
+ 15235 142
= 18728 500
imp 18729 219
imp 18727 18730
imp 18725 18731
= 1910 1115
imp 18733 89
all 18734
imp 18735 89
+ 2264 142
= 18737 391
* 501 1
+ 18739 255
= 18740 391
imp 18741 219
imp 18738 18742
imp 18736 18743
all 18744
= 6827 3248
imp 18746 89
all 18747
imp 18748 89
+ 3412 255
= 18750 506
* 1115 1
+ 18752 17
= 18753 506
imp 18754 219
imp 18751 18755
imp 18749 18756
all 18757
all 18758
= 254 3439
imp 18760 89
all 18761
imp 18762 89
+ 17314 127
= 18764 555
* 3248 1
+ 18766 17
= 18767 555
imp 18768 219
imp 18765 18769
imp 18763 18770
all 18771
all 18772
all 18773
all 6795
spec 274 255 2087
spec 18775 142 18776
spec 18774 17 18777
spec 18759 127 18778
spec 18745 1 18779
spec 18732 5 18780
mp 18721 18781 2087
mp 266 18782 2087
mp 263 18783 2087
mp 123 18717 18784
= 1910 501
imp 18786 89
all 18787
imp 18788 89
= 18708 500
= 18711 500
imp 18791 727
imp 18790 18792
imp 18789 18793
= 6827 1115
imp 18795 89
all 18796
imp 18797 89
+ 2264 255
= 18799 391
+ 18739 142
= 18801 391
imp 18802 219
imp 18800 18803
imp 18798 18804
all 18805
= 6840 3248
imp 18807 89
all 18808
imp 18809 89
+ 3412 500
= 18811 506
imp 18812 18755
imp 18810 18813
all 18814
all 18815
spec 18774 127 18777
spec 18816 17 18817
spec 18806 5 18818
spec 18794 1 18819
mp 260 18820 2087
mp 263 18821 2087
mp 266 18822 2087
mp 219 18785 18823
subst 1237 5 1 18824 3555
subst 1153 1 5 18825 7038
refl 18335
law 18827
subst 18713 5 1 18826 18828
= 1 18726
refl 265
law 18831
subst 18830 265 255 2087 18832
subst 18710 265 18335 18829 18833
subst 18709 255 18335 18834 2087
mp 18702 18707 18835
mp 17381 2087 18836
intro 18837
gen 18838
mp 18701 2087 18839
intro 18840
dne 18841
mp 37 2087 18842
intro 18843
gen 18844
mp 285 2087 18845
intro 18846
dne 18847
intro 18848
mp 298 2087 2087
intro 18850
intro 18851
mp 300 2087 18852
intro 18853
dne 18854
mp 298 18849 18855
intro 18856
mp 300 2087 18412
intro 18858
dne 18859
mp 293 18857 18860
intro 18861
mp 301 18862 2087
intro 18863
mp 286 2087 2087
intro 18865
intro 18866
mp 288 2087 18867
intro 18868
dne 18869
mp 286 18864 18870
intro 18871
intro 8951
intro 18873
mp 288 2087 18874
intro 18875
dne 18876
mp 280 18872 18877
intro 18878
mp 289 18879 2087
intro 18880
intro 18881
gen 18882
gen 18883
gen 18884
gen 18885
mp 307 18699 18886
intro 18887
s 18708
+ 18889 1
= 18890 18708
imp 18891 89
all 18892
imp 18893 89
spec 196 262 2087
+ 18726 1
= 18896 18708
imp 18897 89
all 18898
imp 18899 89
= 18890 18726
imp 18901 89
all 18902
imp 18903 89
+ 17985 255
s 18905
+ 18906 1
* 501 17
+ 18908 142
= 18907 18909
imp 18910 89
all 18911
imp 18912 89
+ 18909 1
= 18914 5
imp 18915 89
all 18916
imp 18917 89
= 18907 5
imp 18919 89
all 18920
imp 18921 89
imp 18918 18922
imp 18913 18923
* 1115 142
+ 18925 500
s 18926
+ 18927 1
= 18928 17
imp 18929 89
all 18930
imp 18931 89
= 18928 5
imp 18933 89
all 18934
imp 18935 89
imp 123 18936
imp 18932 18937
all 18938
s 262
spec 140 18940 2087
spec 18939 265 18941
spec 18924 262 18942
+ 15677 256
+ 18944 1
= 18945 18726
imp 18946 89
all 18947
imp 18948 89
= 18890 18944
imp 18950 89
all 18951
imp 18952 89
+ 17985 501
= 18907 18954
imp 18955 89
all 18956
imp 18957 89
+ 18954 1
= 18959 5
imp 18960 89
all 18961
imp 18962 89
imp 18963 18922
imp 18958 18964
spec 18939 18371 18941
spec 18965 265 18966
+ 15677 253
+ 18968 1
= 18969 18944
imp 18970 89
all 18971
imp 18972 89
= 18890 18968
imp 18974 89
all 18975
imp 18976 89
+ 17985 256
= 18907 18978
imp 18979 89
all 18980
imp 18981 89
+ 18978 1
= 18983 5
imp 18984 89
all 18985
imp 18986 89
imp 18987 18922
imp 18982 18988
+ 261 276
spec 18939 18990 18941
spec 18989 18371 18991
= 18940 18990
= 18889 1
imp 18994 18922
spec 125 18940 2087
spec 18995 18990 18996
= 1 18968
addS 261 127
law 18999
refl 18990
law 19001
subst 18998 18990 18940 19000 19002
mp 18993 18997 19003
mp 18977 18992 19004
+ 15677 1
= 19006 15677
imp 19007 89
all 19008
imp 19009 89
+ 17985 1
= 19011 17985
imp 19012 89
all 19013
imp 19014 89
+ 17985 5
= 18983 19016
imp 19017 89
all 19018
imp 19019 89
imp 6930 19020
imp 19015 19021
+ 18925 1
= 19023 18925
imp 19024 89
all 19025
imp 19026 89
+ 18925 17
+ 19028 1
+ 18925 5
= 19029 19030
imp 19031 89
all 19032
imp 19033 89
imp 123 19034
imp 19027 19035
all 19036
+ 10234 1
= 19038 127
imp 19039 89
all 19040
imp 19041 89
+ 10234 17
+ 19043 1
= 19044 150
imp 19045 89
all 19046
imp 19047 89
imp 123 19048
imp 19042 19049
all 19050
all 19051
spec 159 261 2087
spec 19052 261 19053
spec 19037 276 19054
spec 19022 253 19055
spec 107 261 2087
mp 19010 19056 19057
mp 260 19058 2087
mp 18973 19005 19059
mp 18953 18967 19060
+ 572 1
= 19062 18726
imp 19063 89
all 19064
imp 19065 89
= 18945 572
imp 19067 89
all 19068
imp 19069 89
= 18959 18908
imp 19071 89
all 19072
imp 19073 89
+ 18908 1
= 19075 5
imp 19076 89
all 19077
imp 19078 89
imp 19079 18963
imp 19074 19080
+ 18925 1115
+ 19082 1
= 19083 17
imp 19084 89
all 19085
imp 19086 89
= 19083 5
imp 19088 89
all 19089
imp 19090 89
imp 123 19091
imp 19087 19092
all 19093
spec 140 18371 2087
spec 19094 264 19095
spec 19081 265 19096
* 256 183
+ 19098 1
= 19099 572
imp 19100 89
all 19101
imp 19102 89
= 18945 19098
imp 19104 89
all 19105
imp 19106 89
* 501 276
= 18959 19108
imp 19109 89
all 19110
imp 19111 89
+ 19108 1
= 19113 5
imp 19114 89
all 19115
imp 19116 89
imp 19117 18963
imp 19112 19118
spec 19094 18367 19095
spec 19119 264 19120
= 18371 18367
= 18944 1
imp 19123 18963
spec 125 18371 2087
spec 19124 18367 19125
= 1 19098
mulS 253 5
law 19128
refl 18367
law 19130
subst 19127 18367 18371 19129 19131
mp 19122 19126 19132
mp 19107 19121 19133
= 19113 2264
imp 19135 89
all 19136
imp 19137 89
imp 5813 19138
imp 17984 19139
= 6840 1115
imp 19141 89
all 19142
imp 19143 89
* 1115 17
+ 19145 1
= 19146 3412
imp 19147 89
all 19148
imp 19149 89
imp 123 19150
imp 19144 19151
all 19152
= 10134 127
imp 19154 89
all 19155
imp 19156 89
* 3248 17
+ 19158 1
= 19159 163
imp 19160 89
all 19161
imp 19162 89
imp 123 19163
imp 19157 19164
all 19165
all 19166
spec 172 253 2087
spec 19167 253 19168
spec 19153 6 19169
spec 19140 1 19170
mp 17980 19171 18023
mp 201 19172 2087
mp 19103 19134 19173
mp 19070 19097 19174
= 265 265
spec 19064 17 2087
mp 19176 19177 18832
intro 19178
mp 19066 19175 19179
mp 18949 19061 19180
mp 18904 18943 19181
= 265 262
= 18726 1
imp 19184 18918
spec 125 265 2087
spec 19185 262 19186
= 1 18708
refl 262
law 19189
subst 19188 262 255 2087 19190
subst 19184 255 262 19191 2087
mp 19183 19187 19192
mp 18900 19182 19193
mp 18894 18895 19194
intro 19195
imp 219 89
spec 251 1 2087
spec 250 5 19198
mp 19197 19199 2087
mp 201 19196 19200
intro 19201
dne 19202
intro 19203
intro 19204
intro 19205
gen 19206
gen 19207
gen 19208
gen 19209
gen 19210
gen 19211
mp 275 18888 19212
intro 19213
imp 1153 89
spec 224 5 14379
mp 219 19216 8662
spec 16820 1 16821
subst 1153 1 5 2087 7038
mp 119 19218 19219
mp 123 2087 19220
intro 19221
mp 19215 19217 19222
intro 19223
gen 19224
gen 19225
mp 252 19214 19226
intro 19227
imp 132 89
= 236 235
= 235 5458
imp 19231 5868
imp 15059 19232
= 5458 236
imp 19234 1448
imp 12114 19235
all 19236
spec 241 5 2087
spec 19237 17 19238
spec 19233 1 19239
imp 16662 772
spec 221 17 2087
spec 19241 5 19242
mp 19229 19243 2087
mp 779 19240 19244
* 127 6
= 1 19246
refl 235
law 19248
subst 19247 235 236 2087 19249
mp 19230 19245 19250
subst 1237 5 17 19251 3555
mp 37 2087 19252
intro 19253
= 5458 235
imp 19255 17381
imp 147 19256
* 142 208
= 19258 236
imp 19259 6495
imp 8438 19260
all 19261
spec 241 17 2087
spec 19262 5 19263
spec 19257 1 19264
mp 132 19265 2087
mp 237 19266 2087
mp 37 2087 19267
intro 19268
mp 19229 19254 19269
intro 19270
dne 19271
intro 19272
gen 19273
gen 19274
gen 19275
mp 245 19228 19276
intro 19277
= 16267 0
= 142 143
= 1 12807
refl 3130
law 19282
subst 19281 3130 127 6222 19283
subst 19280 0 1 7039 19284
subst 8532 128 17 2087 19285
intro 19286
= 18373 0
= 13263 0
imp 19289 206
spec 233 64 2087
spec 19290 1 19291
+ 2625 5
= 19293 1
= 1 16671
mulS 1 5
law 19296
refl 16267
law 19298
subst 19295 16267 18373 19297 19299
subst 19294 16267 0 2087 19300
mp 19288 19292 19301
mp 206 19287 19302
intro 19303
+ 19246 16267
+ 19246 0
= 19305 19306
+ 1 16671
= 19308 2561
= 16671 0
imp 19309 19310
+ 1 16676
= 19312 13
= 16676 5
imp 19313 19314
all 19315
spec 46 16267 2087
spec 19316 0 19317
spec 19311 19246 19318
* 142 183
+ 19320 16671
= 19321 1
* 128 6
* 3674 183
= 19324 1
* 17 6
* 127 183
= 19327 1
+ 19320 0
= 1 19329
add0 19246
law 19331
refl 19306
law 19333
subst 19330 19306 19246 19332 19334
= 1 19320
refl 19246
law 19337
subst 19336 19246 19326 2087 19338
subst 19328 19246 19306 19335 19339
* 1 183
= 19324 19341
refl 19323
law 19343
subst 19342 128 17 2087 19344
subst 19325 19326 19306 19340 19345
+ 2518 127
+ 64 19347
+ 1 19348
= 1 19324
* 2529 2526
* 3943 3593
= 19352 1
+ 1 64
+ 19354 19347
+ 15329 1
+ 5 13263
= 19356 19357
spec 22 64 3962
spec 19358 19347 19359
* 1 2526
* 127 2526
+ 19361 19362
* 5 3593
* 142 3593
+ 19364 19365
= 19366 1
+ 19354 19362
+ 15329 19365
= 19369 19356
= 19365 1
spec 3919 2518 3920
+ 13426 163
+ 5049 161
= 19374 1
+ 127 163
+ 142 161
= 19377 143
refl 19376
law 19379
subst 19378 163 2518 5504 19380
= 19374 15614
spec 53 127 2087
refl 19373
law 19384
subst 19382 13426 127 19383 19385
subst 19375 19376 2519 19381 19386
* 142 371
+ 5049 1339
= 19388 19389
spec 15399 51 15400
spec 19390 5 19391
subst 19371 19373 2519 19387 19392
subst 19371 2519 19347 19372 19393
refl 19368
law 19395
subst 19370 19362 19347 19394 19396
+ 1 19365
= 19366 19398
= 19364 1
+ 52 64
+ 12638 2625
= 19402 2640
refl 19401
law 19404
subst 19403 52 1 12699 19405
spec 12706 5 12707
subst 19400 19401 19354 19406 19407
refl 19363
law 19409
subst 19399 19361 19354 19408 19410
subst 19367 19368 19355 19397 19411
* 3943 1
+ 59 1339
= 19413 19414
spec 79 127 12717
spec 19415 2526 19416
subst 19353 19363 19355 19412 19417
subst 19353 19355 19349 19360 19418
* 2529 6
* 3943 183
= 19421 19413
refl 19420
law 19423
subst 19422 6 2526 15098 19424
subst 19342 128 2529 3921 19344
subst 19325 19420 19351 19425 19426
subst 19325 19351 19349 19419 19427
subst 19350 19323 19349 19428 19344
+ 19347 19354
+ 1565 142
+ 19431 15329
= 19432 1
+ 64 127
+ 1 19434
+ 2518 19435
+ 2625 142
+ 5 19437
+ 1565 19438
= 19439 1
+ 2518 19434
+ 1 19441
+ 1565 19437
+ 5 19443
= 19444 8
+ 1565 13263
+ 2625 14532
= 19446 19447
spec 15506 64 15507
spec 19448 127 19449
refl 19442
law 19451
subst 19445 19441 19348 19450 19452
spec 15506 1 15507
spec 14534 19434 19454
subst 19440 19442 19349 19453 19455
+ 127 19354
+ 2518 19457
+ 142 15329
+ 1565 19459
= 19460 14532
= 19459 1
+ 127 64
+ 1 19463
+ 142 2625
+ 5 19465
= 19466 8
spec 3919 64 3920
refl 19464
law 19469
subst 19467 19463 19434 19468 19470
spec 3657 64 13035
subst 19462 19464 19435 19471 19472
refl 19458
law 19474
subst 19461 19457 19435 19473 19475
+ 19431 1
+ 1565 143
= 19477 19478
+ 1791 5
+ 19480 1
= 19481 15502
all 19482
spec 23 2518 2087
spec 19483 127 19484
spec 19479 19354 19485
subst 19433 19458 19436 19476 19486
subst 19433 19436 19349 19456 19487
+ 19347 16267
+ 19431 16671
= 19490 19477
= 16671 1
= 16671 59
subst 19493 6 2526 15098 19299
subst 19492 19361 19354 19408 19494
refl 19489
law 19496
subst 19491 16267 19354 19495 19497
= 19321 19308
= 19320 1
= 19320 1339
subst 19501 6 2526 15098 19338
subst 19500 19362 19347 19394 19502
refl 19305
law 19504
subst 19499 19246 19347 19503 19505
subst 19322 19489 19430 19498 19506
subst 19322 19430 19349 19488 19507
subst 19322 19349 19323 19429 19508
subst 19322 19323 19306 19346 19509
mp 19307 19319 19510
mp 19279 19304 19511
mp 17381 2087 19512
intro 19513
gen 19514
mp 131 2087 19515
intro 19516
dne 19517
intro 19518
intro 19519
gen 19520
gen 19521
gen 19522
mp 242 19278 19523
intro 19524
+ 5 208
= 19526 0
= 208 0
imp 19527 19528
imp 232 19529
all 19530
= 2561 0
imp 19532 7015
ind 232
mp 19533 19534 7031
= 9 0
nz 8
law 19537
s 18
= 19539 1
+ 17 6
= 1 19541
addS 5 1
law 19543
refl 19526
law 19545
subst 19542 19526 9 19544 19546
subst 19540 19526 0 2087 19547
mp 19536 19538 19548
intro 19549
dne 19550
intro 19551
intro 19552
gen 19553
mp 19531 19535 19554
gen 19555
mp 234 19525 19556
intro 19557
spec 11363 1 11364
spec 5815 5 19559
spec 10018 1 10019
mp 123 19561 2087
mp 202 19562 2087
mp 201 19560 19563
mp 219 19564 2087
mp 11349 11350 19565
intro 19566
dne 19567
intro 19568
intro 19569
gen 19570
gen 19571
mp 230 19558 19572
intro 19573
mp 207 16582 2087
= 254 127
imp 19576 89
all 19577
imp 19578 89
spec 19577 1 2087
+ 253 5
= 19581 1
= 1 148
refl 150
law 19584
subst 19583 150 17 2087 19585
subst 1217 17 150 19586 7075
= 19581 143
+ 3595 1
+ 3650 5
= 19590 1
+ 3650 1
= 19592 3926
spec 14547 127 14548
spec 19593 1 19594
subst 19591 3653 3910 3924 19595
= 19581 13
refl 444
law 19598
subst 19597 276 3595 13587 19599
subst 19582 19589 3910 19596 19600
subst 19582 3910 3907 3941 19601
subst 19588 208 5 8904 19602
subst 19582 150 17 19587 19603
mp 5806 19580 19604
intro 19605
mp 19579 2087 19606
intro 19607
gen 19608
mp 211 19575 19609
intro 19610
dne 19611
mp 5809 2087 19612
intro 19613
= 127 128
subst 19615 0 1 7039 3136
subst 6473 25 5 2087 19616
mp 37 2087 19617
intro 19618
dne 19619
mp 5809 2087 19620
intro 19621
mp 207 19614 19622
intro 19623
dne 19624
mp 5809 2087 19625
intro 19626
gen 19627
mp 122 2087 19628
intro 19629
dne 19630
intro 19631
intro 19632
gen 19633
gen 19634
mp 226 19574 19635
intro 19636
imp 201 89
= 8 183
imp 19639 89
all 19640
imp 19641 89
imp 19638 19642
all 19643
imp 221 19644
all 19645
imp 112 89
imp 19647 1189
all 19648
ind 221
mp 112 2087 6968
intro 19651
dne 19652
intro 19653
gen 19654
mp 19649 19650 19655
spec 190 1 2087
spec 189 17 19657
spec 19241 1 2087
imp 936 6718
spec 190 17 2087
spec 19660 1 19661
mp 136 19662 2087
subst 6690 208 5 8904 19663
mp 5809 2087 19664
intro 19665
mp 735 19659 19666
mp 727 19658 19667
subst 16658 208 5 8904 19668
mp 5713 2087 19669
intro 19670
gen 19671
mp 211 19575 19672
intro 19673
dne 19674
mp 19642 2087 19675
intro 19676
spec 112 6 2087
subst 16591 0 1 7039 19678
mp 19642 2087 19679
intro 19680
mp 207 19677 19681
intro 19682
dne 19683
intro 19684
gen 19685
intro 19686
gen 19687
mp 19646 19656 19688
mp 222 19637 19689
intro 19690
imp 19528 89
= 6 208
imp 19693 89
all 19694
imp 19695 89
imp 19692 19696
imp 213 19697
all 19698
imp 7015 89
= 0 208
imp 19701 89
all 19702
imp 19703 89
imp 19700 19704
ind 213
mp 7015 2087 5840
intro 19707
dne 19708
intro 19709
mp 19705 19706 19710
= 208 208
spec 19694 1 2087
refl 208
law 19714
mp 19712 19713 19715
intro 19716
intro 19717
intro 19718
gen 19719
mp 19699 19711 19720
mp 214 19691 19721
intro 19722
mp 201 19560 2087
spec 125 1 2087
spec 124 5 19725
subst 1237 5 1 2087 3555
mp 1153 19726 19727
mp 219 19724 19728
mp 11349 11350 19729
intro 19730
intro 19731
gen 19732
gen 19733
mp 205 19723 19734
intro 19735
nz 1
law 19737
= 19526 2563
+ 1 6
= 19740 2561
= 6 0
imp 19741 19742
+ 1 183
= 19744 13
= 183 5
imp 19745 19746
all 19747
spec 46 208 2087
spec 19748 0 19749
spec 19743 5 19750
= 19541 1
subst 15069 5 2563 3142 2087
+ 17 2526
= 19754 1
+ 17 371
= 19756 15078
spec 12876 51 12877
spec 19757 1 19758
subst 19755 3948 15066 15076 19759
= 19541 25
subst 19761 208 371 2577 19546
subst 19752 3947 15066 19760 19762
subst 19752 15066 7 15103 19763
subst 19752 7 2563 19753 19764
mp 19739 19751 19765
mp 19528 19738 19766
mp 89 2087 19767
intro 19768
gen 19769
mp 194 2087 19770
intro 19771
dne 19772
intro 19773
gen 19774
mp 197 19736 19775
intro 19776
spec 6752 1 2087
+ 276 5
= 19779 208
= 1 150
refl 25
law 19782
subst 19781 25 5 2087 19783
subst 1237 5 25 19784 3555
= 19779 1
+ 51 42
s 25
s 150
= 1 19789
= 19789 1
+ 42 51
+ 7919 51
= 19793 1
+ 1 3593
spec 3949 17 3951
+ 1 3623
+ 5 3625
= 19798 8
refl 19797
law 19800
subst 19799 3623 3593 3624 19801
+ 7919 1
= 19803 12874
spec 22 17 3962
spec 19804 51 19805
subst 19794 19797 19795 19802 19806
subst 19794 19795 19787 19796 19807
s 42
= 1 19793
+ 42 0
s 19811
+ 7919 0
s 19813
= 19814 208
add0 42
law 19816
refl 19812
law 19818
subst 19815 19811 42 19817 19819
addS 42 0
law 19821
subst 19794 19812 19809 19820 19822
refl 19792
law 19824
subst 19810 19792 19809 19823 19825
= 19789 208
refl 19788
law 19828
subst 19827 25 42 7954 19829
subst 19791 19809 19792 19826 19830
subst 19791 19792 19787 19808 19831
subst 19790 19788 19787 19832 19829
+ 3595 5
= 19834 1
+ 51 150
= 19836 371
refl 15078
law 19838
subst 19837 25 42 7954 19839
= 19589 3653
spec 14547 17 14548
spec 19841 1 19842
subst 19835 15078 19787 19840 19843
= 19779 13
refl 184
law 19846
subst 19845 183 3593 3640 19847
subst 19786 15077 19787 19844 19848
subst 19786 19787 19788 19833 19849
subst 19780 25 5 19785 19850
mp 185 19778 19851
intro 19852
mp 6754 2087 19853
intro 19854
gen 19855
mp 122 2087 19856
intro 19857
dne 19858
intro 19859
gen 19860
gen 19861
mp 191 19777 19862
intro 19863
spec 145 1 2087
+ 128 5
= 19866 18
= 3675 128
= 3674 127
imp 19868 19869
= 10803 8
= 10802 5
imp 19871 19872
all 19873
spec 40 128 2087
spec 19874 17 19875
spec 19870 5 19876
+ 3674 17
= 19878 1
+ 1 7919
+ 148 5
= 1 19881
= 19881 1
+ 3588 5
= 19884 1
+ 5 2529
spec 32 127 12892
+ 17 3674
= 19888 25
refl 12874
law 19890
subst 19889 128 2529 3921 19891
+ 3588 1
+ 17 143
= 19893 19894
spec 12547 127 12548
spec 19895 1 19896
subst 19885 12874 19886 19892 19897
subst 19885 19886 19880 19887 19898
= 19881 13
refl 174
law 19901
subst 19900 150 7919 8241 19902
subst 19883 19803 19880 19899 19903
subst 19882 174 19880 19904 19902
+ 2529 5
+ 3943 17
= 19907 1
+ 1 150
+ 5 148
= 19910 8
refl 19909
law 19912
subst 19911 150 7919 8241 19913
spec 3961 5 3963
subst 19908 19909 19880 19914 19915
= 19878 42
refl 19866
law 19918
subst 19917 128 2529 3921 19919
subst 19879 19906 19880 19916 19920
subst 19879 19880 174 19905 19921
subst 19879 174 18 2087 19922
mp 19867 19877 19923
mp 129 19865 19924
intro 19925
mp 147 2087 19926
intro 19927
gen 19928
mp 177 2087 19929
intro 19930
dne 19931
intro 19932
gen 19933
gen 19934
gen 19935
mp 182 19864 19936
intro 19937
+ 5462 1
= 19939 161
imp 19940 89
all 19941
imp 19942 89
* 500 142
+ 19944 1
= 19945 5462
imp 19946 89
all 19947
imp 19948 89
+ 2518 1339
+ 5462 19950
= 19951 161
spec 19947 19950 2087
+ 1565 64
+ 19944 19954
= 19955 2552
= 1 12436
refl 856
law 19958
subst 19957 856 142 2087 19959
subst 6289 142 856 19960 6874
* 12436 5
+ 1565 19962
+ 19944 19963
* 12436 1
= 19964 19965
= 1 3674
subst 19967 128 17 2087 3747
subst 1217 17 128 19968 7075
= 19964 1
+ 2518 1791
+ 4620 19971
+ 64 19972
* 856 128
* 12436 3674
= 1 19975
= 19975 1
+ 5 255
* 19978 2529
+ 17 500
* 19980 3943
= 19981 1
+ 64 2518
+ 4620 1791
+ 19983 19984
+ 2625 1565
+ 7675 2593
+ 19986 19987
= 19988 1
+ 2518 19984
+ 64 19990
+ 1565 19987
+ 2625 19992
= 19993 13263
+ 1565 12517
+ 7675 14532
= 19995 19996
spec 15506 4620 15507
spec 19997 1791 19998
refl 19991
law 20000
subst 19994 19990 19972 19999 20001
+ 19986 1
= 20003 19447
spec 13373 2518 13374
spec 20004 19984 20005
subst 19989 19991 19973 20002 20006
* 5 2529
* 255 2529
+ 20008 20009
* 17 3943
* 500 3943
+ 20011 20012
= 20013 1
+ 19983 20009
+ 19986 20012
= 20016 20003
= 20012 1
+ 1306 5462
+ 4191 19944
= 20020 1
+ 4620 5462
+ 7675 19944
= 20023 12517
spec 13096 127 13097
refl 20022
law 20026
subst 20024 5462 1791 20025 20027
+ 1 19944
= 20020 20029
refl 20019
law 20031
subst 20030 1306 4620 13098 20032
subst 20021 20022 19984 20028 20033
spec 8711 1 8712
spec 4194 127 20035
subst 20018 20019 19984 20034 20036
refl 20015
law 20038
subst 20017 20009 19984 20037 20039
+ 1 20012
= 20013 20041
= 20011 1
+ 59 2518
+ 69 1565
= 20045 15351
refl 20044
law 20047
subst 20046 59 64 14592 20048
spec 12654 1 12655
spec 72 127 20050
subst 20043 20044 19983 20049 20051
refl 20010
law 20053
subst 20042 20008 19983 20052 20054
subst 20014 20015 19985 20040 20055
* 19980 1
+ 70 4192
= 20057 20058
* 150 1
+ 701 59
= 20060 20061
all 20062
spec 80 5 2087
spec 20063 255 20064
spec 20059 2529 20065
subst 19982 20010 19985 20056 20066
subst 19982 19985 19973 20007 20067
* 19978 128
* 19980 3674
= 20070 20057
refl 20069
law 20072
subst 20071 128 2529 3921 20073
* 1 3674
= 19975 20075
spec 8023 5 8024
refl 19974
law 20078
subst 20076 856 19978 20077 20079
subst 19977 20069 19979 20074 20080
subst 19977 19979 19973 20068 20081
subst 19976 19974 19973 20082 20079
+ 4620 2518
+ 64 20084
+ 1791 20085
+ 7675 1565
+ 2625 20087
+ 2593 20088
= 20089 1
+ 1791 20084
+ 64 20091
+ 2593 20087
+ 2625 20093
= 20094 13263
= 20093 1
+ 1791 2518
+ 4620 20097
+ 2593 1565
+ 7675 20099
= 20100 12517
+ 2593 1
+ 1 2593
= 20102 20103
spec 15 1791 2087
spec 20104 2518 20105
refl 20098
law 20107
subst 20101 20097 19971 20106 20108
+ 2593 12517
+ 7675 20102
= 20110 20111
+ 1780 8
+ 1780 1
+ 5 20114
= 20113 20115
all 20116
spec 34 1791 2087
spec 20117 4620 20118
spec 20112 2518 20119
subst 20096 20098 19972 20109 20120
refl 20092
law 20122
subst 20095 20091 19972 20121 20123
+ 2593 13263
+ 2625 20102
= 20125 20126
spec 20117 64 20118
spec 20127 20084 20128
subst 20090 20092 19973 20124 20129
* 856 1
+ 2518 20131
+ 1791 20132
+ 2593 19963
= 20134 20102
= 19963 1
+ 64 4620
+ 2518 20137
+ 2625 7675
+ 1565 20139
= 20140 1
+ 2518 4620
+ 64 20142
+ 1565 7675
+ 2625 20144
= 20145 13263
spec 15352 4620 15353
refl 20143
law 20148
subst 20146 20142 20084 20147 20149
spec 19448 4620 19449
subst 20141 20143 20085 20150 20151
= 19963 14532
= 19962 1
* 19978 1
* 19980 5
= 20156 1
+ 59 1306
+ 69 4191
= 20159 1
+ 64 1306
+ 2625 4191
= 20162 13263
refl 20161
law 20164
subst 20163 1306 4620 13098 20165
= 20159 8682
refl 20158
law 20168
subst 20167 59 64 14592 20169
subst 20160 20161 20137 20166 20170
spec 20059 1 20065
subst 20157 20158 20137 20171 20172
= 19962 64
refl 20131
law 20175
subst 20174 856 19978 20077 20176
subst 20154 20155 20137 20173 20177
refl 20132
law 20179
subst 20153 20131 20137 20178 20180
subst 20136 20138 20085 20152 20181
refl 20133
law 20183
subst 20135 20132 20085 20182 20184
+ 1 19963
= 19964 20186
+ 5462 20132
refl 20188
law 20189
subst 20187 5462 1791 20025 20190
subst 19970 20133 20086 20185 20191
subst 19970 20086 19973 20130 20192
subst 19970 19973 19974 20083 20193
subst 19966 128 17 19969 20194
subst 19956 856 142 19961 20195
mp 19952 19953 20196
intro 20197
mp 19949 2087 20198
intro 20199
gen 20200
mp 131 2087 20201
intro 20202
dne 20203
mp 19943 2087 20204
intro 20205
gen 20206
mp 146 2087 20207
intro 20208
dne 20209
intro 20210
intro 20211
gen 20212
gen 20213
gen 20214
gen 20215
mp 173 19938 20216
intro 20217
+ 1742 1
= 20219 148
imp 20220 89
all 20221
imp 20222 89
+ 1745 1
= 20224 1742
imp 20225 89
all 20226
imp 20227 89
+ 1742 8
= 20229 148
spec 20226 8 2087
+ 1745 18
= 20232 2529
+ 12436 1
= 20232 20234
= 20232 1
+ 5 3647
+ 1 20237
+ 856 128
+ 12436 3674
= 1 20240
= 20240 1
+ 19978 2529
+ 19980 3943
= 20244 1
+ 1 3647
+ 5 20246
spec 32 3647 12892
+ 255 2529
+ 5 20249
+ 500 3943
+ 17 20251
= 20252 25
= 20251 1
+ 1 1742
+ 5 1745
= 20256 8
spec 8023 127 8024
refl 20255
law 20259
subst 20257 1742 3647 20258 20260
+ 391 8
+ 5 8151
= 20262 20263
all 20264
spec 34 255 2087
spec 20265 1 20266
spec 3615 127 20267
subst 20254 20255 20246 20261 20268
refl 20250
law 20270
subst 20253 20249 20246 20269 20271
+ 19980 1
+ 17 3613
= 20273 20274
spec 12547 255 12548
spec 20275 2529 20276
subst 20245 20250 20247 20272 20277
subst 20245 20247 20238 20248 20278
+ 19978 128
+ 19980 3674
= 20281 20273
refl 20280
law 20283
subst 20282 128 2529 3921 20284
+ 1 3674
= 20240 20286
refl 20239
law 20288
subst 20287 856 19978 20077 20289
subst 20242 20280 20243 20285 20290
subst 20242 20243 20238 20279 20291
subst 20241 20239 20238 20292 20289
+ 3647 13
+ 142 500
+ 20295 8364
= 20296 1
+ 1 19978
+ 127 20298
+ 5 19980
+ 142 20300
= 20301 1
+ 127 19978
+ 1 20303
+ 142 19980
+ 5 20305
= 20306 8
+ 142 25
= 20308 19894
spec 3931 5 3932
spec 20309 255 20310
refl 20304
law 20312
subst 20307 20303 20237 20311 20313
spec 3657 19978 13035
subst 20302 20304 20238 20314 20315
+ 255 13
+ 127 20317
+ 500 8364
+ 142 20319
= 20320 143
= 20319 1
+ 1 856
+ 5 12436
= 20324 8
refl 20323
law 20326
subst 20325 856 19978 20077 20327
spec 3615 5 20267
subst 20322 20323 20298 20328 20329
refl 20318
law 20331
subst 20321 20317 20298 20330 20332
+ 20295 1
+ 142 3613
= 20334 20335
= 8430 3928
all 20337
spec 23 127 2087
spec 20338 255 20339
spec 20336 13 20340
subst 20297 20318 20299 20333 20341
subst 20297 20299 20238 20316 20342
+ 3647 8
+ 20295 18
= 20345 20334
refl 20344
law 20347
subst 20346 8 13 8386 20348
+ 1 18
= 20232 20350
refl 20229
law 20352
subst 20351 1742 3647 20258 20353
subst 20236 20344 20294 20349 20354
subst 20236 20294 20238 20343 20355
subst 20236 20238 20239 20293 20356
subst 20235 128 17 19969 20357
subst 20233 856 142 19961 20358
mp 20230 20231 20359
intro 20360
mp 20228 2087 20361
intro 20362
gen 20363
mp 131 2087 20364
intro 20365
dne 20366
mp 20223 2087 20367
intro 20368
gen 20369
mp 146 2087 20370
intro 20371
dne 20372
intro 20373
intro 20374
gen 20375
gen 20376
gen 20377
gen 20378
mp 160 20218 20379
intro 20380
= 3655 17
spec 6735 8 2087
+ 255 18
= 20384 1
= 20384 13
= 1 10802
subst 20387 3674 127 2087 10935
refl 127
law 20389
subst 6131 127 3674 20388 20390
+ 1 3943
+ 10802 5
= 1 20393
= 20393 1
+ 11114 5
= 20396 1
+ 5 3918
spec 32 142 12892
+ 17 856
= 20400 25
spec 3603 1 3604
refl 3656
law 20403
subst 20401 143 3918 20402 20404
+ 11114 1
+ 17 3601
= 20406 20407
spec 12547 142 12548
spec 20408 1 20409
subst 20397 3656 20398 20405 20410
subst 20397 20398 20392 20399 20411
= 20393 13
spec 3603 5 3604
refl 3675
law 20415
subst 20413 3674 3943 20414 20416
subst 20395 3960 20392 20412 20417
subst 20394 3675 20392 20418 20416
+ 142 13
+ 255 8364
= 20421 1
+ 5 10802
= 20423 8
refl 20286
law 20425
subst 20424 3674 3943 20414 20426
spec 3616 1 3617
spec 3930 5 20428
subst 20422 20286 20392 20427 20429
= 20384 3601
refl 3655
law 20432
subst 20431 8 13 8386 20433
subst 20385 20420 20392 20430 20434
subst 20385 20392 3675 20419 20435
subst 20386 3674 127 20391 20436
subst 20385 128 17 19969 20437
mp 20382 20383 20438
intro 20439
mp 6737 2087 20440
intro 20441
gen 20442
mp 131 2087 20443
intro 20444
dne 20445
mp 12114 2087 20446
intro 20447
gen 20448
mp 131 2087 20449
intro 20450
dne 20451
intro 20452
intro 20453
gen 20454
gen 20455
gen 20456
mp 141 20381 20457
intro 20458
= 2563 1
spec 121 0 2087
= 3129 1
subst 20462 5 1 2087 3139
mp 20460 20461 20463
intro 20464
intro 20465
gen 20466
gen 20467
mp 126 20459 20468
intro 20469
= 2555 208
spec 115 51 2087
subst 1151 208 371 2577 19715
subst 2560 371 208 20473 2557
mp 20471 20472 20474
intro 20475
gen 20476
mp 118 20470 20477
intro 20478
spec 110 1 2087
mp 3 20480 6424
intro 20481
gen 20482
mp 113 20479 20483
intro 20484
= 2561 1
spec 105 0 2087
mp 20486 20487 2567
intro 20488
gen 20489
mp 108 20485 20490
intro 20491
* 1 0
= 20493 0
spec 100 0 2087
mul0 1
law 20496
mp 20494 20495 20497
intro 20498
gen 20499
mp 103 20492 20500
intro 20501
spec 95 1 2087
mp 56 20503 13159
intro 20504
gen 20505
mp 98 20502 20506
intro 20507
spec 90 51 2087
mp 53 20509 12699
intro 20510
gen 20511
mp 93 20508 20512
intro 20513
* 69 208
* 17 236
= 20515 20516
imp 84 20517
all 20518
* 59 0
* 5 20493
= 20520 20521
ind 84
* 69 0
= 20524 1
= 6210 70
= 1 7017
refl 20493
law 20528
subst 20527 20493 0 20497 20529
refl 7017
law 20531
subst 20526 0 20493 20530 20532
= 1 6210
mul0 5
law 20535
subst 20534 7017 0 20536 20532
subst 3024 7017 20521 20533 20537
mul0 59
law 20539
subst 20525 0 20521 20538 20540
mp 20522 20523 20541
* 757 6
= 20543 1
+ 82 69
* 757 5
+ 20546 757
= 20547 1
+ 83 69
+ 15748 757
= 20550 1
+ 59 5
* 17 20552
+ 69 17
* 127 20554
= 20555 701
= 1 19326
mulS 5 1
law 20558
refl 236
law 20560
subst 20557 236 20552 20559 20561
refl 20553
law 20563
subst 20556 20552 236 20562 20564
= 1 20555
* 127 1202
+ 15748 701
= 20567 20568
spec 13436 59 13437
spec 20569 5 20570
subst 20566 20553 20549 20571 20564
subst 20551 20553 20516 20565 20572
= 20547 14878
refl 20545
law 20575
subst 20574 82 83 2087 20576
subst 20548 20549 20516 20573 20577
mulS 69 1
law 20579
subst 20544 20545 20516 20578 20580
intro 20581
gen 20582
mp 20519 20542 20583
gen 20584
gen 20585
mp 87 20514 20586
intro 20587
* 1691 5
= 20589 1
* 1 18
* 5 1691
= 20592 1
+ 2515 64
+ 2518 2625
= 20595 1
+ 70 64
+ 163 2625
= 20598 6170
spec 66 1 2087
spec 65 5 20600
refl 20597
law 20602
subst 20599 64 59 20601 20603
= 20595 2640
spec 65 17 20600
refl 20594
law 20607
subst 20605 2515 70 20606 20608
subst 20596 20597 77 20604 20609
* 5 128
+ 2518 59
= 20611 20612
spec 73 17 12691
spec 20613 5 20614
subst 20593 20594 77 20610 20615
* 1691 1
* 1 1691
= 20617 20618
spec 66 18 2087
spec 20619 1 20620
subst 20590 20591 77 20616 20621
gen 20622
gen 20623
gen 20624
mp 81 20588 20625
intro 20626
* 17 19526
+ 69 235
= 20628 20629
imp 72 20630
all 20631
* 5 2561
+ 59 7017
= 20633 20634
ind 72
* 17 2563
= 20637 1
= 69 1
+ 59 0
+ 69 0
= 20641 1202
refl 20640
law 20643
subst 20642 0 7017 20537 20644
= 1 20641
add0 59
law 20647
subst 20646 20640 59 20648 20644
subst 20639 20640 20634 20645 20649
= 20637 70
refl 20633
law 20652
subst 20651 2561 1 2567 20653
subst 20638 59 20634 20650 20654
mp 20635 20636 20655
* 127 19541
= 20657 1
* 17 9
* 127 19539
= 20660 1
+ 68 17
* 127 18
+ 20663 127
= 20664 1
+ 71 17
+ 757 163
+ 20667 127
= 20668 1
+ 70 17
+ 69 20670
+ 163 127
+ 757 20672
= 20673 1402
mulS 17 1
law 20675
subst 19247 235 20670 20676 19249
refl 20671
law 20678
subst 20674 20670 235 20677 20679
+ 20667 1
+ 757 6170
= 20681 20682
+ 6476 1
+ 1433 8
= 20684 20685
all 20686
spec 23 69 2087
spec 20687 70 20688
spec 20683 17 20689
subst 20669 20671 20629 20680 20690
= 20664 2529
refl 20662
law 20693
subst 20692 68 71 2087 20694
subst 20665 20666 20629 20691 20695
mulS 17 8
law 20697
subst 20661 20662 20629 20696 20698
= 20657 701
refl 20628
law 20701
subst 20700 19526 9 19544 20702
subst 20658 20659 20629 20699 20703
intro 20704
gen 20705
mp 20632 20656 20706
gen 20707
gen 20708
mp 75 20627 20709
intro 20710
= 236 2624
imp 65 20712
all 20713
= 20493 48
ind 65
= 7017 1
subst 20717 0 48 2480 20497
mp 20715 20716 20718
= 19326 1
= 20554 1
spec 62 1 2087
spec 61 5 20722
subst 2630 2624 2628 20723 2651
= 20554 42
refl 20552
law 20726
subst 20725 59 64 2087 20727
subst 20721 2628 2624 20724 20728
subst 20720 20552 2624 20729 20559
intro 20730
gen 20731
mp 20714 20719 20732
gen 20733
mp 67 20711 20734
intro 20735
* 6 208
+ 236 208
= 20737 20738
imp 61 20739
all 20740
+ 20493 0
= 18255 20742
ind 61
= 18259 1
+ 7017 0
= 1 20746
add0 20493
law 20748
refl 20742
law 20750
subst 20747 20742 20493 20749 20751
subst 3024 20493 20742 20752 20530
subst 20745 0 20742 20753 18263
mp 20743 20744 20754
* 183 6
= 20756 1
+ 6766 183
= 20758 1
+ 60 6
+ 69 5
+ 20761 183
= 20762 1
+ 60 5
s 20764
+ 20761 17
s 20766
= 20767 1
+ 20552 1
s 20769
+ 20554 5
s 20771
= 20772 1
+ 20552 208
+ 20554 6
= 20775 19740
refl 20774
law 20777
subst 20776 20552 236 20562 20778
= 1 20775
addS 20552 1
law 20781
subst 20780 20774 20770 20782 20778
subst 20773 20774 20738 20779 20783
= 20767 208
+ 20761 1
+ 1202 5
= 20786 20787
+ 839 1
+ 1402 5
= 20789 20790
all 20791
spec 29 59 2087
spec 20792 1 20793
spec 20788 5 20794
refl 20765
law 20796
subst 20785 20764 20769 20795 20797
subst 20768 20770 20738 20784 20798
addS 60 5
law 20800
subst 20763 20765 20738 20799 20801
= 20758 19744
subst 20803 58 60 2087 18383
subst 20759 20760 20738 20802 20804
mulS 6 1
law 20806
subst 20757 18381 20738 20805 20807
intro 20808
gen 20809
mp 20741 20755 20810
gen 20811
mp 63 20736 20812
intro 20813
* 51 208
= 20815 208
imp 56 20816
all 20817
= 17071 0
ind 56
mp 20819 20820 17151
* 51 6
= 20822 1
+ 55 51
+ 372 51
= 20825 1
+ 55 0
s 20827
+ 372 0
s 20829
= 20830 1
s 55
= 373 208
refl 20832
law 20834
subst 20833 55 1 2087 20835
= 20830 208
add0 55
law 20838
refl 20828
law 20840
subst 20837 20827 55 20839 20841
subst 20831 20832 208 20836 20842
addS 55 0
law 20844
subst 20826 20828 208 20843 20845
mulS 51 1
law 20847
subst 20823 20824 208 20846 20848
intro 20849
gen 20850
mp 20818 20821 20851
mp 57 20814 20852
intro 20853
= 12638 1
+ 20493 1
+ 7017 5
= 20857 1
= 20857 13
refl 20856
law 20860
subst 20859 20493 0 20497 20861
subst 20858 2 1 6424 20862
mulS 1 0
law 20864
subst 20855 20856 1 20863 20865
gen 20866
mp 54 20854 20867
intro 20868
* 0 208
= 20870 0
imp 49 20871
all 20872
* 0 0
= 20874 0
ind 49
mul0 0
law 20877
mp 20875 20876 20878
* 0 6
= 20880 1
+ 48 0
+ 2455 0
= 20883 1
add0 48
law 20885
subst 20884 48 0 2087 20886
mulS 0 1
law 20888
subst 20881 20882 0 20887 20889
intro 20890
gen 20891
mp 20873 20879 20892
mp 50 20869 20893
intro 20894
= 128 25
imp 20896 17381
= 143 8
imp 20898 6495
all 20899
spec 40 17 2087
spec 20900 5 20901
spec 20897 1 20902
= 150 1
= 7919 1
spec 14 5 2556
subst 20905 13 8 20906 2087
subst 20904 42 8 20907 7954
mp 36 20903 20908
intro 20909
gen 20910
gen 20911
gen 20912
mp 47 20895 20913
intro 20914
+ 17 208
= 20916 19526
imp 20917 37
imp 38 20918
all 20919
= 2563 2561
imp 20921 119
ind 38
subst 20462 2561 1 2567 2087
subst 1449 2563 1 20924 3142
intro 20925
mp 20922 20923 20926
= 19788 9
inj 25 8
law 20929
+ 127 6
= 20931 1
subst 20932 19526 9 19544 2087
= 1 20931
addS 17 1
law 20935
refl 20916
law 20937
subst 20934 20916 19788 20936 20938
subst 19791 20916 9 20933 20939
mp 20928 20930 20940
mp 36 2087 20941
intro 20942
intro 20943
gen 20944
mp 20920 20927 20945
gen 20946
gen 20947
mp 41 20915 20948
intro 20949
+ 127 18
= 20951 1
+ 1691 5
= 20953 1
+ 8364 1
+ 8484 1
= 20956 13290
spec 12547 17 12548
spec 20957 1 20958
= 20953 13
spec 2530 5 2531
refl 19
law 20962
subst 20960 18 8364 20961 20963
subst 20954 20955 31 20959 20964
= 1 20953
+ 1691 1
= 20967 13289
spec 3677 5 3678
spec 20968 1 20969
subst 20966 19 20 20970 20963
subst 20952 19 31 20965 20971
gen 20972
gen 20973
gen 20974
mp 35 20950 20975
intro 20976
+ 17 13
+ 150 17
= 1 20979
spec 3677 1 3678
spec 12546 5 20981
refl 26
law 20983
subst 20980 26 20978 20982 20984
= 20951 128
refl 20
law 20987
subst 20986 8 13 8386 20988
subst 20952 20978 26 20985 20989
subst 20954 20 26 20990 20970
gen 20991
gen 20992
gen 20993
mp 30 20977 20994
intro 20995
+ 18 208
+ 17 19526
= 20997 20998
imp 21 20999
all 21000
+ 8 0
+ 5 2561
= 21002 21003
ind 21
+ 18 0
= 21006 1
= 18 25
= 1 2563
refl 2561
law 21010
subst 21009 2561 1 2567 21011
refl 8
law 21013
subst 21008 1 2561 21012 21014
add0 8
law 21016
subst 21007 8 21003 21015 21017
mp 21004 21005 21018
+ 1691 6
= 21020 1
s 19
s 20953
= 21023 1
s 20
s 20951
= 21026 1
+ 17 9
+ 127 19539
= 21029 128
refl 21028
law 21031
subst 21030 9 19526 19547 21032
= 1 21029
addS 17 8
law 21035
subst 21034 21028 21025 21036 21032
subst 21027 21028 20998 21033 21037
= 21023 208
refl 21022
law 21040
subst 21039 19 20 2087 21041
subst 21024 21025 20998 21038 21042
addS 18 1
law 21044
subst 21021 21022 20998 21043 21045
intro 21046
gen 21047
mp 21001 21019 21048
gen 21049
gen 21050
mp 24 20996 21051
intro 21052
= 19526 15061
imp 14 21054
all 21055
= 2561 2
ind 14
= 1 8420
refl 2
law 21060
subst 21059 2 1 6424 21061
subst 20460 1 2 21062 2567
mp 21057 21058 21063
s 13
= 1 15064
spec 11 1 2087
spec 10 5 21067
subst 21066 15061 21065 21068 15109
= 19539 208
refl 9
law 21071
subst 21070 8 13 2087 21072
subst 19540 21065 15061 21069 21073
subst 19752 9 15061 21074 19544
intro 21075
gen 21076
mp 21056 21064 21077
gen 21078
mp 16 21053 21079
intro 21080
+ 6 208
s 19526
= 21082 21083
imp 10 21084
all 21085
+ 208 0
= 21087 2562
ind 10
+ 6 0
= 21090 1
subst 19693 1 2561 21012 19715
add0 208
law 21093
subst 21091 208 2562 21092 21094
mp 21088 21089 21095
+ 183 6
= 21097 1
s 7
s 15067
= 21100 1
s 9
s 19539
= 21103 208
refl 21102
law 21105
subst 21104 9 19526 19547 21106
= 21100 208
refl 21099
law 21109
subst 21108 7 9 2087 21110
subst 21101 21102 21083 21107 21111
addS 6 1
law 21113
subst 21098 21099 21083 21112 21114
intro 21115
gen 21116
mp 21086 21096 21117
gen 21118
mp 12 21081 21119
intro 21120
+ 0 208
= 21122 208
imp 3 21123
all 21124
= 17168 0
ind 3
mp 21126 21127 17170
+ 0 6
= 21129 1
s 2
s 8420
= 21132 208
refl 21131
law 21134
subst 21133 2 1 2087 21135
addS 0 1
law 21137
subst 21130 21131 208 21136 21138
intro 21139
gen 21140
mp 21125 21128 21141
mp 4 21121 21142"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 4 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 5 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 * n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n0 * n3)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 * n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n2 = (n0 * n3)))))))))) :=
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
