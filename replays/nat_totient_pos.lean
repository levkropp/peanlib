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
= 3 4
imp 132 8
all 133
imp 134 8
imp 131 135
all 136
imp 137 135
imp 135 137
imp 139 8
imp 138 140
imp 141 8
all 142"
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
imp 880 219
all 1215
all 1216
all 1217
imp 778 973
all 1219
all 1220
imp 1221 869
imp 1222 89
imp 1223 89
imp 246 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 219
all 1233
all 1234
= 184 785
imp 1236 89
all 1237
imp 1238 89
imp 1239 1167
all 1240
all 1241
* 884 5
s 1243
= 657 1244
imp 1245 89
all 1246
imp 1247 89
* 1 1244
+ 1249 142
= 17 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1248 1255
imp 1256 89
imp 1257 89
imp 1242 1258
imp 1259 89
imp 1260 89
imp 246 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1007 1167
all 1270
all 1271
imp 1272 1039
imp 1273 89
imp 1274 89
imp 246 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 123
imp 1269 1284
imp 147 1285
all 1286
all 1287
all 1288
all 1289
all 1290
= 70 5
imp 1292 89
all 1293
imp 1294 89
imp 207 123
imp 1295 1296
all 1297
all 1298
= 48 5
imp 1300 89
all 1301
imp 1302 89
imp 1303 206
all 1304
imp 383 119
imp 1295 1306
all 1307
all 1308
= 59 51
imp 1310 89
all 1311
imp 1312 89
imp 1313 275
all 1314
imp 383 1314
all 1316
imp 89 89
imp 1317 1318
imp 1318 1317
imp 1320 89
imp 1319 1321
imp 1322 89
all 1323
imp 383 275
imp 1313 1325
all 1326
imp 1327 1318
imp 1318 1327
imp 1329 89
imp 1328 1330
imp 1331 89
all 1332
= 184 51
imp 1334 89
all 1335
imp 1336 89
imp 1313 276
all 1338
imp 1339 296
imp 1339 89
imp 1341 310
imp 1342 89
imp 1340 1343
imp 1344 89
imp 265 1345
imp 1337 1346
all 1347
all 1348
s 51
* 1350 5
s 1351
= 760 1352
imp 1353 89
all 1354
imp 1355 89
* 1 1352
+ 1357 127
= 17 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1356 1363
imp 1364 89
imp 1365 89
imp 1349 1366
imp 1367 89
imp 1368 89
imp 246 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 275
all 1378
imp 1232 344
imp 340 1380
all 1381
all 1382
all 1380
imp 344 1384
imp 1384 344
hyp
imp 1232 89
all 1388
spec 959 1 1387
spec 958 1 1390
imp 123 344
imp 340 1392
all 1393
spec 140 51 1387
spec 1394 1 1395
spec 1393 5 1396
imp 1007 865
all 1398
all 1399
imp 1400 1039
imp 1401 89
imp 1402 89
imp 246 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 344
spec 1412 1 1387
mp 1232 1413 1387
mp 344 1397 1414
imp 1411 379
spec 1234 5 1387
spec 1416 1 1417
mp 1232 1418 1387
mp 219 1415 1419
mp 340 1387 1420
intro 1421
gen 1422
mp 1389 1391 1423
intro 1424
dne 1425
intro 1426
mp 1386 1387 1427
imp 589 1412
spec 1382 5 1387
spec 1429 1 1430
mp 340 1431 1387
mp 1232 1432 1387
intro 1433
gen 1434
intro 1435
mp 1385 1428 1436
intro 1437
gen 1438
intro 1439
= 5 51
imp 1441 89
+ 1350 1
= 1443 17
imp 1444 89
all 1445
imp 1446 89
= 184 1350
imp 1448 89
all 1449
imp 1450 89
imp 1451 973
all 1452
all 1453
s 1350
* 1455 5
s 1456
= 1443 1457
imp 1458 89
all 1459
imp 1460 89
* 1 1457
+ 1462 51
= 17 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1461 1468
imp 1469 89
imp 1470 89
imp 1454 1471
imp 1472 89
imp 1473 89
imp 246 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
= 1443 127
imp 1483 89
all 1484
imp 1485 89
imp 1451 865
all 1487
all 1488
imp 1489 1471
imp 1490 89
imp 1491 89
imp 246 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 1412
imp 1486 1501
= 1443 142
imp 1503 89
all 1504
imp 1505 89
imp 1451 1020
all 1507
all 1508
= 657 1457
imp 1510 89
all 1511
imp 1512 89
+ 1462 142
= 17 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1513 1519
imp 1520 89
imp 1521 89
imp 1509 1522
imp 1523 89
imp 1524 89
imp 246 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1239 1020
all 1534
all 1535
= 760 1244
imp 1537 89
all 1538
imp 1539 89
+ 1249 127
= 17 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1540 1546
imp 1547 89
imp 1548 89
imp 1536 1549
imp 1550 89
imp 1551 89
imp 246 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 123
imp 1533 1561
imp 1506 1562
all 1563
imp 1451 1167
all 1565
all 1566
imp 1567 1522
imp 1568 89
imp 1569 89
imp 246 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 1284
imp 1486 1579
all 1580
all 1581
v n11
= 59 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 276
all 1588
imp 1589 296
imp 1589 89
imp 1591 310
imp 1592 89
imp 1590 1593
imp 1594 89
imp 265 1595
imp 1239 1596
all 1597
all 1598
imp 1599 1258
imp 1600 89
imp 1601 89
imp 246 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1007 1596
all 1611
all 1612
imp 1613 1039
imp 1614 89
imp 1615 89
imp 246 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 123
imp 1610 1625
imp 147 1626
all 1627
all 1628
all 1629
spec 1290 5 1387
spec 1630 1350 1631
spec 1582 5 1632
spec 1564 51 1633
spec 1502 1 1634
mp 1447 1635 1387
imp 274 1314
all 1637
imp 1337 973
all 1639
all 1640
= 231 1352
imp 1642 89
all 1643
imp 1644 89
+ 1357 0
= 17 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1645 1651
imp 1652 89
imp 1653 89
imp 1641 1654
imp 1655 89
imp 1656 89
imp 246 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1337 865
all 1666
all 1667
imp 1668 1366
imp 1669 89
imp 1670 89
imp 246 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 593 1314
all 1680
= 926 1457
imp 1682 89
all 1683
imp 1684 89
+ 1462 398
= 17 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 1685 1691
imp 1692 89
imp 1693 89
imp 1489 1694
imp 1695 89
imp 1696 89
imp 246 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1681 1705
imp 1679 1706
imp 778 1020
all 1708
all 1709
imp 1710 869
imp 1711 89
imp 1712 89
imp 246 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 468 276
all 1722
imp 888 1020
all 1724
all 1725
imp 1726 939
imp 1727 89
imp 1728 89
imp 246 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1723 1737
imp 1721 1738
all 1739
spec 954 5 1387
spec 1740 51 1741
spec 1707 0 1742
imp 102 275
imp 274 1744
all 1745
imp 1746 89
imp 976 319
imp 1748 89
imp 1749 89
imp 246 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 250 865
all 1759
all 1760
imp 1761 989
imp 1762 89
imp 1763 89
imp 246 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 593 1744
all 1773
imp 1774 89
imp 1775 1679
imp 1772 1776
imp 1723 89
imp 1726 908
imp 1779 89
imp 1780 89
imp 246 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1778 1789
imp 1721 1790
all 1791
spec 923 5 1387
spec 1792 0 1793
spec 1777 0 1794
spec 330 5 1387
mp 1758 1795 1796
= 51 5
= 1443 5
imp 1799 89
all 1800
imp 1801 89
= 51 1
imp 1803 89
imp 1802 1804
spec 204 51 1387
spec 1805 5 1806
mp 1447 1807 1387
= 1 17
refl 5
law 1810
subst 1809 5 51 1387 1811
mp 1798 1808 1812
intro 1813
= 70 0
imp 1815 89
all 1816
imp 1817 89
= 70 17
imp 1819 89
all 1820
imp 1821 89
spec 1745 5 1387
spec 92 5 1387
mp 1822 1823 1824
spec 102 5 1387
mp 1818 1825 1826
mp 1441 1814 1827
intro 1828
mp 1747 1797 1829
mp 1665 1743 1830
imp 1638 1318
imp 1318 1638
imp 1833 89
imp 1832 1834
spec 1323 5 1387
mp 1833 1387 1387
intro 1837
intro 1838
mp 1835 1836 1839
intro 1840
dne 1841
intro 1387
mp 1318 1842 1843
mp 1638 1831 1844
mp 1482 1636 1845
mp 1232 1846 1387
intro 1847
imp 1798 89
imp 1804 1802
imp 344 1850
spec 225 51 1387
spec 1851 5 1852
mp 340 1853 1387
refl 51
law 1855
subst 275 51 5 1387 1856
mp 1441 1387 1857
intro 1858
mp 1849 1854 1859
mp 1447 1848 1860
mp 344 1387 1861
intro 1862
imp 1803 344
spec 125 51 1387
spec 1864 1 1865
spec 1378 1 1387
imp 607 315
all 1868
all 1869
* 398 5
s 1871
= 657 1872
imp 1873 89
all 1874
imp 1875 89
* 1 1872
+ 1877 142
= 17 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1876 1883
imp 1884 89
imp 1885 89
imp 1870 1886
imp 1887 89
imp 1888 89
imp 246 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
subst 1897 5 51 1387 1387
mp 1377 1867 1898
refl 1
law 1900
subst 1138 1 51 1899 1901
mp 1803 1866 1902
mp 344 1387 1903
intro 1904
mp 1442 1863 1905
intro 1906
dne 1907
intro 1908
intro 1909
gen 1910
gen 1911
mp 1383 1440 1912
intro 1913
= 1443 1352
imp 1915 89
all 1916
imp 1917 89
+ 1357 51
= 17 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1918 1924
imp 1925 89
imp 1926 89
imp 1349 1927
imp 1928 89
imp 1929 89
imp 246 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
= 657 1352
imp 1939 89
all 1940
imp 1941 89
+ 1357 142
= 17 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1942 1948
imp 1949 89
imp 1950 89
imp 1349 1951
imp 1952 89
imp 1953 89
imp 246 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1377 119
imp 1962 1963
all 1964
imp 1007 1346
all 1966
all 1967
imp 1968 1082
imp 1969 89
imp 1970 89
imp 246 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1968 1039
imp 1980 89
imp 1981 89
imp 246 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 119
imp 1979 1991
all 1992
all 1993
spec 1098 51 1387
spec 1994 51 1995
spec 1965 1 1996
spec 1964 51 1997
mp 1377 1998 1387
imp 1313 1744
all 2000
imp 250 1346
all 2002
all 2003
imp 2004 319
imp 2005 89
imp 2006 89
imp 246 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2004 989
imp 2016 89
imp 2017 89
imp 246 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
= 926 1352
imp 2027 89
all 2028
imp 2029 89
+ 1357 398
= 17 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
imp 2038 89
imp 1349 2039
imp 2040 89
imp 2041 89
imp 246 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2001 2050
imp 2026 2051
imp 778 1346
all 2053
all 2054
imp 2055 869
imp 2056 89
imp 2057 89
imp 246 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 888 1346
all 2067
all 2068
imp 2069 939
imp 2070 89
imp 2071 89
imp 246 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 1339 2080
imp 2066 2081
all 2082
spec 954 51 1387
spec 2083 0 2084
spec 2052 0 2085
spec 330 51 1387
mp 2015 2086 2087
imp 2001 1318
imp 1318 2001
imp 2090 89
imp 2089 2091
spec 1332 0 1387
mp 2090 1387 1387
intro 2094
intro 2095
mp 2092 2093 2096
intro 2097
dne 2098
mp 1318 2099 1843
mp 2001 2088 2100
mp 1938 1999 2101
intro 2102
gen 2103
mp 1379 1914 2104
intro 2105
intro 1843
mp 1328 1387 2107
spec 1314 1 1387
mp 1313 2109 1387
intro 2110
intro 2111
gen 2112
intro 2113
mp 1329 2108 2114
intro 2115
gen 2116
mp 1333 2106 2117
intro 2118
mp 1319 1387 2107
mp 1320 2120 2114
intro 2121
gen 2122
mp 1324 2119 2123
intro 2124
spec 1308 1 1387
spec 1307 51 2126
mp 1313 2127 1387
spec 97 1 1387
mp 97 2128 2129
intro 2130
gen 2131
mp 1315 2125 2132
intro 2133
= 5 0
imp 2135 89
= 17 1
imp 379 2137
imp 136 2138
spec 229 5 1387
spec 2139 1 2140
= 353 5
imp 2142 89
all 2143
imp 2144 89
imp 207 136
imp 2145 2146
spec 1298 5 1387
spec 2147 1 2148
mp 1295 2149 1387
mp 207 2150 1387
mp 123 2141 2151
spec 1298 1 1387
spec 1297 5 2153
mp 383 2154 1387
mp 2136 2155 1387
mp 219 2152 2156
mp 119 1387 2157
intro 2158
subst 1809 5 0 1387 1811
subst 119 0 5 2160 1387
intro 2161
= 48 17
imp 2163 89
all 2164
imp 2165 89
spec 1304 5 1387
subst 274 1 0 1387 1387
mp 2166 2167 2168
mp 2135 2162 2169
subst 1138 1 5 2170 1901
mp 119 1387 2171
intro 2172
mp 207 2159 2173
intro 2174
dne 2175
mp 119 1387 2176
intro 2177
subst 1138 1 0 1387 1901
subst 2137 0 1 2179 1387
intro 2180
spec 1304 1 1387
subst 383 5 0 1387 1387
mp 1303 2182 2183
mp 206 2181 2184
mp 119 1387 2185
intro 2186
mp 2136 2178 2187
intro 2188
dne 2189
intro 2190
intro 2191
gen 2192
gen 2193
mp 1309 2134 2194
intro 2195
spec 49 1 1387
* 0 5
= 1 2198
refl 48
law 2200
subst 2199 48 5 1387 2201
subst 2137 48 0 2197 2202
mp 2135 1387 2203
intro 2204
gen 2205
mp 1302 1387 2206
intro 2207
dne 2208
intro 2209
gen 2210
mp 1305 2196 2211
intro 2212
+ 163 1
= 2214 17
imp 2215 89
all 2216
imp 2217 89
= 128 163
imp 2219 89
all 2220
imp 2221 89
= 143 161
imp 2223 89
all 2224
imp 2225 89
= 162 5
imp 2227 89
all 2228
imp 2229 89
imp 2230 730
imp 2226 2231
+ 464 1
= 2233 17
imp 2234 89
all 2235
imp 2236 89
= 2233 5
imp 2238 89
all 2239
imp 2240 89
imp 123 2241
imp 2237 2242
all 2243
spec 140 17 1387
spec 2244 70 2245
spec 2232 5 2246
* 142 5
= 143 2248
imp 2249 89
all 2250
imp 2251 89
imp 344 2252
spec 374 17 1387
spec 2253 1 2254
= 0 1
imp 2256 89
imp 2257 344
imp 112 2258
spec 225 0 1387
spec 2259 1 2260
spec 112 1 1387
mp 112 2261 2262
refl 0
law 2264
subst 206 0 1 1387 2265
mp 206 1387 2266
intro 2267
mp 2257 2263 2268
mp 344 2255 2269
mp 2222 2247 2270
= 163 1
imp 2272 2230
spec 125 70 1387
spec 2273 5 2274
mp 1292 2275 1387
mp 2218 2271 2276
intro 2277
* 17 0
mul0 17
law 2280
= 163 353
refl 70
law 2283
subst 2282 1 0 1387 2284
subst 2272 2279 0 2281 2285
= 1 163
subst 2287 70 5 1387 2284
subst 2137 70 0 2286 2288
mp 2135 1387 2289
intro 2290
mp 207 2278 2291
mp 132 1387 2292
intro 2293
gen 2294
mp 1294 1387 2295
intro 2296
dne 2297
intro 2298
intro 2299
gen 2300
gen 2301
mp 1299 2213 2302
intro 2303
= 25 150
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 132 2309
+ 818 464
= 184 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 1596
all 2316
all 2317
+ 614 127
s 2319
* 2320 5
s 2321
= 657 2322
imp 2323 89
all 2324
imp 2325 89
* 1 2322
+ 2327 142
= 17 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2326 2333
imp 2334 89
imp 2335 89
imp 2318 2336
imp 2337 89
imp 2338 89
imp 246 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
+ 1154 266
= 184 2348
imp 2349 89
all 2350
imp 2351 89
v n12
= 59 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 276
all 2358
imp 2359 296
imp 2359 89
imp 2361 310
imp 2362 89
imp 2360 2363
imp 2364 89
imp 265 2365
imp 2352 2366
all 2367
all 2368
+ 785 142
s 2370
* 2371 5
s 2372
= 760 2373
imp 2374 89
all 2375
imp 2376 89
* 1 2373
+ 2378 127
= 17 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2377 2384
imp 2385 89
imp 2386 89
imp 2369 2387
imp 2388 89
imp 2389 89
imp 246 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
= 8 148
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 730 2403
imp 2404 89
imp 2398 2405
+ 1583 266
= 184 2407
imp 2408 89
all 2409
imp 2410 89
v n13
= 59 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 276
all 2417
imp 2418 296
imp 2418 89
imp 2420 310
imp 2421 89
imp 2419 2422
imp 2423 89
imp 265 2424
imp 2411 2425
all 2426
all 2427
+ 818 142
s 2429
* 2430 5
s 2431
= 760 2432
imp 2433 89
all 2434
imp 2435 89
* 1 2432
+ 2437 127
= 17 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2436 2443
imp 2444 89
imp 2445 89
imp 2428 2446
imp 2447 89
imp 2448 89
imp 246 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
+ 464 17
= 8 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2241 2463
imp 2464 89
imp 2457 2465
all 2466
= 184 818
imp 2468 89
all 2469
imp 2470 89
imp 2471 1596
all 2472
all 2473
+ 658 1
* 1100 5
s 2476
= 2475 2477
imp 2478 89
all 2479
imp 2480 89
* 1 2477
+ 2482 464
= 17 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2481 2488
imp 2489 89
imp 2490 89
imp 2474 2491
imp 2492 89
imp 2493 89
imp 246 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
= 184 1154
imp 2503 89
all 2504
imp 2505 89
imp 2506 2366
all 2507
all 2508
s 785
* 2510 5
s 2511
= 760 2512
imp 2513 89
all 2514
imp 2515 89
* 1 2512
+ 2517 127
= 17 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2516 2523
imp 2524 89
imp 2525 89
imp 2509 2526
imp 2527 89
imp 2528 89
imp 246 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
+ 2353 266
= 184 2538
imp 2539 89
all 2540
imp 2541 89
v n14
= 59 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 276
all 2548
imp 2549 296
imp 2549 89
imp 2551 310
imp 2552 89
imp 2550 2553
imp 2554 89
imp 265 2555
imp 2542 2556
all 2557
all 2558
+ 1154 142
s 2560
* 2561 5
s 2562
= 760 2563
imp 2564 89
all 2565
imp 2566 89
* 1 2563
+ 2568 127
= 17 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2567 2574
imp 2575 89
imp 2576 89
imp 2559 2577
imp 2578 89
imp 2579 89
imp 246 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 1207
all 2589
all 2590
imp 2537 2591
imp 778 2425
all 2593
all 2594
imp 2595 869
imp 2596 89
imp 2597 89
imp 246 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
v n15
= 59 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 276
all 2612
imp 2613 296
imp 2613 89
imp 2615 310
imp 2616 89
imp 2614 2617
imp 2618 89
imp 265 2619
imp 1153 2620
all 2621
all 2622
imp 2623 1188
imp 2624 89
imp 2625 89
imp 246 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 1207
all 2635
all 2636
imp 2606 2637
all 2638
spec 1213 464 1387
spec 2639 142 2640
spec 2592 17 2641
mp 2502 2642 1387
spec 2467 1 2643
spec 2406 5 2644
imp 607 2366
all 2646
all 2647
= 2475 1872
imp 2649 89
all 2650
imp 2651 89
+ 1877 464
= 17 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2652 2658
imp 2659 89
imp 2660 89
imp 2648 2661
imp 2662 89
imp 2663 89
imp 246 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
= 1 571
refl 143
law 2674
subst 2673 143 127 1387 2675
subst 2672 127 143 2676 1387
mp 2347 2645 2677
mp 132 1387 1387
intro 2679
intro 2680
mp 2310 2678 2681
intro 2682
dne 2683
mp 132 1387 2684
intro 2685
gen 2686
mp 146 1387 2687
intro 2688
dne 2689
intro 2690
intro 2691
intro 2692
gen 2693
gen 2694
gen 2695
gen 2696
gen 2697
mp 1291 2304 2698
intro 2699
imp 1721 219
all 2701
spec 1217 5 1387
spec 2702 5 2703
spec 1416 1 2704
mp 1232 2705 1387
intro 2706
gen 2707
gen 2708
mp 1235 2700 2709
intro 2710
= 25 17
imp 2712 89
all 2713
imp 2714 89
imp 123 123
imp 2715 2716
spec 140 1 1387
spec 139 1 2718
spec 2717 5 2719
= 1 1
spec 125 1 1387
spec 124 1 2722
mp 2721 2723 1901
mp 107 2720 2724
+ 0 17
+ 2726 1
= 2727 17
imp 2728 89
all 2729
imp 2730 89
= 8 2726
imp 2732 89
all 2733
imp 2734 89
+ 0 127
= 25 2736
imp 2737 89
all 2738
imp 2739 89
+ 2736 1
= 2741 5
imp 2742 89
all 2743
imp 2744 89
imp 2745 123
imp 2740 2746
+ 0 5
spec 139 2748 2718
spec 2747 5 2749
imp 2735 89
imp 112 2751
+ 0 266
= 184 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 865
all 2758
all 2759
+ 0 142
s 2761
* 2762 5
s 2763
= 760 2764
imp 2765 89
all 2766
imp 2767 89
* 1 2764
+ 2769 127
= 17 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2768 2775
imp 2776 89
imp 2777 89
imp 2760 2778
imp 2779 89
imp 2780 89
imp 246 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
+ 0 614
= 184 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 1020
all 2795
all 2796
+ 0 464
s 2798
* 2799 5
s 2800
= 760 2801
imp 2802 89
all 2803
imp 2804 89
* 1 2801
+ 2806 127
= 17 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2805 2812
imp 2813 89
imp 2814 89
imp 2797 2815
imp 2816 89
imp 2817 89
imp 246 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
= 8 2736
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 112 2831
imp 2832 89
imp 2826 2833
imp 2757 1167
all 2835
all 2836
imp 2837 2778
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
imp 2752 89
imp 2848 2849
all 2850
imp 1761 319
imp 2852 89
imp 2853 89
imp 246 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 250 1020
all 2863
all 2864
imp 2865 989
imp 2866 89
imp 2867 89
imp 246 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2757 1596
all 2877
all 2878
imp 2879 2778
imp 2880 89
imp 2881 89
imp 246 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 1207
all 2891
all 2892
imp 2876 2893
imp 778 1167
all 2895
all 2896
imp 2897 869
imp 2898 89
imp 2899 89
imp 246 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 1153 2366
all 2909
all 2910
imp 2911 1188
imp 2912 89
imp 2913 89
imp 246 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 1207
all 2923
all 2924
imp 2908 2925
all 2926
spec 1213 17 1387
spec 2927 0 2928
spec 2894 0 2929
spec 330 17 1387
mp 2862 2930 2931
spec 2851 5 2932
spec 2834 1 2933
imp 607 1020
all 2935
all 2936
imp 2937 1886
imp 2938 89
imp 2939 89
imp 246 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
= 1 2726
spec 3 5 1387
refl 2748
law 2951
subst 2949 2748 5 2950 2952
subst 2948 5 2748 2953 1387
mp 2789 2934 2954
mp 2735 1387 1387
intro 2956
intro 2957
mp 2752 2955 2958
intro 2959
dne 2960
mp 2735 2750 2961
= 2748 5
= 2726 1
imp 2964 2745
spec 125 2748 1387
spec 2965 5 2966
mp 2963 2967 2950
mp 2731 2962 2968
mp 219 2725 2969
intro 2970
gen 2971
gen 2972
gen 2973
mp 1218 2711 2974
intro 2975
+ 785 884
= 184 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 1167
all 2982
all 2983
+ 266 656
s 2985
* 2986 5
s 2987
= 760 2988
imp 2989 89
all 2990
imp 2991 89
* 1 2988
+ 2993 127
= 17 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2992 2999
imp 3000 89
imp 3001 89
imp 2984 3002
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
+ 127 183
= 8 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 136 3019
imp 3020 89
imp 3013 3021
all 3022
imp 1209 3023
all 3024
+ 614 0
= 184 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 1020
all 3031
all 3032
+ 464 0
s 3034
* 3035 5
s 3036
= 760 3037
imp 3038 89
all 3039
imp 3040 89
* 1 3037
+ 3042 127
= 17 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3041 3048
imp 3049 89
imp 3050 89
imp 3033 3051
imp 3052 89
imp 3053 89
imp 246 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
+ 17 0
= 8 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 123 3068
imp 3069 89
imp 3062 3070
all 3071
ind 1209
imp 2137 136
spec 125 5 1387
spec 3074 1 3075
= 2475 1244
imp 3077 89
all 3078
imp 3079 89
+ 1249 464
= 17 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3080 3086
imp 3087 89
imp 3088 89
imp 1242 3089
imp 3090 89
imp 3091 89
imp 246 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 1242 1549
imp 3101 89
imp 3102 89
imp 246 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 2137
imp 3100 3112
= 657 2477
imp 3114 89
all 3115
imp 3116 89
+ 2482 142
= 17 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3117 3123
imp 3124 89
imp 3125 89
imp 2474 3126
imp 3127 89
imp 3128 89
imp 246 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
= 760 2477
imp 3138 89
all 3139
imp 3140 89
+ 2482 127
= 17 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3141 3147
imp 3148 89
imp 3149 89
imp 2474 3150
imp 3151 89
imp 3152 89
imp 246 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 119
imp 3137 3162
all 3163
imp 1007 2366
all 3165
all 3166
imp 3167 1082
imp 3168 89
imp 3169 89
imp 246 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3167 1039
imp 3179 89
imp 3180 89
imp 246 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 119
imp 3178 3190
all 3191
all 3192
spec 1098 127 1387
spec 3193 17 3194
spec 3164 5 3195
spec 3113 1 3196
mp 1093 3197 1387
imp 607 1167
all 3199
all 3200
imp 3201 1886
imp 3202 89
imp 3203 89
imp 246 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
add0 17
law 3213
subst 3212 3063 17 3214 1387
mp 1050 3198 3215
mp 119 3076 3216
mp 123 1387 3217
+ 5 0
= 1 3219
spec 124 3219 2722
= 1 3063
add0 5
law 3223
refl 3219
law 3225
subst 3222 3219 5 3224 3226
subst 1809 5 1 3216 1811
subst 119 5 3219 3227 3228
mp 3220 3221 3229
mp 3067 3218 3230
intro 3231
intro 3232
gen 3233
mp 3072 3073 3234
+ 818 614
= 184 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 1596
all 3241
all 3242
+ 614 464
s 3244
* 3245 5
s 3246
= 760 3247
imp 3248 89
all 3249
imp 3250 89
* 1 3247
+ 3252 127
= 17 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3251 3258
imp 3259 89
imp 3260 89
imp 3243 3261
imp 3262 89
imp 3263 89
imp 246 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 778 2366
all 3275
all 3276
imp 3277 869
imp 3278 89
imp 3279 89
imp 246 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
spec 959 142 1387
spec 3291 150 3292
= 143 17
imp 3294 89
all 3295
imp 3296 89
+ 142 398
= 25 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3297 3303
imp 3304 89
+ 142 127
= 8 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 730 3311
imp 3312 89
= 59 1171
imp 3314 89
all 3315
imp 3316 89
imp 3317 275
imp 964 3318
all 3319
imp 3320 89
+ 464 656
= 8 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 2241 3327
imp 3328 89
imp 3320 209
imp 3321 119
imp 3331 89
imp 3330 3332
s 3236
= 184 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 1596
all 3339
all 3340
s 3245
* 3342 5
s 3343
= 657 3344
imp 3345 89
all 3346
imp 3347 89
* 1 3344
+ 3349 142
= 17 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3348 3355
imp 3356 89
imp 3357 89
imp 3341 3358
imp 3359 89
imp 3360 89
imp 246 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
+ 1154 785
= 184 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 2366
all 3375
all 3376
s 1149
* 3378 5
s 3379
= 657 3380
imp 3381 89
all 3382
imp 3383 89
* 1 3380
+ 3385 142
= 17 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3384 3391
imp 3392 89
imp 3393 89
imp 3377 3394
imp 3395 89
imp 3396 89
imp 246 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
s 3370
= 184 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 2366
all 3411
all 3412
s 3378
* 3414 5
s 3415
= 760 3416
imp 3417 89
all 3418
imp 3419 89
* 1 3416
+ 3421 127
= 17 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3420 3427
imp 3428 89
imp 3429 89
imp 3413 3430
imp 3431 89
imp 3432 89
imp 246 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
= 59 3244
imp 3442 89
all 3443
imp 3444 89
imp 3445 275
imp 856 3446
all 3447
imp 3448 1136
imp 3448 89
imp 3450 1138
imp 3451 89
imp 3449 3452
imp 3453 89
imp 3441 3454
imp 3405 3455
+ 1583 818
= 184 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 2425
all 3462
all 3463
* 3334 5
s 3465
= 657 3466
imp 3467 89
all 3468
imp 3469 89
* 1 3466
+ 3471 142
= 17 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3470 3477
imp 3478 89
imp 3479 89
imp 3464 3480
imp 3481 89
imp 3482 89
imp 246 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
s 3457
= 184 3492
imp 3493 89
all 3494
imp 3495 89
imp 3496 2425
all 3497
all 3498
s 3334
* 3500 5
s 3501
= 760 3502
imp 3503 89
all 3504
imp 3505 89
* 1 3502
+ 3507 127
= 17 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3506 3513
imp 3514 89
imp 3515 89
imp 3499 3516
imp 3517 89
imp 3518 89
imp 246 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
= 59 1149
imp 3528 89
all 3529
imp 3530 89
imp 3531 275
imp 1011 3532
all 3533
imp 3534 1136
imp 3534 89
imp 3536 1138
imp 3537 89
imp 3535 3538
imp 3539 89
imp 3527 3540
imp 3491 3541
all 3542
imp 1007 2556
all 3544
all 3545
imp 3546 1082
imp 3547 89
imp 3548 89
imp 246 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 1104 2556
all 3558
all 3559
imp 3560 1124
imp 3561 89
imp 3562 89
imp 246 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 1158 1051
all 3572
imp 3573 1136
imp 3573 89
imp 3575 1138
imp 3576 89
imp 3574 3577
imp 3578 89
imp 3571 3579
imp 3557 3580
all 3581
all 3582
spec 1147 464 1387
spec 3583 148 3584
spec 3543 1 3585
spec 3456 5 3586
mp 3272 3587 1387
+ 142 183
s 148
+ 464 398
= 3591 1
+ 17 142
+ 51 3593
+ 464 127
s 3595
= 1 3596
= 3596 1
+ 3593 51
+ 127 464
+ 3600 51
= 3601 1
+ 51 142
+ 17 3603
+ 127 231
+ 51 128
= 3605 3606
+ 142 8
+ 5 143
= 3608 3609
all 3610
spec 34 17 1387
spec 3611 51 3612
spec 3607 142 3613
+ 142 51
+ 17 3615
+ 464 51
+ 127 3617
= 3618 128
+ 1 464
= 2233 3620
spec 15 142 1387
spec 3621 51 3622
refl 3616
law 3624
subst 3619 3615 3603 3623 3625
+ 3600 1
+ 127 2233
= 3627 3628
+ 142 5
+ 3630 1
= 3631 3608
all 3632
spec 23 17 1387
spec 3633 142 3634
spec 3629 51 3635
subst 3602 3616 3604 3626 3636
subst 3602 3604 3594 3614 3637
s 3593
= 1 3601
+ 3593 0
s 3641
+ 3600 0
s 3643
= 3644 208
add0 3593
law 3646
refl 3642
law 3648
subst 3645 3641 3593 3647 3649
addS 3593 0
law 3651
subst 3602 3642 3639 3650 3652
refl 3599
law 3654
subst 3640 3599 3639 3653 3655
= 3596 208
spec 3621 17 3622
refl 3590
law 3659
subst 3657 148 3593 3658 3660
subst 3598 3639 3599 3656 3661
subst 3598 3599 3594 3638 3662
subst 3597 3590 3594 3663 3660
+ 51 17
+ 142 3665
+ 51 127
+ 464 3667
= 3668 1
+ 51 148
+ 51 3595
= 3671 231
refl 3670
law 3673
subst 3672 148 3593 3658 3674
+ 464 231
+ 51 2233
= 3676 3677
+ 266 8
+ 266 1
+ 5 3680
= 3679 3681
all 3682
spec 34 142 1387
spec 3683 51 3684
spec 3678 17 3685
subst 3669 3670 3594 3675 3686
= 3591 2233
= 398 1
+ 17 51
+ 1 127
= 128 3691
spec 15 17 1387
spec 3692 51 3693
+ 127 51
= 1 3695
= 3695 1
s 3063
+ 127 0
s 3699
= 3700 208
refl 3698
law 3702
subst 3701 3063 17 3214 3703
addS 17 0
law 3705
subst 3697 3698 183 3704 3706
refl 3690
law 3708
subst 3696 3690 183 3707 3709
subst 3689 3690 3665 3694 3710
refl 3589
law 3712
subst 3688 183 3665 3711 3713
subst 3592 3666 3594 3687 3714
subst 3592 3594 3590 3664 3715
subst 2672 3589 3590 3716 1387
mp 3369 3588 3717
mp 3331 1387 1387
intro 3719
intro 3720
mp 3333 3718 3721
intro 3722
dne 3723
mp 3321 3724 1387
subst 1809 5 1 3725 1811
= 8 3298
imp 3727 89
all 3728
imp 3729 89
mp 730 1387 1387
+ 3306 1
= 3732 3298
imp 3733 89
all 3734
imp 3735 89
+ 464 142
= 25 3737
imp 3738 89
all 3739
imp 3740 89
+ 3737 1
= 3742 5
imp 3743 89
all 3744
imp 3745 89
imp 3746 123
imp 3741 3747
spec 139 1200 2718
spec 3748 3014 3749
mp 3310 3750 1387
= 128 398
imp 3752 89
all 3753
imp 3754 89
= 143 142
imp 3756 89
all 3757
imp 3758 89
= 2233 464
imp 3760 89
all 3761
imp 3762 89
= 3742 571
imp 3764 89
all 3765
imp 3766 89
imp 730 3767
imp 3763 3768
= 3680 266
imp 3770 89
all 3771
imp 3772 89
+ 266 17
+ 3774 1
+ 266 5
= 3775 3776
imp 3777 89
all 3778
imp 3779 89
imp 123 3780
imp 3773 3781
all 3782
+ 614 1
= 3784 127
imp 3785 89
all 3786
imp 3787 89
+ 614 17
+ 3789 1
= 3790 150
imp 3791 89
all 3792
imp 3793 89
imp 123 3794
imp 3788 3795
all 3796
all 3797
spec 159 127 1387
spec 3798 127 3799
spec 3783 17 3800
spec 3769 183 3801
spec 107 127 1387
mp 3759 3802 3803
spec 117 17 1387
mp 3755 3804 3805
mp 3736 3751 3806
mp 3730 3731 3807
intro 3808
subst 3329 1 5 3726 3809
mp 3305 1387 3810
intro 3811
mp 3330 1387 1387
intro 3813
intro 3814
mp 3333 3718 3815
intro 3816
dne 3817
mp 3320 3818 1387
subst 1809 5 208 3819 1811
= 7 3298
imp 3821 89
all 3822
imp 3823 89
= 143 6
imp 3825 89
all 3826
imp 3827 89
= 3680 17
imp 3829 89
all 3830
imp 3831 89
= 3680 5
imp 3833 89
all 3834
imp 3835 89
imp 123 3836
imp 3832 3837
all 3838
spec 140 127 1387
spec 3839 1 3840
spec 2243 208 3841
mp 730 3842 1387
spec 117 1 1387
mp 117 3843 3844
mp 3828 1387 3845
= 7 6
imp 3847 89
all 3848
imp 3849 89
= 184 183
imp 3851 89
all 3852
imp 3853 89
imp 201 201
imp 3854 3855
= 760 17
imp 3857 89
all 3858
imp 3859 89
= 760 5
imp 3861 89
all 3862
imp 3863 89
imp 123 3864
imp 3860 3865
all 3866
spec 140 208 1387
spec 3867 208 3868
spec 3856 3014 3869
= 208 208
= 6 1
imp 3872 201
spec 125 208 1387
spec 3873 208 3874
refl 208
law 3876
mp 3871 3875 3877
mp 3850 3870 3878
s 3306
+ 3880 1
= 3881 3298
imp 3882 89
all 3883
imp 3884 89
= 7 3880
imp 3886 89
all 3887
imp 3888 89
s 3737
= 184 3890
imp 3891 89
all 3892
imp 3893 89
+ 3890 1
= 3895 5
imp 3896 89
all 3897
imp 3898 89
imp 3899 201
imp 3894 3900
s 1200
spec 3867 3902 3868
spec 3901 3014 3903
spec 190 1 1387
spec 189 1200 3905
mp 3310 3906 1387
mp 3889 3904 3907
= 3902 3014
= 3880 1
imp 3910 3899
spec 125 3902 1387
spec 3911 3014 3912
+ 17 127
+ 51 3914
= 1 3298
= 3298 1
+ 127 3665
+ 142 3667
= 3919 1
+ 51 1200
+ 51 3306
= 3922 231
+ 1 142
= 143 3924
spec 15 127 1387
spec 3925 17 3926
refl 3921
law 3928
subst 3923 1200 3914 3927 3929
+ 142 231
+ 51 143
= 3931 3932
+ 464 8
+ 5 2233
= 3934 3935
all 3936
spec 34 127 1387
spec 3937 51 3938
spec 3933 17 3939
subst 3920 3921 3915 3930 3940
= 3298 143
refl 3014
law 3943
subst 3942 183 3665 3711 3944
subst 3917 3918 3915 3941 3945
subst 3916 3014 3915 3946 3944
+ 3914 51
+ 127 142
+ 3949 51
= 3950 1
+ 17 3667
spec 3607 127 3613
+ 17 3695
+ 127 3615
= 3955 128
spec 3925 51 3926
refl 3954
law 3958
subst 3956 3695 3667 3957 3959
+ 3949 1
+ 127 143
= 3961 3962
spec 3633 127 3634
spec 3963 51 3964
subst 3951 3954 3952 3960 3965
subst 3951 3952 3915 3953 3966
s 3914
= 1 3950
+ 3914 0
s 3970
+ 3949 0
s 3972
= 3973 208
add0 3914
law 3975
refl 3971
law 3977
subst 3974 3970 3914 3976 3978
addS 3914 0
law 3980
subst 3951 3971 3968 3979 3981
refl 3948
law 3983
subst 3969 3948 3968 3982 3984
= 3880 208
refl 3902
law 3987
subst 3986 1200 3914 3927 3988
subst 3910 3968 3948 3985 3989
subst 3910 3948 3915 3967 3990
subst 3910 3915 3014 3947 3991
mp 3909 3913 3992
mp 3885 3908 3993
mp 3824 3879 3994
mp 3824 3846 3995
intro 3996
subst 3329 208 5 3820 3997
mp 3305 1387 3998
intro 3999
mp 3321 3812 4000
intro 4001
dne 4002
intro 4003
mp 3310 1387 1387
intro 4005
intro 4006
mp 3312 1387 4007
intro 4008
dne 4009
mp 3310 4004 4010
intro 4011
intro 3731
intro 4013
mp 3312 1387 4014
intro 4015
dne 4016
mp 730 4012 4017
intro 4018
= 760 3380
imp 4020 89
all 4021
imp 4022 89
+ 3385 127
= 17 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4023 4029
imp 4030 89
imp 4031 89
imp 3377 4032
imp 4033 89
imp 4034 89
imp 246 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
= 8 3737
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 2241 4048
imp 4049 89
imp 4043 4050
spec 4051 1 1387
mp 3272 4052 1387
mp 3313 4019 4053
mp 3305 1387 4054
intro 4055
gen 4056
mp 3274 3293 4057
intro 4058
dne 4059
intro 4060
gen 4061
intro 4062
gen 4063
mp 3025 3235 4064
intro 4065
gen 4066
gen 4067
gen 4068
mp 1214 2976 4069
intro 4070
+ 892 1
= 4072 1110
imp 4073 89
all 4074
imp 4075 89
+ 1115 656
= 17 4077
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 4076 4082
imp 4083 89
imp 4084 89
imp 1107 4085
imp 4086 89
imp 4087 89
imp 246 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
= 184 2510
imp 4097 89
all 4098
imp 4099 89
imp 4100 1167
all 4101
all 4102
s 884
* 4104 5
s 4105
= 657 4106
imp 4107 89
all 4108
imp 4109 89
* 1 4106
+ 4111 142
= 17 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4110 4117
imp 4118 89
imp 4119 89
imp 4103 4120
imp 4121 89
imp 4122 89
imp 246 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
= 760 4106
imp 4132 89
all 4133
imp 4134 89
+ 4111 127
= 17 4136
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 4135 4141
imp 4142 89
imp 4143 89
imp 4103 4144
imp 4145 89
imp 4146 89
imp 246 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 119
imp 4131 4156
s 818
= 184 4158
imp 4159 89
all 4160
imp 4161 89
imp 4162 1596
all 4163
all 4164
s 1100
* 4166 5
s 4167
= 657 4168
imp 4169 89
all 4170
imp 4171 89
* 1 4168
+ 4173 142
= 17 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4172 4179
imp 4180 89
imp 4181 89
imp 4165 4182
imp 4183 89
imp 4184 89
imp 246 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
= 760 4168
imp 4194 89
all 4195
imp 4196 89
+ 4173 127
= 17 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4197 4203
imp 4204 89
imp 4205 89
imp 4165 4206
imp 4207 89
imp 4208 89
imp 246 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 119
imp 4193 4218
all 4219
spec 3193 183 3194
spec 4220 1 4221
spec 4157 6 4222
mp 1135 4223 1387
imp 468 275
imp 270 4225
all 4226
= 926 4106
imp 4228 89
all 4229
imp 4230 89
+ 4111 398
= 17 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4231 4237
imp 4238 89
imp 4239 89
imp 4103 4240
imp 4241 89
imp 4242 89
imp 246 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4227 4251
imp 3111 4252
imp 778 1596
all 4254
all 4255
imp 4256 869
imp 4257 89
imp 4258 89
imp 246 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 888 1596
all 4268
all 4269
imp 4270 939
imp 4271 89
imp 4272 89
imp 246 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 966 4281
imp 4267 4282
all 4283
spec 954 127 1387
spec 4284 17 4285
spec 4253 5 4286
mp 1093 4287 1387
mp 1053 4288 1387
mp 4096 4224 4289
intro 4290
mp 1137 1387 4291
= 657 1110
imp 4293 89
all 4294
imp 4295 89
+ 1115 142
= 17 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4296 4302
imp 4303 89
imp 4304 89
imp 1107 4305
imp 4306 89
imp 4307 89
imp 246 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
spec 4157 5 4222
mp 1135 4317 1387
imp 4227 89
imp 4319 4155
imp 3111 4320
imp 4270 908
imp 4322 89
imp 4323 89
imp 246 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 968 4332
imp 4267 4333
all 4334
spec 923 127 1387
spec 4335 17 4336
spec 4321 5 4337
mp 1093 4338 1387
mp 1055 4339 1387
mp 4316 4318 4340
intro 4341
mp 1139 4292 4342
intro 4343
intro 4344
intro 4345
gen 4346
gen 4347
gen 4348
gen 4349
mp 1148 4071 4350
intro 4351
imp 1135 119
imp 4316 4353
all 4354
all 4355
imp 1097 4356
all 4357
= 657 233
imp 4359 89
all 4360
imp 4361 89
+ 238 142
= 17 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4362 4368
imp 4369 89
imp 4370 89
imp 1761 4371
imp 4372 89
imp 4373 89
imp 246 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 1772 119
imp 4382 4383
all 4384
all 4385
ind 1097
imp 2876 206
spec 1002 17 1387
spec 4388 1 4389
mp 1772 4390 1387
subst 1138 1 0 4391 1901
spec 4388 5 4389
mp 4382 4393 1387
subst 2137 0 1 4392 4394
intro 4395
intro 4396
gen 4397
gen 4398
mp 4386 4387 4399
= 17 208
imp 4227 4401
imp 4319 2137
imp 4403 89
imp 4402 4404
imp 4405 89
imp 4406 89
imp 3111 4407
imp 4408 89
imp 4409 89
all 4410
imp 270 275
imp 964 4412
all 4413
imp 4414 209
imp 4414 89
imp 4416 119
imp 4417 89
imp 4415 4418
imp 4419 89
imp 4420 89
imp 3161 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4155 4426
imp 856 1051
all 4428
imp 4429 209
imp 4429 89
imp 4431 119
imp 4432 89
imp 4430 4433
imp 4434 89
imp 4435 89
imp 3189 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4332 4441
all 4442
spec 1068 127 1387
spec 4443 17 4444
spec 4427 5 4445
mp 4316 4446 1387
imp 4414 4401
imp 4416 2137
imp 4449 89
imp 4448 4450
imp 4451 89
imp 4452 89
imp 3161 4453
imp 4454 89
imp 4455 89
all 4456
imp 964 275
imp 856 4458
all 4459
imp 4460 209
imp 4460 89
imp 4462 119
imp 4463 89
imp 4461 4464
imp 4465 89
imp 4466 89
imp 2537 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4217 4472
imp 888 2366
all 4474
all 4475
imp 4476 908
imp 4477 89
imp 4478 89
imp 246 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 1007 2425
all 4488
all 4489
imp 4490 1039
imp 4491 89
imp 4492 89
imp 246 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 1011 1051
all 4502
imp 4503 209
imp 4503 89
imp 4505 119
imp 4506 89
imp 4504 4507
imp 4508 89
imp 4509 89
imp 4501 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4487 4515
all 4516
spec 1068 142 1387
spec 4517 127 4518
spec 4473 5 4519
mp 4131 4520 1387
= 127 17
= 142 1
= 1 127
mp 4449 1387 1387
intro 4525
intro 4526
mp 4451 1387 4527
intro 4528
dne 4529
mp 4416 4530 1387
refl 17
law 4532
subst 4524 17 1 4531 4533
= 2475 2512
imp 4535 89
all 4536
imp 4537 89
+ 2517 464
= 17 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 4538 4544
imp 4545 89
imp 4546 89
imp 2509 4547
imp 4548 89
imp 4549 89
imp 246 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 2537 2137
imp 4558 4559
= 184 1583
imp 4561 89
all 4562
imp 4563 89
imp 4564 2425
all 4565
all 4566
* 4158 5
s 4568
= 657 4569
imp 4570 89
all 4571
imp 4572 89
* 1 4569
+ 4574 142
= 17 4575
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 4573 4580
imp 4581 89
imp 4582 89
imp 4567 4583
imp 4584 89
imp 4585 89
imp 246 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
= 760 4569
imp 4595 89
all 4596
imp 4597 89
+ 4574 127
= 17 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 4598 4604
imp 4605 89
imp 4606 89
imp 4567 4607
imp 4608 89
imp 4609 89
imp 246 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 119
imp 4594 4619
all 4620
spec 4621 5 1387
spec 4560 1 4622
mp 3137 4623 1387
mp 3161 4624 1387
subst 2137 1 17 4534 4625
= 127 6
imp 4414 4627
= 127 5
imp 4416 4629
imp 4630 89
imp 4628 4631
mp 4630 1387 1387
intro 4633
intro 4634
mp 4632 1387 4635
intro 4636
dne 4637
mp 4416 4638 1387
subst 4523 5 17 4626 4639
mp 4522 1387 4640
intro 4641
= 183 1
mp 4448 1387 1387
intro 4644
intro 4645
mp 4451 1387 4646
intro 4647
dne 4648
mp 4414 4649 1387
subst 4524 17 208 4650 4533
= 183 208
refl 6
law 4653
subst 4652 5 1 4625 4654
subst 4643 208 17 4651 4655
mp 4628 1387 1387
intro 4657
intro 4658
mp 4632 1387 4659
intro 4660
dne 4661
mp 4414 4662 1387
subst 4523 6 17 4656 4663
mp 4522 1387 4664
intro 4665
mp 4416 4642 4666
intro 4667
dne 4668
intro 4669
mp 4452 1387 1387
intro 4671
intro 4672
mp 4454 1387 4673
intro 4674
dne 4675
mp 4452 4670 4676
intro 4677
mp 3161 1387 1387
intro 4679
intro 4680
mp 4454 1387 4681
intro 4682
dne 4683
mp 3161 4678 4684
intro 4685
mp 4455 4686 1387
mp 4522 1387 4687
intro 4688
gen 4689
mp 4457 4521 4690
intro 4691
dne 4692
intro 4693
mp 4406 1387 1387
intro 4695
intro 4696
mp 4408 1387 4697
intro 4698
dne 4699
mp 4406 4694 4700
intro 4701
mp 3111 1387 1387
intro 4703
intro 4704
mp 4408 1387 4705
intro 4706
dne 4707
mp 3111 4702 4708
intro 4709
mp 4409 4710 1387
mp 37 1387 4711
intro 4712
gen 4713
mp 4411 4447 4714
intro 4715
dne 4716
intro 4717
intro 4718
gen 4719
gen 4720
intro 4721
gen 4722
mp 4358 4400 4723
gen 4724
mp 1099 4352 4725
intro 4726
imp 4411 89
= 127 208
imp 4414 4729
= 127 1
imp 4416 4731
imp 4732 89
imp 4730 4733
imp 4734 89
imp 4735 89
imp 3161 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
* 658 17
s 4742
= 7 4743
imp 4744 89
all 4745
imp 4746 89
* 1 4743
+ 4748 5
= 127 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4747 4754
imp 4755 89
imp 4756 89
all 4757
= 464 258
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 256 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
all 4768
spec 435 5 1387
spec 4769 1 4770
spec 433 127 4771
= 142 208
imp 4460 4773
imp 4462 4523
imp 4775 89
imp 4774 4776
imp 4777 89
imp 4778 89
imp 2537 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
spec 4782 1 1387
= 142 239
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 237 4790
imp 4791 89
= 266 258
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 256 4797
imp 4798 89
= 266 289
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 287 4804
imp 4805 89
imp 1160 4806
= 266 303
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 302 4812
imp 4813 89
imp 1162 4814
imp 4815 89
imp 4807 4816
imp 4817 89
imp 4799 4818
imp 1239 4819
all 4820
all 4821
= 184 1244
imp 4823 89
all 4824
imp 4825 89
+ 1249 17
= 142 4827
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 4826 4832
imp 4833 89
imp 4834 89
imp 4822 4835
imp 4836 89
imp 4837 89
imp 4792 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
spec 3159 17 1387
* 51 17
s 4845
= 231 4846
imp 4847 89
all 4848
imp 4849 89
* 1 4846
+ 4851 0
= 127 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 4850 4857
imp 4858 89
* 281 142
s 4860
= 280 4861
imp 4862 89
all 4863
imp 4864 89
* 1 4861
+ 4866 6
= 464 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4865 4872
imp 4873 89
imp 1013 4874
= 7 4861
imp 4876 89
all 4877
imp 4878 89
+ 4866 5
= 464 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 4879 4885
imp 4886 89
imp 1015 4887
imp 4888 89
imp 4875 4889
imp 4890 89
imp 842 4891
imp 1007 4892
all 4893
all 4894
imp 4895 4757
imp 4896 89
imp 4897 89
imp 4859 4898
imp 4899 89
spec 4841 5 1387
mp 4859 1387 1387
= 760 2510
imp 4903 89
all 4904
imp 4905 89
= 7 484
imp 4907 89
all 4908
imp 4909 89
* 1 484
+ 4911 5
= 266 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4910 4917
imp 4918 89
* 925 464
s 4920
= 280 4921
imp 4922 89
all 4923
imp 4924 89
* 1 4921
+ 4926 6
= 266 4927
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
imp 4925 4932
imp 4933 89
imp 3573 4934
= 7 4921
imp 4936 89
all 4937
imp 4938 89
+ 4926 5
= 266 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4939 4945
imp 4946 89
imp 3575 4947
imp 4948 89
imp 4935 4949
imp 4950 89
imp 4919 4951
imp 4906 4952
* 281 266
s 4954
= 280 4955
imp 4956 89
all 4957
imp 4958 89
* 1 4955
+ 4960 6
= 614 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4959 4966
imp 4967 89
imp 1589 4968
= 7 4955
imp 4970 89
all 4971
imp 4972 89
+ 4960 5
= 614 4974
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
imp 4973 4979
imp 4980 89
imp 1591 4981
imp 4982 89
imp 4969 4983
imp 4984 89
imp 623 4985
imp 4162 4986
all 4987
spec 4988 5 1387
spec 4953 1 4989
= 3784 1100
imp 4991 89
all 4992
imp 4993 89
= 760 785
imp 4995 89
all 4996
imp 4997 89
+ 785 1
= 4999 5
imp 5000 89
all 5001
imp 5002 89
imp 5003 3864
imp 4998 5004
= 657 17
imp 5006 89
all 5007
imp 5008 89
= 657 5
imp 5010 89
all 5011
imp 5012 89
imp 123 5013
imp 5009 5014
all 5015
spec 140 6 1387
spec 5016 266 5017
spec 5005 884 5018
mp 1007 5019 1387
spec 117 266 1387
mp 4994 5020 5021
mp 1104 4990 5022
mp 842 5023 1387
intro 5024
intro 5025
gen 5026
gen 5027
mp 4895 1387 5028
mp 4756 5029 1387
intro 5030
mp 4897 4902 5031
intro 5032
mp 4900 4901 5033
intro 5034
mp 4843 4844 5035
intro 5036
mp 3161 1387 5037
* 1108 17
s 5039
= 280 5040
imp 5041 89
all 5042
imp 5043 89
* 1 5040
+ 5045 6
= 127 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5044 5051
imp 5052 89
= 657 5040
imp 5054 89
all 5055
imp 5056 89
+ 5045 142
= 127 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5057 5063
imp 5064 89
* 4104 127
s 5066
= 2475 5067
imp 5068 89
all 5069
imp 5070 89
* 1 5067
+ 5072 464
= 142 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5071 5078
imp 5079 89
= 7 5067
imp 5081 89
all 5082
imp 5083 89
+ 5072 5
= 142 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5084 5090
imp 5091 89
imp 5092 4523
imp 5080 5093
* 4166 142
s 5095
= 184 5096
imp 5097 89
all 5098
imp 5099 89
* 1 5096
+ 5101 17
= 464 5102
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
imp 5100 5107
imp 5108 89
= 7 5096
imp 5110 89
all 5111
imp 5112 89
+ 5101 5
= 464 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5113 5119
imp 5120 89
imp 5121 119
imp 5109 5122
all 5123
= 184 484
imp 5125 89
all 5126
imp 5127 89
+ 4911 17
= 266 5129
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
imp 5128 5134
imp 5135 89
imp 4919 119
imp 5136 5137
all 5138
all 5139
= 614 558
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 556 5145
imp 5146 89
= 614 712
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 711 5152
imp 5153 89
imp 5154 119
imp 5147 5155
all 5156
all 5157
all 5158
spec 725 17 1387
spec 5159 5 5160
spec 5140 656 5161
spec 5124 127 5162
spec 5094 208 5163
mp 5065 5164 1387
imp 4414 5053
= 7 5040
imp 5167 89
all 5168
imp 5169 89
+ 5045 5
= 127 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 5170 5176
imp 5177 89
imp 4416 5178
imp 5179 89
imp 5166 5180
= 2475 658
imp 5182 89
all 5183
imp 5184 89
+ 884 1
= 5186 884
imp 5187 89
all 5188
imp 5189 89
* 884 127
s 5191
= 7 5192
imp 5193 89
all 5194
imp 5195 89
* 1 5192
+ 5197 5
= 142 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5196 5203
imp 5204 89
= 280 5067
imp 5206 89
all 5207
imp 5208 89
+ 5072 6
= 142 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5209 5215
imp 5216 89
imp 4460 5217
imp 4462 5092
imp 5219 89
imp 5218 5220
imp 5221 89
imp 5205 5222
imp 5190 5223
imp 1104 4892
all 5225
spec 5226 142 1387
spec 5224 1 5227
spec 107 656 1387
mp 5185 5228 5229
mp 4756 5230 1387
mp 5166 1387 1387
intro 5232
intro 5233
mp 5181 5231 5234
intro 5235
dne 5236
mp 4414 5237 1387
mp 5053 5165 5238
intro 5239
mp 4730 1387 5240
spec 5094 1 5163
mp 5065 5242 1387
mp 5179 1387 1387
intro 5244
intro 5245
mp 5181 5231 5246
intro 5247
dne 5248
mp 4416 5249 1387
mp 5178 5243 5250
intro 5251
mp 4732 5241 5252
intro 5253
mp 4735 5038 5254
intro 5255
mp 4738 4785 5256
intro 5257
mp 4784 1387 5258
intro 5259
gen 5260
mp 4758 4772 5261
intro 5262
dne 5263
intro 5264
mp 907 1387 1387
intro 5266
intro 5267
mp 909 1387 5268
intro 5269
dne 5270
mp 907 5265 5271
intro 5272
mp 891 1387 1387
intro 5274
intro 5275
mp 909 1387 5276
intro 5277
dne 5278
mp 891 5273 5279
intro 5280
mp 910 1387 1387
intro 5282
intro 5283
mp 912 1387 5284
intro 5285
dne 5286
mp 910 5281 5287
intro 5288
mp 246 1387 1387
intro 5290
intro 5291
mp 912 1387 5292
intro 5293
dne 5294
mp 246 5289 5295
intro 5296
mp 913 5297 1387
mp 4741 1387 5298
intro 5299
gen 5300
mp 915 1387 5301
intro 5302
dne 5303
mp 4728 1387 5304
intro 5305
gen 5306
mp 918 1387 5307
intro 5308
dne 5309
intro 5310
gen 5311
gen 5312
gen 5313
mp 1069 4727 5314
intro 5315
= 17 0
= 657 4846
imp 5318 89
all 5319
imp 5320 89
+ 4851 142
= 127 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 5321 5327
imp 5328 89
= 7 4846
imp 5330 89
all 5331
imp 5332 89
+ 4851 5
= 127 5334
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 5333 5339
imp 5340 89
imp 5341 4731
imp 5329 5342
* 51 127
s 5344
= 184 5345
imp 5346 89
all 5347
imp 5348 89
* 1 5345
+ 5350 17
= 142 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5349 5356
imp 5357 89
= 7 5345
imp 5359 89
all 5360
imp 5361 89
+ 5350 5
= 142 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5362 5368
imp 5369 89
imp 5370 119
imp 5358 5371
all 5372
= 266 558
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 556 5378
imp 5379 89
= 266 712
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 711 5385
imp 5386 89
imp 5387 119
imp 5380 5388
all 5389
all 5390
all 5391
spec 725 5 1387
spec 5392 1 5393
spec 723 0 5394
spec 5373 17 5395
spec 5343 0 5396
mp 988 5397 1387
mp 246 5398 1387
intro 5399
mp 988 1387 1387
intro 5401
intro 5402
mp 990 1387 5403
intro 5404
dne 5405
mp 988 5400 5406
intro 5407
mp 976 1387 1387
intro 5409
intro 5410
mp 990 1387 5411
intro 5412
dne 5413
mp 976 5408 5414
intro 5415
mp 991 1387 1387
intro 5417
intro 5418
mp 993 1387 5419
intro 5420
dne 5421
mp 991 5416 5422
intro 5423
mp 993 1387 5292
intro 5425
dne 5426
mp 246 5424 5427
intro 5428
mp 994 5429 1387
mp 5317 1387 5430
intro 5431
gen 5432
mp 996 1387 5433
intro 5434
dne 5435
mp 2135 1387 5436
intro 5437
gen 5438
mp 999 1387 5439
intro 5440
dne 5441
intro 5442
gen 5443
gen 5444
mp 1003 5316 5445
intro 5446
imp 919 89
all 5448
imp 5449 89
imp 958 5450
all 5451
imp 1000 89
all 5453
imp 5454 89
ind 958
spec 5453 0 1387
spec 330 1 1387
mp 330 5457 5458
intro 5459
mp 5455 5456 5460
imp 1135 89
all 5462
imp 5463 89
spec 5462 1 1387
imp 1055 1135
imp 1050 5466
imp 888 1167
all 5468
all 5469
imp 5470 908
imp 5471 89
imp 5472 89
imp 246 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 298 5481
imp 2908 5482
all 5483
spec 923 17 1387
spec 5484 5 5485
spec 5467 1 5486
mp 880 5487 1387
mp 883 5488 1387
mp 919 5465 5489
intro 5490
mp 5464 1387 5491
intro 5492
spec 5462 208 1387
= 926 1110
imp 5495 89
all 5496
imp 5497 89
+ 1115 398
= 17 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5498 5504
imp 5505 89
imp 5506 89
imp 1107 5507
imp 5508 89
imp 5509 89
imp 246 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 1053 5518
imp 1050 5519
imp 5470 939
imp 5521 89
imp 5522 89
imp 246 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 278 5531
imp 2908 5532
all 5533
spec 954 17 1387
spec 5534 5 5535
spec 5520 1 5536
mp 880 5537 1387
mp 882 5538 1387
mp 950 5494 5539
intro 5540
mp 5464 1387 5541
intro 5542
mp 883 5493 5543
intro 5544
dne 5545
mp 5464 1387 5546
intro 5547
gen 5548
mp 957 1387 5549
intro 5550
dne 5551
intro 5552
gen 5553
mp 5452 5461 5554
gen 5555
mp 960 5447 5556
intro 5557
+ 1108 1
= 5559 4106
imp 5560 89
all 5561
imp 5562 89
+ 4111 658
= 17 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5563 5569
imp 5570 89
imp 5571 89
imp 4103 5572
imp 5573 89
imp 5574 89
imp 246 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
= 7 481
imp 5584 89
all 5585
imp 5586 89
* 1 481
+ 5588 5
= 266 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5587 5594
imp 5595 89
imp 5596 265
imp 4100 5597
all 5598
all 5599
imp 5600 89
imp 5571 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
all 5607
imp 623 265
imp 4162 5609
all 5610
all 5611
imp 5612 89
imp 4205 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
= 818 787
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 784 5626
imp 5627 89
imp 5628 265
imp 778 5629
all 5630
all 5631
imp 5632 89
imp 774 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
all 5641
all 5642
spec 810 5 1387
spec 5643 1 5644
spec 808 398 5645
spec 5621 183 5646
+ 4104 1
= 5648 4168
imp 5649 89
all 5650
imp 5651 89
+ 4173 884
= 17 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 5652 5658
imp 5659 89
imp 5660 89
imp 4165 5661
imp 5662 89
imp 5663 89
imp 246 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
s 1154
= 184 5673
imp 5674 89
all 5675
imp 5676 89
imp 5677 2366
all 5678
all 5679
+ 4166 1
s 2510
* 5682 5
s 5683
= 5681 5684
imp 5685 89
all 5686
imp 5687 89
* 1 5684
+ 5689 1100
= 17 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5688 5695
imp 5696 89
imp 5697 89
imp 5680 5698
imp 5699 89
imp 5700 89
imp 246 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 4460 5571
= 2475 4106
imp 5711 89
all 5712
imp 5713 89
+ 4111 464
= 17 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5714 5720
imp 5721 89
imp 4462 5722
imp 5723 89
imp 5710 5724
imp 5725 89
= 127 239
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 237 5731
imp 5732 89
= 464 289
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 287 5738
imp 5739 89
imp 1589 5740
= 464 303
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 302 5746
imp 5747 89
imp 1591 5748
imp 5749 89
imp 5741 5750
imp 5751 89
imp 4765 5752
imp 4162 5753
all 5754
all 5755
= 127 5653
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 5652 5761
imp 5762 89
imp 5763 89
imp 5756 5764
imp 5765 89
imp 5766 89
imp 5733 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
spec 5707 5 1387
spec 5770 1 1387
= 231 5345
imp 5775 89
all 5776
imp 5777 89
+ 5350 0
= 142 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 5778 5784
imp 5785 89
= 231 884
imp 5787 89
all 5788
imp 5789 89
= 231 1100
imp 5791 89
all 5792
imp 5793 89
* 51 142
s 5795
= 7 5796
imp 5797 89
all 5798
imp 5799 89
* 1 5796
+ 5801 5
= 464 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 5800 5807
imp 5808 89
imp 5809 5341
imp 5794 5810
spec 5599 0 1387
spec 5811 0 5812
spec 335 464 1387
mp 5790 5813 5814
mp 5786 5815 1387
mp 246 1387 5816
= 5 614
imp 5818 89
* 281 464
s 5820
= 280 5821
imp 5822 89
all 5823
imp 5824 89
* 1 5821
+ 5826 6
= 266 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 5825 5832
imp 5833 89
+ 281 1
= 5835 2510
imp 5836 89
all 5837
imp 5838 89
= 926 4158
imp 5840 89
all 5841
imp 5842 89
* 925 266
s 5844
= 7 5845
imp 5846 89
all 5847
imp 5848 89
* 1 5845
+ 5850 5
= 614 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5849 5856
imp 5857 89
* 925 142
s 5859
= 7 5860
imp 5861 89
all 5862
imp 5863 89
* 1 5860
+ 5865 5
= 464 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5864 5871
imp 5872 89
imp 5858 5873
imp 5843 5874
imp 794 5596
imp 5677 5876
all 5877
spec 5878 6 1387
spec 5875 208 5879
= 926 6
imp 5881 89
all 5882
imp 5883 89
imp 3864 5884
spec 190 6 1387
spec 5885 614 5886
mp 1239 5887 1387
mp 5839 5880 5888
imp 1160 5834
= 7 5821
imp 5891 89
all 5892
imp 5893 89
+ 5826 5
= 266 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5894 5900
imp 5901 89
imp 1162 5902
imp 5903 89
imp 5890 5904
= 760 818
imp 5906 89
all 5907
imp 5908 89
* 398 266
s 5910
= 7 5911
imp 5912 89
all 5913
imp 5914 89
* 1 5911
+ 5916 5
= 614 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5915 5922
imp 5923 89
imp 1587 1051
all 5925
= 280 5845
imp 5927 89
all 5928
imp 5929 89
+ 5850 6
= 614 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 5930 5936
imp 5937 89
imp 5926 5938
imp 5926 89
imp 5940 5858
imp 5941 89
imp 5939 5942
imp 5943 89
imp 5924 5944
imp 5909 5945
* 281 614
s 5947
= 280 5948
imp 5949 89
all 5950
imp 5951 89
* 1 5948
+ 5953 6
= 785 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 5952 5959
imp 5960 89
imp 2359 5961
= 7 5948
imp 5963 89
all 5964
imp 5965 89
+ 5953 5
= 785 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5966 5972
imp 5973 89
imp 2361 5974
imp 5975 89
imp 5962 5976
imp 5977 89
imp 794 5978
imp 2506 5979
all 5980
spec 5981 5 1387
spec 5946 1 5982
mp 1239 5983 1387
all 5878
s 1583
= 184 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 828
all 5991
all 5992
= 760 4158
imp 5994 89
all 5995
imp 5996 89
imp 719 5924
imp 5997 5998
imp 5993 5999
s 2353
= 184 6001
imp 6002 89
all 6003
imp 6004 89
* 183 818
s 6006
= 7 6007
imp 6008 89
all 6009
imp 6010 89
* 1 6007
+ 6012 5
= 1154 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 6011 6018
imp 6019 89
imp 6020 794
imp 6005 6021
all 6022
all 6023
imp 5596 794
imp 5677 6025
imp 6024 6026
all 6027
* 183 1154
s 6029
= 7 6030
imp 6031 89
all 6032
imp 6033 89
* 1 6030
+ 6035 5
= 1583 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 6034 6041
imp 6042 89
imp 6043 827
imp 607 6044
all 6045
all 6046
imp 623 827
imp 835 6048
imp 6047 6049
all 6050
all 6051
* 183 1583
s 6053
= 7 6054
imp 6055 89
all 6056
imp 6057 89
* 1 6054
+ 6059 5
= 2353 6060
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 6058 6065
imp 6066 89
= 1154 616
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 613 6072
imp 6073 89
imp 6067 6074
imp 607 6075
all 6076
all 6077
= 785 738
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 736 6083
imp 6084 89
imp 6085 6020
imp 835 6086
imp 6078 6087
all 6088
all 6089
all 6090
* 183 2353
s 6092
= 7 6093
imp 6094 89
all 6095
imp 6096 89
* 1 6093
+ 6098 5
= 2412 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 6097 6104
imp 6105 89
imp 6106 623
imp 607 6107
all 6108
all 6109
imp 842 6043
imp 835 6111
imp 6110 6112
all 6113
all 6114
all 6115
all 6116
= 2543 820
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 817 6122
imp 6123 89
imp 6124 623
imp 607 6125
all 6126
all 6127
= 2353 616
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 613 6133
imp 6134 89
imp 842 6135
imp 835 6136
imp 6128 6137
all 6138
all 6139
all 6140
all 6141
all 6142
spec 851 464 1387
spec 6143 142 6144
spec 6117 127 6145
spec 6091 17 6146
spec 6052 1100 6147
spec 6028 5 6148
spec 6000 1 6149
mp 5985 6150 1387
mp 4100 6151 1387
mp 265 6152 1387
mp 5596 5984 6153
mp 5890 1387 1387
intro 6155
intro 6156
mp 5905 6154 6157
intro 6158
dne 6159
mp 1160 6160 1387
mp 5834 5889 6161
intro 6162
mp 1161 1387 6163
spec 5875 1 5879
mp 5839 6165 5888
mp 5903 1387 1387
intro 6167
intro 6168
mp 5905 6154 6169
intro 6170
dne 6171
mp 1162 6172 1387
mp 5902 6166 6173
intro 6174
mp 1163 6164 6175
intro 6176
intro 6177
= 25 785
imp 6179 89
all 6180
imp 6181 89
imp 2137 89
imp 6183 3864
imp 136 6184
spec 225 5 1387
spec 6185 614 6186
= 760 6
imp 6188 89
all 6189
imp 6190 89
imp 6191 136
spec 367 5 1387
spec 6192 614 6193
mp 4100 6194 1387
mp 6182 6187 6195
mp 5819 6196 1387
mp 1239 6178 6197
mp 1166 1387 6198
intro 6199
imp 1587 1325
all 6201
* 279 142
s 6203
= 5835 6204
imp 6205 89
all 6206
imp 6207 89
* 1 6204
+ 6209 183
= 464 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6208 6215
imp 6216 89
imp 6202 6217
imp 6202 89
= 184 6204
imp 6220 89
all 6221
imp 6222 89
+ 6209 17
= 464 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6223 6229
imp 6230 89
imp 6219 6231
imp 6232 89
imp 6218 6233
imp 6234 89
subst 1809 5 614 1387 1811
imp 1158 275
imp 1587 6237
all 6238
s 4158
* 6240 142
s 6241
= 280 6242
imp 6243 89
all 6244
imp 6245 89
* 1 6242
+ 6247 6
= 464 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6246 6253
imp 6254 89
imp 6239 6255
imp 6239 89
= 7 6242
imp 6258 89
all 6259
imp 6260 89
+ 6247 5
= 464 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6261 6267
imp 6268 89
imp 6257 6269
imp 6270 89
imp 6256 6271
imp 6272 89
* 2510 127
s 6274
= 7 6275
imp 6276 89
all 6277
imp 6278 89
* 1 6275
+ 6280 5
= 142 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6279 6286
imp 6287 89
+ 1100 1
= 6289 6275
imp 6290 89
all 6291
imp 6292 89
+ 6280 614
= 142 6294
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 6293 6299
imp 6300 89
+ 2510 1
* 4158 142
s 6303
= 6302 6304
imp 6305 89
all 6306
imp 6307 89
* 1 6304
+ 6309 785
= 464 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6308 6315
imp 6316 89
= 7 6304
imp 6318 89
all 6319
imp 6320 89
+ 6309 5
= 464 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 6321 6327
imp 6328 89
= 614 1
imp 6329 6330
imp 6317 6331
* 5673 464
s 6333
= 184 6334
imp 6335 89
all 6336
imp 6337 89
* 1 6334
+ 6339 17
= 266 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6338 6345
imp 6346 89
= 7 6334
imp 6348 89
all 6349
imp 6350 89
+ 6339 5
= 266 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6351 6357
imp 6358 89
imp 6359 119
imp 6347 6360
all 6361
= 184 5911
imp 6363 89
all 6364
imp 6365 89
+ 5916 17
= 614 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6366 6372
imp 6373 89
imp 5924 119
imp 6374 6375
all 6376
all 6377
= 785 558
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 556 6383
imp 6384 89
= 785 712
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 711 6390
imp 6391 89
imp 6392 119
imp 6385 6393
all 6394
all 6395
all 6396
spec 725 127 1387
spec 6397 17 6398
spec 6378 614 6399
spec 6362 266 6400
spec 6332 1 6401
* 2510 464
s 6403
= 6289 6404
imp 6405 89
all 6406
imp 6407 89
* 1 6404
+ 6409 614
= 266 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6408 6415
imp 6416 89
= 6302 2510
imp 6418 89
all 6419
imp 6420 89
+ 4158 1
= 6422 4158
imp 6423 89
all 6424
imp 6425 89
* 4158 266
s 6427
= 7 6428
imp 6429 89
all 6430
imp 6431 89
* 1 6428
+ 6433 5
= 614 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 6432 6439
imp 6440 89
imp 6441 6329
imp 6426 6442
spec 5878 614 1387
spec 6443 266 6444
spec 107 1100 1387
mp 6421 6445 6446
mp 6417 6447 1387
mp 6301 6402 6448
= 184 521
imp 6450 89
all 6451
imp 6452 89
* 1 521
+ 6454 17
= 464 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6453 6460
imp 6461 89
subst 6462 5 614 1387 1387
mp 6288 6449 6463
subst 6273 266 1 6464 1387
subst 6235 614 5 6236 6465
mp 1166 1387 6466
intro 6467
mp 5819 6200 6468
intro 6469
dne 6470
intro 6471
intro 6472
gen 6473
gen 6474
mp 4103 1387 6475
mp 5571 6476 1387
intro 6477
mp 5574 5817 6478
intro 6479
mp 5577 5774 6480
intro 6481
mp 5772 5773 6482
intro 6483
intro 6484
mp 5710 1387 1843
mp 4460 1387 1387
intro 6487
dne 6488
intro 6489
mp 5723 6486 6490
intro 6491
mp 5726 6485 6492
intro 6493
mp 5600 1387 1387
intro 6495
intro 6496
mp 5602 1387 6497
intro 6498
dne 6499
mp 5600 6494 6500
intro 6501
mp 5571 1387 1387
intro 6503
intro 6504
mp 5602 1387 6505
intro 6506
dne 6507
mp 5571 6502 6508
intro 6509
mp 5603 6510 1387
mp 5709 1387 6511
intro 6512
gen 6513
mp 5605 1387 6514
intro 6515
dne 6516
mp 5672 1387 6517
intro 6518
gen 6519
mp 5608 5647 6520
intro 6521
dne 6522
intro 6523
mp 774 1387 1387
intro 6525
intro 6526
mp 870 1387 6527
intro 6528
dne 6529
mp 774 6524 6530
intro 6531
mp 868 1387 1387
intro 6533
intro 6534
mp 870 1387 6535
intro 6536
dne 6537
mp 868 6532 6538
intro 6539
mp 871 1387 1387
intro 6541
intro 6542
mp 873 1387 6543
intro 6544
dne 6545
mp 871 6540 6546
intro 6547
mp 873 1387 5292
intro 6549
dne 6550
mp 246 6548 6551
intro 6552
mp 874 6553 1387
mp 5583 1387 6554
intro 6555
gen 6556
mp 876 1387 6557
intro 6558
dne 6559
mp 4096 1387 6560
intro 6561
gen 6562
mp 879 1387 6563
intro 6564
dne 6565
intro 6566
intro 6567
gen 6568
gen 6569
gen 6570
mp 955 5558 6571
intro 6572
imp 5722 89
imp 4103 6574
imp 6575 89
imp 6576 89
imp 246 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 5722 5601
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
spec 5621 17 5646
= 5186 4168
imp 6594 89
all 6595
imp 6596 89
+ 4173 266
= 17 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6597 6603
imp 6604 89
imp 6605 89
imp 4165 6606
imp 6607 89
imp 6608 89
imp 246 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
= 6289 5684
imp 6618 89
all 6619
imp 6620 89
+ 5689 614
= 17 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6621 6627
imp 6628 89
imp 6629 89
imp 5680 6630
imp 6631 89
imp 6632 89
imp 246 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
= 127 6598
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6597 6646
imp 6647 89
imp 6648 89
imp 5756 6649
imp 6650 89
imp 6651 89
imp 5733 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
spec 6639 5 1387
spec 6655 1 1387
mp 5722 6476 1387
intro 6660
mp 6576 5817 6661
intro 6662
mp 6579 6659 6663
intro 6664
mp 6657 6658 6665
intro 6666
intro 6667
mp 5710 1387 6490
mp 5723 6669 1843
intro 6670
mp 5726 6668 6671
intro 6672
mp 6586 1387 6497
intro 6674
dne 6675
mp 5600 6673 6676
intro 6677
mp 5722 1387 1387
intro 6679
intro 6680
mp 6586 1387 6681
intro 6682
dne 6683
mp 5722 6678 6684
intro 6685
mp 6587 6686 1387
mp 6641 1387 6687
intro 6688
gen 6689
mp 6589 1387 6690
intro 6691
dne 6692
mp 6617 1387 6693
intro 6694
gen 6695
mp 6592 6593 6696
intro 6697
dne 6698
intro 6699
mp 774 6700 6530
intro 6701
mp 868 6702 6538
intro 6703
mp 871 6704 6546
intro 6705
mp 246 6706 6551
intro 6707
mp 874 6708 1387
mp 6585 1387 6709
intro 6710
gen 6711
mp 876 1387 6712
intro 6713
dne 6714
mp 4316 1387 6715
intro 6716
gen 6717
mp 879 1387 6718
intro 6719
dne 6720
intro 6721
intro 6722
gen 6723
gen 6724
gen 6725
mp 924 6573 6726
intro 6727
* 398 614
s 6729
= 7 6730
imp 6731 89
all 6732
imp 6733 89
* 1 6730
+ 6735 5
= 785 6736
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
imp 6734 6741
imp 6742 89
imp 6743 89
all 6744
imp 827 89
all 6746
imp 6747 89
= 1154 258
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 256 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
all 6758
spec 435 266 1387
spec 6759 464 6760
spec 6748 5 6761
= 184 6730
imp 6763 89
all 6764
imp 6765 89
+ 6735 17
= 785 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 6766 6772
imp 6773 89
* 656 785
s 6775
= 7 6776
imp 6777 89
all 6778
imp 6779 89
* 1 6776
+ 6781 5
= 818 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6780 6787
imp 6788 89
* 656 266
s 6790
= 184 6791
imp 6792 89
all 6793
imp 6794 89
* 1 6791
+ 6796 17
= 614 6797
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 6795 6802
imp 6803 89
= 7 6791
imp 6805 89
all 6806
imp 6807 89
+ 6796 5
= 614 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6808 6814
imp 6815 89
imp 6816 119
imp 6804 6817
* 658 614
s 6819
= 184 6820
imp 6821 89
all 6822
imp 6823 89
* 1 6820
+ 6825 17
= 785 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 6824 6831
imp 6832 89
= 7 6820
imp 6834 89
all 6835
imp 6836 89
+ 6825 5
= 785 6838
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 6837 6843
imp 6844 89
imp 6845 119
imp 6833 6846
all 6847
* 398 785
s 6849
= 184 6850
imp 6851 89
all 6852
imp 6853 89
* 1 6850
+ 6855 17
= 818 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6854 6861
imp 6862 89
= 7 6850
imp 6864 89
all 6865
imp 6866 89
+ 6855 5
= 818 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 6867 6873
imp 6874 89
imp 6875 119
imp 6863 6876
all 6877
all 6878
= 1154 558
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 556 6884
imp 6885 89
= 1154 712
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 711 6891
imp 6892 89
imp 6893 119
imp 6886 6894
all 6895
all 6896
all 6897
spec 725 464 1387
spec 6898 142 6899
spec 6879 17 6900
spec 6848 1 6901
spec 6818 5 6902
= 760 142
imp 6904 89
all 6905
imp 6906 89
= 657 464
imp 6908 89
all 6909
imp 6910 89
imp 6789 6816
imp 6911 6912
imp 778 6021
all 6914
spec 6915 17 1387
spec 6913 1 6916
mp 6907 6917 1387
mp 6743 6918 1387
mp 4919 6903 6919
mp 5136 6920 1387
subst 6789 1 5 6921 1387
mp 6774 1387 6922
intro 6923
gen 6924
mp 6745 6762 6925
intro 6926
dne 6927
intro 6928
intro 6929
intro 6930
gen 6931
gen 6932
gen 6933
gen 6934
gen 6935
gen 6936
gen 6937
mp 852 6728 6938
intro 6939
imp 463 383
imp 344 6941
all 6942
+ 2458 1
= 6944 5
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6943 6949
imp 6950 89
imp 6951 89
imp 344 6952
imp 6953 89
imp 6954 89
all 6955
+ 266 127
+ 6957 1
= 6958 5
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 386 6963
imp 6964 89
imp 6965 89
imp 344 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
spec 396 128 1387
spec 6971 5 6972
imp 827 265
imp 1007 6974
all 6975
all 6976
imp 6977 89
imp 1081 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 794 745
imp 778 6987
all 6988
all 6989
imp 6990 89
all 6991
= 8 464
imp 6993 89
all 6994
imp 6995 89
imp 6996 383
imp 344 6997
all 6998
imp 827 745
imp 1007 7000
all 7001
all 7002
imp 7003 89
all 7004
imp 7005 89
imp 3836 7006
imp 6999 7007
imp 344 7008
= 3784 5
imp 7010 89
all 7011
imp 7012 89
imp 6020 745
imp 607 7014
all 7015
all 7016
imp 7017 89
all 7018
imp 7019 89
imp 7013 7020
imp 386 7021
imp 344 7022
all 7023
= 1583 616
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 613 7029
imp 7030 89
imp 7031 745
imp 607 7032
all 7033
all 7034
imp 7035 89
all 7036
imp 7037 89
imp 5003 7038
imp 386 7039
imp 344 7040
all 7041
all 7042
spec 758 142 1387
spec 7043 127 7044
spec 7024 17 7045
spec 7009 1 7046
mp 344 7047 1387
mp 6943 7048 1387
= 2233 2458
imp 7050 89
all 7051
imp 7052 89
= 3680 6957
imp 7054 89
all 7055
imp 7056 89
imp 6962 3836
imp 7057 7058
= 3784 17
imp 7060 89
all 7061
imp 7062 89
imp 123 7013
imp 7063 7064
all 7065
spec 140 142 1387
spec 7066 3630 7067
spec 7059 1 7068
= 3630 3630
spec 7051 5 1387
refl 3630
law 7072
mp 7070 7071 7073
intro 7074
mp 7053 7069 7075
mp 6948 7076 1387
mp 2241 7049 7077
imp 6020 265
imp 1239 7079
all 7080
all 7081
imp 7082 89
imp 3088 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
* 658 127
s 7092
= 657 7093
imp 7094 89
all 7095
imp 7096 89
* 1 7093
+ 7098 142
= 5 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7097 7104
imp 7105 89
= 142 5589
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 5587 7111
imp 7112 89
= 127 5589
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
imp 5587 7118
imp 7119 89
imp 7113 7120
imp 1007 7121
all 7122
all 7123
imp 7124 89
imp 7106 7125
imp 7126 89
imp 7127 89
all 7128
imp 6996 274
imp 344 7130
all 7131
= 8 266
imp 7133 89
all 7134
imp 7135 89
imp 7136 593
imp 344 7137
all 7138
* 884 142
s 7140
= 184 7141
imp 7142 89
all 7143
imp 7144 89
* 1 7141
+ 7146 17
= 5 7147
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 7145 7152
imp 7153 89
= 464 616
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
imp 613 7159
imp 7160 89
imp 7161 630
imp 1239 7162
all 7163
all 7164
imp 7165 89
imp 7154 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 379 7171
imp 7139 7172
imp 589 7173
imp 379 468
imp 344 7175
all 7176
= 5 5129
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 5128 7182
imp 7183 89
= 266 787
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 784 7189
imp 7190 89
= 127 787
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 784 7196
imp 7197 89
imp 7191 7198
imp 607 7199
all 7200
all 7201
imp 7202 89
imp 7184 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 463 7208
imp 7177 7209
imp 459 7210
all 7211
spec 646 1 1387
spec 645 5 7213
spec 7212 127 7214
spec 7174 17 7215
mp 340 7216 1387
mp 7132 7217 1387
= 6958 17
imp 7219 89
all 7220
imp 7221 89
= 128 6957
imp 7223 89
all 7224
imp 7225 89
+ 614 142
= 143 7227
imp 7228 89
all 7229
imp 7230 89
+ 7227 1
= 7232 5
imp 7233 89
all 7234
imp 7235 89
imp 7236 730
imp 7231 7237
spec 2244 2458 2245
spec 7238 5 7239
+ 17 464
= 7241 2458
spec 7224 464 1387
spec 3692 464 3693
mp 7242 7243 7244
intro 7245
mp 7226 7240 7246
mp 7222 7247 1387
mp 132 7218 7248
= 5186 2477
imp 7250 89
all 7251
imp 7252 89
+ 2482 266
= 17 7254
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 7253 7259
imp 7260 89
imp 6043 265
imp 2471 7262
all 7263
all 7264
imp 7265 89
imp 7261 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
spec 7272 1 1387
imp 827 7120
imp 1007 7276
all 7277
all 7278
imp 7279 89
imp 7106 7280
imp 7281 89
spec 7086 17 1387
mp 7106 1387 1387
= 464 5917
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 5915 7289
imp 7290 89
= 142 5917
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 5915 7296
imp 7297 89
imp 7291 7298
imp 4998 7299
= 464 787
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 784 7305
imp 7306 89
imp 7191 7307
imp 2471 7308
all 7309
spec 7310 5 1387
spec 7300 1 7311
mp 1007 7312 1387
* 398 818
s 7314
= 7 7315
imp 7316 89
all 7317
imp 7318 89
* 1 7315
+ 7320 5
= 1154 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7319 7326
imp 7327 89
imp 7328 7291
imp 4998 7329
imp 6043 7191
imp 2471 7331
all 7332
spec 7333 5 1387
spec 7330 1 7334
mp 1007 7335 1387
mp 827 7336 1387
mp 7113 7313 7337
intro 7338
intro 7339
gen 7340
gen 7341
mp 7279 7284 7342
intro 7343
mp 7282 7283 7344
intro 7345
mp 7088 7275 7346
intro 7347
intro 7348
mp 7124 1387 1387
intro 7350
intro 7351
mp 7126 1387 7352
intro 7353
dne 7354
mp 7124 7349 7355
intro 7356
intro 7284
intro 7358
mp 7126 1387 7359
intro 7360
dne 7361
mp 7106 7357 7362
intro 7363
mp 7127 7364 1387
mp 7274 1387 7365
intro 7366
gen 7367
mp 7129 7249 7368
intro 7369
dne 7370
mp 7091 1387 7371
intro 7372
gen 7373
mp 6992 7078 7374
intro 7375
dne 7376
intro 7377
mp 6948 1387 1387
intro 7379
intro 7380
mp 6950 1387 7381
intro 7382
dne 7383
mp 6948 7378 7384
intro 7385
mp 6943 1387 1387
intro 7387
intro 7388
mp 6950 1387 7389
intro 7390
dne 7391
mp 6943 7386 7392
intro 7393
mp 6951 1387 1387
intro 7395
intro 7396
mp 6953 1387 7397
intro 7398
dne 7399
mp 6951 7394 7400
intro 7401
mp 344 1387 1387
intro 7403
intro 7404
mp 6953 1387 7405
intro 7406
dne 7407
mp 344 7402 7408
intro 7409
mp 6954 7410 1387
mp 6986 1387 7411
intro 7412
gen 7413
mp 6956 6973 7414
intro 7415
dne 7416
gen 7417
gen 7418
gen 7419
gen 7420
mp 811 6940 7421
intro 7422
= 184 142
imp 7424 89
all 7425
imp 7426 89
imp 794 7120
imp 7427 7428
all 7429
all 7430
imp 7431 89
all 7432
imp 7433 89
imp 379 7434
all 7435
spec 7435 5 1387
spec 107 5 1387
mp 2715 7437 7438
intro 7439
= 184 656
imp 7441 89
all 7442
imp 7443 89
imp 7444 7428
all 7445
all 7446
imp 7447 89
all 7448
imp 7449 89
imp 519 7450
imp 7435 7451
all 7452
= 2 17
imp 7454 89
all 7455
imp 7456 89
imp 250 746
all 7458
all 7459
imp 7460 89
all 7461
imp 7462 89
imp 7457 7463
ind 7435
= 0 258
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 256 7470
imp 7471 89
imp 5596 7472
imp 250 7473
all 7474
all 7475
spec 7461 0 1387
= 184 17
imp 7478 89
all 7479
imp 7480 89
spec 196 5 1387
= 760 0
imp 7483 89
all 7484
imp 7485 89
imp 112 3864
imp 7486 7487
spec 5016 0 5017
spec 7488 5 7489
mp 250 7490 1387
spec 112 5 1387
mp 7457 7491 7492
mp 7481 7482 7493
intro 7494
dne 7495
intro 7496
intro 7497
gen 7498
gen 7499
mp 7476 7477 7500
intro 7501
intro 7502
mp 7464 7465 7503
mp 379 1387 1387
= 184 658
imp 7506 89
all 7507
imp 7508 89
imp 827 630
imp 7509 7510
all 7511
all 7512
imp 7513 89
all 7514
imp 7515 89
imp 5924 89
all 7517
imp 794 89
all 7519
imp 7520 89
= 818 258
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 256 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
all 7531
spec 435 464 1387
spec 7532 142 7533
spec 7521 5 7534
imp 6020 7198
imp 888 7536
all 7537
all 7538
imp 7539 89
all 7540
imp 7541 89
* 656 464
s 7543
= 184 7544
imp 7545 89
all 7546
imp 7547 89
* 1 7544
+ 7549 17
= 5 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7548 7555
imp 7556 89
imp 7307 7198
imp 778 7558
all 7559
all 7560
imp 7561 89
imp 7557 7562
imp 7563 89
imp 7564 89
all 7565
= 231 464
imp 7567 89
all 7568
imp 7569 89
imp 6996 270
imp 344 7571
all 7572
* 658 266
s 7574
= 184 7575
imp 7576 89
all 7577
imp 7578 89
* 1 7575
+ 7580 17
= 5 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7579 7586
imp 7587 89
= 266 820
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 817 7593
imp 7594 89
= 127 820
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
imp 817 7600
imp 7601 89
imp 7595 7602
imp 1007 7603
all 7604
all 7605
imp 7606 89
imp 7588 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 6996 7612
imp 7573 7613
imp 7570 7614
= 231 266
imp 7616 89
all 7617
imp 7618 89
imp 379 964
imp 344 7620
all 7621
= 5 6767
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 6766 7627
imp 7628 89
= 614 6013
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 6011 7634
imp 7635 89
= 127 6013
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 6011 7641
imp 7642 89
imp 7636 7643
imp 607 7644
all 7645
all 7646
imp 7647 89
imp 7629 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7136 7653
imp 7622 7654
imp 7619 7655
all 7656
= 785 616
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 613 7662
imp 7663 89
imp 7664 630
imp 607 7665
all 7666
all 7667
imp 7668 89
imp 603 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 379 7674
imp 596 7675
imp 589 7676
all 7677
all 7678
spec 646 5 1387
spec 7679 127 7680
spec 7657 17 7681
spec 7615 1 7682
mp 459 7683 1387
= 8 614
imp 7685 89
all 7686
imp 7687 89
imp 7688 270
imp 344 7689
spec 7690 1 1387
mp 344 7691 1387
= 143 266
imp 7693 89
all 7694
imp 7695 89
= 25 464
imp 7697 89
all 7698
imp 7699 89
imp 2241 123
imp 7700 7701
spec 139 127 2718
spec 7702 464 7703
mp 463 7704 1387
mp 7696 7705 1387
mp 7136 7692 7706
intro 7707
intro 7708
gen 7709
mp 471 7684 7710
= 3784 142
imp 7712 89
all 7713
imp 7714 89
imp 5003 123
imp 6182 7716
spec 139 266 2718
spec 7717 127 7718
* 656 614
s 7720
= 7 7721
imp 7722 89
all 7723
imp 7724 89
* 1 7721
+ 7726 5
= 785 7727
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 7725 7732
imp 7733 89
= 8 785
imp 7735 89
all 7736
imp 7737 89
imp 7734 7738
= 8 818
imp 7740 89
all 7741
imp 7742 89
imp 827 7743
all 7744
= 8 1154
imp 7746 89
all 7747
imp 7748 89
imp 6755 7749
all 7750
all 7751
spec 651 266 1387
spec 7752 464 7753
spec 7745 17 7754
spec 7739 1 7755
mp 5924 7756 1387
mp 7688 7719 7757
mp 7715 7758 1387
mp 463 7711 7759
imp 6043 7602
imp 1104 7761
all 7762
all 7763
imp 7764 89
all 7765
imp 7766 89
spec 7765 1 1387
= 5 464
imp 7769 89
= 760 614
imp 7771 89
all 7772
imp 7773 89
= 266 6868
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 6867 7779
imp 7780 89
= 142 6868
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 6867 7786
imp 7787 89
imp 7781 7788
imp 7774 7789
= 464 6013
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 6011 7795
imp 7796 89
imp 7636 7797
imp 1239 7798
all 7799
spec 7800 5 1387
spec 7790 1 7801
mp 778 7802 1387
* 398 1154
s 7804
= 7 7805
imp 7806 89
all 7807
imp 7808 89
* 1 7805
+ 7810 5
= 1583 7811
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
imp 7809 7816
imp 7817 89
imp 7818 7781
imp 7774 7819
imp 6067 7636
imp 1239 7821
all 7822
spec 7823 5 1387
spec 7820 1 7824
mp 778 7825 1387
mp 6020 7826 1387
mp 7307 7803 7827
intro 7828
= 25 266
imp 7830 89
all 7831
imp 7832 89
spec 6185 464 6186
spec 6192 464 6193
mp 888 7835 1387
mp 7833 7834 7836
mp 7770 7837 1387
mp 778 7829 7838
mp 7198 1387 7839
intro 7840
* 6 785
s 7842
= 184 7843
imp 7844 89
all 7845
imp 7846 89
* 1 7843
+ 7848 17
= 142 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 7847 7854
imp 7855 89
subst 1809 5 464 1387 1811
* 884 818
s 7858
= 7 7859
imp 7860 89
all 7861
imp 7862 89
* 1 7859
+ 7864 5
= 1154 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 7863 7870
imp 7871 89
* 1100 785
s 7873
= 7 7874
imp 7875 89
all 7876
imp 7877 89
* 1 7874
+ 7879 5
= 142 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 7878 7885
imp 7886 89
= 657 7859
imp 7888 89
all 7889
imp 7890 89
+ 7864 142
= 1154 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7891 7897
imp 7898 89
* 1100 1154
s 7900
= 2475 7901
imp 7902 89
all 7903
imp 7904 89
* 1 7901
+ 7906 464
= 1583 7907
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
imp 7905 7912
imp 7913 89
= 7 7901
imp 7915 89
all 7916
imp 7917 89
+ 7906 5
= 1583 7919
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 7918 7924
imp 7925 89
imp 7926 4523
imp 7914 7927
* 2510 1583
s 7929
= 184 7930
imp 7931 89
all 7932
imp 7933 89
* 1 7930
+ 7935 17
= 2353 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7934 7941
imp 7942 89
= 7 7930
imp 7944 89
all 7945
imp 7946 89
+ 7935 5
= 2353 7948
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 7947 7953
imp 7954 89
imp 7955 119
imp 7943 7956
all 7957
* 398 2353
s 7959
= 184 7960
imp 7961 89
all 7962
imp 7963 89
* 1 7960
+ 7965 17
= 2412 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 7964 7971
imp 7972 89
= 7 7960
imp 7974 89
all 7975
imp 7976 89
+ 7965 5
= 2412 7978
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
imp 7977 7983
imp 7984 89
imp 7985 119
imp 7973 7986
all 7987
all 7988
= 2543 558
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 556 7994
imp 7995 89
= 2543 712
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 711 8001
imp 8002 89
imp 8003 119
imp 7996 8004
all 8005
all 8006
all 8007
spec 725 818 1387
spec 8008 785 8009
spec 7989 464 8010
spec 7958 127 8011
spec 7928 1 8012
mp 7899 8013 1387
mp 7872 8014 1387
subst 7887 127 1 8015 1387
intro 8016
* 6 1154
s 8018
= 184 8019
imp 8020 89
all 8021
imp 8022 89
* 1 8019
+ 8024 17
= 1583 8025
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 8023 8030
imp 8031 89
= 1 266
refl 464
law 8034
subst 8033 464 5 7857 8035
subst 8032 5 464 8036 1387
mp 7872 8017 8037
subst 7856 464 5 7857 8038
mp 7198 1387 8039
intro 8040
mp 7770 7841 8041
intro 8042
dne 8043
intro 8044
intro 8045
gen 8046
gen 8047
mp 7539 7768 8048
intro 8049
intro 8050
mp 7561 1387 1387
intro 8052
intro 8053
mp 7563 1387 8054
intro 8055
dne 8056
mp 7561 8051 8057
intro 8058
mp 7557 1387 1387
intro 8060
intro 8061
mp 7563 1387 8062
intro 8063
dne 8064
mp 7557 8059 8065
intro 8066
mp 7564 8067 1387
mp 7767 1387 8068
intro 8069
gen 8070
mp 7566 7760 8071
intro 8072
dne 8073
mp 7542 1387 8074
intro 8075
gen 8076
mp 7518 7535 8077
intro 8078
dne 8079
mp 7516 1387 8080
intro 8081
gen 8082
mp 7433 7505 8083
intro 8084
dne 8085
intro 8086
= 25 183
imp 8088 89
all 8089
imp 8090 89
imp 201 123
imp 8091 8092
spec 139 208 2718
spec 8093 17 8094
mp 117 8095 3844
mp 519 8096 1387
mp 379 8087 8097
intro 8098
intro 8099
gen 8100
mp 7453 7504 8101
mp 7436 7440 8102
intro 8103
intro 8104
intro 8105
gen 8106
gen 8107
gen 8108
gen 8109
mp 759 7423 8110
intro 8111
+ 566 5
= 8113 464
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 711 8118
imp 8119 89
+ 566 17
= 8121 464
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 556 8126
imp 8127 89
= 760 7544
imp 8129 89
all 8130
imp 8131 89
* 7544 1
+ 8133 127
= 8134 266
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
imp 8132 8139
imp 8140 89
= 7 7544
imp 8142 89
all 8143
imp 8144 89
+ 8133 5
= 8146 266
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8145 8151
imp 8152 89
imp 8153 2137
imp 8141 8154
* 7575 1
+ 8156 17
= 8157 614
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 7579 8162
imp 8163 89
= 7 7575
imp 8165 89
all 8166
imp 8167 89
+ 8156 5
= 8169 614
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
imp 8168 8174
imp 8175 89
imp 8176 119
imp 8164 8177
all 8178
= 682 785
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 681 8184
imp 8185 89
= 404 785
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 402 8191
imp 8192 89
imp 8193 119
imp 8186 8194
all 8195
all 8196
spec 701 142 1387
spec 8197 251 8198
spec 8179 5 8199
spec 8155 1 8200
+ 7549 5
= 266 8202
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
imp 8145 8207
imp 8208 89
imp 8209 8153
* 609 1
+ 8211 5
= 8212 614
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
imp 613 8217
imp 8218 89
imp 623 8219
all 8220
= 785 258
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 256 8226
imp 8227 89
= 418 785
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 256 8233
imp 8234 89
imp 8228 8235
all 8236
all 8237
spec 706 142 1387
spec 8238 127 8239
spec 8221 17 8240
spec 8210 5 8241
mp 565 8242 1387
mp 8128 8201 8243
spec 8210 1 8241
mp 719 8245 1387
mp 8120 8244 8246
intro 8247
intro 8248
gen 8249
gen 8250
gen 8251
gen 8252
gen 8253
mp 726 8112 8254
intro 8255
mp 256 1387 1387
intro 8257
intro 8258
mp 264 1387 8259
intro 8260
dne 8261
mp 256 1387 8262
mp 262 1387 1387
intro 8264
intro 8265
mp 264 1387 8266
intro 8267
dne 8268
spec 8123 1 1387
* 524 5
+ 8271 17
= 8272 1
= 1 464
refl 142
law 8275
subst 8274 142 258 1387 8276
= 8272 42
= 566 557
spec 66 252 1387
spec 8279 1 8280
refl 418
law 8282
subst 8278 417 257 8281 8283
subst 8273 258 142 8277 8284
mp 419 8270 8285
intro 8286
mp 8125 1387 8287
intro 8288
gen 8289
mp 261 8269 8290
intro 8291
dne 8292
mp 422 8263 8293
intro 8294
intro 8295
gen 8296
gen 8297
gen 8298
gen 8299
mp 707 8256 8300
intro 8301
imp 668 89
all 8303
+ 663 17
= 664 8305
= 3924 3691
= 142 127
imp 8307 8308
= 3620 13
= 464 5
imp 8310 8311
all 8312
spec 46 127 1387
spec 8313 17 8314
spec 8309 663 8315
+ 4742 142
= 8317 1
= 266 1
* 658 1
+ 8320 127
+ 4742 127
= 8321 8322
= 760 658
imp 8324 89
all 8325
imp 8326 89
= 657 884
imp 8328 89
all 8329
imp 8330 89
+ 1024 127
= 8332 266
+ 8320 142
= 8334 266
imp 8335 219
imp 8333 8336
imp 8331 8337
= 2475 1100
imp 8339 89
all 8340
imp 8341 89
+ 1243 142
= 8343 614
* 884 1
+ 8345 464
= 8346 614
imp 8347 219
imp 8344 8348
imp 8342 8349
all 8350
= 5186 2510
imp 8352 89
all 8353
imp 8354 89
+ 2476 464
= 8356 785
* 1100 1
+ 8358 17
= 8359 785
imp 8360 219
imp 8357 8361
imp 8355 8362
all 8363
all 8364
= 657 4158
imp 8366 89
all 8367
imp 8368 89
+ 2511 127
= 8370 818
* 2510 1
+ 8372 17
= 8373 818
imp 8374 219
imp 8371 8375
imp 8369 8376
all 8377
all 8378
all 8379
= 664 1154
= 667 1154
imp 8382 219
imp 8381 8383
imp 662 8384
all 8385
all 8386
all 8387
all 8388
spec 676 464 1387
spec 8389 142 8390
spec 8380 17 8391
spec 8365 127 8392
spec 8351 1 8393
spec 8338 5 8394
mp 8327 8395 1387
mp 668 8396 1387
mp 665 8397 1387
mp 123 2141 8398
= 2475 884
imp 8400 89
all 8401
imp 8402 89
= 8317 266
= 8321 266
imp 8405 379
imp 8404 8406
imp 8403 8407
= 5186 1100
imp 8409 89
all 8410
imp 8411 89
+ 1243 464
= 8413 614
+ 8345 142
= 8415 614
imp 8416 219
imp 8414 8417
imp 8412 8418
all 8419
= 6289 2510
imp 8421 89
all 8422
imp 8423 89
+ 2476 266
= 8425 785
imp 8426 8361
imp 8424 8427
all 8428
all 8429
spec 8380 127 8391
spec 8430 17 8431
spec 8420 5 8432
spec 8408 1 8433
mp 662 8434 1387
mp 665 8435 1387
mp 668 8436 1387
mp 219 8399 8437
subst 1809 5 1 8438 1811
subst 1138 1 5 8439 1901
refl 8305
law 8441
subst 8323 5 1 8440 8442
= 1 8332
refl 667
law 8445
subst 8444 667 464 1387 8446
subst 8319 667 8305 8443 8447
subst 8318 464 8305 8448 1387
mp 8306 8316 8449
mp 4522 1387 8450
intro 8451
gen 8452
mp 8304 1387 8453
intro 8454
dne 8455
mp 37 1387 8456
intro 8457
gen 8458
mp 685 1387 8459
intro 8460
dne 8461
intro 8462
mp 693 1387 1387
intro 8464
intro 8465
mp 695 1387 8466
intro 8467
dne 8468
mp 693 8463 8469
intro 8470
mp 402 1387 1387
intro 8472
intro 8473
mp 695 1387 8474
intro 8475
dne 8476
mp 402 8471 8477
intro 8478
mp 696 8479 1387
intro 8480
mp 686 1387 1387
intro 8482
intro 8483
mp 688 1387 8484
intro 8485
dne 8486
mp 686 8481 8487
intro 8488
mp 681 1387 1387
intro 8490
intro 8491
mp 688 1387 8492
intro 8493
dne 8494
mp 681 8489 8495
intro 8496
mp 689 8497 1387
intro 8498
intro 8499
gen 8500
gen 8501
gen 8502
gen 8503
mp 702 8302 8504
intro 8505
s 8317
+ 8507 1
= 8508 8317
imp 8509 89
all 8510
imp 8511 89
spec 196 664 1387
+ 8332 1
= 8514 8317
imp 8515 89
all 8516
imp 8517 89
= 8508 8332
imp 8519 89
all 8520
imp 8521 89
+ 5191 464
s 8523
+ 8524 1
* 884 17
+ 8526 142
= 8525 8527
imp 8528 89
all 8529
imp 8530 89
+ 8527 1
= 8532 5
imp 8533 89
all 8534
imp 8535 89
= 8525 5
imp 8537 89
all 8538
imp 8539 89
imp 8536 8540
imp 8531 8541
* 1100 142
+ 8543 266
s 8544
+ 8545 1
= 8546 17
imp 8547 89
all 8548
imp 8549 89
= 8546 5
imp 8551 89
all 8552
imp 8553 89
imp 123 8554
imp 8550 8555
all 8556
s 664
spec 140 8558 1387
spec 8557 667 8559
spec 8542 664 8560
+ 4742 658
+ 8562 1
= 8563 8332
imp 8564 89
all 8565
imp 8566 89
= 8508 8562
imp 8568 89
all 8569
imp 8570 89
+ 5191 884
= 8525 8572
imp 8573 89
all 8574
imp 8575 89
+ 8572 1
= 8577 5
imp 8578 89
all 8579
imp 8580 89
imp 8581 8540
imp 8576 8582
+ 663 656
spec 8557 8584 8559
spec 8583 667 8585
+ 4742 656
+ 8587 1
= 8588 8562
imp 8589 89
all 8590
imp 8591 89
= 8508 8587
imp 8593 89
all 8594
imp 8595 89
+ 5191 658
= 8525 8597
imp 8598 89
all 8599
imp 8600 89
+ 8597 1
= 8602 5
imp 8603 89
all 8604
imp 8605 89
imp 8606 8540
imp 8601 8607
+ 663 398
spec 8557 8609 8559
spec 8608 8584 8610
= 8558 8609
= 8507 1
imp 8613 8540
spec 125 8558 1387
spec 8614 8609 8615
= 1 8587
addS 663 127
law 8618
refl 8609
law 8620
subst 8617 8609 8558 8619 8621
mp 8612 8616 8622
mp 8596 8611 8623
+ 4742 1
= 8625 4742
imp 8626 89
all 8627
imp 8628 89
+ 5191 1
= 8630 5191
imp 8631 89
all 8632
imp 8633 89
= 2475 5
imp 8635 89
all 8636
imp 8637 89
+ 5191 5
= 8602 8639
imp 8640 89
all 8641
imp 8642 89
imp 8638 8643
imp 8634 8644
+ 8543 1
= 8646 8543
imp 8647 89
all 8648
imp 8649 89
+ 8543 17
+ 8651 1
+ 8543 5
= 8652 8653
imp 8654 89
all 8655
imp 8656 89
imp 123 8657
imp 8650 8658
all 8659
+ 6403 1
= 8661 127
imp 8662 89
all 8663
imp 8664 89
+ 6403 17
+ 8666 1
= 8667 150
imp 8668 89
all 8669
imp 8670 89
imp 123 8671
imp 8665 8672
all 8673
all 8674
spec 159 663 1387
spec 8675 663 8676
spec 8660 398 8677
spec 8645 656 8678
spec 107 663 1387
mp 8629 8679 8680
mp 662 8681 1387
mp 8592 8624 8682
mp 8571 8586 8683
+ 1024 1
= 8685 8332
imp 8686 89
all 8687
imp 8688 89
= 8563 1024
imp 8690 89
all 8691
imp 8692 89
= 8577 8526
imp 8694 89
all 8695
imp 8696 89
+ 8526 1
= 8698 5
imp 8699 89
all 8700
imp 8701 89
imp 8702 8581
imp 8697 8703
+ 8543 1100
+ 8705 1
= 8706 17
imp 8707 89
all 8708
imp 8709 89
= 8706 5
imp 8711 89
all 8712
imp 8713 89
imp 123 8714
imp 8710 8715
all 8716
spec 140 8584 1387
spec 8717 666 8718
spec 8704 667 8719
* 658 183
+ 8721 1
= 8722 1024
imp 8723 89
all 8724
imp 8725 89
= 8563 8721
imp 8727 89
all 8728
imp 8729 89
* 884 398
= 8577 8731
imp 8732 89
all 8733
imp 8734 89
+ 8731 1
= 8736 5
imp 8737 89
all 8738
imp 8739 89
imp 8740 8581
imp 8735 8741
* 656 6
spec 8717 8743 8718
spec 8742 666 8744
= 8584 8743
= 8562 1
imp 8747 8581
spec 125 8584 1387
spec 8748 8743 8749
= 1 8721
mulS 656 5
law 8752
refl 8743
law 8754
subst 8751 8743 8584 8753 8755
mp 8746 8750 8756
mp 8730 8745 8757
= 8736 1243
imp 8759 89
all 8760
imp 8761 89
imp 3864 8762
imp 5190 8763
= 6289 1100
imp 8765 89
all 8766
imp 8767 89
* 1100 17
+ 8769 1
= 8770 2476
imp 8771 89
all 8772
imp 8773 89
imp 123 8774
imp 8768 8775
all 8776
= 6302 127
imp 8778 89
all 8779
imp 8780 89
* 2510 17
+ 8782 1
= 8783 163
imp 8784 89
all 8785
imp 8786 89
imp 123 8787
imp 8781 8788
all 8789
all 8790
spec 172 656 1387
spec 8791 656 8792
spec 8777 6 8793
spec 8764 1 8794
mp 5185 8795 5229
mp 201 8796 1387
mp 8726 8758 8797
mp 8693 8720 8798
= 667 667
spec 8687 17 1387
mp 8800 8801 8446
intro 8802
mp 8689 8799 8803
mp 8567 8684 8804
mp 8522 8561 8805
= 667 664
= 8332 1
imp 8808 8536
spec 125 667 1387
spec 8809 664 8810
= 1 8317
refl 664
law 8813
subst 8812 664 464 1387 8814
subst 8808 464 664 8815 1387
mp 8807 8811 8816
mp 8518 8806 8817
mp 8512 8513 8818
intro 8819
imp 219 89
spec 654 1 1387
spec 653 5 8822
mp 8821 8823 1387
mp 201 8820 8824
intro 8825
dne 8826
intro 8827
intro 8828
intro 8829
gen 8830
gen 8831
gen 8832
gen 8833
gen 8834
gen 8835
mp 677 8506 8836
intro 8837
imp 1138 89
spec 225 1 1387
spec 224 5 8840
imp 387 379
spec 221 5 1387
spec 8842 1 8843
mp 215 8844 1387
mp 219 8841 8845
subst 1138 1 5 1387 1901
mp 119 3076 8847
mp 123 1387 8848
intro 8849
mp 8839 8846 8850
intro 8851
gen 8852
gen 8853
mp 655 8838 8854
intro 8855
+ 5 257
= 8857 142
spec 7698 257 1387
* 5 524
+ 17 8860
= 8861 1
= 25 42
spec 15 5 1387
spec 8863 257 8864
subst 8862 258 142 8277 8865
mp 8858 8859 8866
intro 8867
mp 7700 1387 8868
intro 8869
gen 8870
mp 261 8269 8871
intro 8872
dne 8873
intro 8874
gen 8875
gen 8876
gen 8877
gen 8878
mp 652 8856 8879
intro 8880
= 7 142
imp 8882 89
all 8883
imp 8884 89
* 6 464
s 8886
* 8887 1
* 7544 17
s 8889
= 8888 8890
imp 8891 89
all 8892
imp 8893 89
imp 8885 8894
all 8895
imp 8896 89
all 8897
imp 219 468
imp 344 8899
all 8900
* 6 266
s 8902
* 8903 1
* 5911 17
s 8905
= 8904 8906
imp 8907 89
all 8908
imp 8909 89
imp 519 8910
all 8911
imp 8912 89
all 8913
imp 8914 89
imp 8901 8915
imp 459 8916
spec 538 17 1387
spec 8917 5 8918
mp 589 8919 1387
mp 596 8920 1387
+ 7549 127
= 5 8922
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
imp 8132 8927
imp 8928 89
imp 794 7198
imp 778 8930
all 8931
all 8932
imp 8933 89
imp 8929 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
s 8271
* 523 464
+ 8941 17
* 8940 8942
+ 464 8943
= 8944 558
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 556 8949
imp 8950 89
* 7575 127
s 8952
* 7574 614
+ 8954 142
* 8953 8955
+ 614 8956
= 8957 616
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
imp 613 8962
imp 8963 89
imp 623 8964
imp 607 8965
all 8966
all 8967
imp 8968 89
imp 8951 8969
imp 8970 89
s 417
* 251 142
+ 8973 5
* 8972 8974
+ 142 8975
spec 8937 8976 1387
= 25 523
imp 8978 89
all 8979
imp 8980 89
imp 136 6191
spec 190 5 1387
spec 8982 251 8983
= 143 523
imp 8985 89
all 8986
imp 8987 89
= 25 142
imp 8989 89
all 8990
imp 8991 89
= 128 464
imp 8993 89
all 8994
imp 8995 89
imp 2241 136
imp 8996 8997
imp 123 730
imp 3297 8999
all 9000
spec 140 5 1387
spec 9001 127 9002
spec 8998 251 9003
mp 8992 9004 1387
+ 5795 1
= 9006 523
imp 9007 89
all 9008
imp 9009 89
= 143 5795
imp 9011 89
all 9012
imp 9013 89
* 51 464
= 2233 9015
imp 9016 89
all 9017
imp 9018 89
+ 9015 1
= 9020 5
imp 9021 89
all 9022
imp 9023 89
imp 9024 2241
imp 9019 9025
spec 3839 5344 3840
spec 9026 251 9027
= 127 5344
imp 4523 2241
spec 125 127 1387
spec 9030 5344 9031
= 1 5795
spec 56 127 1387
refl 5344
law 9035
subst 9033 5344 127 9034 9036
mp 9029 9032 9037
mp 9014 9028 9038
= 231 398
imp 9040 89
all 9041
imp 9042 89
= 231 656
imp 9044 89
all 9045
imp 9046 89
= 9020 663
imp 9048 89
all 9049
imp 9050 89
imp 2241 9051
imp 9047 9052
= 231 658
imp 9054 89
all 9055
imp 9056 89
+ 4845 1
= 9058 1024
imp 9059 89
all 9060
imp 9061 89
imp 123 9062
imp 9057 9063
all 9064
= 9058 163
imp 9066 89
all 9067
imp 9068 89
imp 123 9069
imp 589 9070
all 9071
all 9072
spec 172 51 1387
spec 9073 183 9074
spec 9065 127 9075
spec 9053 127 9076
spec 335 17 1387
mp 9043 9077 9078
mp 3759 9079 3803
mp 9010 9039 9080
mp 8988 9005 9081
mp 8981 8984 9082
mp 556 1387 9083
* 1 8974
+ 9085 142
* 9086 252
+ 9087 5
= 8976 9088
spec 8946 9086 1387
s 566
* 9091 8942
+ 464 9092
* 1 8942
+ 9094 464
* 9095 524
+ 9096 17
= 9093 9097
s 8133
* 7543 266
+ 9100 5
* 9099 9101
+ 266 9102
* 1 9101
+ 9104 266
* 9105 7544
+ 9106 5
= 9103 9107
all 9108
s 8156
* 7574 17
+ 9111 5
* 9110 9112
+ 17 9113
* 1 9112
+ 9115 17
* 9116 7575
+ 9117 5
= 9114 9118
all 9119
all 9120
spec 551 251 1387
spec 9121 142 9122
spec 9109 5 9123
spec 9098 1 9124
mp 9089 9090 9125
intro 9126
mp 8948 9084 9127
intro 9128
mp 8951 1387 9129
= 8211 8956
imp 9131 89
all 9132
imp 9133 89
* 6730 1
= 9135 5
imp 9136 89
all 9137
imp 9138 89
+ 785 5
= 9140 6767
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 6766 9145
imp 9146 89
imp 9139 9147
imp 6774 9148
+ 9100 127
* 8890 9150
= 184 6776
imp 9152 89
all 9153
imp 9154 89
+ 6781 17
= 818 9156
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
imp 9155 9161
imp 9162 89
* 6776 1
= 9164 5
imp 9165 89
all 9166
imp 9167 89
+ 818 5
= 9169 9156
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
imp 9155 9174
imp 9175 89
imp 9168 9176
imp 9163 9177
all 9178
= 184 7315
imp 9180 89
all 9181
imp 9182 89
+ 7320 17
= 1154 9184
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
imp 9183 9189
imp 9190 89
* 7315 1
= 9192 5
imp 9193 89
all 9194
imp 9195 89
+ 1154 5
= 9197 9184
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
imp 9183 9202
imp 9203 89
imp 9196 9204
imp 9191 9205
all 9206
all 9207
= 1583 558
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
imp 556 9213
imp 9214 89
+ 1583 5
= 9216 558
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
imp 556 9221
imp 9222 89
imp 570 9223
imp 9215 9224
all 9225
all 9226
all 9227
spec 584 266 1387
spec 9228 464 9229
spec 9208 5 9230
spec 9179 1 9231
spec 9149 9151 9232
mp 623 9233 1387
= 8211 8953
imp 9235 89
all 9236
imp 9237 89
* 884 614
s 9239
* 9240 142
s 9241
= 9135 9242
imp 9243 89
all 9244
imp 9245 89
* 9242 5
= 9135 9247
imp 9248 89
all 9249
imp 9250 89
imp 9246 9251
= 9164 17
imp 9253 89
all 9254
imp 9255 89
= 9164 69
imp 9257 89
all 9258
imp 9259 89
imp 9256 9260
all 9261
spec 364 8887 1387
spec 9262 8890 9263
spec 9252 9150 9264
= 7 266
imp 9266 89
all 9267
imp 9268 89
* 6 614
s 9270
* 9271 1
= 9272 9242
imp 9273 89
all 9274
imp 9275 89
imp 9269 9276
spec 9277 5 1387
mp 607 9278 1387
mp 9238 9265 9279
mp 9134 9234 9280
intro 9281
intro 9282
gen 9283
gen 9284
mp 8968 9130 9285
intro 9286
mp 8971 8977 9287
intro 9288
mp 8939 1387 9289
intro 9290
gen 9291
mp 8898 8921 9292
intro 9293
dne 9294
intro 9295
intro 9296
intro 9297
gen 9298
gen 9299
gen 9300
gen 9301
mp 647 8881 9302
intro 9303
mp 556 1387 1387
intro 9305
intro 9306
mp 564 1387 9307
intro 9308
dne 9309
mp 556 1387 9310
mp 562 1387 1387
intro 9312
intro 9313
mp 564 1387 9314
intro 9315
dne 9316
= 3774 8922
imp 9318 89
all 9319
imp 9320 89
= 8133 17
imp 9322 89
all 9323
+ 7580 142
= 2319 9325
imp 9326 89
all 9327
imp 9328 89
* 8 7544
+ 9330 127
= 3774 9331
spec 9327 8 1387
* 18 7575
+ 9334 142
= 3691 9335
* 5 7544
+ 9337 127
= 1 614
refl 266
law 9340
subst 9339 266 9338 1387 9341
* 17 7575
+ 9343 142
+ 9344 1
= 9345 9335
* 7575 5
= 1 9347
refl 8133
law 9349
subst 9348 8133 17 1387 9350
subst 4524 17 8133 9351 4533
+ 9344 9347
= 9353 1
* 142 464
* 1 9355
* 1 464
* 5 9355
* 5 464
+ 9359 127
+ 9358 9360
+ 5 9361
+ 9357 9362
+ 9356 9363
+ 1 9364
= 1 9335
= 9335 1
+ 9358 9359
+ 5 9368
+ 9357 9369
+ 9356 9370
+ 1 9371
+ 9372 127
* 464 266
* 5 9374
* 5 266
* 17 9374
* 17 266
+ 9377 9378
+ 17 9379
+ 9376 9380
+ 9375 9381
+ 5 9382
+ 9383 142
= 9384 1
+ 9371 127
+ 1 9386
+ 9382 142
+ 5 9388
= 9389 8
= 9388 1
+ 9370 127
+ 9356 9392
+ 9381 142
+ 9375 9394
+ 9375 1
= 9395 9396
= 9394 1
+ 9369 127
+ 9357 9399
+ 9380 142
+ 9376 9401
+ 9376 1
= 9402 9403
= 9401 1
+ 9368 127
+ 5 9406
+ 9379 142
+ 17 9408
= 9409 25
+ 9379 1
+ 9378 1
+ 9377 9412
= 9411 9413
* 266 614
* 127 9415
+ 9416 5
+ 9417 1
+ 9416 8
= 9418 9419
all 9420
spec 23 9358 1387
spec 9421 9359 9422
spec 9414 127 9423
refl 9407
law 9425
subst 9410 9406 9361 9424 9426
+ 9380 1
+ 17 9411
= 9428 9429
+ 127 8
= 174 9431
all 9432
spec 23 5 1387
spec 9433 9368 9434
spec 9430 127 9435
subst 9405 9407 9362 9427 9436
refl 9400
law 9438
subst 9404 9399 9362 9437 9439
+ 9381 1
+ 9376 9428
= 9441 9442
* 17 614
+ 9444 5
+ 9445 1
+ 9444 8
= 9446 9447
all 9448
spec 23 9357 1387
spec 9449 9369 9450
spec 9443 127 9451
subst 9398 9400 9363 9440 9452
refl 9393
law 9454
subst 9397 9392 9363 9453 9455
+ 9382 1
+ 9375 9441
= 9457 9458
* 17 9415
+ 9460 5
+ 9461 1
+ 9460 8
= 9462 9463
all 9464
spec 23 9356 1387
spec 9465 9370 9466
spec 9459 127 9467
subst 9391 9393 9364 9456 9468
refl 9387
law 9470
subst 9390 9386 9364 9469 9471
+ 9383 1
+ 5 9457
= 9473 9474
spec 23 1 1387
spec 22 9371 9476
spec 9475 127 9477
subst 9385 9387 9365 9472 9478
= 9335 3924
= 9334 1
+ 9355 464
+ 51 9482
* 13 9483
+ 5 17
+ 9374 266
+ 51 9486
* 9485 9487
= 9488 1
+ 9356 9357
+ 1 9490
+ 9491 9369
+ 9375 9376
+ 5 9493
+ 9494 9380
= 9495 1
+ 9490 9369
+ 1 9497
+ 9493 9380
+ 5 9499
= 9500 8
+ 9493 1
+ 9375 9403
= 9502 9503
spec 9465 9357 9466
spec 9504 9369 9505
refl 9498
law 9507
subst 9501 9497 9371 9506 9508
+ 9494 1
+ 5 9502
= 9510 9511
spec 22 9490 9476
spec 9512 9369 9513
subst 9496 9498 9372 9509 9514
* 1 9483
* 5 9483
+ 9516 9517
* 5 9487
* 17 9487
+ 9519 9520
= 9521 1
+ 9491 9517
+ 9494 9520
= 9524 9510
= 9520 1
* 5 51
* 5 9482
+ 9527 9528
* 17 51
* 17 9486
+ 9530 9531
= 9532 1
+ 5 9528
+ 17 9531
= 9535 25
+ 9374 1
* 17 9537
+ 9377 70
= 9538 9539
* 127 8
+ 163 353
= 9541 9542
all 9543
spec 74 5 1387
spec 9544 9355 9545
spec 9540 464 9546
refl 9534
law 9548
subst 9536 9528 9368 9547 9549
+ 1 9531
= 9532 9551
spec 53 5 1387
refl 9529
law 9554
subst 9552 9527 5 9553 9555
subst 9533 9534 9369 9550 9556
* 17 231
+ 9530 70
= 9558 9559
spec 9544 51 9545
spec 9560 9482 9561
subst 9526 9529 9369 9557 9562
refl 9523
law 9564
subst 9525 9517 9369 9563 9565
+ 1 9520
= 9521 9567
= 9519 1
* 1 9482
+ 52 9570
* 5 9486
+ 9527 9572
= 9573 1
+ 1 9570
+ 5 9572
= 9576 8
* 5 9537
+ 9375 59
= 9578 9579
spec 74 1 1387
spec 73 9355 9581
spec 9580 464 9582
refl 9575
law 9584
subst 9577 9570 9490 9583 9585
+ 1 9572
= 9573 9587
spec 53 1 1387
refl 9571
law 9590
subst 9588 52 1 9589 9591
subst 9574 9575 9491 9586 9592
* 5 231
+ 9527 59
= 9594 9595
spec 73 51 9581
spec 9596 9482 9597
subst 9569 9571 9491 9593 9598
refl 9518
law 9600
subst 9568 9516 9491 9599 9601
subst 9522 9523 9492 9566 9602
* 9485 1
+ 59 70
= 9604 9605
spec 80 1 1387
spec 79 5 9607
spec 9606 9483 9608
subst 9489 9518 9492 9603 9609
subst 9489 9492 9372 9515 9610
* 13 7544
* 9485 7575
= 9613 9604
= 7575 1
+ 9482 51
+ 9486 51
= 9617 1
+ 51 464
+ 9355 9619
+ 9374 231
+ 51 9537
= 9621 9622
+ 9415 8
+ 9415 1
+ 5 9625
= 9624 9626
all 9627
spec 34 9355 1387
spec 9628 51 9629
spec 9623 464 9630
+ 9355 3617
+ 266 51
+ 9374 9633
= 9634 9537
+ 1 266
= 3680 9636
spec 15 464 1387
spec 9637 51 9638
refl 9632
law 9640
subst 9635 3617 9619 9639 9641
+ 9486 1
+ 9374 3680
= 9643 9644
+ 9415 5
+ 9646 1
= 9647 9624
all 9648
spec 23 9355 1387
spec 9649 464 9650
spec 9645 51 9651
subst 9618 9632 9620 9642 9652
subst 9618 9620 9483 9631 9653
s 9482
= 1 9617
+ 9482 0
s 9657
+ 9486 0
s 9659
= 9660 208
add0 9482
law 9662
refl 9658
law 9664
subst 9661 9657 9482 9663 9665
addS 9482 0
law 9667
subst 9618 9658 9655 9666 9668
refl 9616
law 9670
subst 9656 9616 9655 9669 9671
= 7575 208
= 7574 1
* 3603 464
* 9619 266
= 9676 1
+ 464 9355
spec 9637 9355 9638
+ 9015 9355
* 51 266
+ 9681 9374
+ 1 9374
= 9682 9683
spec 56 464 1387
refl 9680
law 9686
subst 9684 9015 464 9685 9687
* 9619 1
* 464 1
+ 55 9690
= 9689 9691
+ 51 5
* 9693 1
+ 55 59
= 9694 9695
all 9696
spec 80 51 1387
spec 9697 142 9698
spec 9692 464 9699
subst 9677 9680 9678 9688 9700
subst 9677 9678 9482 9679 9701
* 1 266
= 7574 9703
= 658 1
= 1 3617
= 3617 1
+ 142 0
s 9708
= 3035 208
add0 142
law 9711
refl 9709
law 9713
subst 9710 9708 142 9712 9714
addS 142 0
law 9716
subst 9707 9709 656 9715 9717
refl 3615
law 9719
subst 9706 3615 656 9718 9720
subst 9705 3615 3603 3623 9721
refl 7543
law 9723
subst 9704 656 3603 9722 9724
subst 9674 9675 9482 9702 9725
refl 7544
law 9727
subst 9673 7543 9482 9726 9728
subst 9615 9655 9616 9672 9729
subst 9615 9616 9483 9654 9730
refl 9612
law 9732
subst 9614 7544 9483 9731 9733
= 9334 7580
spec 8863 1 8864
refl 9330
law 9737
subst 9735 8 13 9736 9738
subst 9481 9612 9484 9734 9739
subst 9481 9484 9372 9611 9740
refl 9331
law 9742
subst 9480 9330 9372 9741 9743
subst 9367 9373 9365 9479 9744
subst 9366 9331 9365 9745 9743
+ 9362 9491
+ 9378 142
+ 9377 9748
+ 17 9749
+ 9750 9494
= 9751 1
+ 9357 9361
+ 9356 9753
+ 1 9754
+ 5 9755
+ 9376 9749
+ 9375 9757
+ 5 9758
+ 17 9759
= 9760 1
+ 5 9754
+ 1 9762
+ 17 9758
+ 5 9764
= 9765 8
= 9764 1
+ 5 9753
+ 9356 9768
+ 17 9757
+ 9375 9770
= 9771 9396
+ 17 9403
+ 9376 25
= 9773 9774
+ 5 128
= 9431 9776
all 9777
spec 34 5 1387
spec 9778 9357 9779
spec 9775 9361 9780
refl 9769
law 9782
subst 9772 9768 9363 9781 9783
+ 17 9396
+ 9375 25
= 9785 9786
spec 9778 9356 9779
spec 9787 9753 9788
subst 9767 9769 9364 9784 9789
refl 9763
law 9791
subst 9766 9762 9364 9790 9792
spec 9778 1 9779
spec 32 9754 9794
subst 9761 9763 9365 9793 9795
+ 9361 9491
+ 5 9797
+ 9749 9494
+ 17 9799
= 9800 25
= 9799 1
+ 9357 9360
+ 9356 9803
+ 1 9804
+ 9358 9805
+ 9376 9748
+ 9375 9807
+ 5 9808
+ 9377 9809
= 9810 1
+ 9358 9804
+ 1 9812
+ 9377 9808
+ 5 9814
= 9815 8
= 9814 1
+ 9358 9803
+ 9356 9818
+ 9377 9807
+ 9375 9820
= 9821 9396
+ 9377 9403
+ 9377 1
+ 9376 9824
= 9823 9825
+ 9416 1
+ 5 9827
= 9419 9828
all 9829
spec 34 9358 1387
spec 9830 9357 9831
spec 9826 9360 9832
refl 9819
law 9834
subst 9822 9818 9753 9833 9835
+ 9377 9396
+ 9375 9824
= 9837 9838
spec 9830 9356 9831
spec 9839 9803 9840
subst 9817 9819 9754 9836 9841
refl 9813
law 9843
subst 9816 9812 9754 9842 9844
+ 9377 8
+ 5 9824
= 9846 9847
spec 9830 1 9831
spec 9848 9804 9849
subst 9811 9813 9755 9845 9850
+ 9360 9491
+ 9358 9852
+ 9748 9494
+ 9377 9854
= 9855 9824
= 9854 1
+ 9357 127
+ 9356 9858
+ 1 9859
+ 9359 9860
+ 9376 142
+ 9375 9862
+ 5 9863
+ 9378 9864
= 9865 1
+ 9359 9859
+ 1 9867
+ 9378 9863
+ 5 9869
= 9870 8
= 9869 1
+ 9359 9858
+ 9356 9873
+ 9378 9862
+ 9375 9875
= 9876 9396
+ 9378 9403
+ 9376 9412
= 9878 9879
* 127 614
+ 9881 8
+ 9881 1
+ 5 9883
= 9882 9884
all 9885
spec 34 9359 1387
spec 9886 9357 9887
spec 9880 127 9888
refl 9874
law 9890
subst 9877 9873 9803 9889 9891
+ 9378 9396
+ 9375 9412
= 9893 9894
spec 9886 9356 9887
spec 9895 9858 9896
subst 9872 9874 9804 9892 9897
refl 9868
law 9899
subst 9871 9867 9804 9898 9900
+ 9378 8
+ 5 9412
= 9902 9903
spec 9886 1 9887
spec 9904 9859 9905
subst 9866 9868 9805 9901 9906
+ 127 9491
+ 9359 9908
+ 142 9494
+ 9378 9910
= 9911 9412
= 9910 1
+ 127 9490
+ 1 9914
+ 142 9493
+ 5 9916
= 9917 8
= 9916 1
+ 127 9357
+ 9356 9920
+ 142 9376
+ 9375 9922
= 9923 9396
spec 3925 9357 3926
refl 9921
law 9926
subst 9924 9920 9858 9925 9927
+ 142 9396
+ 9375 143
= 9929 9930
spec 3937 9356 3938
spec 9931 9357 9932
subst 9919 9921 9859 9928 9933
refl 9915
law 9935
subst 9918 9914 9859 9934 9936
spec 3937 1 3938
spec 3610 9490 9938
subst 9913 9915 9860 9937 9939
refl 9909
law 9941
subst 9912 9908 9860 9940 9942
+ 9748 1
+ 9378 143
= 9944 9945
+ 9881 5
+ 9947 1
= 9948 9882
all 9949
spec 23 9359 1387
spec 9950 127 9951
spec 9946 9491 9952
subst 9857 9909 9861 9943 9953
subst 9857 9861 9805 9907 9954
refl 9853
law 9956
subst 9856 9852 9805 9955 9957
+ 9749 1
+ 9377 9944
= 9959 9960
spec 9421 9360 9422
spec 9961 9491 9962
subst 9802 9853 9806 9958 9963
subst 9802 9806 9755 9851 9964
refl 9798
law 9966
subst 9801 9797 9755 9965 9967
+ 9750 1
+ 17 9959
= 9969 9970
spec 9433 9361 9434
spec 9971 9491 9972
subst 9752 9798 9756 9968 9973
subst 9752 9756 9365 9796 9974
+ 9362 8133
+ 9750 9347
= 9977 9969
= 9347 1
* 9483 1
* 9487 5
= 9981 1
* 9482 1
+ 55 9983
* 9486 5
+ 232 9985
= 9986 1
+ 1 9983
+ 5 9985
= 9989 8
= 9985 1
* 9355 1
+ 9992 9690
* 9374 5
* 266 5
+ 9994 9995
= 9996 1
+ 9356 9690
+ 9375 9995
= 9999 9396
* 266 1
= 10001 9703
spec 66 464 1387
spec 10002 1 10003
refl 9998
law 10005
subst 10000 9690 9357 10004 10006
+ 1 9995
= 9996 10008
= 9994 1
* 142 9357
* 464 9376
= 10012 1
* 1 142
* 10014 464
* 9359 1
* 5 9690
= 10016 10017
spec 86 1 1387
spec 85 142 10019
spec 10018 464 10020
* 142 1
* 10022 464
* 464 5
* 10024 266
= 10025 9703
= 9690 9357
spec 66 142 1387
spec 10027 1 10028
refl 10023
law 10030
subst 10026 10022 10014 10029 10031
= 1 10025
* 10024 1
* 464 59
= 10034 10035
* 9995 1
* 266 59
= 10037 10038
all 10039
spec 86 142 1387
spec 10040 1 10041
spec 10036 464 10042
subst 10033 10023 10011 10043 10031
subst 10013 10023 10015 10032 10044
subst 10013 10015 9356 10021 10045
* 142 9690
* 464 9995
= 10048 9690
refl 10047
law 10050
subst 10049 9690 9357 10004 10051
* 9374 1
* 464 10001
= 10053 10054
spec 10040 464 10041
spec 10055 1 10056
subst 10010 10047 10011 10052 10057
subst 10010 10011 9356 10046 10058
refl 9993
law 10060
subst 10009 9992 9356 10059 10061
subst 9997 9998 9490 10007 10062
* 9486 1
+ 10053 10001
= 10064 10065
* 9646 1
* 9415 1
+ 10068 59
= 10067 10069
all 10070
spec 80 9355 1387
spec 10071 464 10072
spec 10066 1 10073
subst 9991 9993 9490 10063 10074
refl 9988
law 10076
subst 9990 9983 9490 10075 10077
+ 1 9985
= 9986 10079
spec 56 1 1387
refl 9984
law 10082
subst 10080 55 1 10081 10083
subst 9987 9988 9491 10078 10084
* 9487 1
+ 55 10064
= 10086 10087
spec 9697 9482 9698
spec 10088 1 10089
subst 9982 9984 9491 10085 10090
= 9347 64
subst 10092 7544 9483 9731 9350
subst 9979 9980 9491 10091 10093
refl 9976
law 10095
subst 9978 8133 9491 10094 10096
+ 1 9347
= 9353 10098
= 9344 1
= 9344 3924
= 9343 1
= 9343 70
refl 9337
law 10104
subst 10103 7544 9483 9731 10105
subst 10102 9517 9369 9563 10106
refl 9338
law 10108
subst 10101 9337 9369 10107 10109
subst 10100 9399 9362 9437 10110
+ 9338 8133
refl 10112
law 10113
subst 10099 9338 9362 10111 10114
subst 9354 9976 9747 10097 10115
subst 9354 9747 9365 9975 10116
subst 9354 9365 9331 9746 10117
subst 9346 8133 17 9352 10118
subst 9336 9338 266 9342 10119
mp 9332 9333 10120
intro 10121
mp 9329 1387 10122
intro 10123
gen 10124
mp 9324 1387 10125
intro 10126
dne 10127
mp 9321 1387 10128
intro 10129
gen 10130
mp 561 9317 10131
intro 10132
dne 10133
mp 575 9311 10134
intro 10135
intro 10136
intro 10137
gen 10138
gen 10139
gen 10140
gen 10141
gen 10142
mp 585 9304 10143
intro 10144
* 142 127
+ 10146 17
* 761 10147
+ 127 10148
= 10149 1
* 5 127
* 1 10151
* 17 127
* 1 10153
* 127 127
* 17 10155
* 1 10156
+ 17 10153
+ 5 10158
+ 10157 10159
+ 10154 10160
+ 10152 10161
+ 64 10162
* 5 10147
+ 10164 127
* 10165 656
+ 10166 17
= 1 10167
= 10167 1
+ 10157 10158
+ 10154 10170
+ 10152 10171
+ 64 10172
+ 10173 5
* 5 17
* 17 142
* 5 10176
* 127 142
* 5 10178
* 142 142
* 127 10180
* 5 10181
+ 127 10178
+ 10182 10183
+ 10179 10184
+ 10177 10185
+ 10175 10186
+ 10187 17
= 10188 1
+ 10172 5
+ 64 10190
+ 10186 17
+ 10175 10192
+ 10175 1
= 10193 10194
= 10192 1
+ 10171 5
+ 10152 10197
+ 10185 17
+ 10177 10199
+ 10177 1
= 10200 10201
= 10199 1
+ 10170 5
+ 10154 10204
+ 10184 17
+ 10179 10206
+ 10179 1
= 10207 10208
= 10206 1
+ 10158 5
+ 10157 10211
+ 10183 17
+ 10182 10213
+ 10182 1
= 10214 10215
= 10213 1
+ 5 10153
+ 17 10218
+ 127 25
+ 17 128
= 10220 10221
spec 3611 5 3612
spec 10222 10153 10223
+ 10153 5
+ 17 10225
+ 10178 17
+ 127 10227
= 10228 128
+ 10178 1
+ 1 10178
= 10230 10231
spec 15 10153 1387
spec 10232 5 10233
refl 10226
law 10235
subst 10229 10225 10218 10234 10236
+ 10183 1
+ 127 10230
= 10238 10239
spec 3633 10153 3634
spec 10240 5 10241
subst 10217 10226 10219 10237 10242
subst 10217 10219 10159 10224 10243
refl 10212
law 10245
subst 10216 10211 10159 10244 10246
+ 10184 1
+ 10182 10238
= 10248 10249
* 464 464
* 142 10251
* 17 10252
+ 10253 5
+ 10254 1
+ 10253 8
= 10255 10256
all 10257
spec 23 10157 1387
spec 10258 10158 10259
spec 10250 5 10260
subst 10210 10212 10160 10247 10261
refl 10205
law 10263
subst 10209 10204 10160 10262 10264
+ 10185 1
+ 10179 10248
= 10266 10267
* 17 9355
+ 10269 5
+ 10270 1
+ 10269 8
= 10271 10272
all 10273
spec 23 10154 1387
spec 10274 10170 10275
spec 10268 5 10276
subst 10203 10205 10161 10265 10277
refl 10198
law 10279
subst 10202 10197 10161 10278 10280
+ 10186 1
+ 10177 10266
= 10282 10283
* 127 464
* 17 10285
+ 10286 5
+ 10287 1
+ 10286 8
= 10288 10289
all 10290
spec 23 10152 1387
spec 10291 10171 10292
spec 10284 5 10293
subst 10196 10198 10162 10281 10294
refl 10191
law 10296
subst 10195 10190 10162 10295 10297
+ 10187 1
+ 10175 10282
= 10299 10300
+ 10225 1
+ 10153 8
= 10302 10303
all 10304
spec 23 64 1387
spec 10305 10172 10306
spec 10301 5 10307
subst 10189 10191 10163 10298 10308
= 10167 42
= 10166 1
+ 10154 17
+ 64 10312
* 10313 3667
+ 10179 127
+ 10175 10315
* 10316 3603
= 10317 1
+ 64 10152
+ 10319 10171
+ 10175 10177
+ 10321 1
+ 10175 10201
= 10322 10323
spec 10305 10152 10306
spec 10324 10171 10325
* 64 3667
* 10312 3667
+ 10327 10328
* 10175 3603
* 10315 3603
+ 10330 10331
= 10332 1
+ 10319 10328
+ 10321 10331
= 10335 10322
= 10331 1
+ 10154 10157
+ 10338 10158
+ 10179 10182
+ 10340 1
+ 10179 10215
= 10341 10342
spec 10274 10157 10275
spec 10343 10158 10344
* 10154 3667
* 17 3667
+ 10346 10347
* 10179 3603
* 127 3603
+ 10349 10350
= 10351 1
+ 10338 10347
+ 10340 10350
= 10354 10341
= 10350 1
+ 9530 10153
* 127 51
+ 10358 10178
= 10359 10231
spec 53 17 1387
refl 10357
law 10362
subst 10360 9530 17 10361 10363
* 127 231
+ 10358 353
= 10365 10366
* 142 8
+ 2248 10022
= 10368 10369
all 10370
spec 74 17 1387
spec 10371 51 10372
spec 10367 127 10373
subst 10356 10357 10158 10364 10374
refl 10353
law 10376
subst 10355 10347 10158 10375 10377
+ 1 10350
= 10351 10379
= 10349 1
* 10154 51
* 10154 127
+ 10382 10383
* 10179 51
* 10179 142
+ 10385 10386
= 10387 1
+ 10154 10383
+ 10179 10386
= 10390 10208
= 10386 1
* 10153 127
* 1 10393
* 10178 142
* 5 10395
= 10396 59
* 10178 1
* 127 10022
= 10398 10399
* 2248 1
* 142 59
= 10401 10402
all 10403
spec 86 17 1387
spec 10404 127 10405
spec 10400 127 10406
refl 10394
law 10408
subst 10397 10393 10156 10407 10409
* 10179 1
* 5 10398
= 10411 10412
spec 85 10153 10019
spec 10413 127 10414
subst 10392 10394 10157 10410 10415
refl 10389
law 10417
subst 10391 10383 10157 10416 10418
+ 1 10386
= 10387 10420
spec 53 10154 1387
refl 10384
law 10423
subst 10421 10382 10154 10422 10424
subst 10388 10389 10338 10419 10425
* 10179 231
+ 10385 10411
= 10427 10428
* 10269 8
* 10269 5
* 10269 1
+ 10431 10432
= 10430 10433
all 10434
spec 74 10154 1387
spec 10435 51 10436
spec 10429 127 10437
subst 10381 10384 10338 10426 10438
refl 10348
law 10440
subst 10380 10346 10338 10439 10441
subst 10352 10353 10339 10378 10442
* 10315 1
+ 10411 353
= 10444 10445
* 10270 1
+ 10432 59
= 10447 10448
all 10449
spec 80 10154 1387
spec 10450 17 10451
spec 10446 3667 10452
subst 10337 10348 10339 10443 10453
subst 10337 10339 10171 10345 10454
refl 10334
law 10456
subst 10336 10328 10171 10455 10457
+ 1 10331
= 10332 10459
= 10330 1
* 64 51
* 64 127
+ 10462 10463
* 10175 51
* 10175 142
+ 10465 10466
= 10467 1
+ 64 10463
+ 10175 10466
= 10470 10194
* 10175 1
* 5 70
= 10472 10473
spec 85 5 10019
spec 10474 127 10475
refl 10469
law 10477
subst 10471 10463 10152 10476 10478
+ 1 10466
= 10467 10480
spec 53 64 1387
refl 10464
law 10483
subst 10481 10462 64 10482 10484
subst 10468 10469 10319 10479 10485
* 10175 231
+ 10465 10472
= 10487 10488
* 10153 8
* 10153 5
* 10153 1
+ 10491 10492
= 10490 10493
all 10494
spec 74 64 1387
spec 10495 51 10496
spec 10489 127 10497
subst 10461 10464 10319 10486 10498
refl 10329
law 10500
subst 10460 10327 10319 10499 10501
subst 10333 10334 10320 10458 10502
* 10316 1
+ 10472 10444
= 10504 10505
* 10225 1
+ 10492 59
= 10507 10508
all 10509
spec 80 64 1387
spec 10510 10312 10511
spec 10506 3667 10512
subst 10318 10329 10320 10503 10513
subst 10318 10320 10173 10326 10514
* 10313 398
* 10316 656
= 10517 10504
= 656 1
= 1 3615
= 3615 1
= 9709 208
add0 127
law 10523
refl 3700
law 10525
subst 10522 3699 127 10524 10526
addS 127 0
law 10528
subst 10521 3700 398 10527 10529
refl 3695
law 10531
subst 10520 3695 398 10530 10532
subst 10519 3695 3667 3957 10533
refl 10516
law 10535
subst 10518 398 3667 10534 10536
* 1 656
= 10166 10538
= 10165 1
+ 64 10154
+ 10541 17
+ 10175 10179
+ 10543 1
+ 10175 10208
= 10544 10545
spec 10305 10154 10306
spec 10546 17 10547
= 10165 3691
= 10164 1
* 1 10218
* 5 25
+ 10175 59
= 10552 10553
spec 73 5 9581
spec 10554 10153 10555
= 10164 59
= 10147 1
= 10147 42
= 10022 10014
spec 66 127 1387
spec 10560 17 10561
refl 541
law 10563
subst 10559 448 10153 10562 10564
subst 10558 10225 10218 10234 10565
refl 544
law 10567
subst 10557 541 10218 10566 10568
subst 10550 10551 10541 10556 10569
refl 545
law 10571
subst 10549 544 10541 10570 10572
subst 10540 10542 10313 10548 10573
refl 546
law 10575
subst 10539 545 10313 10574 10576
subst 10311 10516 10314 10537 10577
subst 10311 10314 10173 10515 10578
refl 547
law 10580
subst 10310 546 10173 10579 10581
subst 10169 10174 10163 10309 10582
subst 10168 547 10163 10583 10581
+ 10157 10218
+ 10154 10585
+ 10152 10586
+ 64 10587
+ 17 10588
+ 17 10178
+ 10182 10590
+ 10179 10591
+ 10177 10592
+ 10175 10593
+ 127 10594
= 10595 1
+ 17 10587
+ 64 10597
+ 127 10593
+ 10175 10599
= 10600 10194
= 10599 1
+ 17 10586
+ 10152 10603
+ 127 10592
+ 10177 10605
= 10606 10201
= 10605 1
+ 17 10585
+ 10154 10609
+ 127 10591
+ 10179 10611
= 10612 10208
= 10611 1
+ 10157 10219
+ 127 10590
+ 10182 10616
= 10617 10215
refl 10615
law 10619
subst 10618 10219 10159 10224 10620
+ 127 10215
+ 10182 128
= 10622 10623
spec 3611 10157 3612
spec 10624 10218 10625
subst 10614 10615 10160 10621 10626
refl 10610
law 10628
subst 10613 10609 10160 10627 10629
+ 127 10208
+ 10179 128
= 10631 10632
spec 3611 10154 3612
spec 10633 10585 10634
subst 10608 10610 10161 10630 10635
refl 10604
law 10637
subst 10607 10603 10161 10636 10638
+ 127 10201
+ 10177 128
= 10640 10641
spec 3611 10152 3612
spec 10642 10586 10643
subst 10602 10604 10162 10639 10644
refl 10598
law 10646
subst 10601 10597 10162 10645 10647
+ 127 10194
+ 10175 128
= 10649 10650
spec 3611 64 3612
spec 10651 10587 10652
subst 10596 10598 10163 10648 10653
= 10149 128
= 10148 1
* 1 127
+ 1 10657
+ 51 10658
* 10659 10218
* 5 142
+ 5 10661
+ 51 10662
* 10663 10590
= 10664 1
+ 10152 10338
+ 64 10666
+ 10218 10667
+ 10177 10340
+ 10175 10669
+ 10590 10670
= 10671 1
+ 10157 10153
+ 10154 10673
+ 10152 10674
+ 64 10675
+ 5 10676
+ 10182 10178
+ 10179 10678
+ 10177 10679
+ 10175 10680
+ 17 10681
= 10682 1
+ 5 10675
+ 64 10684
+ 17 10680
+ 10175 10686
= 10687 10194
= 10686 1
+ 5 10674
+ 10152 10690
+ 17 10679
+ 10177 10692
= 10693 10201
= 10692 1
+ 5 10673
+ 10154 10696
+ 17 10678
+ 10179 10698
= 10699 10208
+ 17 10215
+ 10182 25
= 10701 10702
spec 9778 10157 9779
spec 10703 10153 10704
refl 10697
law 10706
subst 10700 10696 10585 10705 10707
+ 17 10208
+ 10179 25
= 10709 10710
spec 9778 10154 9779
spec 10711 10673 10712
subst 10695 10697 10586 10708 10713
refl 10691
law 10715
subst 10694 10690 10586 10714 10716
+ 17 10201
+ 10177 25
= 10718 10719
spec 9778 10152 9779
spec 10720 10674 10721
subst 10689 10691 10587 10717 10722
refl 10685
law 10724
subst 10688 10684 10587 10723 10725
+ 17 10194
+ 10175 25
= 10727 10728
spec 9778 64 9779
spec 10729 10675 10730
subst 10683 10685 10588 10726 10731
+ 10153 10667
+ 5 10733
+ 10178 10670
+ 17 10735
= 10736 25
= 10735 1
+ 10153 10666
+ 64 10739
+ 10178 10669
+ 10175 10741
= 10742 10194
= 10741 1
+ 10153 10338
+ 10152 10745
+ 10178 10340
+ 10177 10747
= 10748 10201
= 10747 1
+ 10153 10157
+ 10154 10751
+ 10178 10182
+ 10179 10753
= 10754 10208
spec 10232 10157 10233
refl 10752
law 10757
subst 10755 10751 10673 10756 10758
+ 10178 10208
+ 10179 10230
= 10760 10761
+ 9355 8
+ 9355 1
+ 5 10764
= 10763 10765
all 10766
spec 34 10153 1387
spec 10767 10154 10768
spec 10762 10157 10769
subst 10750 10752 10674 10759 10770
refl 10746
law 10772
subst 10749 10745 10674 10771 10773
+ 10178 10201
+ 10177 10230
= 10775 10776
spec 10767 10152 10768
spec 10777 10338 10778
subst 10744 10746 10675 10774 10779
refl 10740
law 10781
subst 10743 10739 10675 10780 10782
+ 10178 10194
+ 10175 10230
= 10784 10785
spec 10767 64 10768
spec 10786 10666 10787
subst 10738 10740 10676 10783 10788
refl 10734
law 10790
subst 10737 10733 10676 10789 10791
+ 10590 1
+ 17 10230
= 10793 10794
spec 9433 10153 9434
spec 10795 10667 10796
subst 10672 10734 10677 10792 10797
subst 10672 10677 10588 10732 10798
* 51 10218
* 10658 10218
+ 10800 10801
* 51 10590
* 10662 10590
+ 10803 10804
= 10805 1
+ 10218 10801
+ 10590 10804
= 10808 10793
= 10804 1
+ 10152 10157
+ 10541 10811
+ 10177 10182
+ 10543 10813
= 10814 1
+ 10154 10811
+ 64 10816
+ 10179 10813
+ 10175 10818
= 10819 10194
+ 10179 10201
+ 10177 10208
= 10821 10822
+ 10269 1
+ 5 10824
= 10272 10825
all 10826
spec 34 10154 1387
spec 10827 10152 10828
spec 10823 10157 10829
refl 10817
law 10831
subst 10820 10816 10666 10830 10832
spec 10546 10811 10547
subst 10815 10817 10667 10833 10834
* 10657 10218
+ 10551 10836
* 5 10590
* 10661 10590
+ 10838 10839
= 10840 1
+ 10541 10836
+ 10543 10839
= 10843 10544
= 10839 1
* 10657 5
* 10657 10153
+ 10846 10847
* 10661 17
* 10661 10178
+ 10849 10850
= 10851 1
+ 10152 10847
+ 10177 10850
= 10854 10201
= 10850 1
* 127 10153
* 1 10857
* 142 10178
* 5 10859
= 10860 59
= 10859 1
* 448 127
* 10146 142
= 10864 10014
refl 10863
law 10866
subst 10865 448 10153 10562 10867
= 1 10864
* 10146 1
* 142 353
= 10870 10871
all 10036
spec 86 127 1387
spec 10873 17 10874
spec 10872 127 10875
subst 10869 10863 10857 10876 10867
subst 10862 10863 10393 10868 10877
subst 10862 10393 10156 10407 10878
refl 10858
law 10880
subst 10861 10857 10156 10879 10881
* 10661 1
* 5 10022
= 10883 10884
spec 85 127 10019
spec 10885 10153 10886
subst 10856 10858 10157 10882 10887
refl 10853
law 10889
subst 10855 10847 10157 10888 10890
+ 1 10850
= 10851 10892
= 10849 1
* 1 163
* 5 161
= 10896 59
spec 10560 5 10561
refl 10895
law 10899
subst 10897 163 10151 10898 10900
spec 10885 5 10886
subst 10894 10895 10152 10901 10902
refl 10848
law 10904
subst 10893 10846 10152 10903 10905
subst 10852 10853 10811 10891 10906
* 10661 25
+ 10849 10883
= 10908 10909
* 17 464
* 10911 8
* 10911 5
* 10911 1
+ 10913 10914
= 10912 10915
all 10916
spec 74 10657 1387
spec 10917 5 10918
spec 10910 10153 10919
subst 10845 10848 10811 10907 10920
refl 10842
law 10922
subst 10844 10836 10811 10921 10923
+ 1 10839
= 10840 10925
refl 10837
law 10927
subst 10926 10551 10541 10556 10928
subst 10841 10842 10812 10924 10929
* 10662 1
+ 59 10883
= 10931 10932
spec 79 10657 9607
spec 10933 10218 10934
subst 10810 10837 10812 10930 10935
subst 10810 10812 10667 10835 10936
refl 10807
law 10938
subst 10809 10801 10667 10937 10939
+ 1 10804
= 10805 10941
= 10803 1
* 51 10153
+ 232 10944
* 51 10178
+ 4845 10946
= 10947 1
+ 5 10944
+ 17 10946
= 10950 25
spec 56 10153 1387
refl 10949
law 10953
subst 10951 10944 10153 10952 10954
+ 1 10946
= 10947 10956
spec 56 5 1387
refl 10945
law 10959
subst 10957 232 5 10958 10960
subst 10948 10949 10218 10955 10961
* 51 25
+ 4845 55
= 10963 10964
* 51 8
+ 232 55
= 10966 10967
all 10968
spec 74 51 1387
spec 10969 5 10970
spec 10965 10153 10971
subst 10943 10945 10218 10962 10972
refl 10802
law 10974
subst 10942 10800 10218 10973 10975
subst 10806 10807 10668 10940 10976
* 10663 1
+ 55 10931
= 10978 10979
spec 9697 10658 9698
spec 10980 10218 10981
subst 10665 10802 10668 10977 10982
subst 10665 10668 10588 10799 10983
* 10659 541
* 10663 10147
= 10986 10978
refl 10985
law 10988
subst 10987 541 10218 10566 10989
* 1 10147
= 10148 10991
= 761 1
+ 10658 51
+ 10662 51
= 10995 1
+ 51 10657
+ 1 10997
+ 5 231
+ 51 8
= 10999 11000
spec 34 1 1387
spec 33 51 11002
spec 11001 10657 11003
+ 10657 51
+ 1 11005
+ 10661 51
+ 5 11007
= 11008 8
+ 10661 1
+ 1 10661
= 11010 11011
spec 15 10657 1387
spec 11012 51 11013
refl 11006
law 11015
subst 11009 11005 10997 11014 11016
+ 10662 1
+ 5 11010
= 11018 11019
spec 22 10657 9476
spec 11020 51 11021
subst 10996 11006 10998 11017 11022
subst 10996 10998 10659 11004 11023
s 10658
= 1 10995
+ 10658 0
s 11027
+ 10662 0
s 11029
= 11030 208
add0 10658
law 11032
refl 11028
law 11034
subst 11031 11027 10658 11033 11035
addS 10658 0
law 11037
subst 10996 11028 11025 11036 11038
refl 10994
law 11040
subst 11026 10994 11025 11039 11041
= 761 208
= 663 1
* 3667 1
* 3603 5
= 11046 1
+ 55 353
+ 232 2248
= 11049 1
+ 1 353
+ 5 2248
= 11052 8
spec 10560 1 10561
refl 11051
law 11055
subst 11053 353 10657 11054 11056
+ 1 2248
= 11049 11058
refl 11048
law 11060
subst 11059 55 1 10081 11061
subst 11050 11051 10658 11057 11062
* 3603 1
+ 55 10022
= 11064 11065
spec 9697 127 9698
spec 11066 1 11067
subst 11047 11048 10658 11063 11068
= 663 64
refl 403
law 11071
subst 11070 398 3667 10534 11072
subst 11044 11045 10658 11069 11073
refl 540
law 11075
subst 11043 403 10658 11074 11076
subst 10993 11025 10994 11042 11077
subst 10993 10994 10659 11024 11078
refl 542
law 11080
subst 10992 540 10659 11079 11081
subst 10656 10985 10660 10990 11082
subst 10656 10660 10588 10984 11083
refl 543
law 11085
subst 10655 542 10588 11084 11086
subst 10150 10589 10163 10654 11087
subst 10150 10163 547 10584 11088
gen 11089
gen 11090
gen 11091
gen 11092
mp 552 10145 11093
intro 11094
imp 519 8894
all 11096
imp 11097 89
all 11098
imp 11099 89
imp 219 11100
all 11101
spec 11101 1 1387
spec 107 1 1387
mp 107 11103 11104
intro 11105
imp 402 8894
all 11107
imp 11108 89
all 11109
imp 11110 89
imp 479 11111
imp 11101 11112
all 11113
= 7 0
imp 11115 89
all 11116
imp 11117 89
imp 11118 530
all 11119
imp 11120 89
all 11121
imp 11122 89
imp 112 11123
ind 11101
* 6 127
s 11126
* 11127 1
* 252 0
s 11129
= 11128 11130
imp 11131 89
all 11132
imp 11133 89
imp 11118 11134
all 11135
spec 11121 0 1387
spec 196 1 1387
imp 112 201
imp 250 11139
spec 3867 0 3868
spec 11140 1 11141
mp 11118 11142 1387
mp 112 11143 2262
mp 195 11138 11144
intro 11145
dne 11146
intro 11147
gen 11148
mp 11136 11137 11149
intro 11150
intro 11151
mp 11124 11125 11152
spec 8093 5 8094
mp 117 11154 3844
mp 479 11155 1387
mp 219 1387 11156
= 7 656
imp 11158 89
all 11159
imp 11160 89
* 7575 17
s 11162
= 8904 11163
imp 11164 89
all 11165
imp 11166 89
imp 11161 11167
all 11168
imp 11169 89
all 11170
imp 11171 89
* 484 5
= 11173 9099
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
all 11178
= 128 127
imp 11180 89
all 11181
imp 11182 89
* 609 5
= 11184 9110
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
imp 8885 11191
imp 3759 11192
imp 7573 11193
imp 7570 11194
imp 7136 964
imp 344 11196
all 11197
* 780 5
s 9135
= 11199 11200
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 479 11207
imp 7700 11208
imp 11198 11209
imp 7619 11210
all 11211
= 231 614
imp 11213 89
all 11214
imp 11215 89
imp 463 856
imp 344 11217
all 11218
* 813 5
* 6850 1
s 11221
= 11220 11222
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 479 11229
imp 475 11230
imp 11219 11231
imp 11216 11232
all 11233
all 11234
spec 500 127 1387
spec 11235 17 11236
spec 11212 17 11237
spec 11195 5 11238
mp 459 11239 1387
mp 471 11240 1387
spec 107 17 1387
mp 11183 11241 11242
mp 835 11243 1387
= 7 658
imp 11245 89
all 11246
imp 11247 89
* 9240 17
s 11249
= 9272 11250
imp 11251 89
all 11252
imp 11253 89
imp 11248 11254
all 11255
imp 11256 89
all 11257
imp 11258 89
= 7 884
imp 11260 89
all 11261
imp 11262 89
* 7843 1
* 7874 17
s 11265
= 11264 11266
imp 11267 89
all 11268
imp 11269 89
imp 11263 11270
all 11271
imp 11272 89
all 11273
imp 11274 89
* 142 11250
+ 11276 17
* 9240 11277
s 11278
= 9272 11279
imp 11280 89
all 11281
imp 11282 89
imp 11248 11283
all 11284
* 17 9099
+ 11286 1
spec 11273 11287 1387
* 813 1
= 11289 5
imp 11290 89
all 11291
imp 11292 89
s 9347
* 8953 11294
* 127 11294
+ 11296 5
* 7575 11297
s 11298
= 1 11279
* 9240 1
s 11301
* 142 11302
+ 11303 1
* 9240 11304
s 11305
* 9242 11302
= 11306 11307
* 7874 1
s 11309
* 5 11310
+ 11311 1
* 7874 11312
s 11313
* 7874 5
s 11315
* 11316 11310
= 11314 11317
all 11318
spec 511 7575 1387
spec 11319 127 11320
spec 11308 5 11321
refl 11299
law 11323
subst 11300 11299 11295 11322 11324
= 1 142
imp 11326 89
* 9242 11250
= 9272 11328
imp 11329 89
all 11330
imp 11331 89
* 7874 464
s 11333
= 11289 11334
imp 11335 89
all 11336
imp 11337 89
* 11334 5
= 11289 11339
imp 11340 89
all 11341
imp 11342 89
imp 11338 11343
= 9192 17
imp 11345 89
all 11346
imp 11347 89
= 9192 69
imp 11349 89
all 11350
imp 11351 89
imp 11348 11352
all 11353
* 208 266
s 11355
spec 364 11356 1387
spec 11354 8953 11357
spec 11344 11294 11358
= 7 464
imp 11360 89
all 11361
imp 11362 89
= 11264 11334
imp 11364 89
all 11365
imp 11366 89
imp 9269 11367
spec 11368 1 1387
spec 224 142 8840
spec 367 1 1387
spec 366 142 11371
mp 11248 11372 1387
mp 6996 11370 11373
mp 11327 11374 1387
mp 11363 11369 11375
mp 9276 11359 11376
mp 11332 1387 11377
intro 11378
* 7874 127
s 11380
* 11334 11381
= 11264 11382
imp 11383 89
all 11384
imp 11385 89
subst 1138 1 142 1387 1901
* 884 785
s 11388
* 11389 1
= 11390 5
imp 11391 89
all 11392
imp 11393 89
* 11294 8953
= 1 11328
* 9242 1
* 1 9242
= 11397 11398
spec 66 8953 1387
spec 11399 11294 11400
refl 11295
law 11402
subst 11396 11295 11395 11401 11403
* 6820 1
= 11405 11250
imp 11406 89
all 11407
imp 11408 89
= 11390 11381
imp 11410 89
all 11411
imp 11412 89
* 11381 5
= 11390 11414
imp 11415 89
all 11416
imp 11417 89
imp 11413 11418
* 1100 818
s 11420
* 11421 1
= 11422 17
imp 11423 89
all 11424
imp 11425 89
= 11422 69
imp 11427 89
all 11428
imp 11429 89
imp 11426 11430
all 11431
spec 364 6791 1387
spec 11432 11294 11433
spec 11419 8953 11434
* 6791 17
= 11436 11294
spec 11407 17 1387
mp 11437 11438 1387
intro 11439
mp 11409 11435 11440
subst 11394 11395 11295 11404 11441
subst 11386 142 1 11387 11442
mp 11332 1387 11443
intro 11444
mp 11327 11379 11445
intro 11446
dne 11447
subst 11293 11295 11299 11325 11448
intro 11449
gen 11450
mp 11285 11288 11451
intro 11452
mp 11275 1387 11453
intro 11454
gen 11455
mp 11176 1387 11456
intro 11457
dne 11458
mp 11259 1387 11459
intro 11460
gen 11461
mp 11179 11244 11462
intro 11463
dne 11464
mp 11172 1387 11465
intro 11466
gen 11467
mp 11099 11157 11468
intro 11469
dne 11470
intro 11471
intro 11472
gen 11473
mp 11114 11153 11474
mp 11102 11106 11475
intro 11476
intro 11477
gen 11478
gen 11479
mp 539 11095 11480
intro 11481
s 163
* 17 11483
+ 11484 5
* 127 11485
s 11486
= 11487 1
* 17 17
* 5 11489
* 1 11490
* 1 17
+ 11492 10175
+ 11491 11493
+ 51 11494
s 448
* 11496 11483
= 1 11497
= 11497 1
+ 51 10175
+ 51 11492
* 11500 11501
+ 51 10153
+ 51 10151
* 11503 11504
= 11505 1
+ 11491 10175
+ 11501 11507
* 5 10156
+ 11509 10153
+ 11504 11510
= 11511 1
+ 11492 11507
+ 51 11513
+ 10151 11510
+ 51 11515
= 11516 231
+ 11509 1
+ 10151 11518
+ 10151 1
+ 11509 11520
= 11519 11521
+ 10176 8
+ 10176 1
+ 5 11524
= 11523 11525
all 11526
spec 34 11492 1387
spec 11527 11491 11528
spec 11522 10175 11529
refl 11514
law 11531
subst 11517 11513 11494 11530 11532
+ 11504 1
+ 51 11520
= 11534 11535
+ 9693 1
= 11537 11000
all 11538
spec 23 51 1387
spec 11539 11492 11540
spec 11536 11507 11541
subst 11512 11514 11495 11533 11542
* 51 11501
* 10175 11501
+ 11544 11545
* 51 11504
* 10153 11504
+ 11547 11548
= 11549 1
+ 11501 11545
+ 11504 11548
= 11552 11534
= 11548 1
+ 10175 11491
+ 10153 1
+ 1 10153
= 11556 11557
spec 15 10175 1387
spec 11558 11491 11559
* 10175 11492
+ 10465 11561
* 10153 51
* 10153 10151
+ 11563 11564
= 11565 1
+ 10175 11561
+ 10153 11564
= 11568 11556
= 11564 1
* 1 11489
* 5 11571
* 5 10155
* 17 11573
= 11574 1
* 64 11489
spec 10474 11489 10475
* 59 11489
* 69 10155
* 1 10155
= 11579 11580
= 70 11492
spec 66 5 1387
spec 11582 1 11583
refl 11578
law 11585
subst 11581 59 64 11584 11586
= 1 11579
* 163 1
* 127 59
= 11589 11590
all 11591
spec 86 5 1387
spec 11592 1 11593
spec 84 11489 11594
subst 11588 11578 11572 11595 11586
subst 11575 11578 11576 11587 11596
subst 11575 11576 11491 11577 11597
* 17 11492
* 5 11599
* 127 10151
* 17 11601
= 11602 70
= 11601 1
* 11492 17
* 10151 1
* 5 353
= 11606 11607
spec 85 17 10019
spec 11608 17 11609
* 70 17
* 163 127
= 11612 10657
= 353 10657
spec 66 17 1387
spec 11614 1 11615
refl 11611
law 11617
subst 11613 70 11492 11616 11618
= 1 11612
spec 10404 1 10405
spec 11591 17 11621
subst 11620 11611 11599 11622 11618
subst 11604 11611 11605 11619 11623
subst 11604 11605 11571 11610 11624
refl 11600
law 11626
subst 11603 11599 11571 11625 11627
* 17 353
= 10492 11629
spec 11592 17 11593
spec 11630 11492 11631
subst 11570 11600 11572 11628 11632
subst 11570 11572 11491 11598 11633
refl 11567
law 11635
subst 11569 11561 11491 11634 11636
+ 1 11564
= 11565 11638
spec 53 10175 1387
refl 11562
law 11641
subst 11639 10465 10175 11640 11642
subst 11566 11567 11555 11637 11643
* 10153 231
+ 11563 10492
= 11645 11646
* 10178 8
* 10178 5
+ 11649 10398
= 11648 11650
all 11651
spec 74 10175 1387
spec 11652 51 11653
spec 11647 11492 11654
subst 11554 11562 11555 11644 11655
subst 11554 11555 11507 11560 11656
refl 11551
law 11658
subst 11553 11545 11507 11657 11659
+ 1 11548
= 11549 11661
= 11547 1
* 51 51
* 51 11492
+ 11664 11665
* 51 10151
+ 11664 11667
= 11668 1
+ 51 11665
+ 51 11667
= 11671 231
spec 56 11492 1387
refl 11670
law 11674
subst 11672 11665 11492 11673 11675
+ 1 11667
= 11668 11677
spec 56 51 1387
refl 11666
law 11680
subst 11678 11664 51 11679 11681
subst 11669 11670 11501 11676 11682
* 51 231
+ 11664 55
= 11684 11685
spec 10969 51 10970
spec 11686 11492 11687
subst 11663 11666 11501 11683 11688
refl 11546
law 11690
subst 11662 11544 11501 11689 11691
subst 11550 11551 11508 11660 11692
* 11503 1
+ 55 10492
= 11694 11695
spec 9697 10175 9698
spec 11696 11501 11697
subst 11506 11546 11508 11693 11698
subst 11506 11508 11495 11543 11699
* 11500 502
* 11503 11483
= 11702 11694
= 11483 1
+ 11492 51
+ 1 10151
= 11520 11706
spec 15 11492 1387
spec 11707 51 11708
s 11492
+ 10151 51
= 1 11711
= 11711 1
+ 11492 0
s 11714
+ 10151 0
s 11716
= 11717 208
add0 11492
law 11719
refl 11715
law 11721
subst 11718 11714 11492 11720 11722
addS 11492 0
law 11724
subst 11713 11715 11710 11723 11725
refl 11705
law 11727
subst 11712 11705 11710 11726 11728
= 11483 208
refl 502
law 11731
subst 11730 70 11492 11616 11732
subst 11704 11710 11705 11729 11733
subst 11704 11705 11501 11709 11734
refl 11701
law 11736
subst 11703 502 11501 11735 11737
* 1 11483
= 11497 11739
= 11496 1
+ 10175 51
spec 11558 51 11559
s 10175
+ 10153 51
= 1 11745
= 11745 1
+ 10175 0
s 11748
+ 10153 0
s 11750
= 11751 208
add0 10175
law 11753
refl 11749
law 11755
subst 11752 11748 10175 11754 11756
addS 10175 0
law 11758
subst 11747 11749 11744 11757 11759
refl 11742
law 11761
subst 11746 11742 11744 11760 11762
= 11496 208
spec 11614 5 11615
refl 507
law 11766
subst 11764 69 10175 11765 11767
subst 11741 11744 11742 11763 11768
subst 11741 11742 11500 11743 11769
refl 508
law 11771
subst 11740 507 11500 11770 11772
subst 11499 11701 11502 11738 11773
subst 11499 11502 11495 11700 11774
subst 11498 508 11495 11775 11772
+ 11494 51
+ 10151 10153
+ 11509 11778
+ 11779 51
= 11780 1
+ 51 11493
+ 11491 11782
+ 11509 231
+ 51 11518
= 11784 11785
* 17 10181
+ 11787 8
+ 11787 1
+ 5 11789
= 11788 11790
all 11791
spec 34 11491 1387
spec 11792 51 11793
spec 11786 11493 11794
+ 11493 51
+ 11491 11796
+ 11778 51
+ 11509 11798
= 11799 11518
= 11798 1
+ 11492 11500
+ 10151 231
= 11803 11535
spec 11527 51 11528
spec 11804 10175 11805
+ 11492 11742
+ 10151 11745
= 11808 11520
refl 11807
law 11810
subst 11809 11742 11500 11743 11811
+ 11778 1
+ 10151 11556
= 11813 11814
+ 10176 5
+ 11816 1
= 11817 11523
all 11818
spec 23 11492 1387
spec 11819 10175 11820
spec 11815 51 11821
subst 11801 11807 11802 11812 11822
subst 11801 11802 11782 11806 11823
refl 11797
law 11825
subst 11800 11796 11782 11824 11826
+ 11779 1
+ 11509 11813
= 11828 11829
+ 11787 5
+ 11831 1
= 11832 11788
all 11833
spec 23 11491 1387
spec 11834 11493 11835
spec 11830 51 11836
subst 11781 11797 11783 11827 11837
subst 11781 11783 11495 11795 11838
s 11494
= 1 11780
+ 11494 0
s 11842
+ 11779 0
s 11844
= 11845 208
add0 11494
law 11847
refl 11843
law 11849
subst 11846 11842 11494 11848 11850
addS 11494 0
law 11852
subst 11781 11843 11840 11851 11853
refl 11777
law 11855
subst 11841 11777 11840 11854 11856
= 11487 208
= 11486 1
* 1 10175
+ 11860 5
+ 1 11861
* 17 11862
* 5 10153
+ 11864 17
+ 5 11865
* 127 11866
= 11867 1
* 17 11861
+ 70 11869
* 127 11865
+ 163 11871
= 11872 1
+ 11492 11869
+ 10151 11871
= 11875 11520
= 11871 1
* 17 11860
+ 11878 69
* 127 11864
+ 11880 448
= 11881 1
+ 11491 69
+ 11509 448
= 11884 11518
refl 11883
law 11886
subst 11885 69 10175 11765 11887
+ 1 448
= 11881 11889
= 11880 1
* 17 10175
* 1 11892
* 5 10857
= 11894 59
= 10857 1
* 10175 17
spec 11630 17 11631
* 69 17
= 10863 10657
refl 11899
law 11901
subst 11900 69 10175 11765 11902
= 1 10863
* 448 1
* 127 70
= 11905 11906
spec 10404 5 10405
spec 11907 17 11908
subst 11904 11899 11892 11909 11902
subst 11896 11899 11897 11903 11910
subst 11896 11897 11490 11898 11911
refl 11893
law 11913
subst 11895 11892 11490 11912 11914
* 11492 10175
spec 11608 10175 11609
* 70 10175
* 163 10153
= 11919 10154
refl 11918
law 11921
subst 11920 70 11492 11616 11922
= 1 11919
spec 11591 10175 11621
subst 11924 11918 11878 11925 11922
subst 11891 11918 11916 11923 11926
subst 11891 11916 11893 11917 11927
subst 11891 11893 11491 11915 11928
refl 11879
law 11930
subst 11890 11878 11491 11929 11931
subst 11882 11883 11507 11888 11932
+ 11864 1
* 127 11934
+ 11880 353
= 11935 11936
spec 10371 11860 10372
spec 11937 5 11938
subst 11877 11879 11507 11933 11939
refl 11874
law 11941
subst 11876 11869 11507 11940 11942
+ 1 11871
= 11872 11944
refl 11870
law 11946
subst 11945 70 11492 11616 11947
subst 11873 11874 11513 11943 11948
spec 10371 1 10372
spec 9543 11861 11950
subst 11868 11870 11513 11949 11951
subst 11868 11513 11494 11530 11952
= 11486 353
= 11485 1
+ 11861 1
+ 11865 5
= 11957 1
+ 11860 13
+ 11864 8
+ 5 11934
= 11960 11961
* 17 10178
+ 11963 8
+ 11963 1
+ 5 11965
= 11964 11966
all 11967
spec 34 11860 1387
spec 11968 1 11969
spec 11962 5 11970
+ 11860 8
+ 11864 18
= 11973 11934
refl 11972
law 11975
subst 11974 8 13 9736 11976
+ 11865 1
+ 11864 25
= 11978 11979
+ 11963 5
+ 11981 1
= 11982 11964
all 11983
spec 23 11860 1387
spec 11984 5 11985
spec 11980 1 11986
subst 11958 11972 11959 11977 11987
subst 11958 11959 11862 11971 11988
= 11485 13
= 11484 1
* 5 11501
* 17 11504
= 11993 1
+ 5 11860
spec 8863 11860 8864
* 5 11492
+ 9527 11997
* 17 10151
+ 9530 11999
= 12000 1
+ 5 11997
+ 17 11999
= 12003 25
= 11999 1
* 64 17
spec 10474 17 10475
* 59 17
* 69 127
= 12009 10657
refl 12008
law 12011
subst 12010 59 64 11584 12012
= 1 12009
spec 84 17 11594
subst 12014 12008 11997 12015 12012
subst 12005 12008 12006 12013 12016
subst 12005 12006 11860 12007 12017
refl 12002
law 12019
subst 12004 11997 11860 12018 12020
+ 1 11999
= 12000 12022
refl 11998
law 12024
subst 12023 9527 5 9553 12025
subst 12001 12002 11995 12021 12026
spec 9560 11492 9561
subst 11994 11998 11995 12027 12028
subst 11994 11995 11861 11996 12029
= 11484 70
refl 503
law 12032
subst 12031 502 11501 11735 12033
subst 11991 11992 11861 12030 12034
refl 504
law 12036
subst 11990 503 11861 12035 12037
subst 11955 11956 11862 11989 12038
refl 505
law 12040
subst 11954 504 11862 12039 12041
subst 11859 11863 11494 11953 12042
refl 506
law 12044
subst 11858 505 11494 12043 12045
subst 11488 11840 11777 11857 12046
subst 11488 11777 11495 11839 12047
subst 11488 11495 508 11776 12048
gen 12049
gen 12050
gen 12051
mp 512 11482 12052
intro 12053
* 5911 5
* 6791 1
s 12056
= 12055 12057
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
= 58 464
imp 12065 89
all 12066
spec 7572 208 1387
spec 335 1 1387
mp 335 12068 12069
= 128 142
imp 12071 89
all 12072
imp 12073 89
imp 730 201
imp 7427 12075
spec 3867 17 3868
spec 12076 127 12077
+ 208 5
= 12079 17
spec 517 5 1387
+ 6 17
= 12082 1
+ 51 13
+ 183 5
= 1 12085
= 12085 1
+ 3665 5
= 12088 1
+ 51 18
= 12090 231
refl 11000
law 12092
subst 12091 8 13 9736 12093
+ 3665 1
+ 51 25
= 12095 12096
spec 11539 5 11540
spec 12097 1 12098
subst 12089 11000 12084 12094 12099
= 12085 13
+ 5 51
spec 8863 51 8864
= 1 3690
= 3690 1
s 3219
= 3698 208
refl 12106
law 12108
subst 12107 3219 5 3224 12109
addS 5 0
law 12111
subst 12105 12106 6 12110 12112
refl 12102
law 12114
subst 12104 12102 6 12113 12115
subst 4643 12102 9693 12103 12116
refl 7
law 12118
subst 12101 6 9693 12117 12119
subst 12087 11537 12084 12100 12120
subst 12086 7 12084 12121 12119
+ 231 5
spec 11539 1 11540
spec 11538 5 12124
= 12082 42
+ 1 51
spec 15 1 1387
spec 14 51 12128
= 1 12102
= 12102 1
+ 1 0
s 12132
= 12106 208
add0 1
law 12135
refl 12133
law 12137
subst 12134 12132 1 12136 12138
addS 1 0
law 12140
subst 12131 12133 208 12139 12141
refl 12127
law 12143
subst 12130 12127 208 12142 12144
subst 3872 12127 231 12129 12145
refl 12079
law 12147
subst 12126 208 231 12146 12148
subst 12083 12123 12084 12125 12149
subst 12083 12084 7 12122 12150
subst 12083 7 17 1387 12151
mp 12080 12081 12152
intro 12153
mp 519 12078 12154
mp 12074 12155 1387
mp 8885 12070 12156
* 7721 5
s 11405
= 12158 12159
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
* 5911 1
* 5910 5910
* 5910 12168
s 12169
= 12167 12170
imp 12171 89
all 12172
= 231 5910
imp 12174 89
all 12175
imp 12176 89
spec 446 480 1387
= 231 663
imp 12179 89
all 12180
imp 12181 89
imp 344 12182
imp 9047 12183
spec 351 183 1387
spec 12184 464 12185
mp 9043 12186 9078
mp 7619 12187 1387
mp 12177 12178 12188
* 658 785
s 12190
* 12191 5
s 11390
= 12192 12193
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
* 656 17
* 656 7720
* 12201 12202
+ 12203 5
* 7721 12204
= 12205 12159
imp 12206 89
all 12207
imp 12208 89
* 398 5910
* 1871 12210
+ 12211 1
spec 12198 12212 1387
* 5911 12212
* 6791 12211
s 12215
= 12214 12216
spec 12207 12211 1387
= 12205 1
* 5911 12211
+ 12220 12167
* 7721 12203
+ 12222 12158
= 12223 1
+ 12220 12170
* 7720 7720
* 7720 12226
s 12227
+ 12222 12228
= 12229 1
* 608 12211
s 12231
+ 12220 12232
* 6729 12203
s 12234
+ 12222 12235
= 12236 1
+ 5911 608
* 12238 12211
s 12239
+ 7721 6729
* 12241 12203
s 12242
* 1 12203
s 12244
= 12243 12245
= 1 6820
= 6820 1
+ 398 183
* 12249 266
s 12250
+ 656 398
* 12252 614
s 12253
= 12254 1
+ 5910 608
s 12256
= 1 12241
+ 7721 1
+ 7720 1
s 12260
= 12259 12261
spec 11 5910 1387
spec 12262 608 12263
refl 12238
law 12265
subst 12258 12238 12257 12264 12266
= 12254 208
* 12252 1
+ 666 403
= 12269 12270
+ 658 5
* 12272 1
+ 8320 59
= 12273 12274
all 12275
spec 80 398 1387
spec 12276 183 12277
spec 12271 266 12278
refl 12251
law 12280
subst 12268 12250 12256 12279 12281
subst 12255 12257 12238 12267 12282
* 1 614
s 12284
= 6820 12285
+ 398 17
s 12287
= 1 12252
addS 398 17
law 12290
refl 12249
law 12292
subst 12289 12249 12288 12291 12293
= 658 208
+ 656 127
= 1 12296
refl 12287
law 12298
subst 12297 12287 142 1387 12299
refl 656
law 12301
subst 12295 142 12287 12300 12302
subst 9705 12288 12249 12294 12303
refl 6791
law 12305
subst 12286 656 12249 12304 12306
subst 12248 12251 12238 12283 12307
subst 12247 6791 12238 12308 12306
refl 12240
law 12310
subst 12246 12238 6791 12309 12311
+ 12220 12231
s 12313
+ 12222 12234
s 12315
= 12316 208
= 1 12242
* 12241 1
* 7721 1
* 6729 1
+ 12320 12321
= 12319 12322
+ 12191 5
* 12324 1
* 12191 1
+ 12326 59
= 12325 12327
all 12328
spec 80 5911 1387
spec 12329 608 12330
spec 12323 12211 12331
refl 12239
law 12333
subst 12318 12239 12313 12332 12334
refl 12314
law 12336
subst 12317 12313 12239 12335 12337
addS 12220 12231
law 12339
subst 12237 12314 12240 12338 12340
subst 12237 12240 12216 12312 12341
+ 12222 208
= 12229 12343
= 1 12234
= 12234 1
* 183 1871
* 266 12210
* 12347 12348
* 614 12202
* 1 12350
= 12351 12227
* 398 12201
= 1 12353
= 12353 1
* 183 5
* 398 12356
* 398 17
* 656 12358
= 12359 666
refl 12357
law 12361
subst 12360 12356 266 1387 12362
+ 11864 10151
+ 10175 12364
+ 5 12365
= 1 12359
= 12359 1
+ 5 10175
* 3667 12369
* 3603 10158
= 12371 1
+ 12369 12364
+ 10158 1
+ 17 11556
= 12374 12375
spec 9433 10175 9434
spec 12376 12364 12377
* 51 12369
* 127 12369
+ 12379 12380
* 51 10158
* 142 10158
+ 12382 12383
= 12384 1
+ 12369 12380
+ 10158 12383
= 12387 12374
= 12383 1
+ 10151 11864
+ 1 10176
= 11524 12391
spec 15 10151 1387
spec 12392 11864 12393
* 127 10175
+ 163 12395
* 142 10153
+ 161 12397
= 12398 1
+ 10151 12395
+ 10176 12397
= 12401 11524
= 12397 1
* 5 448
* 17 10146
= 12405 70
refl 12404
law 12407
subst 12406 448 10153 10562 12408
* 10151 17
* 10176 1
* 17 10022
= 12411 12412
spec 11592 127 11593
spec 12413 17 12414
* 163 17
* 161 127
= 12417 10657
refl 12416
law 12419
subst 12418 163 10151 10898 12420
= 1 12417
* 161 1
* 142 70
= 12423 12424
spec 10873 5 10874
spec 12425 17 12426
subst 12422 12416 12395 12427 12420
subst 12403 12416 12410 12421 12428
subst 12403 12410 12404 12415 12429
subst 12403 12404 11864 12409 12430
refl 12400
law 12432
subst 12402 12395 11864 12431 12433
+ 1 12397
= 12398 12435
refl 12396
law 12437
subst 12436 163 10151 10898 12438
subst 12399 12400 12390 12434 12439
* 142 25
+ 161 10022
= 12441 12442
* 464 8
+ 10024 9690
= 12444 12445
all 12446
spec 74 127 1387
spec 12447 5 12448
spec 12443 10175 12449
subst 12389 12396 12390 12440 12450
subst 12389 12390 12364 12394 12451
refl 12386
law 12453
subst 12388 12380 12364 12452 12454
+ 1 12383
= 12384 12456
= 12382 1
* 51 10175
+ 232 12459
+ 4845 10944
= 12461 1
+ 5 12459
+ 17 10944
= 12464 25
spec 56 10175 1387
refl 12463
law 12467
subst 12465 12459 10175 12466 12468
+ 1 10944
= 12461 12470
refl 12460
law 12472
subst 12471 232 5 10958 12473
subst 12462 12463 12369 12469 12474
spec 10965 10175 10971
subst 12458 12460 12369 12475 12476
refl 12381
law 12478
subst 12457 12379 12369 12477 12479
subst 12385 12386 12373 12455 12480
spec 11066 12369 11067
subst 12372 12381 12373 12481 12482
subst 12372 12373 12366 12378 12483
* 3667 12356
* 3603 12358
= 12486 11064
= 12358 1
* 3665 5
* 3667 17
= 12490 1
+ 232 69
+ 4845 448
= 12493 1
+ 5 69
+ 17 448
= 12496 25
refl 12495
law 12498
subst 12497 69 10175 11765 12499
= 12493 11889
refl 12492
law 12502
subst 12501 232 5 10958 12503
subst 12494 12495 12369 12500 12504
= 11045 11048
spec 9697 17 9698
spec 12506 5 12507
subst 12491 12492 12369 12505 12508
= 12358 11492
refl 12356
law 12511
subst 12510 183 3665 3711 12512
subst 12488 12489 12369 12509 12513
refl 12485
law 12515
subst 12487 12356 12369 12514 12516
* 1 12358
= 12359 12518
subst 12519 398 3667 10534 12362
subst 12368 12485 12370 12517 12520
subst 12368 12370 12366 12484 12521
subst 12367 12357 12366 12522 12362
+ 5 10151
* 3665 12524
+ 17 10176
* 3667 12526
= 12527 1
+ 10175 11864
+ 12524 12529
+ 10153 11963
+ 12526 12531
= 12532 1
+ 10151 12529
+ 5 12534
+ 10176 12531
+ 17 12536
= 12537 25
= 12536 1
+ 10175 12390
+ 10176 11963
+ 10153 12541
= 12542 11556
refl 12540
law 12544
subst 12543 12390 12364 12394 12545
+ 10176 11556
+ 10153 11524
= 12547 12548
+ 10285 8
+ 10285 1
+ 5 12551
= 12550 12552
all 12553
spec 34 10151 1387
spec 12554 10175 12555
spec 12549 11864 12556
subst 12539 12540 12365 12546 12557
refl 12535
law 12559
subst 12538 12534 12365 12558 12560
+ 12526 1
+ 17 11524
= 12562 12563
spec 9433 10151 9434
spec 12564 12529 12565
subst 12533 12535 12366 12561 12566
* 51 12524
* 17 12524
+ 12568 12569
* 51 12526
* 127 12526
+ 12571 12572
= 12573 1
+ 12524 12569
+ 12526 12572
= 12576 12562
= 12572 1
+ 69 11999
* 127 10176
+ 448 12580
= 12581 1
+ 10175 11999
+ 10153 12580
= 12584 11556
= 12580 1
* 10175 127
spec 11630 127 11631
* 448 142
= 12589 10014
refl 12009
law 12591
subst 12590 69 10175 11765 12592
= 1 12589
spec 11907 127 11908
subst 12594 12009 11999 12595 12592
subst 12586 12009 12587 12593 12596
subst 12586 12587 11864 12588 12597
refl 12583
law 12599
subst 12585 11999 11864 12598 12600
+ 1 12580
= 12581 12602
refl 12579
law 12604
subst 12603 69 10175 11765 12605
subst 12582 12583 12529 12601 12606
* 127 25
+ 448 353
= 12608 12609
spec 10371 5 10372
spec 12610 10151 12611
subst 12578 12579 12529 12607 12612
refl 12575
law 12614
subst 12577 12569 12529 12613 12615
+ 1 12572
= 12573 12617
= 12571 1
+ 232 11667
* 51 10176
+ 4845 12621
= 12622 1
+ 5 11667
+ 17 12621
= 12625 25
spec 56 10151 1387
refl 12624
law 12628
subst 12626 11667 10151 12627 12629
+ 1 12621
= 12622 12631
refl 12620
law 12633
subst 12632 232 5 10958 12634
subst 12623 12624 12524 12630 12635
spec 10965 10151 10971
subst 12619 12620 12524 12636 12637
refl 12570
law 12639
subst 12618 12568 12524 12638 12640
subst 12574 12575 12530 12616 12641
spec 12506 12524 12507
subst 12528 12570 12530 12642 12643
subst 12528 12530 12366 12567 12644
* 3665 1871
* 3667 12201
= 12647 11045
= 12201 1
* 3667 5
* 3603 17
= 12651 1
+ 232 163
+ 4845 161
= 12654 1
+ 5 163
+ 17 161
= 12657 25
refl 12656
law 12659
subst 12658 163 10151 10898 12660
+ 1 161
= 12654 12662
refl 12653
law 12664
subst 12663 232 5 10958 12665
subst 12655 12656 12524 12661 12666
spec 11066 5 11067
subst 12652 12653 12524 12667 12668
= 12201 11492
refl 1871
law 12671
subst 12670 398 3667 10534 12672
subst 12649 12650 12524 12669 12673
refl 12646
law 12675
subst 12648 1871 12524 12674 12676
* 1 12201
= 12353 12678
refl 12347
law 12680
subst 12679 183 3665 3711 12681
subst 12355 12646 12525 12677 12682
subst 12355 12525 12366 12645 12683
subst 12355 12366 12357 12523 12684
subst 12355 12357 5910 12363 12685
subst 12354 12347 5910 12686 12681
* 7720 1
= 12688 12227
= 1 12350
= 12350 1
* 266 398
* 12692 5910
* 614 656
* 12694 7720
* 1 7720
= 12695 12696
* 614 1
= 12698 12284
spec 66 266 1387
spec 12699 398 12700
refl 12693
law 12702
subst 12697 12692 5910 12701 12703
= 1 12695
* 12694 1
* 614 666
= 12706 12707
* 785 5
* 12709 1
* 785 59
= 12710 12711
all 12712
spec 86 266 1387
spec 12713 398 12714
spec 12708 5910 12715
subst 12705 12693 12348 12716 12703
subst 12691 12693 12168 12704 12717
refl 12348
law 12719
subst 12690 12348 12168 12718 12720
refl 12169
law 12722
subst 12689 12168 12348 12721 12723
subst 12352 5910 12347 12687 12724
* 12201 1
* 6729 12726
* 12353 12698
= 12727 12728
* 6775 59
* 785 1
* 663 12731
= 12730 12732
all 12733
* 4742 59
* 1024 70
= 12735 12736
all 12737
all 12738
spec 454 183 1387
spec 12739 266 12740
spec 12734 1871 12741
spec 12729 12210 12742
subst 12346 12349 12169 12725 12743
refl 12231
law 12745
subst 12345 12231 12169 12744 12746
refl 12225
law 12748
subst 12344 12169 12231 12747 12749
subst 12230 12233 12216 12342 12750
+ 12222 1
= 12223 12752
refl 12221
law 12754
subst 12753 12167 12170 1387 12755
subst 12224 12225 12216 12751 12756
+ 12203 1
* 7721 12758
+ 12222 12320
= 12759 12760
* 12191 8
+ 12192 12326
= 12762 12763
all 12764
spec 74 5911 1387
spec 12765 12211 12766
spec 12761 1 12767
subst 12219 12221 12216 12757 12768
mp 12217 12218 12769
intro 12770
mp 12209 12213 12771
intro 12772
mp 12200 1387 12773
intro 12774
gen 12775
mp 12173 12189 12776
intro 12777
dne 12778
mp 12166 1387 12779
intro 12780
gen 12781
mp 12067 12157 12782
intro 12783
dne 12784
mp 12064 1387 12785
intro 12786
gen 12787
mp 478 1387 12788
intro 12789
dne 12790
intro 12791
intro 12792
intro 12793
intro 12794
gen 12795
gen 12796
gen 12797
gen 12798
mp 501 12054 12799
intro 12800
* 10146 69
= 12802 1
* 127 83
* 127 69
* 142 12805
= 12806 1
* 127 10473
* 161 163
= 1 12809
spec 12425 70 12426
refl 450
law 12812
subst 12810 450 12808 12811 12813
= 12806 10022
= 12805 1
* 17 163
= 1 12817
= 12817 1
= 12817 70
refl 10473
law 12821
subst 12820 70 11492 11616 12822
subst 12819 11997 11860 12018 12823
subst 12818 10473 11860 12824 12822
* 17 64
= 12395 1
* 1 69
= 12404 59
refl 12828
law 12830
subst 12829 69 10175 11765 12831
* 11492 5
spec 11608 5 11609
* 70 5
= 12416 11492
refl 12835
law 12837
subst 12836 70 11492 11616 12838
= 1 12416
spec 11591 5 11621
subst 12840 12835 12826 12841 12838
subst 12827 12835 12833 12839 12842
subst 12827 12833 12828 12834 12843
subst 12827 12828 11860 12832 12844
= 12805 353
refl 83
law 12847
subst 12846 59 64 11584 12848
subst 12816 12826 11860 12845 12849
subst 12816 11860 10473 12825 12850
refl 12804
law 12852
subst 12815 83 10473 12851 12853
subst 12807 12808 450 12814 12854
spec 10872 59 10875
subst 12803 12804 450 12855 12856
gen 12857
gen 12858
gen 12859
gen 12860
mp 455 12801 12861
intro 12862
spec 437 1 1387
mp 344 12864 1387
* 183 1
* 17 11489
s 12867
= 12866 12868
imp 12869 89
all 12870
imp 12871 89
s 59
* 6 12873
= 12874 441
spec 12870 12873 1387
s 64
* 208 12877
* 1 1
* 1 12879
s 12880
= 12878 12881
subst 1809 5 208 1387 1811
* 6 5
s 12884
* 279 12885
= 12886 1
+ 12879 12880
+ 12879 12888
+ 12879 12889
+ 1 12890
+ 1 12891
+ 1 12892
+ 51 12893
+ 51 12894
* 208 208
* 208 12896
s 12897
* 6 6
* 6 12899
s 12900
= 1 12901
= 12901 1
+ 12894 51
+ 439 440
+ 439 12905
+ 439 12906
+ 5 12907
+ 5 12908
+ 5 12909
+ 51 12910
+ 12911 51
= 12912 1
+ 12893 51
+ 51 12914
+ 12910 51
+ 51 12916
= 12917 231
= 12916 1
+ 51 12892
+ 1 12920
spec 11001 12892 11003
+ 12892 51
+ 1 12923
+ 12909 51
+ 5 12925
= 12926 8
= 12925 1
+ 51 12891
+ 1 12929
spec 11001 12891 11003
+ 12891 51
+ 1 12932
+ 12908 51
+ 5 12934
= 12935 8
= 12934 1
+ 51 12890
+ 1 12938
spec 11001 12890 11003
+ 12890 51
+ 1 12941
+ 12907 51
+ 5 12943
= 12944 8
= 12943 1
+ 51 12889
+ 12879 12947
+ 439 231
+ 439 1
+ 51 12950
= 12949 12951
+ 11489 8
+ 11489 1
+ 5 12954
= 12953 12955
all 12956
spec 34 12879 1387
spec 12957 51 12958
spec 12952 12889 12959
+ 12889 51
+ 12879 12961
+ 12906 51
+ 439 12963
= 12964 12950
= 12963 1
+ 51 12888
+ 12879 12967
spec 12952 12888 12959
+ 12888 51
+ 12879 12970
+ 12905 51
+ 439 12972
= 12973 12950
= 12972 1
+ 51 12880
+ 12879 12976
spec 12952 12880 12959
+ 12880 51
+ 12879 12979
+ 440 51
+ 439 12981
= 12982 12950
+ 440 1
+ 1 440
= 12984 12985
spec 15 12880 1387
spec 12986 51 12987
refl 12980
law 12989
subst 12983 12979 12976 12988 12990
+ 12905 1
+ 439 12984
= 12992 12993
+ 11489 5
+ 12995 1
= 12996 12953
all 12997
spec 23 12879 1387
spec 12998 12880 12999
spec 12994 51 13000
subst 12975 12980 12977 12991 13001
subst 12975 12977 12967 12978 13002
refl 12971
law 13004
subst 12974 12970 12967 13003 13005
+ 12906 1
+ 439 12992
= 13007 13008
spec 12998 12888 12999
spec 13009 51 13010
subst 12966 12971 12968 13006 13011
subst 12966 12968 12947 12969 13012
refl 12962
law 13014
subst 12965 12961 12947 13013 13015
+ 12907 1
+ 439 13007
= 13017 13018
spec 12998 12889 12999
spec 13019 51 13020
subst 12946 12962 12948 13016 13021
subst 12946 12948 12938 12960 13022
refl 12942
law 13024
subst 12945 12941 12938 13023 13025
+ 12908 1
+ 5 13017
= 13027 13028
spec 22 12890 9476
spec 13029 51 13030
subst 12937 12942 12939 13026 13031
subst 12937 12939 12929 12940 13032
refl 12933
law 13034
subst 12936 12932 12929 13033 13035
+ 12909 1
+ 5 13027
= 13037 13038
spec 22 12891 9476
spec 13039 51 13040
subst 12928 12933 12930 13036 13041
subst 12928 12930 12920 12931 13042
refl 12924
law 13044
subst 12927 12923 12920 13043 13045
+ 12910 1
+ 5 13037
= 13047 13048
spec 22 12892 9476
spec 13049 51 13050
subst 12919 12924 12921 13046 13051
subst 12919 12921 12894 12922 13052
refl 12915
law 13054
subst 12918 12914 12894 13053 13055
+ 12911 1
+ 51 13047
= 13057 13058
spec 11539 12893 11540
spec 13059 51 13060
subst 12913 12915 12895 13056 13061
s 12894
= 1 12912
+ 12894 0
s 13065
+ 12911 0
s 13067
= 13068 208
add0 12894
law 13070
refl 13066
law 13072
subst 13069 13065 12894 13071 13073
addS 12894 0
law 13075
subst 12913 13066 13063 13074 13076
refl 12904
law 13078
subst 13064 12904 13063 13077 13079
= 12901 208
= 12900 1
+ 1 12879
+ 1 13083
+ 51 13084
* 231 13085
+ 5 439
+ 5 13087
+ 51 13088
* 9693 13089
= 13090 1
+ 1 12889
+ 13085 13092
+ 5 12906
+ 13089 13094
= 13095 1
+ 13084 13092
+ 51 13097
+ 13088 13094
+ 51 13099
= 13100 231
= 13099 1
+ 13083 13092
+ 1 13103
+ 13087 13094
+ 5 13105
= 13106 8
= 13105 1
+ 12879 13092
+ 1 13109
+ 439 13094
+ 5 13111
= 13112 8
+ 439 8
+ 5 12950
= 13114 13115
spec 12957 1 12958
spec 13116 12889 13117
refl 13110
law 13119
subst 13113 13109 12891 13118 13120
+ 13087 1
= 13122 13115
spec 22 12879 9476
spec 13123 13092 13124
subst 13108 13110 12892 13121 13125
refl 13104
law 13127
subst 13107 13103 12892 13126 13128
+ 13088 1
+ 5 13122
= 13130 13131
spec 22 13083 9476
spec 13132 13092 13133
subst 13102 13104 12893 13129 13134
refl 13098
law 13136
subst 13101 13097 12893 13135 13137
+ 13089 1
+ 51 13130
= 13139 13140
spec 11539 13084 11540
spec 13141 13092 13142
subst 13096 13098 12894 13138 13143
* 51 13085
* 1 13085
+ 13145 13146
* 51 13089
* 5 13089
+ 13148 13149
= 13150 1
+ 13085 13146
+ 13089 13149
= 13153 13139
= 13149 1
* 1 13084
+ 52 13156
* 5 13088
+ 9527 13158
= 13159 1
+ 1 13156
+ 5 13158
= 13162 8
= 13158 1
* 1 13083
+ 12879 13165
* 5 13087
+ 439 13167
= 13168 12950
* 5 8
+ 439 59
= 13170 13171
spec 73 1 9581
spec 13172 12879 13173
refl 13166
law 13175
subst 13169 13165 12888 13174 13176
spec 13172 13083 13173
subst 13164 13166 12889 13177 13178
refl 13161
law 13180
subst 13163 13156 12889 13179 13181
+ 1 13158
= 13159 13183
refl 13157
law 13185
subst 13184 52 1 9589 13186
subst 13160 13161 13092 13182 13187
spec 9596 13084 9597
subst 13155 13157 13092 13188 13189
refl 13152
law 13191
subst 13154 13146 13092 13190 13192
+ 1 13149
= 13150 13194
= 13148 1
* 51 13084
+ 11664 13197
* 51 13088
+ 11664 13199
= 13200 1
+ 51 13197
+ 51 13199
= 13203 231
= 13199 1
* 51 13083
+ 55 13206
* 51 13087
+ 232 13208
= 13209 1
+ 1 13206
+ 5 13208
= 13212 8
= 13208 1
* 51 12879
+ 55 13215
* 51 439
+ 232 13217
= 13218 1
+ 1 13215
+ 5 13217
= 13221 8
spec 56 12879 1387
refl 13220
law 13224
subst 13222 13215 12879 13223 13225
+ 1 13217
= 13218 13227
refl 13216
law 13229
subst 13228 55 1 10081 13230
subst 13219 13220 13083 13226 13231
spec 10969 1 10970
spec 10968 12879 13233
subst 13214 13216 13083 13232 13234
refl 13211
law 13236
subst 13213 13206 13083 13235 13237
+ 1 13208
= 13209 13239
refl 13207
law 13241
subst 13240 55 1 10081 13242
subst 13210 13211 13084 13238 13243
spec 10968 13083 13233
subst 13205 13207 13084 13244 13245
refl 13202
law 13247
subst 13204 13197 13084 13246 13248
+ 1 13199
= 13200 13250
refl 13198
law 13252
subst 13251 11664 51 11679 13253
subst 13201 13202 13085 13249 13254
spec 11686 13084 11687
subst 13196 13198 13085 13255 13256
refl 13147
law 13258
subst 13195 13145 13085 13257 13259
subst 13151 13152 13093 13193 13260
spec 9697 1 9698
spec 9696 13085 13262
subst 13091 13147 13093 13261 13263
subst 13091 13093 12894 13144 13264
* 231 12896
* 9693 12899
= 13267 9694
= 12899 1
* 231 231
* 9693 9693
= 13271 1
+ 231 13083
spec 11538 13083 12124
* 1 231
+ 11684 13275
* 51 9693
* 5 9693
+ 13277 13278
= 13279 1
+ 231 13275
+ 9693 13278
= 13282 11537
= 13278 1
+ 52 12879
+ 9527 439
+ 1 439
= 13286 13287
refl 13285
law 13289
subst 13288 52 1 9589 13290
spec 9596 1 9597
subst 13284 13285 13083 13291 13292
refl 13281
law 13294
subst 13283 13275 13083 13293 13295
+ 1 13278
= 13279 13297
= 13277 1
+ 11664 232
= 13300 1
+ 51 55
+ 51 232
= 13303 231
refl 13302
law 13305
subst 13304 55 1 10081 13306
+ 1 232
= 13300 13308
refl 11685
law 13310
subst 13309 11664 51 11679 13311
subst 13301 13302 231 13307 13312
spec 11686 1 11687
subst 13299 11685 231 13313 13314
refl 13276
law 13316
subst 13298 11684 231 13315 13317
subst 13280 13281 13273 13296 13318
spec 9696 231 13262
subst 13272 13276 13273 13319 13320
subst 13272 13273 13085 13274 13321
* 231 208
* 9693 6
= 13324 9694
refl 13323
law 13326
subst 13325 208 231 12146 13327
* 1 6
= 12899 13329
refl 12896
law 13331
subst 13330 208 231 12146 13332
subst 13269 13323 13270 13328 13333
subst 13269 13270 13085 13322 13334
refl 13266
law 13336
subst 13268 12896 13085 13335 13337
* 1 12899
= 12900 13339
refl 12897
law 13341
subst 13340 208 231 12146 13342
subst 13082 13266 13086 13338 13343
subst 13082 13086 12894 13265 13344
refl 12898
law 13346
subst 13081 12897 12894 13345 13347
subst 12903 13063 12904 13080 13348
subst 12903 12904 12895 13062 13349
subst 12902 12898 12895 13350 13347
+ 51 231
+ 51 13083
* 13352 13353
+ 51 9693
+ 51 13087
* 13355 13356
= 13357 1
+ 1 13092
+ 51 13359
+ 13353 13360
+ 5 13094
+ 51 13362
+ 13356 13363
= 13364 1
+ 13083 13360
+ 51 13366
+ 13087 13363
+ 51 13368
= 13369 231
= 13368 1
+ 12879 13360
+ 1 13372
+ 439 13363
+ 5 13374
= 13375 8
= 13374 1
+ 12879 13359
+ 51 13378
+ 439 13362
+ 51 13380
= 13381 231
= 13380 1
spec 13116 13092 13117
subst 13383 13110 12892 13121 13384
refl 13379
law 13386
subst 13382 13378 12892 13385 13387
spec 12952 13359 12959
subst 13377 13379 12920 13388 13389
refl 13373
law 13391
subst 13376 13372 12920 13390 13392
spec 13123 13360 13124
subst 13371 13373 12921 13393 13394
subst 13371 12921 12894 12922 13395
refl 13367
law 13397
subst 13370 13366 12894 13396 13398
+ 13356 1
+ 51 13122
= 13400 13401
spec 11539 13083 11540
spec 13402 13360 13403
subst 13365 13367 12895 13399 13404
* 51 13353
* 231 13353
+ 13406 13407
* 51 13356
* 9693 13356
+ 13409 13410
= 13411 1
+ 13353 13407
+ 13356 13410
= 13414 13400
= 13410 1
+ 1 12888
+ 13353 13417
+ 5 12905
+ 13356 13419
= 13420 1
+ 13083 13417
+ 51 13422
+ 13087 13419
+ 51 13424
= 13425 231
= 13424 1
+ 12879 13417
+ 1 13428
+ 439 13419
+ 5 13430
= 13431 8
spec 13116 12888 13117
refl 13429
law 13434
subst 13432 13428 13092 13433 13435
spec 13123 13417 13124
subst 13427 13429 13359 13436 13437
refl 13423
law 13439
subst 13426 13422 13359 13438 13440
spec 13402 13417 13403
subst 13421 13423 13360 13441 13442
* 1 13353
+ 13406 13444
* 5 13356
+ 13409 13446
= 13447 1
+ 13353 13444
+ 13356 13446
= 13450 13400
= 13446 1
+ 52 13165
+ 9527 13167
= 13454 1
+ 1 13165
+ 5 13167
= 13457 8
refl 13456
law 13459
subst 13458 13165 12888 13174 13460
+ 1 13167
= 13454 13462
refl 13453
law 13464
subst 13463 52 1 9589 13465
subst 13455 13456 13417 13461 13466
spec 9596 13083 9597
subst 13452 13453 13417 13467 13468
refl 13449
law 13470
subst 13451 13444 13417 13469 13471
+ 1 13446
= 13447 13473
= 13409 1
+ 11664 13206
+ 11664 13208
= 13477 1
+ 51 13206
+ 51 13208
= 13480 231
refl 13479
law 13482
subst 13481 13206 13083 13235 13483
= 13477 13239
refl 13476
law 13486
subst 13485 11664 51 11679 13487
subst 13478 13479 13353 13484 13488
spec 11686 13083 11687
subst 13475 13476 13353 13489 13490
refl 13445
law 13492
subst 13474 13406 13353 13491 13493
subst 13448 13449 13418 13472 13494
spec 9696 13353 13262
subst 13416 13445 13418 13495 13496
subst 13416 13418 13360 13443 13497
refl 13413
law 13499
subst 13415 13407 13360 13498 13500
+ 1 13410
= 13411 13502
refl 13408
law 13504
subst 13503 13406 13353 13491 13505
subst 13412 13413 13361 13501 13506
* 13355 1
+ 55 9694
= 13508 13509
spec 9697 231 9698
spec 13510 13353 13511
subst 13358 13408 13361 13507 13512
subst 13358 13361 12895 13405 13513
* 208 1
s 13515
* 13352 13516
* 13355 12885
= 13518 13508
= 12885 1
+ 13083 51
+ 13087 51
= 13522 1
+ 51 12879
+ 1 13524
spec 11001 12879 11003
+ 12879 51
+ 1 13527
+ 439 51
+ 5 13529
= 13530 8
= 12950 13287
spec 15 12879 1387
spec 13532 51 13533
refl 13528
law 13535
subst 13531 13527 13524 13534 13536
spec 13123 51 13124
subst 13523 13528 13525 13537 13538
subst 13523 13525 13353 13526 13539
s 13083
= 1 13522
+ 13083 0
s 13543
+ 13087 0
s 13545
= 13546 208
add0 13083
law 13548
refl 13544
law 13550
subst 13547 13543 13083 13549 13551
addS 13083 0
law 13553
subst 13523 13544 13541 13552 13554
refl 13521
law 13556
subst 13542 13521 13541 13555 13557
= 12885 208
= 12884 1
* 231 1
* 9693 5
= 13562 1
+ 55 12879
+ 232 439
= 13565 13287
refl 13564
law 13567
subst 13566 55 1 10081 13568
spec 9696 1 13262
subst 13563 13564 13083 13569 13570
= 12884 64
refl 13515
law 13573
subst 13572 208 231 12146 13574
subst 13560 13561 13083 13571 13575
refl 13516
law 13577
subst 13559 13515 13083 13576 13578
subst 13520 13541 13521 13558 13579
subst 13520 13521 13353 13540 13580
refl 13517
law 13582
subst 13519 13516 13353 13581 13583
* 1 12885
= 12886 13585
s 208
= 279 1
+ 231 51
+ 9693 51
= 13590 1
+ 51 12127
+ 51 12102
= 13593 231
refl 13592
law 13595
subst 13594 12127 231 12129 13596
spec 11538 51 12124
subst 13591 13592 13352 13597 13598
s 231
= 1 13590
+ 231 0
s 13602
+ 9693 0
s 13604
= 13605 208
add0 231
law 13607
refl 13603
law 13609
subst 13606 13602 231 13608 13610
addS 231 0
law 13612
subst 13591 13603 13600 13611 13613
refl 13589
law 13615
subst 13601 13589 13600 13614 13616
= 279 208
refl 13587
law 13619
subst 13618 208 231 12146 13620
subst 13588 13600 13589 13617 13621
subst 13588 13589 13352 13599 13622
* 13587 13516
refl 13624
law 13625
subst 13586 13587 13352 13623 13626
subst 12887 13517 13354 13584 13627
subst 12887 13354 12895 13514 13628
subst 12887 12895 12898 13351 13629
subst 12882 208 5 12883 13630
mp 12875 12876 13631
intro 13632
mp 12872 1387 13633
intro 13634
gen 13635
mp 211 12865 13636
intro 13637
dne 13638
intro 13639
gen 13640
mp 447 12863 13641
intro 13642
spec 213 1 1387
imp 344 2257
spec 204 0 1387
spec 13645 1 13646
mp 344 13647 1387
mp 2256 13648 2179
intro 13649
mp 207 13644 13650
intro 13651
gen 13652
mp 438 13643 13653
intro 13654
imp 425 89
all 13656
= 8113 17
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 711 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
* 208 5
spec 415 13668 1387
spec 13667 17 13669
imp 719 89
all 13671
imp 13672 89
spec 13671 1 1387
imp 8120 719
* 481 1
+ 13676 5
= 13677 266
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
imp 5587 13682
imp 13683 89
imp 13684 5596
all 13685
= 418 614
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 256 13691
imp 13692 89
= 614 258
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
imp 256 13698
imp 13699 89
imp 13693 13700
all 13701
all 13702
spec 429 127 1387
spec 13703 17 13704
spec 13686 5 13705
spec 13675 1 13706
mp 425 13707 1387
mp 265 13674 13708
intro 13709
mp 13673 1387 13710
intro 13711
gen 13712
mp 13657 13670 13713
intro 13714
dne 13715
gen 13716
gen 13717
gen 13718
mp 436 13655 13719
intro 13720
mp 424 1387 8259
intro 13722
dne 13723
mp 256 1387 13724
mp 422 1387 1387
intro 13726
intro 13727
mp 424 1387 13728
intro 13729
dne 13730
spec 560 1 1387
= 464 1
= 1 8272
subst 13734 418 142 1387 8283
subst 13733 418 258 8284 13735
mp 259 13732 13736
intro 13737
mp 562 1387 13738
intro 13739
gen 13740
mp 421 13731 13741
intro 13742
dne 13743
mp 262 13725 13744
intro 13745
intro 13746
gen 13747
gen 13748
gen 13749
gen 13750
mp 430 13721 13751
intro 13752
= 404 183
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 402 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
imp 414 13763
all 13764
= 7 183
imp 13766 89
all 13767
imp 13768 89
+ 12866 5
= 13770 0
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
imp 13769 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
ind 414
+ 58 0
= 13782 0
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 335 13787
imp 13788 89
spec 13778 0 1387
mp 335 1387 12069
* 208 0
+ 13792 0
= 13793 0
spec 13784 0 1387
* 6 0
+ 13796 0
= 13797 1
mul0 208
law 13799
add0 13792
law 13801
subst 13798 13792 0 13800 13802
mp 13794 13795 13803
intro 13804
mp 13786 13791 13805
intro 13806
mp 13789 13790 13807
intro 13808
mp 13780 13781 13809
+ 666 5
= 13811 398
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
imp 11161 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
mp 408 1387 1387
intro 13822
intro 13823
mp 410 1387 13824
intro 13825
dne 13826
+ 8320 5
= 13828 656
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
imp 11248 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
= 6 398
imp 13839 89
= 5835 656
imp 13841 89
all 13842
imp 13843 89
+ 666 183
= 13845 398
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 13844 13850
imp 13851 89
spec 13836 6 1387
imp 4643 89
= 926 5
imp 13855 89
all 13856
imp 13857 89
imp 13854 13858
imp 3864 13859
spec 225 6 1387
spec 13860 398 13861
mp 7444 13862 1387
mp 13840 13863 1387
mp 13844 1387 13864
+ 403 6
= 13866 183
spec 13847 1 1387
+ 663 183
= 13869 1
s 404
s 8305
= 13872 208
refl 13871
law 13874
subst 13873 404 17 1387 13875
addS 403 5
law 13877
subst 13870 13871 183 13876 13878
mp 13867 13868 13879
intro 13880
mp 13849 13865 13881
intro 13882
mp 13852 13853 13883
intro 13884
mp 13838 1387 13885
intro 13886
+ 666 0
= 13888 398
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
imp 9047 13893
imp 13894 89
spec 13836 0 1387
spec 335 127 1387
mp 9047 1387 13897
* 398 208
+ 13899 0
= 13900 183
spec 13890 208 1387
+ 8743 0
= 13903 1
+ 403 398
= 8584 1
+ 64 1
+ 64 183
= 13907 13908
= 1 656
= 1 183
subst 13911 6 398 1387 4654
refl 398
law 13913
subst 13910 398 6 13912 13914
+ 58 6
refl 13916
law 13917
subst 13909 6 398 13915 13918
subst 13906 13866 183 13879 13919
mulS 398 1
law 13921
add0 13899
law 13923
subst 13904 13899 13905 13922 13924
subst 13904 13905 183 13920 13925
mp 13901 13902 13926
intro 13927
mp 13892 13898 13928
intro 13929
mp 13895 13896 13930
intro 13931
mp 13838 1387 13932
intro 13933
mp 13840 13887 13934
intro 13935
dne 13936
mp 13838 1387 13937
intro 13938
gen 13939
mp 407 13827 13940
intro 13941
dne 13942
intro 13943
mp 410 1387 8474
intro 13945
dne 13946
mp 402 13944 13947
mp 13821 1387 13948
intro 13949
gen 13950
mp 413 1387 13951
intro 13952
dne 13953
intro 13954
gen 13955
mp 13765 13810 13956
gen 13957
mp 416 13753 13958
intro 13959
= 8 398
imp 13961 89
all 13962
imp 13963 89
imp 13964 383
imp 344 13965
all 13966
imp 13967 387
imp 13968 89
imp 13969 89
imp 344 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
imp 395 13975
all 13976
= 8 0
imp 13978 89
all 13979
imp 13980 89
imp 13981 383
imp 344 13982
all 13983
imp 13984 215
imp 13985 89
imp 13986 89
imp 344 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
ind 395
= 59 183
imp 13994 89
all 13995
imp 13996 89
imp 13981 13997
imp 344 13998
all 13999
imp 117 89
imp 14000 14001
imp 14002 89
imp 14003 89
imp 335 14004
imp 14005 89
spec 13990 208 1387
= 231 0
imp 14008 89
all 14009
imp 14010 89
spec 196 0 1387
spec 1393 0 1396
mp 344 14013 1387
mp 13981 14014 1387
mp 14011 14012 14015
intro 14016
dne 14017
intro 14018
intro 14019
gen 14020
mp 14000 1387 14021
mp 117 14022 3844
intro 14023
mp 14003 13791 14024
intro 14025
mp 14006 14007 14026
intro 14027
mp 13992 13993 14028
= 8 656
imp 14030 89
all 14031
imp 14032 89
imp 14033 383
imp 344 14034
all 14035
imp 730 89
imp 14036 14037
imp 14038 89
imp 14039 89
imp 344 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
* 5 183
= 231 14046
imp 14047 89
all 14048
imp 14049 89
* 17 398
= 59 14051
imp 14052 89
all 14053
imp 14054 89
imp 13964 14055
imp 344 14056
all 14057
= 128 14046
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
imp 14058 14063
imp 14064 89
imp 14065 89
imp 14050 14066
imp 14067 89
spec 14043 13329 1387
= 231 183
imp 14070 89
all 14071
imp 14072 89
spec 351 1 1387
spec 350 6 14074
mp 344 14075 1387
spec 335 5 1387
mp 14073 14076 14077
mp 14050 1387 14078
imp 13911 89
= 70 127
imp 14081 89
all 14082
imp 14083 89
= 70 163
imp 14085 89
all 14086
imp 14087 89
imp 14084 14088
spec 364 1 1387
spec 363 5 14090
spec 14089 183 14091
imp 463 274
imp 344 14093
spec 14094 1 1387
mp 344 14095 1387
spec 366 17 11371
spec 224 183 8840
mp 13964 14098 1387
mp 14080 14099 1387
mp 402 14097 14100
mp 379 14096 14101
mp 383 14092 14102
mp 14055 1387 14103
intro 14104
= 64 14046
spec 14053 5 1387
= 11492 14051
subst 1138 1 183 1387 1901
* 1 398
= 403 14110
spec 66 183 1387
spec 14111 5 14112
subst 14108 183 1 14109 14113
mp 14106 14107 14114
intro 14115
mp 14055 1387 14116
intro 14117
mp 14080 14105 14118
intro 14119
dne 14120
intro 14121
intro 14122
gen 14123
mp 14058 1387 14124
= 8 14046
imp 14126 89
all 14127
imp 14128 89
spec 2244 1 2245
spec 9000 13329 14130
mp 136 14131 1387
spec 374 1 1387
spec 373 6 14133
mp 14073 14134 14077
mp 14129 14132 14135
mp 14062 14125 14136
intro 14137
mp 14065 14079 14138
intro 14139
mp 14068 14069 14140
intro 14141
intro 14142
mp 136 1387 1387
intro 14144
intro 14145
mp 388 1387 14146
intro 14147
dne 14148
mp 136 14143 14149
intro 14150
mp 386 1387 1387
intro 14152
intro 14153
mp 388 1387 14154
intro 14155
dne 14156
mp 386 14151 14157
intro 14158
mp 389 1387 1387
intro 14160
intro 14161
mp 391 1387 14162
intro 14163
dne 14164
mp 389 14159 14165
intro 14166
mp 391 1387 7405
intro 14168
dne 14169
mp 344 14167 14170
intro 14171
mp 392 14172 1387
mp 14045 1387 14173
intro 14174
gen 14175
mp 394 1387 14176
intro 14177
dne 14178
intro 14179
gen 14180
mp 13977 14029 14181
gen 14182
mp 397 13960 14183
intro 14184
+ 9530 1
= 14186 69
imp 14187 89
all 14188
imp 14189 89
= 25 9530
imp 14191 89
all 14192
imp 14193 89
= 128 10358
imp 14195 89
all 14196
imp 14197 89
+ 10358 1
= 14199 5
imp 14200 89
all 14201
imp 14202 89
imp 14203 136
imp 14198 14204
spec 9001 9527 9002
spec 14205 59 14206
= 5 9527
spec 3074 9527 3075
= 1 9530
refl 9527
law 14211
subst 14210 9527 5 9553 14212
mp 14208 14209 14213
mp 14194 14207 14214
= 14199 163
imp 14216 89
all 14217
imp 14218 89
imp 344 14219
imp 11183 14220
= 162 2248
imp 14222 89
all 14223
imp 14224 89
imp 123 14225
imp 3759 14226
all 14227
= 2233 127
imp 14229 89
all 14230
imp 14231 89
* 464 17
+ 14233 1
= 14234 163
imp 14235 89
all 14236
imp 14237 89
imp 123 14238
imp 14232 14239
all 14240
all 14241
spec 172 5 1387
spec 14242 5 14243
spec 14228 51 14244
spec 14221 1 14245
mp 2715 14246 7438
mp 344 14247 1387
mp 14190 14215 14248
intro 14249
gen 14250
gen 14251
mp 375 14185 14252
intro 14253
+ 3690 1
= 14255 12102
imp 14256 89
all 14257
imp 14258 89
= 3631 18
imp 14260 89
all 14261
imp 14262 89
imp 14263 3297
all 14264
spec 181 5 1387
spec 14265 1 14266
spec 179 51 14267
= 184 12102
imp 14269 89
all 14270
imp 14271 89
= 14255 183
imp 14273 89
all 14274
imp 14275 89
+ 3695 1
= 14277 398
imp 14278 89
all 14279
imp 14280 89
= 14277 5
imp 14282 89
all 14283
imp 14284 89
imp 3864 14285
imp 14281 14286
+ 3615 1
= 14288 17
imp 14289 89
all 14290
imp 14291 89
= 14288 5
imp 14293 89
all 14294
imp 14295 89
imp 123 14296
imp 14292 14297
all 14298
spec 140 12102 1387
spec 14299 6 14300
spec 14287 12127 14301
= 12102 6
imp 12105 14285
spec 125 12102 1387
spec 14304 6 14305
subst 13911 6 9693 12117 4654
subst 12105 9693 6 14307 12103
mp 14303 14306 14308
mp 14276 14302 14309
= 7 12102
imp 14311 89
all 14312
imp 14313 89
= 760 183
imp 14315 89
all 14316
imp 14317 89
imp 201 3864
imp 14318 14319
spec 5016 208 5017
spec 14320 12127 14321
mp 188 14322 1387
= 208 12127
spec 3873 12127 3874
subst 12130 12127 231 12129 12144
subst 3872 231 12127 14326 12146
mp 14324 14325 14327
mp 14314 14323 14328
mp 14272 14310 14329
mp 14259 14268 14330
intro 14331
gen 14332
gen 14333
mp 368 14254 14334
intro 14335
= 10022 448
imp 14337 89
all 14338
imp 14339 89
* 127 64
= 14341 69
spec 14338 64 1387
* 142 10175
= 14344 1
* 353 5
* 2248 17
= 14347 11492
refl 14346
law 14349
subst 14348 353 17 1387 14350
= 1 14347
spec 10873 1 10874
spec 10403 5 14353
subst 14352 14346 14341 14354 14350
subst 14345 14346 69 14351 14355
mp 14342 14343 14356
intro 14357
mp 14340 1387 14358
intro 14359
gen 14360
mp 356 1387 14361
intro 14362
dne 14363
intro 14364
gen 14365
gen 14366
gen 14367
mp 365 14336 14368
intro 14369
+ 11664 1
= 14371 69
imp 14372 89
all 14373
imp 14374 89
= 231 11664
imp 14376 89
all 14377
imp 14378 89
= 14371 5
imp 14380 89
all 14381
imp 14382 89
imp 14383 344
imp 14379 14384
spec 1394 11664 1395
spec 14385 59 14386
= 51 11664
spec 1864 11664 1865
= 1 11664
refl 11664
law 14391
subst 14390 11664 51 11679 14392
mp 14388 14389 14393
mp 14379 14387 14394
= 14371 163
imp 14396 89
all 14397
imp 14398 89
imp 344 14399
imp 589 14400
= 9058 2248
imp 14402 89
all 14403
imp 14404 89
imp 123 14405
imp 459 14406
all 14407
spec 9073 5 9074
spec 14408 51 14409
spec 14401 1 14410
mp 340 14411 1387
mp 344 14412 1387
mp 14375 14395 14413
intro 14414
intro 14415
gen 14416
gen 14417
mp 352 14370 14418
intro 14419
imp 112 335
spec 190 0 1387
spec 14421 1 14422
mp 112 14423 2262
gen 14424
mp 336 14420 14425
intro 14426
= 0 239
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
imp 237 14432
imp 14433 89
= 0 289
imp 14435 89
all 14436
imp 14437 89
imp 14438 89
imp 287 14439
imp 14440 89
imp 1723 14441
= 0 303
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
imp 302 14447
imp 14448 89
imp 1778 14449
imp 14450 89
imp 14442 14451
imp 14452 89
imp 7472 14453
imp 250 14454
all 14455
all 14456
imp 14434 89
imp 14457 14458
imp 14459 89
imp 14460 89
imp 14434 14461
imp 14462 89
imp 14463 89
all 14464
imp 14465 89
spec 328 0 1387
* 51 0
s 14468
= 231 14469
imp 14470 89
all 14471
imp 14472 89
* 1 14469
+ 14474 0
= 0 14475
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
imp 14473 14480
imp 14481 89
* 183 0
s 14483
= 7 14484
imp 14485 89
all 14486
imp 14487 89
* 1 14484
+ 14489 5
= 0 14490
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 14488 14495
imp 14496 89
* 281 0
s 14498
= 280 14499
imp 14500 89
all 14501
imp 14502 89
* 1 14499
+ 14504 6
= 0 14505
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 14503 14510
imp 14511 89
imp 882 14512
= 7 14499
imp 14514 89
all 14515
imp 14516 89
+ 14504 5
= 0 14518
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
imp 14517 14523
imp 14524 89
imp 883 14525
imp 14526 89
imp 14513 14527
imp 14528 89
imp 14497 14529
imp 250 14530
all 14531
all 14532
imp 14482 89
imp 14533 14534
imp 14535 89
imp 14536 89
imp 14482 14537
imp 14538 89
spec 14464 0 1387
+ 51 0
= 14541 14469
spec 14471 0 1387
= 14541 1
= 1 14469
= 14469 208
mul0 51
law 14547
refl 14469
law 14549
subst 14546 14468 0 14548 14550
subst 14545 14469 51 14551 14550
add0 51
law 14553
subst 14544 51 14469 14552 14554
mp 14542 14543 14555
intro 14556
mp 14473 1387 14557
* 0 14469
+ 14559 0
= 0 14560
spec 14477 0 1387
= 1 14560
= 14560 1
+ 0 0
add0 0
law 14566
= 14560 12132
= 14559 1
* 0 51
spec 49 51 1387
= 14559 48
refl 14559
law 14573
subst 14572 14469 51 14551 14574
subst 14569 14570 0 14571 14575
refl 14560
law 14577
subst 14568 14559 0 14576 14578
subst 14564 14565 0 14567 14579
subst 14563 14560 0 14580 14578
mp 14561 14562 14581
intro 14582
mp 14479 14558 14583
intro 14584
mp 14482 1387 14585
mp 14533 1387 7500
mp 14482 14587 14585
intro 14588
mp 14536 14586 14589
intro 14590
mp 14539 14540 14591
intro 14592
mp 14466 14467 14593
intro 14594
gen 14595
mp 331 14427 14596
intro 14597
spec 5016 1 5017
spec 3866 5 14599
spec 6185 1 6186
mp 123 14601 1387
mp 202 14602 1387
mp 201 14600 14603
mp 219 14604 1387
mp 7481 7482 14605
intro 14606
dne 14607
intro 14608
intro 14609
gen 14610
gen 14611
mp 230 14598 14612
intro 14613
mp 207 13644 1387
= 657 127
imp 14616 89
all 14617
imp 14618 89
spec 14617 1 1387
+ 656 5
= 14621 1
= 1 148
refl 150
law 14624
subst 14623 150 17 1387 14625
subst 4524 17 150 14626 4533
= 14621 143
+ 51 3691
+ 127 208
+ 142 6
= 1 14631
= 14631 1
+ 142 9693
= 14634 1
+ 51 3630
= 14636 231
spec 3925 1 3926
refl 3606
law 14639
subst 14637 128 3691 14638 14640
spec 3933 1 3939
subst 14635 3606 14629 14641 14642
= 14631 143
refl 14630
law 14645
subst 14644 208 231 12146 14646
subst 14633 3605 14629 14643 14647
subst 14632 14630 14629 14648 14646
+ 3667 1
+ 3603 5
= 14651 1
+ 3603 1
= 14653 3932
spec 11539 127 11540
spec 14654 1 14655
subst 14652 3606 14629 14641 14656
= 14621 13
refl 760
law 14659
subst 14658 398 3667 10534 14660
subst 14622 14650 14629 14657 14661
subst 14622 14629 14630 14649 14662
subst 14628 208 5 12883 14663
subst 14622 150 17 14627 14664
mp 3857 14620 14665
intro 14666
mp 14619 1387 14667
intro 14668
gen 14669
mp 211 14615 14670
intro 14671
dne 14672
mp 3860 1387 14673
intro 14674
= 127 128
= 1 3699
refl 3063
law 14678
subst 14677 3063 17 3214 14679
subst 14676 0 1 2179 14680
subst 4731 25 5 1387 14681
mp 37 1387 14682
intro 14683
dne 14684
mp 3860 1387 14685
intro 14686
mp 207 14675 14687
intro 14688
dne 14689
mp 3860 1387 14690
intro 14691
gen 14692
mp 122 1387 14693
intro 14694
dne 14695
intro 14696
intro 14697
gen 14698
gen 14699
mp 226 14614 14700
intro 14701
imp 201 89
= 8 183
imp 14704 89
all 14705
imp 14706 89
imp 14703 14707
all 14708
imp 221 14709
all 14710
imp 112 89
imp 14712 13981
all 14713
ind 221
mp 112 1387 2262
intro 14716
dne 14717
intro 14718
gen 14719
mp 14714 14715 14720
= 25 398
imp 14722 89
all 14723
imp 14724 89
spec 189 17 3905
imp 14037 463
spec 14727 1 1387
= 657 6
imp 14729 89
all 14730
imp 14731 89
imp 730 14732
spec 190 17 1387
spec 14733 1 14734
mp 136 14735 1387
subst 5013 208 5 12883 14736
mp 3860 1387 14737
intro 14738
mp 387 14728 14739
mp 379 14726 14740
subst 14033 208 5 12883 14741
mp 14725 1387 14742
intro 14743
gen 14744
mp 211 14615 14745
intro 14746
dne 14747
mp 14707 1387 14748
intro 14749
spec 112 6 1387
subst 13964 0 1 2179 14751
mp 14707 1387 14752
intro 14753
mp 207 14750 14754
intro 14755
dne 14756
intro 14757
gen 14758
intro 14759
gen 14760
mp 14711 14721 14761
mp 222 14702 14762
intro 14763
= 208 0
imp 14765 89
= 6 208
imp 14767 89
all 14768
imp 14769 89
imp 14766 14770
imp 213 14771
all 14772
= 0 0
imp 14774 89
= 0 208
imp 14776 89
all 14777
imp 14778 89
imp 14775 14779
ind 213
mp 14774 1387 2265
intro 14782
dne 14783
intro 14784
mp 14780 14781 14785
spec 14768 1 1387
mp 3871 14787 3877
intro 14788
intro 14789
intro 14790
gen 14791
mp 14773 14786 14792
mp 214 14764 14793
intro 14794
mp 201 14600 1387
spec 124 5 2722
subst 1809 5 1 1387 1811
mp 1138 14797 14798
mp 219 14796 14799
mp 7481 7482 14800
intro 14801
intro 14802
gen 14803
gen 14804
mp 205 14795 14805
intro 14806
nz 1
law 14808
+ 5 208
= 14810 3219
+ 1 6
= 14812 12132
= 6 0
imp 14813 14814
+ 1 183
= 14816 13
= 183 5
imp 14817 14818
all 14819
spec 46 208 1387
spec 14820 0 14821
spec 14815 5 14822
+ 17 6
= 14824 1
subst 12087 5 3219 3227 1387
+ 17 9693
= 14827 1
+ 17 231
= 14829 12096
spec 9778 51 9779
spec 14830 1 14831
subst 14828 11000 12084 12094 14832
= 14824 25
refl 14810
law 14835
subst 14834 208 231 12146 14836
subst 14825 10999 12084 14833 14837
subst 14825 12084 7 12122 14838
subst 14825 7 3219 14826 14839
mp 14811 14823 14840
mp 14765 14809 14841
mp 89 1387 14842
intro 14843
gen 14844
mp 194 1387 14845
intro 14846
dne 14847
intro 14848
gen 14849
mp 197 14807 14850
intro 14851
spec 14316 1 1387
+ 398 5
= 14854 208
= 1 150
refl 25
law 14857
subst 14856 25 5 1387 14858
subst 1809 5 25 14859 1811
= 14854 1
+ 51 42
s 25
s 150
= 1 14864
= 14864 1
+ 42 51
+ 5 127
+ 14868 51
= 14869 1
+ 1 3665
spec 11001 17 11003
+ 1 3690
+ 5 3695
= 14874 8
refl 14873
law 14876
subst 14875 3690 3665 3694 14877
+ 14868 1
= 14879 9776
spec 22 17 9476
spec 14880 51 14881
subst 14870 14873 14871 14878 14882
subst 14870 14871 14862 14872 14883
s 42
= 1 14869
+ 42 0
s 14887
+ 14868 0
s 14889
= 14890 208
add0 42
law 14892
refl 14888
law 14894
subst 14891 14887 42 14893 14895
addS 42 0
law 14897
subst 14870 14888 14885 14896 14898
refl 14867
law 14900
subst 14886 14867 14885 14899 14901
= 14864 208
spec 3692 1 3693
refl 14863
law 14905
subst 14903 25 42 14904 14906
subst 14866 14885 14867 14902 14907
subst 14866 14867 14862 14884 14908
subst 14865 14863 14862 14909 14906
+ 3667 5
= 14911 1
+ 51 150
= 14913 231
refl 12096
law 14915
subst 14914 25 42 14904 14916
= 14650 3606
spec 11539 17 11540
spec 14918 1 14919
subst 14912 12096 14862 14917 14920
= 14854 13
refl 184
law 14923
subst 14922 183 3665 3711 14924
subst 14861 12095 14862 14921 14925
subst 14861 14862 14863 14910 14926
subst 14855 25 5 14860 14927
mp 185 14853 14928
intro 14929
mp 14318 1387 14930
intro 14931
gen 14932
mp 122 1387 14933
intro 14934
dne 14935
intro 14936
gen 14937
gen 14938
mp 191 14852 14939
intro 14940
spec 145 1 1387
+ 128 5
= 14943 18
= 3631 128
= 3630 127
imp 14945 14946
= 6944 8
= 2458 5
imp 14948 14949
all 14950
spec 40 128 1387
spec 14951 17 14952
spec 14947 5 14953
+ 3630 17
= 14955 1
+ 1 14868
+ 148 5
= 1 14958
= 14958 1
+ 3593 5
= 14961 1
+ 5 3691
spec 32 127 9794
+ 17 3630
= 14965 25
refl 9776
law 14967
subst 14966 128 3691 14638 14968
+ 3593 1
+ 17 143
= 14970 14971
spec 9433 127 9434
spec 14972 1 14973
subst 14962 9776 14963 14969 14974
subst 14962 14963 14957 14964 14975
= 14958 13
spec 3925 5 3926
refl 174
law 14979
subst 14977 150 14868 14978 14980
subst 14960 14879 14957 14976 14981
subst 14959 174 14957 14982 14980
+ 3691 5
+ 5 142
+ 14985 17
= 14986 1
+ 1 150
+ 5 148
= 14989 8
refl 14988
law 14991
subst 14990 150 14868 14978 14992
+ 14985 1
= 14994 3609
spec 22 127 9476
spec 14995 5 14996
subst 14987 14988 14957 14993 14997
= 14955 42
refl 14943
law 15000
subst 14999 128 3691 14638 15001
subst 14956 14984 14957 14998 15002
subst 14956 14957 174 14983 15003
subst 14956 174 18 1387 15004
mp 14944 14954 15005
mp 129 14942 15006
intro 15007
mp 147 1387 15008
intro 15009
gen 15010
mp 177 1387 15011
intro 15012
dne 15013
intro 15014
gen 15015
gen 15016
gen 15017
mp 182 14941 15018
intro 15019
* 464 127
+ 15021 1
= 15022 161
imp 15023 89
all 15024
imp 15025 89
* 266 142
+ 15027 1
= 15028 15021
imp 15029 89
all 15030
imp 15031 89
+ 10151 10022
+ 15021 15033
= 15034 161
spec 15030 15033 1387
+ 10176 64
+ 15027 15037
= 15038 10657
= 1 3774
refl 571
law 15041
subst 15040 571 142 1387 15042
subst 8274 142 571 15043 8276
* 3774 5
+ 10176 15045
+ 15027 15046
* 3774 1
= 15047 15048
= 1 3630
refl 128
law 15051
subst 15050 128 17 1387 15052
subst 4524 17 128 15053 4533
= 15047 1
+ 10151 10285
+ 9357 15056
+ 64 15057
* 571 128
* 3774 3630
= 1 15060
= 15060 1
+ 5 464
* 15063 3691
+ 17 266
* 15065 14985
= 15066 1
+ 64 10151
+ 9357 10285
+ 15068 15069
+ 10175 10176
* 142 266
+ 9376 15072
+ 15071 15073
= 15074 1
+ 10151 15069
+ 64 15076
+ 10176 15073
+ 10175 15078
= 15079 10194
+ 10176 9403
+ 9376 11524
= 15081 15082
spec 12554 9357 12555
spec 15083 10285 15084
refl 15077
law 15086
subst 15080 15076 15057 15085 15087
+ 15071 1
+ 10175 11524
= 15089 15090
spec 10305 10151 10306
spec 15091 15069 15092
subst 15075 15077 15058 15088 15093
* 5 3691
* 464 3691
+ 15095 15096
* 17 14985
* 266 14985
+ 15098 15099
= 15100 1
+ 15068 15096
+ 15071 15099
= 15103 15089
= 15099 1
+ 9690 15021
+ 9995 15027
= 15107 1
+ 9357 15021
+ 9376 15027
= 15110 9403
spec 10002 127 10003
refl 15109
law 15113
subst 15111 15021 10285 15112 15114
+ 1 15027
= 15107 15116
refl 15106
law 15118
subst 15117 9690 9357 10004 15119
subst 15108 15109 15069 15115 15120
* 266 8
+ 9995 10001
= 15122 15123
* 614 8
* 614 5
+ 15126 12698
= 15125 15127
all 15128
spec 74 464 1387
spec 15129 1 15130
spec 15124 127 15131
subst 15105 15106 15069 15121 15132
refl 15102
law 15134
subst 15104 15096 15069 15133 15135
+ 1 15099
= 15100 15137
= 15098 1
+ 59 10151
+ 69 10176
= 15141 12391
refl 15140
law 15143
subst 15142 59 64 11584 15144
spec 9544 1 9545
spec 72 127 15146
subst 15139 15140 15068 15145 15147
refl 15097
law 15149
subst 15138 15095 15068 15148 15150
subst 15101 15102 15070 15136 15151
* 15065 1
+ 70 10001
= 15153 15154
* 150 1
+ 353 59
= 15156 15157
all 15158
spec 80 5 1387
spec 15159 464 15160
spec 15155 3691 15161
subst 15067 15097 15070 15152 15162
subst 15067 15070 15058 15094 15163
* 15063 128
* 15065 3630
= 15166 15153
refl 15165
law 15168
subst 15167 128 3691 14638 15169
* 1 3630
= 15060 15171
spec 9637 5 9638
refl 15059
law 15174
subst 15172 571 15063 15173 15175
subst 15062 15165 15064 15170 15176
subst 15062 15064 15058 15164 15177
subst 15061 15059 15058 15178 15175
+ 9357 10151
+ 64 15180
+ 10285 15181
+ 9376 10176
+ 10175 15183
+ 15072 15184
= 15185 1
+ 10285 15180
+ 64 15187
+ 15072 15183
+ 10175 15189
= 15190 10194
= 15189 1
+ 10285 10151
+ 9357 15193
+ 15072 10176
+ 9376 15195
= 15196 9403
+ 15072 1
+ 1 15072
= 15198 15199
spec 15 10285 1387
spec 15200 10151 15201
refl 15194
law 15203
subst 15197 15193 15056 15202 15204
+ 15072 9403
+ 9376 15198
= 15206 15207
* 464 614
+ 15209 8
+ 15209 1
+ 5 15211
= 15210 15212
all 15213
spec 34 10285 1387
spec 15214 9357 15215
spec 15208 10151 15216
subst 15192 15194 15057 15205 15217
refl 15188
law 15219
subst 15191 15187 15057 15218 15220
+ 15072 10194
+ 10175 15198
= 15222 15223
spec 15214 64 15215
spec 15224 15180 15225
subst 15186 15188 15058 15221 15226
* 571 1
+ 10151 15228
+ 10285 15229
+ 15072 15046
= 15231 15198
= 15046 1
+ 64 9357
+ 10151 15234
+ 10175 9376
+ 10176 15236
= 15237 1
+ 10151 9357
+ 64 15239
+ 10176 9376
+ 10175 15241
= 15242 10194
spec 12392 9357 12393
refl 15240
law 15245
subst 15243 15239 15180 15244 15246
+ 10176 10194
= 15248 15090
spec 12554 64 12555
spec 15249 9357 15250
subst 15238 15240 15181 15247 15251
= 15046 11524
= 15045 1
* 15063 1
* 15065 5
= 15256 1
+ 59 9690
+ 69 9995
= 15259 1
+ 64 9690
+ 10175 9995
= 15262 10194
refl 15261
law 15264
subst 15263 9690 9357 10004 15265
= 15259 10008
refl 15258
law 15268
subst 15267 59 64 11584 15269
subst 15260 15261 15234 15266 15270
spec 15155 1 15161
subst 15257 15258 15234 15271 15272
= 15045 64
refl 15228
law 15275
subst 15274 571 15063 15173 15276
subst 15254 15255 15234 15273 15277
refl 15229
law 15279
subst 15253 15228 15234 15278 15280
subst 15233 15235 15181 15252 15281
refl 15230
law 15283
subst 15232 15229 15181 15282 15284
+ 1 15046
= 15047 15286
+ 15021 15229
refl 15288
law 15289
subst 15287 15021 10285 15112 15290
subst 15055 15230 15182 15285 15291
subst 15055 15182 15058 15227 15292
subst 15055 15058 15059 15179 15293
subst 15049 128 17 15054 15294
subst 15039 571 142 15044 15295
mp 15035 15036 15296
intro 15297
mp 15032 1387 15298
intro 15299
gen 15300
mp 131 1387 15301
intro 15302
dne 15303
mp 15026 1387 15304
intro 15305
gen 15306
mp 146 1387 15307
intro 15308
dne 15309
intro 15310
intro 15311
gen 15312
gen 15313
gen 15314
gen 15315
mp 173 15020 15316
intro 15317
+ 3595 1
= 15319 148
imp 15320 89
all 15321
imp 15322 89
+ 1171 1
= 15324 3595
imp 15325 89
all 15326
imp 15327 89
+ 3595 8
= 15329 148
spec 15326 8 1387
+ 1171 18
= 15332 3691
= 15332 3775
= 15332 1
+ 5 3600
+ 1 15336
+ 571 128
+ 3774 3630
= 1 15339
= 15339 1
+ 15063 3691
+ 15065 14985
= 15343 1
+ 1 3600
+ 5 15345
spec 32 3600 9794
+ 464 3691
+ 5 15348
+ 266 14985
+ 17 15350
= 15351 25
= 15350 1
+ 1 3595
+ 5 1171
= 15355 8
spec 9637 127 9638
refl 15354
law 15358
subst 15356 3595 3600 15357 15359
+ 614 8
+ 5 3784
= 15361 15362
all 15363
spec 34 464 1387
spec 15364 1 15365
spec 3682 127 15366
subst 15353 15354 15345 15360 15367
refl 15349
law 15369
subst 15352 15348 15345 15368 15370
+ 15065 1
+ 17 3680
= 15372 15373
spec 9433 464 9434
spec 15374 3691 15375
subst 15344 15349 15346 15371 15376
subst 15344 15346 15337 15347 15377
+ 15063 128
+ 15065 3630
= 15380 15372
refl 15379
law 15382
subst 15381 128 3691 14638 15383
+ 1 3630
= 15339 15385
refl 15338
law 15387
subst 15386 571 15063 15173 15388
subst 15341 15379 15342 15384 15389
subst 15341 15342 15337 15378 15390
subst 15340 15338 15337 15391 15388
+ 3600 13
+ 142 266
+ 15394 9485
= 15395 1
+ 1 15063
+ 127 15397
+ 5 15065
+ 142 15399
= 15400 1
+ 127 15063
+ 1 15402
+ 142 15065
+ 5 15404
= 15405 8
+ 142 25
= 15407 14971
spec 3937 5 3938
spec 15408 464 15409
refl 15403
law 15411
subst 15406 15402 15336 15410 15412
spec 3610 15063 9938
subst 15401 15403 15337 15413 15414
+ 464 13
+ 127 15416
+ 266 9485
+ 142 15418
= 15419 143
= 15418 1
+ 1 571
+ 5 3774
= 15423 8
refl 15422
law 15425
subst 15424 571 15063 15173 15426
spec 3682 5 15366
subst 15421 15422 15397 15427 15428
refl 15417
law 15430
subst 15420 15416 15397 15429 15431
+ 15394 1
+ 142 3680
= 15433 15434
+ 571 1
= 15436 3934
all 15437
spec 23 127 1387
spec 15438 464 15439
spec 15435 13 15440
subst 15396 15417 15398 15432 15441
subst 15396 15398 15337 15415 15442
+ 3600 8
+ 15394 18
= 15445 15433
refl 15444
law 15447
subst 15446 8 13 9736 15448
+ 1 18
= 15332 15450
refl 15329
law 15452
subst 15451 3595 3600 15357 15453
subst 15335 15444 15393 15449 15454
subst 15335 15393 15337 15443 15455
subst 15335 15337 15338 15392 15456
subst 15334 128 17 15054 15457
subst 15333 571 142 15044 15458
mp 15330 15331 15459
intro 15460
mp 15328 1387 15461
intro 15462
gen 15463
mp 131 1387 15464
intro 15465
dne 15466
mp 15323 1387 15467
intro 15468
gen 15469
mp 146 1387 15470
intro 15471
dne 15472
intro 15473
intro 15474
gen 15475
gen 15476
gen 15477
gen 15478
mp 160 15318 15479
intro 15480
= 3608 17
spec 14230 8 1387
+ 464 18
= 15484 1
= 15484 13
= 1 2458
subst 15487 3630 127 1387 7073
refl 127
law 15489
subst 11326 127 3630 15488 15490
+ 1 14985
+ 2458 5
= 1 15493
= 15493 1
+ 7241 5
= 15496 1
+ 5 3924
spec 32 142 9794
+ 17 571
= 15500 25
spec 3621 1 3622
refl 3609
law 15503
subst 15501 143 3924 15502 15504
+ 7241 1
+ 17 2233
= 15506 15507
spec 9433 142 9434
spec 15508 1 15509
subst 15497 3609 15498 15505 15510
subst 15497 15498 15492 15499 15511
= 15493 13
spec 3621 5 3622
refl 3631
law 15515
subst 15513 3630 14985 15514 15516
subst 15495 14994 15492 15512 15517
subst 15494 3631 15492 15518 15516
+ 142 13
+ 464 9485
= 15521 1
+ 5 2458
= 15523 8
refl 15385
law 15525
subst 15524 3630 14985 15514 15526
spec 3683 1 3684
spec 3936 5 15528
subst 15522 15385 15492 15527 15529
= 15484 2233
refl 3608
law 15532
subst 15531 8 13 9736 15533
subst 15485 15520 15492 15530 15534
subst 15485 15492 3631 15519 15535
subst 15486 3630 127 15491 15536
subst 15485 128 17 15054 15537
mp 15482 15483 15538
intro 15539
mp 14232 1387 15540
intro 15541
gen 15542
mp 131 1387 15543
intro 15544
dne 15545
mp 3297 1387 15546
intro 15547
gen 15548
mp 131 1387 15549
intro 15550
dne 15551
intro 15552
intro 15553
gen 15554
gen 15555
gen 15556
mp 141 15481 15557
intro 15558
= 3219 1
spec 121 0 1387
= 3063 1
subst 15562 5 1 1387 3224
mp 15560 15561 15563
intro 15564
intro 15565
gen 15566
gen 15567
mp 126 15559 15568
intro 15569
= 12127 208
spec 115 51 1387
subst 1136 208 231 12146 3877
subst 12131 231 208 15573 12129
mp 15571 15572 15574
intro 15575
gen 15576
mp 118 15570 15577
intro 15578
spec 110 1 1387
spec 3 1 1387
mp 3 15580 15581
intro 15582
gen 15583
mp 113 15579 15584
intro 15585
= 12132 1
spec 105 0 1387
mp 15587 15588 12136
intro 15589
gen 15590
mp 108 15586 15591
intro 15592
* 1 0
= 15594 0
spec 100 0 1387
mul0 1
law 15597
mp 15595 15596 15598
intro 15599
gen 15600
mp 103 15593 15601
intro 15602
spec 95 1 1387
mp 56 15604 10081
intro 15605
gen 15606
mp 98 15603 15607
intro 15608
spec 90 51 1387
mp 53 15610 9589
intro 15611
gen 15612
mp 93 15609 15613
intro 15614
* 69 208
* 5 208
* 17 15617
= 15616 15618
imp 84 15619
all 15620
* 59 0
* 5 15594
= 15622 15623
ind 84
* 69 0
= 15626 1
* 5 0
= 2279 70
= 1 15628
refl 15594
law 15631
subst 15630 15594 0 15598 15632
refl 15628
law 15634
subst 15629 0 15594 15633 15635
= 1 2279
mul0 5
law 15638
subst 15637 15628 0 15639 15635
subst 2256 15628 15623 15636 15640
mul0 59
law 15642
subst 15627 0 15623 15641 15643
mp 15624 15625 15644
* 448 6
= 15646 1
+ 82 69
* 448 5
+ 15649 448
= 15650 1
+ 83 69
+ 12805 448
= 15653 1
+ 59 5
* 17 15655
+ 69 17
* 127 15657
= 15658 353
* 17 6
= 1 15660
mulS 5 1
law 15662
refl 15617
law 15664
subst 15661 15617 15655 15663 15665
refl 15656
law 15667
subst 15659 15655 15617 15666 15668
= 1 15658
+ 69 1
* 127 15671
+ 12805 353
= 15672 15673
spec 10371 59 10372
spec 15674 5 15675
subst 15670 15656 15652 15676 15668
subst 15654 15656 15618 15669 15677
= 15650 11889
refl 15648
law 15680
subst 15679 82 83 1387 15681
subst 15651 15652 15618 15678 15682
mulS 69 1
law 15684
subst 15647 15648 15618 15683 15685
intro 15686
gen 15687
mp 15621 15645 15688
gen 15689
gen 15690
mp 87 15615 15691
intro 15692
* 1200 5
= 15694 1
* 1 18
* 5 1200
= 15697 1
+ 11492 64
+ 10151 10175
= 15700 1
+ 70 64
+ 163 10175
= 15703 2214
spec 66 1 1387
spec 65 5 15705
refl 15702
law 15707
subst 15704 64 59 15706 15708
+ 1 10175
= 15700 15710
spec 65 17 15705
refl 15699
law 15713
subst 15711 11492 70 15712 15714
subst 15701 15702 77 15709 15715
* 5 128
+ 10151 59
= 15717 15718
spec 73 17 9581
spec 15719 5 15720
subst 15698 15699 77 15716 15721
* 1200 1
* 1 1200
= 15723 15724
spec 66 18 1387
spec 15725 1 15726
subst 15695 15696 77 15722 15727
gen 15728
gen 15729
gen 15730
mp 81 15693 15731
intro 15732
* 17 14810
* 17 208
+ 69 15735
= 15734 15736
imp 72 15737
all 15738
* 5 12132
+ 59 15628
= 15740 15741
ind 72
* 17 3219
= 15744 1
= 69 1
+ 59 0
+ 69 0
= 15748 15671
refl 15747
law 15750
subst 15749 0 15628 15640 15751
= 1 15748
add0 59
law 15754
subst 15753 15747 59 15755 15751
subst 15746 15747 15741 15752 15756
= 15744 70
refl 15740
law 15759
subst 15758 12132 1 12136 15760
subst 15745 59 15741 15757 15761
mp 15742 15743 15762
* 127 14824
= 15764 1
* 17 9
s 18
* 127 15767
= 15768 1
+ 68 17
* 127 18
+ 15771 127
= 15772 1
+ 71 17
+ 448 163
+ 15775 127
= 15776 1
+ 70 17
+ 69 15778
+ 163 127
+ 448 15780
+ 448 1
= 15781 15782
* 127 6
= 1 15784
mulS 17 1
law 15786
refl 15735
law 15788
subst 15785 15735 15778 15787 15789
refl 15779
law 15791
subst 15783 15778 15735 15790 15792
+ 15775 1
+ 448 2214
= 15794 15795
+ 10146 5
+ 15797 1
+ 10146 8
= 15798 15799
all 15800
spec 23 69 1387
spec 15801 70 15802
spec 15796 17 15803
subst 15777 15779 15736 15793 15804
= 15772 3691
refl 15770
law 15807
subst 15806 68 71 1387 15808
subst 15773 15774 15736 15805 15809
mulS 17 8
law 15811
subst 15769 15770 15736 15810 15812
= 15764 353
addS 5 1
law 15815
refl 15734
law 15817
subst 15814 14810 9 15816 15818
subst 15765 15766 15736 15813 15819
intro 15820
gen 15821
mp 15739 15763 15822
gen 15823
gen 15824
mp 75 15733 15825
intro 15826
= 15617 13668
imp 65 15828
all 15829
= 15594 48
ind 65
= 15628 1
subst 2199 48 0 2197 2201
subst 15833 0 48 15834 15598
mp 15831 15832 15835
= 15660 1
= 15657 1
+ 64 5
* 6 17
= 1 15840
spec 62 1 1387
spec 61 5 15842
refl 13668
law 15844
subst 15841 13668 15839 15843 15845
= 15657 42
refl 15655
law 15848
subst 15847 59 64 1387 15849
subst 15838 15839 13668 15846 15850
subst 15837 15655 13668 15851 15663
intro 15852
gen 15853
mp 15830 15836 15854
gen 15855
mp 67 15827 15856
intro 15857
* 6 208
+ 15617 208
= 15859 15860
imp 61 15861
all 15862
+ 15594 0
= 13792 15864
ind 61
= 13796 1
+ 15628 0
= 1 15868
add0 15594
law 15870
refl 15864
law 15872
subst 15869 15864 15594 15871 15873
subst 2256 15594 15864 15874 15633
subst 15867 0 15864 15875 13800
mp 15865 15866 15876
* 183 6
= 15878 1
+ 12356 183
= 15880 1
+ 60 6
+ 69 5
+ 15883 183
= 15884 1
+ 60 5
s 15886
+ 15883 17
s 15888
= 15889 1
+ 15655 1
s 15891
+ 15657 5
s 15893
= 15894 1
+ 15655 208
+ 15657 6
= 15897 14812
refl 15896
law 15899
subst 15898 15655 15617 15666 15900
= 1 15897
addS 15655 1
law 15903
subst 15902 15896 15892 15904 15900
subst 15895 15896 15860 15901 15905
= 15889 208
+ 15883 1
+ 15671 5
= 15908 15909
+ 541 1
+ 15782 5
= 15911 15912
all 15913
spec 29 59 1387
spec 15914 1 15915
spec 15910 5 15916
refl 15887
law 15918
subst 15907 15886 15891 15917 15919
subst 15890 15892 15860 15906 15920
addS 60 5
law 15922
subst 15885 15887 15860 15921 15923
= 15880 14816
subst 15925 58 60 1387 13918
subst 15881 15882 15860 15924 15926
mulS 6 1
law 15928
subst 15879 13916 15860 15927 15929
intro 15930
gen 15931
mp 15863 15877 15932
gen 15933
mp 63 15858 15934
intro 15935
* 51 208
= 15937 208
imp 56 15938
all 15939
= 14468 0
ind 56
mp 15941 15942 14548
* 51 6
= 15944 1
+ 55 51
+ 232 51
= 15947 1
+ 55 0
s 15949
+ 232 0
s 15951
= 15952 1
s 55
= 233 208
refl 15954
law 15956
subst 15955 55 1 1387 15957
= 15952 208
add0 55
law 15960
refl 15950
law 15962
subst 15959 15949 55 15961 15963
subst 15953 15954 208 15958 15964
addS 55 0
law 15966
subst 15948 15950 208 15965 15967
mulS 51 1
law 15969
subst 15945 15946 208 15968 15970
intro 15971
gen 15972
mp 15940 15943 15973
mp 57 15936 15974
intro 15975
= 9527 1
+ 15594 1
+ 15628 5
= 15979 1
= 15979 13
refl 15978
law 15982
subst 15981 15594 0 15598 15983
subst 15980 2 1 15581 15984
mulS 1 0
law 15986
subst 15977 15978 1 15985 15987
gen 15988
mp 54 15976 15989
intro 15990
* 0 208
= 15992 0
imp 49 15993
all 15994
* 0 0
= 15996 0
ind 49
mul0 0
law 15999
mp 15997 15998 16000
* 0 6
= 16002 1
+ 48 0
+ 2198 0
= 16005 1
add0 48
law 16007
subst 16006 48 0 1387 16008
mulS 0 1
law 16010
subst 16003 16004 0 16009 16011
intro 16012
gen 16013
mp 15995 16001 16014
mp 50 15991 16015
intro 16016
= 128 25
imp 16018 4522
= 143 8
= 142 5
imp 16020 16021
all 16022
spec 40 17 1387
spec 16023 5 16024
spec 16019 1 16025
= 150 1
= 14868 1
spec 14 5 12128
subst 16028 13 8 16029 1387
subst 16027 42 8 16030 14904
mp 36 16026 16031
intro 16032
gen 16033
gen 16034
gen 16035
mp 47 16017 16036
intro 16037
+ 17 208
= 16039 14810
imp 16040 37
imp 38 16041
all 16042
= 3219 12132
imp 16044 119
ind 38
subst 15562 12132 1 12136 1387
subst 2137 3219 1 16047 3227
intro 16048
mp 16045 16046 16049
= 14863 9
inj 25 8
law 16052
+ 127 6
= 16054 1
subst 16055 14810 9 15816 1387
= 1 16054
addS 17 1
law 16058
refl 16039
law 16060
subst 16057 16039 14863 16059 16061
subst 14866 16039 9 16056 16062
mp 16051 16053 16063
mp 36 1387 16064
intro 16065
intro 16066
gen 16067
mp 16043 16050 16068
gen 16069
gen 16070
mp 41 16038 16071
intro 16072
+ 127 18
= 16074 1
+ 1200 5
= 16076 1
+ 9485 1
+ 3914 1
= 16079 10221
spec 9433 17 9434
spec 16080 1 16081
= 16076 13
spec 3692 5 3693
refl 19
law 16085
subst 16083 18 9485 16084 16086
subst 16077 16078 31 16082 16087
= 1 16076
+ 1200 1
= 16090 10220
spec 3633 5 3634
spec 16091 1 16092
subst 16089 19 20 16093 16086
subst 16075 19 31 16088 16094
gen 16095
gen 16096
gen 16097
mp 35 16073 16098
intro 16099
+ 17 13
+ 150 17
= 1 16102
spec 3633 1 3634
spec 9432 5 16104
refl 26
law 16106
subst 16103 26 16101 16105 16107
= 16074 128
refl 20
law 16110
subst 16109 8 13 9736 16111
subst 16075 16101 26 16108 16112
subst 16077 20 26 16113 16093
gen 16114
gen 16115
gen 16116
mp 30 16100 16117
intro 16118
+ 18 208
+ 17 14810
= 16120 16121
imp 21 16122
all 16123
+ 8 0
+ 5 12132
= 16125 16126
ind 21
+ 18 0
= 16129 1
= 18 25
refl 12132
law 16132
subst 3220 12132 1 12136 16133
refl 8
law 16135
subst 16131 1 12132 16134 16136
add0 8
law 16138
subst 16130 8 16126 16137 16139
mp 16127 16128 16140
+ 1200 6
= 16142 1
s 19
s 16076
= 16145 1
s 20
s 16074
= 16148 1
+ 17 9
+ 127 15767
= 16151 128
= 1 14824
subst 16153 14810 9 15816 14836
refl 16150
law 16155
subst 16152 9 14810 16154 16156
= 1 16151
addS 17 8
law 16159
subst 16158 16150 16147 16160 16156
subst 16149 16150 16121 16157 16161
= 16145 208
refl 16144
law 16164
subst 16163 19 20 1387 16165
subst 16146 16147 16121 16162 16166
addS 18 1
law 16168
subst 16143 16144 16121 16167 16169
intro 16170
gen 16171
mp 16124 16141 16172
gen 16173
gen 16174
mp 24 16119 16175
intro 16176
= 14810 12079
imp 14 16178
all 16179
= 12132 2
ind 14
= 1 2748
refl 2
law 16184
subst 16183 2 1 15581 16185
subst 15560 1 2 16186 12136
mp 16181 16182 16187
= 15767 1
s 13
= 1 12082
spec 11 1 1387
spec 10 5 16192
subst 16191 12079 16190 16193 12148
= 15767 208
refl 9
law 16196
subst 16195 8 13 1387 16197
subst 16189 16190 12079 16194 16198
subst 14825 9 12079 16199 15816
intro 16200
gen 16201
mp 16180 16188 16202
gen 16203
mp 16 16177 16204
intro 16205
+ 6 208
s 14810
= 16207 16208
imp 10 16209
all 16210
+ 208 0
= 16212 12133
ind 10
+ 6 0
= 16215 1
subst 14767 1 12132 16134 3877
add0 208
law 16218
subst 16216 208 12133 16217 16219
mp 16213 16214 16220
+ 183 6
= 16222 1
s 7
s 12085
= 16225 1
s 9
s 15767
= 16228 208
refl 16227
law 16230
subst 16229 9 14810 16154 16231
= 16225 208
refl 16224
law 16234
subst 16233 7 9 1387 16235
subst 16226 16227 16208 16232 16236
addS 6 1
law 16238
subst 16223 16224 16208 16237 16239
intro 16240
gen 16241
mp 16211 16221 16242
gen 16243
mp 12 16206 16244
intro 16245
+ 0 208
= 16247 208
imp 3 16248
all 16249
= 14565 0
ind 3
mp 16251 16252 14567
+ 0 6
= 16254 1
s 2
s 2748
= 16257 208
refl 16256
law 16259
subst 16258 2 1 1387 16260
addS 0 1
law 16262
subst 16255 16256 208 16261 16263
intro 16264
gen 16265
mp 16250 16253 16266
mp 4 16246 16267"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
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
    (link Peanis.Theory.pa target part9.rest 11 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False))) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)))) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0))) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1))))))) :=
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
