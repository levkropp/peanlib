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
s 1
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
= 48 24
imp 49 8
all 50
imp 51 8
= 48 31
imp 53 8
all 54
imp 55 8
= 2 1
imp 56 57
imp 52 58
all 59
s 29
+ 61 2
s 22
* 63 31
s 64
= 62 65
imp 66 8
all 67
imp 68 8
* 2 65
+ 70 29
= 38 71
imp 72 8
all 73
imp 74 8
imp 75 8
imp 69 76
imp 77 8
imp 60 78
imp 60 8
= 30 65
imp 81 8
all 82
imp 83 8
+ 70 4
= 38 85
imp 86 8
all 87
imp 88 8
imp 89 8
imp 84 90
imp 91 8
imp 80 92
imp 93 8
imp 79 94
imp 95 8
imp 47 96
imp 28 97
all 98
all 99
s 31
+ 101 2
s 24
* 103 4
s 104
= 102 105
imp 106 8
all 107
imp 108 8
* 2 105
+ 110 31
= 12 111
imp 112 8
all 113
imp 114 8
imp 115 8
imp 109 116
imp 117 8
imp 118 8
imp 100 119
imp 120 8
imp 121 8
imp 21 122
imp 123 8
imp 124 8
all 125
imp 126 8
imp 127 8
all 128
imp 129 8
imp 130 57
all 131"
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
= 7 17
imp 231 89
all 232
imp 233 89
imp 215 234
all 235
all 236
s 142
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 127
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 219
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 127
= 184 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 142
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 142
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 119
imp 274 287
all 288
all 289
all 290
all 291
* 183 127
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 142 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 142
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 142
s 322
= 184 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 119
imp 336 349
all 350
all 351
all 352
all 353
all 354
+ 51 1
* 51 5
s 357
= 356 358
imp 359 89
all 360
imp 361 89
* 1 358
+ 363 0
= 17 364
imp 365 89
all 366
imp 367 89
imp 368 89
imp 362 369
imp 370 89
= 184 0
imp 372 89
all 373
imp 374 89
v n7
= 59 376
imp 377 89
all 378
imp 379 89
= 59 127
imp 381 89
all 382
imp 383 89
= 1 51
imp 384 385
imp 380 386
all 387
s 6
+ 389 1
s 183
* 391 127
s 392
= 390 393
imp 394 89
all 395
imp 396 89
* 1 393
+ 398 6
= 142 399
imp 400 89
all 401
imp 402 89
imp 403 89
imp 397 404
imp 405 89
imp 388 406
imp 388 89
= 7 393
imp 409 89
all 410
imp 411 89
+ 398 5
= 142 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 412 418
imp 419 89
imp 408 420
imp 421 89
imp 407 422
imp 423 89
imp 307 424
imp 375 425
all 426
all 427
+ 261 1
= 429 358
imp 430 89
all 431
imp 432 89
+ 363 127
= 17 434
imp 435 89
all 436
imp 437 89
imp 438 89
imp 433 439
imp 440 89
imp 441 89
imp 428 442
imp 443 89
imp 444 89
imp 371 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 453 206
all 454
all 455
= 356 6
imp 457 89
all 458
imp 459 89
all 460
= 279 17
imp 462 89
all 463
imp 464 89
imp 465 89
imp 278 466
imp 467 89
imp 468 89
all 469
imp 470 89
all 471
all 472
imp 316 307
all 474
all 475
all 476
all 477
imp 307 89
all 479
imp 480 89
all 481
all 482
all 483
v n6
s 485
= 184 486
imp 487 89
all 488
imp 489 89
v n8
= 59 491
imp 492 89
all 493
imp 494 89
imp 495 386
all 496
imp 497 406
imp 497 89
imp 499 420
imp 500 89
imp 498 501
imp 502 89
imp 307 503
imp 490 504
all 505
all 506
s 238
* 508 5
s 509
= 429 510
imp 511 89
all 512
imp 513 89
* 1 510
+ 515 127
= 17 516
imp 517 89
all 518
imp 519 89
imp 520 89
imp 514 521
imp 522 89
imp 523 89
imp 507 524
imp 525 89
imp 526 89
imp 371 527
imp 528 89
imp 529 89
all 530
imp 531 89
imp 532 89
all 533
imp 534 89
= 184 376
imp 536 89
all 537
imp 538 89
v n9
= 59 540
imp 541 89
all 542
imp 543 89
imp 544 386
all 545
imp 546 406
imp 546 89
imp 548 420
imp 549 89
imp 547 550
imp 551 89
imp 307 552
imp 539 553
all 554
all 555
* 241 5
s 557
= 429 558
imp 559 89
all 560
imp 561 89
* 1 558
+ 563 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 562 569
imp 570 89
imp 571 89
imp 556 572
imp 573 89
imp 574 89
imp 371 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
= 59 240
imp 584 89
all 585
imp 586 89
= 59 142
imp 588 89
all 589
imp 590 89
imp 591 385
imp 587 592
all 593
imp 594 209
imp 594 89
imp 596 119
imp 597 89
imp 595 598
imp 599 89
imp 600 89
imp 583 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 535 606
all 607
all 608
all 609
= 239 558
imp 611 89
all 612
imp 613 89
+ 563 142
= 17 615
imp 616 89
all 617
imp 618 89
imp 619 89
imp 614 620
imp 621 89
imp 622 89
imp 556 623
imp 624 89
imp 625 89
imp 371 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 583 119
imp 634 635
all 636
all 637
all 638
all 639
= 356 17
imp 641 89
all 642
imp 643 89
= 356 5
imp 645 89
all 646
imp 647 89
= 356 69
imp 649 89
all 650
imp 651 89
imp 648 652
imp 644 653
all 654
all 655
* 127 1
= 657 17
imp 658 89
all 659
imp 660 89
= 657 69
imp 662 89
all 663
imp 664 89
imp 661 665
all 666
all 667
all 668
imp 188 123
all 670
all 671
= 25 69
imp 673 89
all 674
imp 675 89
imp 648 676
all 677
all 678
= 8 127
imp 680 89
all 681
imp 682 89
= 59 17
imp 684 89
all 685
imp 686 89
imp 683 687
imp 648 688
all 689
imp 136 89
imp 690 691
imp 692 89
imp 693 89
imp 648 694
imp 695 89
imp 696 89
all 697
imp 698 89
all 699
all 700
imp 648 212
all 702
* 5 5
* 5 704
s 705
= 58 706
imp 707 89
all 708
imp 709 89
imp 648 710
all 711
* 127 17
* 713 59
* 163 70
= 714 715
all 716
all 717
all 718
all 719
= 356 142
imp 721 89
all 722
imp 723 89
= 8 142
imp 725 89
all 726
imp 727 89
imp 728 587
imp 648 729
all 730
= 25 127
imp 732 89
all 733
imp 734 89
* 183 240
s 736
* 737 5
* 261 240
s 739
* 740 1
s 741
= 738 742
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
imp 234 749
imp 735 750
imp 731 751
imp 724 752
all 753
all 754
all 755
all 756
s 70
* 5 758
+ 759 1
* 17 760
s 761
s 69
* 763 758
= 762 764
all 765
all 766
all 767
imp 219 384
imp 648 769
all 770
= 7 127
imp 772 89
all 773
imp 774 89
* 6 142
s 776
* 777 1
* 323 17
s 779
= 778 780
imp 781 89
all 782
imp 783 89
imp 775 784
all 785
imp 786 89
all 787
imp 788 89
imp 771 789
imp 644 790
all 791
all 792
s 266
+ 713 5
* 794 795
+ 17 796
* 1 795
+ 798 17
* 799 261
+ 800 5
= 797 801
all 802
all 803
all 804
all 805
* 323 1
= 807 5
imp 808 89
all 809
imp 810 89
+ 240 5
= 812 329
imp 813 89
all 814
imp 815 89
imp 816 89
imp 327 817
imp 818 89
imp 811 819
imp 336 820
all 821
all 822
all 823
all 824
all 825
= 356 127
imp 827 89
all 828
imp 829 89
imp 683 591
imp 648 831
all 832
= 5 329
imp 834 89
all 835
imp 836 89
imp 837 89
imp 327 838
imp 839 89
= 184 240
imp 841 89
all 842
imp 843 89
* 183 485
s 845
= 7 846
imp 847 89
all 848
imp 849 89
* 1 846
+ 851 5
= 376 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 850 857
imp 858 89
= 127 852
imp 860 89
all 861
imp 862 89
imp 863 89
imp 850 864
imp 865 89
imp 859 866
imp 844 867
all 868
all 869
imp 870 89
imp 840 871
imp 872 89
imp 873 89
all 874
imp 875 89
imp 683 876
imp 833 877
imp 830 878
all 879
all 880
all 881
all 882
imp 307 728
all 884
all 885
all 886
all 887
= 143 5
imp 889 89
all 890
imp 891 89
* 183 142
s 893
= 7 894
imp 895 89
all 896
imp 897 89
* 1 894
+ 899 5
= 127 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 898 905
imp 906 89
imp 859 907
imp 844 908
all 909
all 910
imp 911 89
all 912
imp 913 89
imp 892 914
imp 690 915
imp 648 916
all 917
all 918
all 919
all 920
s 246
= 429 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 127
= 17 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
= 184 485
imp 936 89
all 937
imp 938 89
* 183 376
s 940
= 7 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 5
= 491 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
imp 954 307
imp 939 955
all 956
all 957
imp 958 89
imp 935 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
all 967
all 968
all 969
all 970
* 183 491
s 972
= 7 973
imp 974 89
all 975
imp 976 89
* 1 973
+ 978 5
= 540 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 977 984
imp 985 89
imp 986 859
imp 844 987
all 988
all 989
= 184 127
imp 991 89
all 992
imp 993 89
= 240 900
imp 995 89
all 996
imp 997 89
imp 998 89
imp 898 999
imp 1000 89
imp 1001 859
imp 994 1002
imp 990 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
all 1010
imp 939 504
all 1012
all 1013
imp 935 89
imp 1014 1015
imp 1016 89
imp 1017 89
imp 371 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 591 386
all 1027
s 261
+ 1029 1
= 1030 510
imp 1031 89
all 1032
imp 1033 89
+ 515 261
= 17 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 1034 1040
imp 1041 89
imp 1042 89
imp 507 1043
imp 1044 89
imp 1045 89
imp 371 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1028 1054
imp 1026 1055
all 1056
all 1057
all 1058
imp 1028 89
imp 1060 535
imp 1026 1061
all 1062
all 1063
all 1064
= 59 485
imp 1066 89
all 1067
imp 1068 89
imp 1069 386
all 1070
imp 1071 406
imp 1071 89
imp 1073 420
imp 1074 89
imp 1072 1075
imp 1076 89
imp 307 1077
imp 375 1078
all 1079
all 1080
imp 371 89
imp 1081 1082
imp 1083 89
imp 1084 89
imp 371 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
all 1093
= 70 5
imp 1095 89
all 1096
imp 1097 89
imp 207 123
imp 1098 1099
all 1100
all 1101
= 48 5
imp 1103 89
all 1104
imp 1105 89
imp 1106 206
all 1107
imp 687 119
imp 1098 1109
all 1110
all 1111
= 59 51
imp 1113 89
all 1114
imp 1115 89
imp 1116 385
all 1117
imp 687 1117
all 1119
imp 89 89
imp 1120 1121
imp 1121 1120
imp 1123 89
imp 1122 1124
imp 1125 89
all 1126
s 51
= 184 1128
imp 1129 89
all 1130
imp 1131 89
= 59 1128
imp 1133 89
all 1134
imp 1135 89
imp 1136 386
all 1137
imp 1138 406
imp 1138 89
imp 1140 420
imp 1141 89
imp 1139 1142
imp 1143 89
imp 307 1144
imp 1132 1145
all 1146
all 1147
+ 1128 1
s 1128
* 1150 5
s 1151
= 1149 1152
imp 1153 89
all 1154
imp 1155 89
* 1 1152
+ 1157 51
= 17 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1156 1163
imp 1164 89
imp 1165 89
imp 1148 1166
imp 1167 89
imp 1168 89
imp 371 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
= 429 1152
imp 1178 89
all 1179
imp 1180 89
+ 1157 127
= 17 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1181 1187
imp 1188 89
imp 1189 89
imp 1148 1190
imp 1191 89
imp 1192 89
imp 371 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
= 239 1152
imp 1202 89
all 1203
imp 1204 89
+ 1157 142
= 17 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1205 1211
imp 1212 89
imp 1213 89
imp 1148 1214
imp 1215 89
imp 1216 89
imp 371 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1201 119
imp 1225 1226
all 1227
imp 539 1145
all 1229
all 1230
imp 1231 623
imp 1232 89
imp 1233 89
imp 371 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1231 572
imp 1243 89
imp 1244 89
imp 371 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 119
imp 1242 1254
all 1255
all 1256
hyp
spec 639 1128 1258
spec 1257 1128 1259
spec 1228 1 1260
spec 1227 51 1261
mp 1201 1262 1258
imp 1136 1117
all 1264
= 184 51
imp 1266 89
all 1267
imp 1268 89
imp 1269 1145
all 1270
all 1271
* 1128 5
s 1273
= 356 1274
imp 1275 89
all 1276
imp 1277 89
* 1 1274
+ 1279 0
= 17 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1278 1285
imp 1286 89
imp 1287 89
imp 1272 1288
imp 1289 89
imp 1290 89
imp 371 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
= 429 1274
imp 1300 89
all 1301
imp 1302 89
+ 1279 127
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1303 1309
imp 1310 89
imp 1311 89
imp 1272 1312
imp 1313 89
imp 1314 89
imp 371 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
= 1030 1152
imp 1324 89
all 1325
imp 1326 89
+ 1157 261
= 17 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1327 1333
imp 1334 89
imp 1335 89
imp 1148 1336
imp 1337 89
imp 1338 89
imp 371 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1265 1347
imp 1323 1348
imp 939 1145
all 1350
all 1351
imp 1352 1015
imp 1353 89
imp 1354 89
imp 371 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 490 1145
all 1364
all 1365
imp 1366 1043
imp 1367 89
imp 1368 89
imp 371 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1138 1377
imp 1363 1378
all 1379
spec 1058 1128 1258
spec 1380 51 1381
spec 1349 0 1382
imp 102 385
imp 1136 1384
all 1385
imp 1386 89
imp 375 1145
all 1388
all 1389
imp 1390 1082
imp 1391 89
imp 1392 89
imp 371 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1390 442
imp 1402 89
imp 1403 89
imp 371 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1387 1323
imp 1412 1413
imp 1366 524
imp 1415 89
imp 1416 89
imp 371 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1140 1425
imp 1363 1426
all 1427
spec 1064 1128 1258
spec 1428 0 1429
spec 1414 0 1430
spec 1093 1128 1258
mp 1401 1431 1432
= 1128 51
= 51 1128
= 1149 1128
imp 1436 89
all 1437
imp 1438 89
= 1149 5
imp 1440 89
all 1441
imp 1442 89
= 51 1
imp 1444 89
imp 1443 1445
spec 204 51 1258
spec 1446 1128 1447
spec 107 1128 1258
mp 1439 1448 1449
= 1 1128
refl 1128
law 1452
subst 1451 1128 51 1258 1453
mp 1435 1450 1454
intro 1455
* 1128 1
= 1457 0
imp 1458 89
all 1459
imp 1460 89
= 1457 1128
imp 1462 89
all 1463
imp 1464 89
spec 1385 1128 1258
spec 92 1128 1258
mp 1465 1466 1467
spec 102 1128 1258
mp 1461 1468 1469
mp 1434 1456 1470
intro 1471
mp 1387 1433 1472
mp 1299 1383 1473
imp 1265 1121
imp 1121 1265
imp 1476 89
imp 1475 1477
spec 1126 1128 1258
mp 1476 1258 1258
intro 1480
intro 1481
mp 1478 1479 1482
intro 1483
dne 1484
intro 1258
mp 1121 1485 1486
mp 1265 1474 1487
mp 1177 1263 1488
intro 1489
gen 1490
intro 1491
intro 1486
mp 1122 1258 1493
spec 1117 1 1258
mp 1116 1495 1258
intro 1496
intro 1497
gen 1498
intro 1499
mp 1123 1494 1500
intro 1501
gen 1502
mp 1127 1492 1503
intro 1504
spec 1111 1 1258
spec 1110 51 1506
mp 1116 1507 1258
spec 97 1 1258
mp 97 1508 1509
intro 1510
gen 1511
mp 1118 1505 1512
intro 1513
= 5 0
imp 1515 89
= 17 1
imp 683 1517
imp 136 1518
spec 229 5 1258
spec 1519 1 1520
= 657 5
imp 1522 89
all 1523
imp 1524 89
imp 207 136
imp 1525 1526
spec 1101 5 1258
spec 1527 1 1528
mp 1098 1529 1258
mp 207 1530 1258
mp 123 1521 1531
spec 1101 1 1258
spec 1100 5 1533
mp 687 1534 1258
mp 1516 1535 1258
mp 219 1532 1536
mp 119 1258 1537
intro 1538
= 1 5
= 1 17
refl 5
law 1542
subst 1541 5 0 1258 1543
subst 119 0 5 1544 1258
intro 1545
= 48 17
imp 1547 89
all 1548
imp 1549 89
spec 1107 5 1258
subst 384 1 0 1258 1258
mp 1550 1551 1552
mp 1515 1546 1553
refl 1
law 1555
subst 1540 1 5 1554 1556
mp 119 1258 1557
intro 1558
mp 207 1539 1559
intro 1560
dne 1561
mp 119 1258 1562
intro 1563
subst 1540 1 0 1258 1556
subst 1517 0 1 1565 1258
intro 1566
spec 1107 1 1258
subst 687 5 0 1258 1258
mp 1106 1568 1569
mp 206 1567 1570
mp 119 1258 1571
intro 1572
mp 1516 1564 1573
intro 1574
dne 1575
intro 1576
intro 1577
gen 1578
gen 1579
mp 1112 1514 1580
intro 1581
spec 49 1 1258
* 0 5
= 1 1584
refl 48
law 1586
subst 1585 48 5 1258 1587
subst 1517 48 0 1583 1588
mp 1515 1258 1589
intro 1590
gen 1591
mp 1105 1258 1592
intro 1593
dne 1594
intro 1595
gen 1596
mp 1108 1582 1597
intro 1598
+ 163 1
= 1600 17
imp 1601 89
all 1602
imp 1603 89
= 128 163
imp 1605 89
all 1606
imp 1607 89
= 143 161
imp 1609 89
all 1610
imp 1611 89
= 162 5
imp 1613 89
all 1614
imp 1615 89
imp 1616 892
imp 1612 1617
+ 240 1
= 1619 17
imp 1620 89
all 1621
imp 1622 89
= 1619 5
imp 1624 89
all 1625
imp 1626 89
imp 123 1627
imp 1623 1628
all 1629
spec 140 17 1258
spec 1630 70 1631
spec 1618 5 1632
* 142 5
= 143 1634
imp 1635 89
all 1636
imp 1637 89
imp 648 1638
spec 678 17 1258
spec 1639 1 1640
= 0 1
imp 1642 89
imp 1643 648
imp 112 1644
spec 225 0 1258
spec 1645 1 1646
spec 112 1 1258
mp 112 1647 1648
refl 0
law 1650
subst 206 0 1 1258 1651
mp 206 1258 1652
intro 1653
mp 1643 1649 1654
mp 648 1641 1655
mp 1608 1633 1656
= 163 1
imp 1658 1616
spec 125 70 1258
spec 1659 5 1660
mp 1095 1661 1258
mp 1604 1657 1662
intro 1663
* 17 0
mul0 17
law 1666
= 163 657
refl 70
law 1669
subst 1668 1 0 1258 1670
subst 1658 1665 0 1667 1671
= 1 163
subst 1673 70 5 1258 1670
subst 1517 70 0 1672 1674
mp 1515 1258 1675
intro 1676
mp 207 1664 1677
mp 132 1258 1678
intro 1679
gen 1680
mp 1097 1258 1681
intro 1682
dne 1683
intro 1684
intro 1685
gen 1686
gen 1687
mp 1102 1599 1688
intro 1689
= 0 364
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 362 1695
imp 1696 89
= 0 300
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 298 1702
imp 1703 89
imp 587 386
all 1705
= 0 399
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 397 1711
imp 1712 89
imp 1706 1713
imp 1706 89
= 0 413
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 412 1720
imp 1721 89
imp 1715 1722
imp 1723 89
imp 1714 1724
imp 1725 89
imp 1704 1726
imp 375 1727
all 1728
all 1729
imp 1697 89
imp 1730 1731
imp 1732 89
imp 1733 89
imp 1697 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
spec 1091 0 1258
* 51 0
s 1741
= 356 1742
imp 1743 89
all 1744
imp 1745 89
* 1 1742
+ 1747 0
= 0 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1746 1753
imp 1754 89
* 183 0
s 1756
= 7 1757
imp 1758 89
all 1759
imp 1760 89
* 1 1757
+ 1762 5
= 0 1763
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
imp 1761 1768
imp 1769 89
* 391 0
s 1771
= 390 1772
imp 1773 89
all 1774
imp 1775 89
* 1 1772
+ 1777 6
= 0 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1776 1783
imp 1784 89
imp 1028 1785
= 7 1772
imp 1787 89
all 1788
imp 1789 89
+ 1777 5
= 0 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1790 1796
imp 1797 89
imp 1060 1798
imp 1799 89
imp 1786 1800
imp 1801 89
imp 1770 1802
imp 375 1803
all 1804
all 1805
imp 1755 89
imp 1806 1807
imp 1808 89
imp 1809 89
imp 1755 1810
imp 1811 89
spec 1737 0 1258
+ 51 0
= 1814 1742
spec 1744 0 1258
= 1814 1
= 1 1742
= 1742 208
mul0 51
law 1820
refl 1742
law 1822
subst 1819 1741 0 1821 1823
subst 1818 1742 51 1824 1823
add0 51
law 1826
subst 1817 51 1742 1825 1827
mp 1815 1816 1828
intro 1829
mp 1746 1258 1830
* 0 1742
+ 1832 0
= 0 1833
spec 1750 0 1258
= 1 1833
= 1833 1
+ 0 0
add0 0
law 1839
+ 1 0
= 1833 1841
= 1832 1
* 0 51
spec 49 51 1258
= 1832 48
refl 1832
law 1847
subst 1846 1742 51 1824 1848
subst 1843 1844 0 1845 1849
refl 1833
law 1851
subst 1842 1832 0 1850 1852
subst 1837 1838 0 1840 1853
subst 1836 1833 0 1854 1852
mp 1834 1835 1855
intro 1856
mp 1752 1831 1857
intro 1858
mp 1755 1258 1859
= 184 17
imp 1861 89
all 1862
imp 1863 89
spec 196 5 1258
= 2 17
imp 1866 89
all 1867
imp 1868 89
= 429 0
imp 1870 89
all 1871
imp 1872 89
= 429 5
imp 1874 89
all 1875
imp 1876 89
imp 112 1877
imp 1873 1878
= 239 17
imp 1880 89
all 1881
imp 1882 89
= 239 5
imp 1884 89
all 1885
imp 1886 89
imp 123 1887
imp 1883 1888
all 1889
spec 140 6 1258
spec 1890 0 1891
spec 1879 5 1892
mp 375 1893 1258
spec 112 5 1258
mp 1869 1894 1895
mp 1864 1865 1896
intro 1897
dne 1898
intro 1899
intro 1900
gen 1901
gen 1902
mp 1806 1258 1903
mp 1755 1904 1859
intro 1905
mp 1809 1860 1906
intro 1907
mp 1812 1813 1908
intro 1909
mp 1739 1740 1910
intro 1911
gen 1912
mp 1094 1690 1913
intro 1914
s 376
= 184 1916
imp 1917 89
all 1918
imp 1919 89
imp 1920 553
all 1921
all 1922
s 241
* 1924 5
s 1925
= 239 1926
imp 1927 89
all 1928
imp 1929 89
* 1 1926
+ 1931 142
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1930 1937
imp 1938 89
imp 1939 89
imp 1923 1940
imp 1941 89
imp 1942 89
imp 371 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
s 491
= 184 1952
imp 1953 89
all 1954
imp 1955 89
v n10
= 59 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 386
all 1962
imp 1963 406
imp 1963 89
imp 1965 420
imp 1966 89
imp 1964 1967
imp 1968 89
imp 307 1969
imp 1956 1970
all 1971
all 1972
+ 241 1
s 486
* 1975 5
s 1976
= 1974 1977
imp 1978 89
all 1979
imp 1980 89
* 1 1977
+ 1982 240
= 17 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1981 1988
imp 1989 89
imp 1990 89
imp 1973 1991
imp 1992 89
imp 1993 89
imp 371 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
= 7 737
imp 2003 89
all 2004
imp 2005 89
* 1 737
+ 2007 5
= 485 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2006 2013
imp 2014 89
imp 2015 307
imp 1956 2016
all 2017
all 2018
imp 2019 89
imp 1990 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
s 1916
* 2028 5
s 2029
= 429 2030
imp 2031 89
all 2032
imp 2033 89
* 1 2030
+ 2035 127
= 17 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2034 2041
imp 2042 89
s 540
= 184 2044
imp 2045 89
all 2046
imp 2047 89
imp 859 307
imp 2048 2049
all 2050
all 2051
imp 2052 89
imp 2043 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
= 540 947
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 945 2066
imp 2067 89
imp 2068 307
imp 939 2069
all 2070
all 2071
imp 2072 89
imp 935 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
all 2081
all 2082
spec 970 5 1258
spec 2083 1 2084
spec 968 261 2085
spec 2061 17 2086
v n11
= 59 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 386
all 2093
imp 2094 406
imp 2094 89
imp 2096 420
imp 2097 89
imp 2095 2098
imp 2099 89
imp 307 2100
imp 2048 2101
all 2102
all 2103
+ 486 1
= 2105 2030
imp 2106 89
all 2107
imp 2108 89
+ 2035 485
= 17 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2109 2115
imp 2116 89
imp 2117 89
imp 2104 2118
imp 2119 89
imp 2120 89
imp 371 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
s 1957
= 184 2130
imp 2131 89
all 2132
imp 2133 89
v n12
= 59 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 386
all 2140
imp 2141 406
imp 2141 89
imp 2143 420
imp 2144 89
imp 2142 2145
imp 2146 89
imp 307 2147
imp 2134 2148
all 2149
all 2150
+ 1916 1
s 1952
* 2153 5
s 2154
= 2152 2155
imp 2156 89
all 2157
imp 2158 89
* 1 2155
+ 2160 376
= 17 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2159 2166
imp 2167 89
imp 2168 89
imp 2151 2169
imp 2170 89
imp 2171 89
imp 371 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 380 385
imp 495 2181
all 2182
+ 1924 1
= 2184 1977
imp 2185 89
all 2186
imp 2187 89
+ 1982 241
= 17 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2188 2194
imp 2195 89
imp 2183 2196
imp 2183 89
imp 2198 1990
imp 2199 89
imp 2197 2200
imp 2201 89
= 127 364
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 362 2207
imp 2208 89
= 240 300
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 298 2214
imp 2215 89
= 240 399
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 397 2221
imp 2222 89
imp 2094 2223
= 240 413
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
imp 412 2229
imp 2230 89
imp 2096 2231
imp 2232 89
imp 2224 2233
imp 2234 89
imp 2216 2235
imp 2048 2236
all 2237
all 2238
= 127 2110
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2109 2244
imp 2245 89
imp 2246 89
imp 2239 2247
imp 2248 89
imp 2249 89
imp 2209 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
spec 2178 5 1258
spec 2253 1 1258
* 51 127
s 2258
= 356 2259
imp 2260 89
all 2261
imp 2262 89
* 1 2259
+ 2264 0
= 142 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2263 2270
imp 2271 89
= 356 486
imp 2273 89
all 2274
imp 2275 89
= 356 1916
imp 2277 89
all 2278
imp 2279 89
* 51 142
s 2281
= 7 2282
imp 2283 89
all 2284
imp 2285 89
* 1 2282
+ 2287 5
= 240 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2286 2293
imp 2294 89
* 51 17
s 2296
= 7 2297
imp 2298 89
all 2299
imp 2300 89
* 1 2297
+ 2302 5
= 127 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2301 2308
imp 2309 89
imp 2295 2310
imp 2280 2311
spec 2018 0 1258
spec 2312 0 2313
spec 460 240 1258
mp 2276 2314 2315
mp 2272 2316 1258
mp 371 1258 2317
= 5 376
imp 2319 89
= 184 491
imp 2321 89
all 2322
imp 2323 89
* 391 240
s 2325
= 390 2326
imp 2327 89
all 2328
imp 2329 89
* 1 2326
+ 2331 6
= 485 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2330 2337
imp 2338 89
+ 391 1
= 2340 1952
imp 2341 89
all 2342
imp 2343 89
= 1030 2044
imp 2345 89
all 2346
imp 2347 89
* 1029 485
s 2349
= 7 2350
imp 2351 89
all 2352
imp 2353 89
* 1 2350
+ 2355 5
= 376 2356
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
imp 2354 2361
imp 2362 89
* 1029 142
s 2364
= 7 2365
imp 2366 89
all 2367
imp 2368 89
* 1 2365
+ 2370 5
= 240 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2369 2376
imp 2377 89
imp 2363 2378
imp 2348 2379
imp 954 2015
imp 2134 2381
all 2382
spec 2383 6 1258
spec 2380 208 2384
= 1030 6
imp 2386 89
all 2387
imp 2388 89
imp 1877 2389
spec 190 6 1258
spec 2390 376 2391
mp 2324 2392 1258
mp 2344 2385 2393
imp 1963 2339
= 7 2326
imp 2396 89
all 2397
imp 2398 89
+ 2331 5
= 485 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 2399 2405
imp 2406 89
imp 1965 2407
imp 2408 89
imp 2395 2409
= 429 540
imp 2411 89
all 2412
imp 2413 89
* 261 485
s 2415
= 7 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 5
= 376 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
imp 2092 592
all 2430
= 390 2350
imp 2432 89
all 2433
imp 2434 89
+ 2355 6
= 376 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2435 2441
imp 2442 89
imp 2431 2443
imp 2431 89
imp 2445 2363
imp 2446 89
imp 2444 2447
imp 2448 89
imp 2429 2449
imp 2414 2450
= 184 1957
imp 2452 89
all 2453
imp 2454 89
* 391 376
s 2456
= 390 2457
imp 2458 89
all 2459
imp 2460 89
* 1 2457
+ 2462 6
= 491 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2461 2468
imp 2469 89
imp 2141 2470
= 7 2457
imp 2472 89
all 2473
imp 2474 89
+ 2462 5
= 491 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2475 2481
imp 2482 89
imp 2143 2483
imp 2484 89
imp 2471 2485
imp 2486 89
imp 954 2487
imp 2455 2488
all 2489
spec 2490 5 1258
spec 2451 1 2491
mp 2324 2492 1258
all 2383
s 2088
= 184 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 987
all 2500
all 2501
= 429 2044
imp 2503 89
all 2504
imp 2505 89
imp 348 2429
imp 2506 2507
imp 2502 2508
s 2135
= 184 2510
imp 2511 89
all 2512
imp 2513 89
* 183 540
s 2515
= 7 2516
imp 2517 89
all 2518
imp 2519 89
* 1 2516
+ 2521 5
= 1957 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2520 2527
imp 2528 89
imp 2529 954
imp 2514 2530
all 2531
all 2532
imp 2015 954
imp 2134 2534
imp 2533 2535
all 2536
* 183 1957
s 2538
= 7 2539
imp 2540 89
all 2541
imp 2542 89
* 1 2539
+ 2544 5
= 2088 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
imp 2552 986
imp 844 2553
all 2554
all 2555
imp 859 986
imp 994 2557
imp 2556 2558
all 2559
all 2560
* 183 2088
s 2562
= 7 2563
imp 2564 89
all 2565
imp 2566 89
* 1 2563
+ 2568 5
= 2135 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2567 2574
imp 2575 89
= 1957 852
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 850 2581
imp 2582 89
imp 2576 2583
imp 844 2584
all 2585
all 2586
= 491 900
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 898 2592
imp 2593 89
imp 2594 2529
imp 994 2595
imp 2587 2596
all 2597
all 2598
all 2599
* 183 2135
s 2601
= 7 2602
imp 2603 89
all 2604
imp 2605 89
v n13
* 1 2602
+ 2608 5
= 2607 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2606 2614
imp 2615 89
imp 2616 859
imp 844 2617
all 2618
all 2619
imp 1001 2552
imp 994 2621
imp 2620 2622
all 2623
all 2624
all 2625
all 2626
v n14
= 2628 979
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 977 2633
imp 2634 89
imp 2635 859
imp 844 2636
all 2637
all 2638
= 2135 852
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 850 2644
imp 2645 89
imp 1001 2646
imp 994 2647
imp 2639 2648
all 2649
all 2650
all 2651
all 2652
all 2653
spec 1010 240 1258
spec 2654 142 2655
spec 2627 127 2656
spec 2600 17 2657
spec 2561 1916 2658
spec 2537 5 2659
spec 2509 1 2660
mp 2494 2661 1258
mp 1956 2662 1258
mp 307 2663 1258
mp 2015 2493 2664
mp 2395 1258 1258
intro 2666
intro 2667
mp 2410 2665 2668
intro 2669
dne 2670
mp 1963 2671 1258
mp 2339 2394 2672
intro 2673
mp 1964 1258 2674
spec 2380 1 2384
mp 2344 2676 2393
mp 2408 1258 1258
intro 2678
intro 2679
mp 2410 2665 2680
intro 2681
dne 2682
mp 1965 2683 1258
mp 2407 2677 2684
intro 2685
mp 1966 2675 2686
intro 2687
intro 2688
= 25 491
imp 2690 89
all 2691
imp 2692 89
imp 1517 89
imp 2694 1877
imp 136 2695
spec 225 5 1258
spec 2696 376 2697
= 429 6
imp 2699 89
all 2700
imp 2701 89
imp 2702 136
spec 671 5 1258
spec 2703 376 2704
mp 1956 2705 1258
mp 2693 2698 2706
mp 2320 2707 1258
mp 2324 2689 2708
mp 1969 1258 2709
intro 2710
imp 687 385
imp 2092 2712
all 2713
* 389 142
s 2715
= 2340 2716
imp 2717 89
all 2718
imp 2719 89
* 1 2716
+ 2721 183
= 240 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2720 2727
imp 2728 89
imp 2714 2729
imp 2714 89
= 184 2716
imp 2732 89
all 2733
imp 2734 89
+ 2721 17
= 240 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2735 2741
imp 2742 89
imp 2731 2743
imp 2744 89
imp 2730 2745
imp 2746 89
subst 1541 5 376 1258 1543
imp 1961 385
imp 2092 2749
all 2750
s 2044
* 2752 142
s 2753
= 390 2754
imp 2755 89
all 2756
imp 2757 89
* 1 2754
+ 2759 6
= 240 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2758 2765
imp 2766 89
imp 2751 2767
imp 2751 89
= 7 2754
imp 2770 89
all 2771
imp 2772 89
+ 2759 5
= 240 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2773 2779
imp 2780 89
imp 2769 2781
imp 2782 89
imp 2768 2783
imp 2784 89
* 1952 127
s 2786
= 7 2787
imp 2788 89
all 2789
imp 2790 89
* 1 2787
+ 2792 5
= 142 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2791 2798
imp 2799 89
= 2152 2787
imp 2801 89
all 2802
imp 2803 89
+ 2792 376
= 142 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2804 2810
imp 2811 89
+ 1952 1
* 2044 142
s 2814
= 2813 2815
imp 2816 89
all 2817
imp 2818 89
* 1 2815
+ 2820 491
= 240 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 2819 2826
imp 2827 89
= 7 2815
imp 2829 89
all 2830
imp 2831 89
+ 2820 5
= 240 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2832 2838
imp 2839 89
= 376 1
imp 2840 2841
imp 2828 2842
* 2130 240
s 2844
= 184 2845
imp 2846 89
all 2847
imp 2848 89
* 1 2845
+ 2850 17
= 485 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2849 2856
imp 2857 89
= 7 2845
imp 2859 89
all 2860
imp 2861 89
+ 2850 5
= 485 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2862 2868
imp 2869 89
imp 2870 119
imp 2858 2871
all 2872
= 184 2416
imp 2874 89
all 2875
imp 2876 89
+ 2421 17
= 376 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2877 2883
imp 2884 89
imp 2429 119
imp 2885 2886
all 2887
all 2888
= 491 329
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 327 2894
imp 2895 89
= 491 341
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 340 2901
imp 2902 89
imp 2903 119
imp 2896 2904
all 2905
all 2906
all 2907
spec 354 127 1258
spec 2908 17 2909
spec 2889 376 2910
spec 2873 485 2911
spec 2843 1 2912
* 1952 240
s 2914
= 2152 2915
imp 2916 89
all 2917
imp 2918 89
* 1 2915
+ 2920 376
= 485 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2919 2926
imp 2927 89
= 2813 1952
imp 2929 89
all 2930
imp 2931 89
+ 2044 1
= 2933 2044
imp 2934 89
all 2935
imp 2936 89
* 2044 485
s 2938
= 7 2939
imp 2940 89
all 2941
imp 2942 89
* 1 2939
+ 2944 5
= 376 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2943 2950
imp 2951 89
imp 2952 2840
imp 2937 2953
spec 2383 376 1258
spec 2954 485 2955
spec 107 1916 1258
mp 2932 2956 2957
mp 2928 2958 1258
mp 2812 2913 2959
= 184 777
imp 2961 89
all 2962
imp 2963 89
* 1 777
+ 2965 17
= 240 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2964 2971
imp 2972 89
subst 2973 5 376 1258 1258
mp 2800 2960 2974
subst 2785 485 1 2975 1258
subst 2747 376 5 2748 2976
mp 1969 1258 2977
intro 2978
mp 2320 2711 2979
intro 2980
dne 2981
intro 2982
intro 2983
gen 2984
gen 2985
mp 1973 1258 2986
mp 1990 2987 1258
intro 2988
mp 1993 2318 2989
intro 2990
mp 1996 2257 2991
intro 2992
mp 2255 2256 2993
intro 2994
intro 2995
mp 2183 1258 1258
intro 2997
dne 2998
intro 2999
mp 2197 1258 3000
mp 2199 3001 1486
intro 3002
mp 2202 2996 3003
intro 3004
mp 2019 1258 1258
intro 3006
intro 3007
mp 2021 1258 3008
intro 3009
dne 3010
mp 2019 3005 3011
intro 3012
mp 1990 1258 1258
intro 3014
intro 3015
mp 2021 1258 3016
intro 3017
dne 3018
mp 1990 3013 3019
intro 3020
mp 2022 3021 1258
mp 2180 1258 3022
intro 3023
gen 3024
mp 2024 1258 3025
intro 3026
dne 3027
mp 2129 1258 3028
intro 3029
gen 3030
mp 2027 2087 3031
intro 3032
dne 3033
intro 3034
mp 935 1258 1258
intro 3036
intro 3037
mp 1016 1258 3038
intro 3039
dne 3040
mp 935 3035 3041
intro 3042
mp 1014 1258 1258
intro 3044
intro 3045
mp 1016 1258 3046
intro 3047
dne 3048
mp 1014 3043 3049
intro 3050
mp 1017 1258 1258
intro 3052
intro 3053
mp 1019 1258 3054
intro 3055
dne 3056
mp 1017 3051 3057
intro 3058
mp 371 1258 1258
intro 3060
intro 3061
mp 1019 1258 3062
intro 3063
dne 3064
mp 371 3059 3065
intro 3066
mp 1020 3067 1258
mp 2002 1258 3068
intro 3069
gen 3070
mp 1022 1258 3071
intro 3072
dne 3073
mp 1951 1258 3074
intro 3075
gen 3076
mp 1025 1258 3077
intro 3078
dne 3079
intro 3080
intro 3081
gen 3082
gen 3083
gen 3084
mp 1065 1915 3085
intro 3086
+ 508 1
= 3088 1926
imp 3089 89
all 3090
imp 3091 89
+ 1931 238
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3092 3098
imp 3099 89
imp 3100 89
imp 1923 3101
imp 3102 89
imp 3103 89
imp 371 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 2196 89
imp 1973 3113
imp 3114 89
imp 3115 89
imp 371 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 2196 2020
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
spec 2061 183 2086
+ 1975 1
= 3133 2030
imp 3134 89
all 3135
imp 3136 89
+ 2035 486
= 17 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3137 3143
imp 3144 89
imp 3145 89
imp 2104 3146
imp 3147 89
imp 3148 89
imp 371 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
+ 2028 1
= 3158 2155
imp 3159 89
all 3160
imp 3161 89
+ 2160 1916
= 17 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3162 3168
imp 3169 89
imp 3170 89
imp 2151 3171
imp 3172 89
imp 3173 89
imp 371 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
= 127 3138
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3137 3187
imp 3188 89
imp 3189 89
imp 2239 3190
imp 3191 89
imp 3192 89
imp 2209 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
spec 3180 5 1258
spec 3196 1 1258
mp 2196 2987 1258
intro 3201
mp 3115 2318 3202
intro 3203
mp 3118 3200 3204
intro 3205
mp 3198 3199 3206
intro 3207
intro 3208
mp 2197 1258 1486
mp 2199 3210 3000
intro 3211
mp 2202 3209 3212
intro 3213
mp 3125 1258 3008
intro 3215
dne 3216
mp 2019 3214 3217
intro 3218
mp 2196 1258 1258
intro 3220
intro 3221
mp 3125 1258 3222
intro 3223
dne 3224
mp 2196 3219 3225
intro 3226
mp 3126 3227 1258
mp 3182 1258 3228
intro 3229
gen 3230
mp 3128 1258 3231
intro 3232
dne 3233
mp 3157 1258 3234
intro 3235
gen 3236
mp 3131 3132 3237
intro 3238
dne 3239
intro 3240
mp 935 3241 3041
intro 3242
mp 1014 3243 3049
intro 3244
mp 1017 3245 3057
intro 3246
mp 371 3247 3065
intro 3248
mp 1020 3249 1258
mp 3124 1258 3250
intro 3251
gen 3252
mp 1022 1258 3253
intro 3254
dne 3255
mp 3112 1258 3256
intro 3257
gen 3258
mp 1025 1258 3259
intro 3260
dne 3261
intro 3262
intro 3263
gen 3264
gen 3265
gen 3266
mp 1059 3087 3267
intro 3268
* 261 376
s 3270
= 7 3271
imp 3272 89
all 3273
imp 3274 89
* 1 3271
+ 3276 5
= 491 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3275 3282
imp 3283 89
imp 3284 89
all 3285
imp 986 89
all 3287
imp 3288 89
= 1957 300
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 298 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
all 3299
spec 483 485 1258
spec 3300 240 3301
spec 3289 5 3302
= 184 3271
imp 3304 89
all 3305
imp 3306 89
+ 3276 17
= 491 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3307 3313
imp 3314 89
* 238 491
s 3316
= 7 3317
imp 3318 89
all 3319
imp 3320 89
* 1 3317
+ 3322 5
= 540 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3321 3328
imp 3329 89
= 184 740
imp 3331 89
all 3332
imp 3333 89
* 1 740
+ 3335 17
= 485 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 3334 3341
imp 3342 89
= 7 740
imp 3344 89
all 3345
imp 3346 89
+ 3335 5
= 485 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3347 3353
imp 3354 89
* 238 485
s 3356
= 184 3357
imp 3358 89
all 3359
imp 3360 89
* 1 3357
+ 3362 17
= 376 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3361 3368
imp 3369 89
= 7 3357
imp 3371 89
all 3372
imp 3373 89
+ 3362 5
= 376 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3374 3380
imp 3381 89
imp 3382 119
imp 3370 3383
* 241 376
s 3385
= 184 3386
imp 3387 89
all 3388
imp 3389 89
* 1 3386
+ 3391 17
= 491 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3390 3397
imp 3398 89
= 7 3386
imp 3400 89
all 3401
imp 3402 89
+ 3391 5
= 491 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3403 3409
imp 3410 89
imp 3411 119
imp 3399 3412
all 3413
* 261 491
s 3415
= 184 3416
imp 3417 89
all 3418
imp 3419 89
* 1 3416
+ 3421 17
= 540 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3420 3427
imp 3428 89
= 7 3416
imp 3430 89
all 3431
imp 3432 89
+ 3421 5
= 540 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3433 3439
imp 3440 89
imp 3441 119
imp 3429 3442
all 3443
all 3444
= 1957 329
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 327 3450
imp 3451 89
= 1957 341
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 340 3457
imp 3458 89
imp 3459 119
imp 3452 3460
all 3461
all 3462
all 3463
spec 354 240 1258
spec 3464 142 3465
spec 3445 17 3466
spec 3414 1 3467
spec 3384 5 3468
= 429 142
imp 3470 89
all 3471
imp 3472 89
= 239 240
imp 3474 89
all 3475
imp 3476 89
imp 3330 3382
imp 3477 3478
imp 939 2530
all 3480
spec 3481 17 1258
spec 3479 1 3482
mp 3473 3483 1258
mp 3284 3484 1258
mp 3355 3469 3485
mp 3343 3486 1258
subst 3330 1 5 3487 1258
mp 3315 1258 3488
intro 3489
gen 3490
mp 3286 3303 3491
intro 3492
dne 3493
intro 3494
intro 3495
intro 3496
gen 3497
gen 3498
gen 3499
gen 3500
gen 3501
gen 3502
gen 3503
mp 1011 3269 3504
intro 3505
imp 728 687
imp 648 3507
all 3508
+ 240 17
+ 3510 1
= 3511 5
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3509 3516
imp 3517 89
imp 3518 89
imp 648 3519
imp 3520 89
imp 3521 89
all 3522
+ 485 127
+ 3524 1
= 3525 5
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 690 3530
imp 3531 89
imp 3532 89
imp 648 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
spec 700 128 1258
spec 3538 5 3539
imp 986 307
imp 539 3541
all 3542
all 3543
imp 3544 89
imp 622 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 954 907
imp 939 3554
all 3555
all 3556
imp 3557 89
all 3558
= 8 240
imp 3560 89
all 3561
imp 3562 89
imp 3563 687
imp 648 3564
all 3565
+ 485 1
= 3567 5
imp 3568 89
all 3569
imp 3570 89
imp 986 907
imp 539 3572
all 3573
all 3574
imp 3575 89
all 3576
imp 3577 89
imp 3571 3578
imp 3566 3579
imp 648 3580
+ 376 1
= 3582 5
imp 3583 89
all 3584
imp 3585 89
imp 2529 907
imp 844 3587
all 3588
all 3589
imp 3590 89
all 3591
imp 3592 89
imp 3586 3593
imp 690 3594
imp 648 3595
all 3596
+ 491 1
= 3598 5
imp 3599 89
all 3600
imp 3601 89
= 2088 852
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 850 3607
imp 3608 89
imp 3609 907
imp 844 3610
all 3611
all 3612
imp 3613 89
all 3614
imp 3615 89
imp 3602 3616
imp 690 3617
imp 648 3618
all 3619
all 3620
spec 920 142 1258
spec 3621 127 3622
spec 3597 17 3623
spec 3581 1 3624
mp 648 3625 1258
mp 3509 3626 1258
= 1619 3510
imp 3628 89
all 3629
imp 3630 89
= 3567 3524
imp 3632 89
all 3633
imp 3634 89
imp 3529 3571
imp 3635 3636
= 3582 17
imp 3638 89
all 3639
imp 3640 89
imp 123 3586
imp 3641 3642
all 3643
+ 142 5
spec 140 142 1258
spec 3644 3645 3646
spec 3637 1 3647
= 3645 3645
spec 3629 5 1258
refl 3645
law 3651
mp 3649 3650 3652
intro 3653
mp 3631 3648 3654
mp 3515 3655 1258
mp 1627 3627 3656
* 486 5
s 3658
= 1974 3659
imp 3660 89
all 3661
imp 3662 89
* 1 3659
+ 3664 240
= 17 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3663 3670
imp 3671 89
imp 2529 307
imp 2324 3673
all 3674
all 3675
imp 3676 89
imp 3672 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
* 241 127
s 3686
= 239 3687
imp 3688 89
all 3689
imp 3690 89
* 1 3687
+ 3692 142
= 5 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3691 3698
imp 3699 89
= 142 2008
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 2006 3705
imp 3706 89
= 127 2008
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 2006 3712
imp 3713 89
imp 3707 3714
imp 539 3715
all 3716
all 3717
imp 3718 89
imp 3700 3719
imp 3720 89
imp 3721 89
all 3722
imp 3563 384
imp 648 3724
all 3725
= 8 485
imp 3727 89
all 3728
imp 3729 89
imp 3730 591
imp 648 3731
all 3732
* 486 142
s 3734
= 184 3735
imp 3736 89
all 3737
imp 3738 89
* 1 3735
+ 3740 17
= 5 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3739 3746
imp 3747 89
= 240 852
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 850 3753
imp 3754 89
imp 3755 866
imp 2324 3756
all 3757
all 3758
imp 3759 89
imp 3748 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 683 3765
imp 3733 3766
imp 830 3767
imp 683 587
imp 648 3769
all 3770
= 5 3336
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3334 3776
imp 3777 89
= 485 947
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 945 3783
imp 3784 89
= 127 947
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 945 3790
imp 3791 89
imp 3785 3792
imp 844 3793
all 3794
all 3795
imp 3796 89
imp 3778 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 728 3802
imp 3771 3803
imp 724 3804
all 3805
spec 882 1 1258
spec 881 5 3807
spec 3806 127 3808
spec 3768 17 3809
mp 644 3810 1258
mp 3726 3811 1258
= 3525 17
imp 3813 89
all 3814
imp 3815 89
= 128 3524
imp 3817 89
all 3818
imp 3819 89
+ 376 142
= 143 3821
imp 3822 89
all 3823
imp 3824 89
+ 3821 1
= 3826 5
imp 3827 89
all 3828
imp 3829 89
imp 3830 892
imp 3825 3831
spec 1630 3510 1631
spec 3832 5 3833
+ 17 240
= 3835 3510
spec 3818 240 1258
+ 1 127
= 128 3838
spec 15 17 1258
spec 3839 240 3840
mp 3836 3837 3841
intro 3842
mp 3820 3834 3843
mp 3816 3844 1258
mp 132 3812 3845
* 1916 5
s 3847
= 2105 3848
imp 3849 89
all 3850
imp 3851 89
* 1 3848
+ 3853 485
= 17 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3852 3859
imp 3860 89
= 184 540
imp 3862 89
all 3863
imp 3864 89
imp 2552 307
imp 3865 3866
all 3867
all 3868
imp 3869 89
imp 3861 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
spec 3876 1 1258
imp 986 3714
imp 539 3880
all 3881
all 3882
imp 3883 89
imp 3700 3884
imp 3885 89
spec 3680 17 1258
mp 3700 1258 1258
= 429 491
imp 3889 89
all 3890
imp 3891 89
= 240 2422
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 2420 3897
imp 3898 89
= 142 2422
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 2420 3904
imp 3905 89
imp 3899 3906
imp 3892 3907
= 240 947
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 945 3913
imp 3914 89
imp 3785 3915
imp 3865 3916
all 3917
spec 3918 5 1258
spec 3908 1 3919
mp 539 3920 1258
* 261 540
s 3922
= 7 3923
imp 3924 89
all 3925
imp 3926 89
* 1 3923
+ 3928 5
= 1957 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3927 3934
imp 3935 89
imp 3936 3899
imp 3892 3937
imp 2552 3785
imp 3865 3939
all 3940
spec 3941 5 1258
spec 3938 1 3942
mp 539 3943 1258
mp 986 3944 1258
mp 3707 3921 3945
intro 3946
intro 3947
gen 3948
gen 3949
mp 3883 3888 3950
intro 3951
mp 3886 3887 3952
intro 3953
mp 3682 3879 3954
intro 3955
intro 3956
mp 3718 1258 1258
intro 3958
intro 3959
mp 3720 1258 3960
intro 3961
dne 3962
mp 3718 3957 3963
intro 3964
intro 3888
intro 3966
mp 3720 1258 3967
intro 3968
dne 3969
mp 3700 3965 3970
intro 3971
mp 3721 3972 1258
mp 3878 1258 3973
intro 3974
gen 3975
mp 3723 3846 3976
intro 3977
dne 3978
mp 3685 1258 3979
intro 3980
gen 3981
mp 3559 3657 3982
intro 3983
dne 3984
intro 3985
mp 3515 1258 1258
intro 3987
intro 3988
mp 3517 1258 3989
intro 3990
dne 3991
mp 3515 3986 3992
intro 3993
mp 3509 1258 1258
intro 3995
intro 3996
mp 3517 1258 3997
intro 3998
dne 3999
mp 3509 3994 4000
intro 4001
mp 3518 1258 1258
intro 4003
intro 4004
mp 3520 1258 4005
intro 4006
dne 4007
mp 3518 4002 4008
intro 4009
mp 648 1258 1258
intro 4011
intro 4012
mp 3520 1258 4013
intro 4014
dne 4015
mp 648 4010 4016
intro 4017
mp 3521 4018 1258
mp 3553 1258 4019
intro 4020
gen 4021
mp 3523 3540 4022
intro 4023
dne 4024
gen 4025
gen 4026
gen 4027
gen 4028
mp 971 3506 4029
intro 4030
= 184 142
imp 4032 89
all 4033
imp 4034 89
imp 954 3714
imp 4035 4036
all 4037
all 4038
imp 4039 89
all 4040
imp 4041 89
imp 683 4042
all 4043
= 25 17
imp 4045 89
all 4046
imp 4047 89
spec 4043 5 1258
spec 107 5 1258
mp 4048 4049 4050
intro 4051
= 184 238
imp 4053 89
all 4054
imp 4055 89
imp 4056 4036
all 4057
all 4058
imp 4059 89
all 4060
imp 4061 89
imp 775 4062
imp 4043 4063
all 4064
imp 375 908
all 4066
all 4067
imp 4068 89
all 4069
imp 4070 89
imp 1869 4071
ind 4043
imp 2015 1704
imp 375 4074
all 4075
all 4076
spec 4069 0 1258
mp 4077 4078 1903
intro 4079
intro 4080
mp 4072 4073 4081
mp 683 1258 1258
= 184 241
imp 4084 89
all 4085
imp 4086 89
imp 986 866
imp 4087 4088
all 4089
all 4090
imp 4091 89
all 4092
imp 4093 89
imp 2429 89
all 4095
imp 954 89
all 4097
imp 4098 89
= 540 300
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 298 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
all 4109
spec 483 240 1258
spec 4110 142 4111
spec 4099 5 4112
imp 2529 3792
imp 490 4114
all 4115
all 4116
imp 4117 89
all 4118
imp 4119 89
* 238 240
s 4121
= 184 4122
imp 4123 89
all 4124
imp 4125 89
* 1 4122
+ 4127 17
= 5 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 4126 4133
imp 4134 89
imp 3915 3792
imp 939 4136
all 4137
all 4138
imp 4139 89
imp 4135 4140
imp 4141 89
imp 4142 89
all 4143
= 356 240
imp 4145 89
all 4146
imp 4147 89
imp 3563 1069
imp 648 4149
all 4150
* 241 485
s 4152
= 184 4153
imp 4154 89
all 4155
imp 4156 89
* 1 4153
+ 4158 17
= 5 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 4157 4164
imp 4165 89
= 485 979
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 977 4171
imp 4172 89
= 127 979
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 977 4178
imp 4179 89
imp 4173 4180
imp 539 4181
all 4182
all 4183
imp 4184 89
imp 4166 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 3563 4190
imp 4151 4191
imp 4148 4192
= 356 485
imp 4194 89
all 4195
imp 4196 89
imp 683 380
imp 648 4198
all 4199
= 5 3308
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 3307 4205
imp 4206 89
= 376 2522
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 2520 4212
imp 4213 89
= 127 2522
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 2520 4219
imp 4220 89
imp 4214 4221
imp 844 4222
all 4223
all 4224
imp 4225 89
imp 4207 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 3730 4231
imp 4200 4232
imp 4197 4233
all 4234
= 491 852
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 850 4240
imp 4241 89
imp 4242 866
imp 844 4243
all 4244
all 4245
imp 4246 89
imp 840 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 683 4252
imp 833 4253
imp 830 4254
all 4255
all 4256
spec 882 5 1258
spec 4257 127 4258
spec 4235 17 4259
spec 4193 1 4260
mp 724 4261 1258
= 8 376
imp 4263 89
all 4264
imp 4265 89
imp 4266 1069
imp 648 4267
spec 4268 1 1258
mp 648 4269 1258
= 143 485
imp 4271 89
all 4272
imp 4273 89
= 25 240
imp 4275 89
all 4276
imp 4277 89
imp 1627 123
imp 4278 4279
spec 140 1 1258
spec 139 127 4281
spec 4280 240 4282
mp 728 4283 1258
mp 4274 4284 1258
mp 3730 4270 4285
intro 4286
intro 4287
gen 4288
mp 731 4262 4289
= 3582 142
imp 4291 89
all 4292
imp 4293 89
imp 3602 123
imp 2693 4295
spec 139 485 4281
spec 4296 127 4297
* 238 376
s 4299
= 7 4300
imp 4301 89
all 4302
imp 4303 89
* 1 4300
+ 4305 5
= 491 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 4304 4311
imp 4312 89
= 8 491
imp 4314 89
all 4315
imp 4316 89
imp 4313 4317
= 8 540
imp 4319 89
all 4320
imp 4321 89
imp 986 4322
all 4323
= 8 1957
imp 4325 89
all 4326
imp 4327 89
imp 3296 4328
all 4329
all 4330
spec 887 485 1258
spec 4331 240 4332
spec 4324 17 4333
spec 4318 1 4334
mp 2429 4335 1258
mp 4266 4298 4336
mp 4294 4337 1258
mp 728 4290 4338
imp 2552 4180
imp 1920 4340
all 4341
all 4342
imp 4343 89
all 4344
imp 4345 89
spec 4344 1 1258
= 5 240
imp 4348 89
= 429 376
imp 4350 89
all 4351
imp 4352 89
= 485 3434
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 3433 4358
imp 4359 89
= 142 3434
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 3433 4365
imp 4366 89
imp 4360 4367
imp 4353 4368
= 240 2522
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 2520 4374
imp 4375 89
imp 4214 4376
imp 2324 4377
all 4378
spec 4379 5 1258
spec 4369 1 4380
mp 939 4381 1258
* 261 1957
s 4383
= 7 4384
imp 4385 89
all 4386
imp 4387 89
* 1 4384
+ 4389 5
= 2088 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 4388 4395
imp 4396 89
imp 4397 4360
imp 4353 4398
imp 2576 4214
imp 2324 4400
all 4401
spec 4402 5 1258
spec 4399 1 4403
mp 939 4404 1258
mp 2529 4405 1258
mp 3915 4382 4406
intro 4407
= 25 485
imp 4409 89
all 4410
imp 4411 89
spec 2696 240 2697
spec 2703 240 2704
mp 490 4414 1258
mp 4412 4413 4415
mp 4349 4416 1258
mp 939 4408 4417
mp 3792 1258 4418
intro 4419
* 6 491
s 4421
= 184 4422
imp 4423 89
all 4424
imp 4425 89
* 1 4422
+ 4427 17
= 142 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4426 4433
imp 4434 89
subst 1541 5 240 1258 1543
* 486 540
s 4437
= 7 4438
imp 4439 89
all 4440
imp 4441 89
* 1 4438
+ 4443 5
= 1957 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 4442 4449
imp 4450 89
* 1916 491
s 4452
= 7 4453
imp 4454 89
all 4455
imp 4456 89
* 1 4453
+ 4458 5
= 142 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4457 4464
imp 4465 89
= 239 4438
imp 4467 89
all 4468
imp 4469 89
+ 4443 142
= 1957 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4470 4476
imp 4477 89
* 1916 1957
s 4479
= 1974 4480
imp 4481 89
all 4482
imp 4483 89
* 1 4480
+ 4485 240
= 2088 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4484 4491
imp 4492 89
= 7 4480
imp 4494 89
all 4495
imp 4496 89
+ 4485 5
= 2088 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4497 4503
imp 4504 89
= 142 1
imp 4505 4506
imp 4493 4507
* 1952 2088
s 4509
= 184 4510
imp 4511 89
all 4512
imp 4513 89
* 1 4510
+ 4515 17
= 2135 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4514 4521
imp 4522 89
= 7 4510
imp 4524 89
all 4525
imp 4526 89
+ 4515 5
= 2135 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4527 4533
imp 4534 89
imp 4535 119
imp 4523 4536
all 4537
* 261 2135
s 4539
= 184 4540
imp 4541 89
all 4542
imp 4543 89
* 1 4540
+ 4545 17
= 2607 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4544 4551
imp 4552 89
= 7 4540
imp 4554 89
all 4555
imp 4556 89
+ 4545 5
= 2607 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4557 4563
imp 4564 89
imp 4565 119
imp 4553 4566
all 4567
all 4568
= 2628 329
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 327 4574
imp 4575 89
= 2628 341
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 340 4581
imp 4582 89
imp 4583 119
imp 4576 4584
all 4585
all 4586
all 4587
spec 354 540 1258
spec 4588 491 4589
spec 4569 240 4590
spec 4538 127 4591
spec 4508 1 4592
mp 4478 4593 1258
mp 4451 4594 1258
subst 4466 127 1 4595 1258
intro 4596
* 6 1957
s 4598
= 184 4599
imp 4600 89
all 4601
imp 4602 89
* 1 4599
+ 4604 17
= 2088 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4603 4610
imp 4611 89
= 1 485
refl 240
law 4614
subst 4613 240 5 4436 4615
subst 4612 5 240 4616 1258
mp 4451 4597 4617
subst 4435 240 5 4436 4618
mp 3792 1258 4619
intro 4620
mp 4349 4420 4621
intro 4622
dne 4623
intro 4624
intro 4625
gen 4626
gen 4627
mp 4117 4347 4628
intro 4629
intro 4630
mp 4139 1258 1258
intro 4632
intro 4633
mp 4141 1258 4634
intro 4635
dne 4636
mp 4139 4631 4637
intro 4638
mp 4135 1258 1258
intro 4640
intro 4641
mp 4141 1258 4642
intro 4643
dne 4644
mp 4135 4639 4645
intro 4646
mp 4142 4647 1258
mp 4346 1258 4648
intro 4649
gen 4650
mp 4144 4339 4651
intro 4652
dne 4653
mp 4120 1258 4654
intro 4655
gen 4656
mp 4096 4113 4657
intro 4658
dne 4659
mp 4094 1258 4660
intro 4661
gen 4662
mp 4041 4083 4663
intro 4664
dne 4665
intro 4666
= 25 183
imp 4668 89
all 4669
imp 4670 89
imp 201 123
imp 4671 4672
spec 139 208 4281
spec 4673 17 4674
spec 117 1 1258
mp 117 4675 4676
mp 775 4677 1258
mp 683 4667 4678
intro 4679
intro 4680
gen 4681
mp 4065 4082 4682
mp 4044 4052 4683
intro 4684
intro 4685
intro 4686
gen 4687
gen 4688
gen 4689
gen 4690
mp 921 4031 4691
intro 4692
mp 304 1258 1258
intro 4694
intro 4695
mp 306 1258 4696
intro 4697
dne 4698
+ 5 299
= 4700 142
spec 4276 299 1258
* 5 323
+ 17 4703
= 4704 1
= 1 240
refl 142
law 4707
subst 4706 142 300 1258 4708
= 25 42
spec 15 5 1258
spec 4710 299 4711
subst 4705 300 142 4709 4712
mp 4701 4702 4713
intro 4714
mp 4278 1258 4715
intro 4716
gen 4717
mp 303 4699 4718
intro 4719
dne 4720
intro 4721
gen 4722
gen 4723
gen 4724
gen 4725
mp 888 4693 4726
intro 4727
= 7 142
imp 4729 89
all 4730
imp 4731 89
* 6 240
s 4733
* 4734 1
* 4122 17
s 4736
= 4735 4737
imp 4738 89
all 4739
imp 4740 89
imp 4732 4741
all 4742
imp 4743 89
all 4744
imp 219 587
imp 648 4746
all 4747
* 6 485
s 4749
* 4750 1
* 2416 17
s 4752
= 4751 4753
imp 4754 89
all 4755
imp 4756 89
imp 775 4757
all 4758
imp 4759 89
all 4760
imp 4761 89
imp 4748 4762
imp 724 4763
spec 792 17 1258
spec 4764 5 4765
mp 830 4766 1258
mp 833 4767 1258
= 429 4122
imp 4769 89
all 4770
imp 4771 89
+ 4127 127
= 5 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4772 4778
imp 4779 89
imp 954 3792
imp 939 4781
all 4782
all 4783
imp 4784 89
imp 4780 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
* 323 5
s 4791
* 322 240
+ 4793 17
* 4792 4794
+ 240 4795
= 4796 329
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 327 4801
imp 4802 89
* 4153 127
s 4804
* 4152 376
+ 4806 142
* 4805 4807
+ 376 4808
= 4809 852
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 850 4814
imp 4815 89
imp 859 4816
imp 844 4817
all 4818
all 4819
imp 4820 89
imp 4803 4821
imp 4822 89
s 308
* 293 142
+ 4825 5
* 4824 4826
+ 142 4827
spec 4788 4828 1258
= 25 322
imp 4830 89
all 4831
imp 4832 89
imp 136 2702
spec 190 5 1258
spec 4834 293 4835
= 143 322
imp 4837 89
all 4838
imp 4839 89
= 25 142
imp 4841 89
all 4842
imp 4843 89
= 128 240
imp 4845 89
all 4846
imp 4847 89
imp 1627 136
imp 4848 4849
= 143 17
imp 4851 89
all 4852
imp 4853 89
imp 123 892
imp 4854 4855
all 4856
spec 140 5 1258
spec 4857 127 4858
spec 4850 293 4859
mp 4844 4860 1258
+ 2281 1
= 4862 322
imp 4863 89
all 4864
imp 4865 89
= 143 2281
imp 4867 89
all 4868
imp 4869 89
* 51 240
= 1619 4871
imp 4872 89
all 4873
imp 4874 89
+ 4871 1
= 4876 5
imp 4877 89
all 4878
imp 4879 89
imp 4880 1627
imp 4875 4881
= 3567 17
imp 4883 89
all 4884
imp 4885 89
imp 123 3571
imp 4886 4887
all 4888
spec 140 127 1258
spec 4889 2258 4890
spec 4882 293 4891
= 127 2258
imp 4506 1627
spec 125 127 1258
spec 4894 2258 4895
= 1 2281
spec 56 127 1258
refl 2258
law 4899
subst 4897 2258 127 4898 4900
mp 4893 4896 4901
mp 4870 4892 4902
= 143 142
imp 4904 89
all 4905
imp 4906 89
= 356 261
imp 4908 89
all 4909
imp 4910 89
= 356 238
imp 4912 89
all 4913
imp 4914 89
= 4876 246
imp 4916 89
all 4917
imp 4918 89
imp 1627 4919
imp 4915 4920
= 356 241
imp 4922 89
all 4923
imp 4924 89
+ 2296 1
= 4926 557
imp 4927 89
all 4928
imp 4929 89
imp 123 4930
imp 4925 4931
all 4932
= 4926 163
imp 4934 89
all 4935
imp 4936 89
imp 123 4937
imp 830 4938
all 4939
all 4940
spec 172 51 1258
spec 4941 183 4942
spec 4933 127 4943
spec 4921 127 4944
spec 460 17 1258
mp 4911 4945 4946
spec 107 127 1258
mp 4907 4947 4948
mp 4866 4903 4949
mp 4840 4861 4950
mp 4833 4836 4951
mp 327 1258 4952
* 1 4826
+ 4954 142
* 4955 294
+ 4956 5
= 4828 4957
spec 4798 4955 1258
s 807
* 4960 4794
+ 240 4961
* 1 4794
+ 4963 240
* 4964 323
+ 4965 17
= 4962 4966
* 4122 1
s 4968
* 4121 485
+ 4970 5
* 4969 4971
+ 485 4972
* 1 4971
+ 4974 485
* 4975 4122
+ 4976 5
= 4973 4977
all 4978
* 4153 1
s 4980
* 4152 17
+ 4982 5
* 4981 4983
+ 17 4984
* 1 4983
+ 4986 17
* 4987 4153
+ 4988 5
= 4985 4989
all 4990
all 4991
spec 805 293 1258
spec 4992 142 4993
spec 4979 5 4994
spec 4967 1 4995
mp 4958 4959 4996
intro 4997
mp 4800 4953 4998
intro 4999
mp 4803 1258 5000
* 846 1
= 5002 4808
imp 5003 89
all 5004
imp 5005 89
* 3271 1
= 5007 5
imp 5008 89
all 5009
imp 5010 89
+ 491 5
= 5012 3308
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 3307 5017
imp 5018 89
imp 5011 5019
imp 3315 5020
+ 4970 127
* 4737 5022
= 184 3317
imp 5024 89
all 5025
imp 5026 89
+ 3322 17
= 540 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5027 5033
imp 5034 89
* 3317 1
= 5036 5
imp 5037 89
all 5038
imp 5039 89
+ 540 5
= 5041 5028
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 5027 5046
imp 5047 89
imp 5040 5048
imp 5035 5049
all 5050
= 184 3923
imp 5052 89
all 5053
imp 5054 89
+ 3928 17
= 1957 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5055 5061
imp 5062 89
* 3923 1
= 5064 5
imp 5065 89
all 5066
imp 5067 89
+ 1957 5
= 5069 5056
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5055 5074
imp 5075 89
imp 5068 5076
imp 5063 5077
all 5078
all 5079
= 2088 329
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 327 5085
imp 5086 89
+ 2088 5
= 5088 329
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 327 5093
imp 5094 89
imp 811 5095
imp 5087 5096
all 5097
all 5098
all 5099
spec 825 485 1258
spec 5100 240 5101
spec 5080 5 5102
spec 5051 1 5103
spec 5021 5023 5104
mp 859 5105 1258
= 5002 4805
imp 5107 89
all 5108
imp 5109 89
* 486 376
s 5111
* 5112 142
s 5113
= 5007 5114
imp 5115 89
all 5116
imp 5117 89
* 5114 5
= 5007 5119
imp 5120 89
all 5121
imp 5122 89
imp 5118 5123
= 5036 17
imp 5125 89
all 5126
imp 5127 89
= 5036 69
imp 5129 89
all 5130
imp 5131 89
imp 5128 5132
all 5133
spec 668 4734 1258
spec 5134 4737 5135
spec 5124 5022 5136
= 7 485
imp 5138 89
all 5139
imp 5140 89
* 6 376
s 5142
* 5143 1
= 5144 5114
imp 5145 89
all 5146
imp 5147 89
imp 5141 5148
spec 5149 5 1258
mp 844 5150 1258
mp 5110 5137 5151
mp 5006 5106 5152
intro 5153
intro 5154
gen 5155
gen 5156
mp 4820 5001 5157
intro 5158
mp 4823 4829 5159
intro 5160
mp 4790 1258 5161
intro 5162
gen 5163
mp 4745 4768 5164
intro 5165
dne 5166
intro 5167
intro 5168
intro 5169
gen 5170
gen 5171
gen 5172
gen 5173
mp 883 4728 5174
intro 5175
mp 327 1258 1258
intro 5177
intro 5178
mp 335 1258 5179
intro 5180
dne 5181
mp 327 1258 5182
mp 333 1258 1258
intro 5184
intro 5185
mp 335 1258 5186
intro 5187
dne 5188
+ 485 17
= 5190 4773
imp 5191 89
all 5192
imp 5193 89
= 4968 17
imp 5195 89
all 5196
+ 376 127
+ 4158 142
= 5198 5199
imp 5200 89
all 5201
imp 5202 89
* 8 4122
+ 5204 127
= 5190 5205
spec 5201 8 1258
* 18 4153
+ 5208 142
= 3838 5209
* 5 4122
+ 5211 127
= 1 376
refl 485
law 5214
subst 5213 485 5212 1258 5215
* 17 4153
+ 5217 142
+ 5218 1
= 5219 5209
= 1 127
* 4153 5
= 1 5222
refl 4968
law 5224
subst 5223 4968 17 1258 5225
refl 17
law 5227
subst 5221 17 4968 5226 5228
+ 5218 5222
= 5230 1
* 142 240
* 1 5232
* 1 240
* 5 5232
* 5 240
+ 5236 127
+ 5235 5237
+ 5 5238
+ 5234 5239
+ 5233 5240
+ 1 5241
= 1 5209
= 5209 1
+ 5235 5236
+ 5 5245
+ 5234 5246
+ 5233 5247
+ 1 5248
+ 5249 127
* 240 485
* 5 5251
* 5 485
* 17 5251
* 17 485
+ 5254 5255
+ 17 5256
+ 5253 5257
+ 5252 5258
+ 5 5259
+ 5260 142
= 5261 1
+ 5248 127
+ 1 5263
+ 5259 142
+ 5 5265
= 5266 8
= 5265 1
+ 5247 127
+ 5233 5269
+ 5258 142
+ 5252 5271
+ 5252 1
= 5272 5273
= 5271 1
+ 5246 127
+ 5234 5276
+ 5257 142
+ 5253 5278
+ 5253 1
= 5279 5280
= 5278 1
+ 5245 127
+ 5 5283
+ 5256 142
+ 17 5285
= 5286 25
+ 5256 1
+ 5255 1
+ 5254 5289
= 5288 5290
* 485 376
* 127 5292
+ 5293 5
+ 5294 1
+ 5293 8
= 5295 5296
all 5297
spec 23 5235 1258
spec 5298 5236 5299
spec 5291 127 5300
refl 5284
law 5302
subst 5287 5283 5238 5301 5303
+ 5257 1
+ 17 5288
= 5305 5306
+ 127 8
= 174 5308
all 5309
spec 23 5 1258
spec 5310 5245 5311
spec 5307 127 5312
subst 5282 5284 5239 5304 5313
refl 5277
law 5315
subst 5281 5276 5239 5314 5316
+ 5258 1
+ 5253 5305
= 5318 5319
* 17 376
+ 5321 5
+ 5322 1
+ 5321 8
= 5323 5324
all 5325
spec 23 5234 1258
spec 5326 5246 5327
spec 5320 127 5328
subst 5275 5277 5240 5317 5329
refl 5270
law 5331
subst 5274 5269 5240 5330 5332
+ 5259 1
+ 5252 5318
= 5334 5335
* 17 5292
+ 5337 5
+ 5338 1
+ 5337 8
= 5339 5340
all 5341
spec 23 5233 1258
spec 5342 5247 5343
spec 5336 127 5344
subst 5268 5270 5241 5333 5345
refl 5264
law 5347
subst 5267 5263 5241 5346 5348
+ 5260 1
+ 5 5334
= 5350 5351
spec 23 1 1258
spec 22 5248 5353
spec 5352 127 5354
subst 5262 5264 5242 5349 5355
+ 1 142
= 5209 5357
= 5208 1
+ 5232 240
+ 51 5360
* 13 5361
+ 5 17
+ 5251 485
+ 51 5364
* 5363 5365
= 5366 1
+ 5233 5234
+ 1 5368
+ 5369 5246
+ 5252 5253
+ 5 5371
+ 5372 5257
= 5373 1
+ 5368 5246
+ 1 5375
+ 5371 5257
+ 5 5377
= 5378 8
+ 5371 1
+ 5252 5280
= 5380 5381
spec 5342 5234 5343
spec 5382 5246 5383
refl 5376
law 5385
subst 5379 5375 5248 5384 5386
+ 5372 1
+ 5 5380
= 5388 5389
spec 22 5368 5353
spec 5390 5246 5391
subst 5374 5376 5249 5387 5392
* 1 5361
* 5 5361
+ 5394 5395
* 5 5365
* 17 5365
+ 5397 5398
= 5399 1
+ 5369 5395
+ 5372 5398
= 5402 5388
= 5398 1
* 5 51
* 5 5360
+ 5405 5406
* 17 51
* 17 5364
+ 5408 5409
= 5410 1
+ 5 5406
+ 17 5409
= 5413 25
+ 5251 1
* 17 5415
+ 5254 70
= 5416 5417
* 127 8
+ 163 657
= 5419 5420
all 5421
spec 74 5 1258
spec 5422 5232 5423
spec 5418 240 5424
refl 5412
law 5426
subst 5414 5406 5245 5425 5427
+ 1 5409
= 5410 5429
spec 53 5 1258
refl 5407
law 5432
subst 5430 5405 5 5431 5433
subst 5411 5412 5246 5428 5434
* 17 356
+ 5408 70
= 5436 5437
spec 5422 51 5423
spec 5438 5360 5439
subst 5404 5407 5246 5435 5440
refl 5401
law 5442
subst 5403 5395 5246 5441 5443
+ 1 5398
= 5399 5445
= 5397 1
* 1 5360
+ 52 5448
* 5 5364
+ 5405 5450
= 5451 1
+ 1 5448
+ 5 5450
= 5454 8
* 5 5415
+ 5252 59
= 5456 5457
spec 74 1 1258
spec 73 5232 5459
spec 5458 240 5460
refl 5453
law 5462
subst 5455 5448 5368 5461 5463
+ 1 5450
= 5451 5465
spec 53 1 1258
refl 5449
law 5468
subst 5466 52 1 5467 5469
subst 5452 5453 5369 5464 5470
* 5 356
+ 5405 59
= 5472 5473
spec 73 51 5459
spec 5474 5360 5475
subst 5447 5449 5369 5471 5476
refl 5396
law 5478
subst 5446 5394 5369 5477 5479
subst 5400 5401 5370 5444 5480
* 5363 1
+ 59 70
= 5482 5483
spec 80 1 1258
spec 79 5 5485
spec 5484 5361 5486
subst 5367 5396 5370 5481 5487
subst 5367 5370 5249 5393 5488
* 13 4122
* 5363 4153
= 5491 5482
= 4153 1
+ 5360 51
+ 5364 51
= 5495 1
+ 51 240
+ 5232 5497
+ 5251 356
+ 51 5415
= 5499 5500
+ 5292 8
+ 5292 1
+ 5 5503
= 5502 5504
all 5505
spec 34 5232 1258
spec 5506 51 5507
spec 5501 240 5508
+ 240 51
+ 5232 5510
+ 485 51
+ 5251 5512
= 5513 5415
+ 1 485
= 3567 5515
spec 15 240 1258
spec 5516 51 5517
refl 5511
law 5519
subst 5514 5510 5497 5518 5520
+ 5364 1
+ 5251 3567
= 5522 5523
+ 5292 5
+ 5525 1
= 5526 5502
all 5527
spec 23 5232 1258
spec 5528 240 5529
spec 5524 51 5530
subst 5496 5511 5498 5521 5531
subst 5496 5498 5361 5509 5532
s 5360
= 1 5495
+ 5360 0
s 5536
+ 5364 0
s 5538
= 5539 208
add0 5360
law 5541
refl 5537
law 5543
subst 5540 5536 5360 5542 5544
addS 5360 0
law 5546
subst 5496 5537 5534 5545 5547
refl 5494
law 5549
subst 5535 5494 5534 5548 5550
= 4153 208
= 4152 1
+ 51 142
* 5554 240
* 5497 485
= 5556 1
+ 240 5232
spec 5516 5232 5517
+ 4871 5232
* 51 485
+ 5561 5251
+ 1 5251
= 5562 5563
spec 56 240 1258
refl 5560
law 5566
subst 5564 4871 240 5565 5567
* 5497 1
* 240 1
+ 55 5570
= 5569 5571
+ 51 5
* 5573 1
+ 55 59
= 5574 5575
all 5576
spec 80 51 1258
spec 5577 142 5578
spec 5572 240 5579
subst 5557 5560 5558 5568 5580
subst 5557 5558 5360 5559 5581
* 1 485
= 4152 5583
= 241 1
+ 142 51
+ 1 240
= 1619 5587
spec 15 142 1258
spec 5588 51 5589
= 1 5510
= 5510 1
+ 142 0
s 5593
+ 240 0
s 5595
= 5596 208
add0 142
law 5598
refl 5594
law 5600
subst 5597 5593 142 5599 5601
addS 142 0
law 5603
subst 5592 5594 238 5602 5604
refl 5586
law 5606
subst 5591 5586 238 5605 5607
subst 5585 5586 5554 5590 5608
refl 4121
law 5610
subst 5584 238 5554 5609 5611
subst 5553 5555 5360 5582 5612
refl 4122
law 5614
subst 5552 4121 5360 5613 5615
subst 5493 5534 5494 5551 5616
subst 5493 5494 5361 5533 5617
refl 5490
law 5619
subst 5492 4122 5361 5618 5620
= 5208 4158
spec 4710 1 4711
refl 5204
law 5624
subst 5622 8 13 5623 5625
subst 5359 5490 5362 5621 5626
subst 5359 5362 5249 5489 5627
refl 5205
law 5629
subst 5358 5204 5249 5628 5630
subst 5244 5250 5242 5356 5631
subst 5243 5205 5242 5632 5630
+ 5239 5369
+ 5255 142
+ 5254 5635
+ 17 5636
+ 5637 5372
= 5638 1
+ 5234 5238
+ 5233 5640
+ 1 5641
+ 5 5642
+ 5253 5636
+ 5252 5644
+ 5 5645
+ 17 5646
= 5647 1
+ 5 5641
+ 1 5649
+ 17 5645
+ 5 5651
= 5652 8
= 5651 1
+ 5 5640
+ 5233 5655
+ 17 5644
+ 5252 5657
= 5658 5273
+ 17 5280
+ 5253 25
= 5660 5661
+ 5 128
= 5308 5663
all 5664
spec 34 5 1258
spec 5665 5234 5666
spec 5662 5238 5667
refl 5656
law 5669
subst 5659 5655 5240 5668 5670
+ 17 5273
+ 5252 25
= 5672 5673
spec 5665 5233 5666
spec 5674 5640 5675
subst 5654 5656 5241 5671 5676
refl 5650
law 5678
subst 5653 5649 5241 5677 5679
spec 5665 1 5666
spec 32 5641 5681
subst 5648 5650 5242 5680 5682
+ 5238 5369
+ 5 5684
+ 5636 5372
+ 17 5686
= 5687 25
= 5686 1
+ 5234 5237
+ 5233 5690
+ 1 5691
+ 5235 5692
+ 5253 5635
+ 5252 5694
+ 5 5695
+ 5254 5696
= 5697 1
+ 5235 5691
+ 1 5699
+ 5254 5695
+ 5 5701
= 5702 8
= 5701 1
+ 5235 5690
+ 5233 5705
+ 5254 5694
+ 5252 5707
= 5708 5273
+ 5254 5280
+ 5254 1
+ 5253 5711
= 5710 5712
+ 5293 1
+ 5 5714
= 5296 5715
all 5716
spec 34 5235 1258
spec 5717 5234 5718
spec 5713 5237 5719
refl 5706
law 5721
subst 5709 5705 5640 5720 5722
+ 5254 5273
+ 5252 5711
= 5724 5725
spec 5717 5233 5718
spec 5726 5690 5727
subst 5704 5706 5641 5723 5728
refl 5700
law 5730
subst 5703 5699 5641 5729 5731
+ 5254 8
+ 5 5711
= 5733 5734
spec 5717 1 5718
spec 5735 5691 5736
subst 5698 5700 5642 5732 5737
+ 5237 5369
+ 5235 5739
+ 5635 5372
+ 5254 5741
= 5742 5711
= 5741 1
+ 5234 127
+ 5233 5745
+ 1 5746
+ 5236 5747
+ 5253 142
+ 5252 5749
+ 5 5750
+ 5255 5751
= 5752 1
+ 5236 5746
+ 1 5754
+ 5255 5750
+ 5 5756
= 5757 8
= 5756 1
+ 5236 5745
+ 5233 5760
+ 5255 5749
+ 5252 5762
= 5763 5273
+ 5255 5280
+ 5253 5289
= 5765 5766
* 127 376
+ 5768 8
+ 5768 1
+ 5 5770
= 5769 5771
all 5772
spec 34 5236 1258
spec 5773 5234 5774
spec 5767 127 5775
refl 5761
law 5777
subst 5764 5760 5690 5776 5778
+ 5255 5273
+ 5252 5289
= 5780 5781
spec 5773 5233 5774
spec 5782 5745 5783
subst 5759 5761 5691 5779 5784
refl 5755
law 5786
subst 5758 5754 5691 5785 5787
+ 5255 8
+ 5 5289
= 5789 5790
spec 5773 1 5774
spec 5791 5746 5792
subst 5753 5755 5692 5788 5793
+ 127 5369
+ 5236 5795
+ 142 5372
+ 5255 5797
= 5798 5289
= 5797 1
+ 127 5368
+ 1 5801
+ 142 5371
+ 5 5803
= 5804 8
= 5803 1
+ 127 5234
+ 5233 5807
+ 142 5253
+ 5252 5809
= 5810 5273
= 143 5357
spec 15 127 1258
spec 5812 5234 5813
refl 5808
law 5815
subst 5811 5807 5745 5814 5816
+ 142 5273
+ 5252 143
= 5818 5819
+ 240 8
+ 5 1619
= 5821 5822
all 5823
spec 34 127 1258
spec 5824 5233 5825
spec 5820 5234 5826
subst 5806 5808 5746 5817 5827
refl 5802
law 5829
subst 5805 5801 5746 5828 5830
+ 142 8
+ 5 143
= 5832 5833
spec 5824 1 5825
spec 5834 5368 5835
subst 5800 5802 5747 5831 5836
refl 5796
law 5838
subst 5799 5795 5747 5837 5839
+ 5635 1
+ 5255 143
= 5841 5842
+ 5768 5
+ 5844 1
= 5845 5769
all 5846
spec 23 5236 1258
spec 5847 127 5848
spec 5843 5369 5849
subst 5744 5796 5748 5840 5850
subst 5744 5748 5692 5794 5851
refl 5740
law 5853
subst 5743 5739 5692 5852 5854
+ 5636 1
+ 5254 5841
= 5856 5857
spec 5298 5237 5299
spec 5858 5369 5859
subst 5689 5740 5693 5855 5860
subst 5689 5693 5642 5738 5861
refl 5685
law 5863
subst 5688 5684 5642 5862 5864
+ 5637 1
+ 17 5856
= 5866 5867
spec 5310 5238 5311
spec 5868 5369 5869
subst 5639 5685 5643 5865 5870
subst 5639 5643 5242 5683 5871
+ 5239 4968
+ 5637 5222
= 5874 5866
= 5222 1
* 5361 1
* 5365 5
= 5878 1
* 5360 1
+ 55 5880
* 5364 5
+ 357 5882
= 5883 1
+ 1 5880
+ 5 5882
= 5886 8
= 5882 1
* 5232 1
+ 5889 5570
* 5251 5
* 485 5
+ 5891 5892
= 5893 1
+ 5233 5570
+ 5252 5892
= 5896 5273
* 485 1
= 5898 5583
spec 66 240 1258
spec 5899 1 5900
refl 5895
law 5902
subst 5897 5570 5234 5901 5903
+ 1 5892
= 5893 5905
= 5891 1
* 142 5234
* 240 5253
= 5909 1
* 1 142
* 5911 240
* 5236 1
* 5 5570
= 5913 5914
spec 86 1 1258
spec 85 142 5916
spec 5915 240 5917
* 142 1
* 5919 240
* 240 5
* 5921 485
= 5922 5583
= 5570 5234
spec 66 142 1258
spec 5924 1 5925
refl 5920
law 5927
subst 5923 5919 5911 5926 5928
= 1 5922
* 5921 1
* 240 59
= 5931 5932
* 5892 1
* 485 59
= 5934 5935
all 5936
spec 86 142 1258
spec 5937 1 5938
spec 5933 240 5939
subst 5930 5920 5908 5940 5928
subst 5910 5920 5912 5929 5941
subst 5910 5912 5233 5918 5942
* 142 5570
* 240 5892
= 5945 5570
refl 5944
law 5947
subst 5946 5570 5234 5901 5948
* 5251 1
* 240 5898
= 5950 5951
spec 5937 240 5938
spec 5952 1 5953
subst 5907 5944 5908 5949 5954
subst 5907 5908 5233 5943 5955
refl 5890
law 5957
subst 5906 5889 5233 5956 5958
subst 5894 5895 5368 5904 5959
* 5364 1
+ 5950 5898
= 5961 5962
* 5525 1
* 5292 1
+ 5965 59
= 5964 5966
all 5967
spec 80 5232 1258
spec 5968 240 5969
spec 5963 1 5970
subst 5888 5890 5368 5960 5971
refl 5885
law 5973
subst 5887 5880 5368 5972 5974
+ 1 5882
= 5883 5976
spec 56 1 1258
refl 5881
law 5979
subst 5977 55 1 5978 5980
subst 5884 5885 5369 5975 5981
* 5365 1
+ 55 5961
= 5983 5984
spec 5577 5360 5578
spec 5985 1 5986
subst 5879 5881 5369 5982 5987
= 5222 64
subst 5989 4122 5361 5618 5225
subst 5876 5877 5369 5988 5990
refl 5873
law 5992
subst 5875 4968 5369 5991 5993
+ 1 5222
= 5230 5995
= 5218 1
= 5218 5357
= 5217 1
= 5217 70
refl 5211
law 6001
subst 6000 4122 5361 5618 6002
subst 5999 5395 5246 5441 6003
refl 5212
law 6005
subst 5998 5211 5246 6004 6006
subst 5997 5276 5239 5314 6007
+ 5212 4968
refl 6009
law 6010
subst 5996 5212 5239 6008 6011
subst 5231 5873 5634 5994 6012
subst 5231 5634 5242 5872 6013
subst 5231 5242 5205 5633 6014
subst 5220 4968 17 5229 6015
subst 5210 5212 485 5216 6016
mp 5206 5207 6017
intro 6018
mp 5203 1258 6019
intro 6020
gen 6021
mp 5197 1258 6022
intro 6023
dne 6024
mp 5194 1258 6025
intro 6026
gen 6027
mp 332 5189 6028
intro 6029
dne 6030
mp 816 5183 6031
intro 6032
intro 6033
intro 6034
gen 6035
gen 6036
gen 6037
gen 6038
gen 6039
mp 826 5176 6040
intro 6041
* 142 127
+ 6043 17
* 922 6044
+ 127 6045
= 6046 1
* 5 127
* 1 6048
* 17 127
* 1 6050
* 127 127
* 17 6052
* 1 6053
+ 17 6050
+ 5 6055
+ 6054 6056
+ 6051 6057
+ 6049 6058
+ 64 6059
* 5 6044
+ 6061 127
* 6062 238
+ 6063 17
= 1 6064
= 6064 1
+ 6054 6055
+ 6051 6067
+ 6049 6068
+ 64 6069
+ 6070 5
* 5 17
* 17 142
* 5 6073
* 127 142
* 5 6075
* 142 142
* 127 6077
* 5 6078
+ 127 6075
+ 6079 6080
+ 6076 6081
+ 6074 6082
+ 6072 6083
+ 6084 17
= 6085 1
+ 6069 5
+ 64 6087
+ 6083 17
+ 6072 6089
+ 6072 1
= 6090 6091
= 6089 1
+ 6068 5
+ 6049 6094
+ 6082 17
+ 6074 6096
+ 6074 1
= 6097 6098
= 6096 1
+ 6067 5
+ 6051 6101
+ 6081 17
+ 6076 6103
+ 6076 1
= 6104 6105
= 6103 1
+ 6055 5
+ 6054 6108
+ 6080 17
+ 6079 6110
+ 6079 1
= 6111 6112
= 6110 1
+ 5 6050
+ 17 6115
+ 127 25
+ 17 128
= 6117 6118
all 5834
spec 34 17 1258
spec 6120 5 6121
spec 6119 6050 6122
+ 6050 5
+ 17 6124
+ 6075 17
+ 127 6126
= 6127 128
+ 6075 1
+ 1 6075
= 6129 6130
spec 15 6050 1258
spec 6131 5 6132
refl 6125
law 6134
subst 6128 6124 6115 6133 6135
+ 6080 1
+ 127 6129
= 6137 6138
+ 3645 1
= 6140 5832
all 6141
spec 23 17 1258
spec 6142 6050 6143
spec 6139 5 6144
subst 6114 6125 6116 6136 6145
subst 6114 6116 6056 6123 6146
refl 6109
law 6148
subst 6113 6108 6056 6147 6149
+ 6081 1
+ 6079 6137
= 6151 6152
* 240 240
* 142 6154
* 17 6155
+ 6156 5
+ 6157 1
+ 6156 8
= 6158 6159
all 6160
spec 23 6054 1258
spec 6161 6055 6162
spec 6153 5 6163
subst 6107 6109 6057 6150 6164
refl 6102
law 6166
subst 6106 6101 6057 6165 6167
+ 6082 1
+ 6076 6151
= 6169 6170
* 17 5232
+ 6172 5
+ 6173 1
+ 6172 8
= 6174 6175
all 6176
spec 23 6051 1258
spec 6177 6067 6178
spec 6171 5 6179
subst 6100 6102 6058 6168 6180
refl 6095
law 6182
subst 6099 6094 6058 6181 6183
+ 6083 1
+ 6074 6169
= 6185 6186
* 127 240
* 17 6188
+ 6189 5
+ 6190 1
+ 6189 8
= 6191 6192
all 6193
spec 23 6049 1258
spec 6194 6068 6195
spec 6187 5 6196
subst 6093 6095 6059 6184 6197
refl 6088
law 6199
subst 6092 6087 6059 6198 6200
+ 6084 1
+ 6072 6185
= 6202 6203
+ 6124 1
+ 6050 8
= 6205 6206
all 6207
spec 23 64 1258
spec 6208 6069 6209
spec 6204 5 6210
subst 6086 6088 6060 6201 6211
= 6064 42
= 6063 1
+ 6051 17
+ 64 6215
+ 51 127
* 6216 6217
+ 6076 127
+ 6072 6219
* 6220 5554
= 6221 1
+ 64 6049
+ 6223 6068
+ 6072 6074
+ 6225 1
+ 6072 6098
= 6226 6227
spec 6208 6049 6209
spec 6228 6068 6229
* 64 6217
* 6215 6217
+ 6231 6232
* 6072 5554
* 6219 5554
+ 6234 6235
= 6236 1
+ 6223 6232
+ 6225 6235
= 6239 6226
= 6235 1
+ 6051 6054
+ 6242 6055
+ 6076 6079
+ 6244 1
+ 6076 6112
= 6245 6246
spec 6177 6054 6178
spec 6247 6055 6248
* 6051 6217
* 17 6217
+ 6250 6251
* 6076 5554
* 127 5554
+ 6253 6254
= 6255 1
+ 6242 6251
+ 6244 6254
= 6258 6245
= 6254 1
+ 5408 6050
* 127 51
+ 6262 6075
= 6263 6130
spec 53 17 1258
refl 6261
law 6266
subst 6264 5408 17 6265 6267
* 127 356
+ 6262 657
= 6269 6270
* 142 8
+ 1634 5919
= 6272 6273
all 6274
spec 74 17 1258
spec 6275 51 6276
spec 6271 127 6277
subst 6260 6261 6055 6268 6278
refl 6257
law 6280
subst 6259 6251 6055 6279 6281
+ 1 6254
= 6255 6283
= 6253 1
* 6051 51
* 6051 127
+ 6286 6287
* 6076 51
* 6076 142
+ 6289 6290
= 6291 1
+ 6051 6287
+ 6076 6290
= 6294 6105
= 6290 1
* 6050 127
* 1 6297
* 6075 142
* 5 6299
= 6300 59
* 6075 1
* 127 5919
= 6302 6303
* 1634 1
* 142 59
= 6305 6306
all 6307
spec 86 17 1258
spec 6308 127 6309
spec 6304 127 6310
refl 6298
law 6312
subst 6301 6297 6053 6311 6313
* 6076 1
* 5 6302
= 6315 6316
spec 85 6050 5916
spec 6317 127 6318
subst 6296 6298 6054 6314 6319
refl 6293
law 6321
subst 6295 6287 6054 6320 6322
+ 1 6290
= 6291 6324
spec 53 6051 1258
refl 6288
law 6327
subst 6325 6286 6051 6326 6328
subst 6292 6293 6242 6323 6329
* 6076 356
+ 6289 6315
= 6331 6332
* 6172 8
* 6172 5
* 6172 1
+ 6335 6336
= 6334 6337
all 6338
spec 74 6051 1258
spec 6339 51 6340
spec 6333 127 6341
subst 6285 6288 6242 6330 6342
refl 6252
law 6344
subst 6284 6250 6242 6343 6345
subst 6256 6257 6243 6282 6346
* 6219 1
+ 6315 657
= 6348 6349
* 6173 1
+ 6336 59
= 6351 6352
all 6353
spec 80 6051 1258
spec 6354 17 6355
spec 6350 6217 6356
subst 6241 6252 6243 6347 6357
subst 6241 6243 6068 6249 6358
refl 6238
law 6360
subst 6240 6232 6068 6359 6361
+ 1 6235
= 6236 6363
= 6234 1
* 64 51
* 64 127
+ 6366 6367
* 6072 51
* 6072 142
+ 6369 6370
= 6371 1
+ 64 6367
+ 6072 6370
= 6374 6091
* 6072 1
* 5 70
= 6376 6377
spec 85 5 5916
spec 6378 127 6379
refl 6373
law 6381
subst 6375 6367 6049 6380 6382
+ 1 6370
= 6371 6384
spec 53 64 1258
refl 6368
law 6387
subst 6385 6366 64 6386 6388
subst 6372 6373 6223 6383 6389
* 6072 356
+ 6369 6376
= 6391 6392
* 6050 8
* 6050 5
* 6050 1
+ 6395 6396
= 6394 6397
all 6398
spec 74 64 1258
spec 6399 51 6400
spec 6393 127 6401
subst 6365 6368 6223 6390 6402
refl 6233
law 6404
subst 6364 6231 6223 6403 6405
subst 6237 6238 6224 6362 6406
* 6220 1
+ 6376 6348
= 6408 6409
* 6124 1
+ 6396 59
= 6411 6412
all 6413
spec 80 64 1258
spec 6414 6215 6415
spec 6410 6217 6416
subst 6222 6233 6224 6407 6417
subst 6222 6224 6070 6230 6418
* 6216 261
* 6220 238
= 6421 6408
= 238 1
+ 127 51
spec 5812 51 5813
= 1 5586
= 5586 1
+ 127 0
s 6428
= 5594 208
add0 127
law 6431
refl 6429
law 6433
subst 6430 6428 127 6432 6434
addS 127 0
law 6436
subst 6427 6429 261 6435 6437
refl 6424
law 6439
subst 6426 6424 261 6438 6440
subst 6423 6424 6217 6425 6441
refl 6420
law 6443
subst 6422 261 6217 6442 6444
* 1 238
= 6063 6446
= 6062 1
+ 64 6051
+ 6449 17
+ 6072 6076
+ 6451 1
+ 6072 6105
= 6452 6453
spec 6208 6051 6209
spec 6454 17 6455
= 6062 3838
= 6061 1
* 1 6115
* 5 25
+ 6072 59
= 6460 6461
spec 73 5 5459
spec 6462 6050 6463
= 6061 59
= 6044 1
= 6044 42
= 5919 5911
spec 66 127 1258
spec 6468 17 6469
refl 795
law 6471
subst 6467 713 6050 6470 6472
subst 6466 6124 6115 6133 6473
refl 798
law 6475
subst 6465 795 6115 6474 6476
subst 6458 6459 6449 6464 6477
refl 799
law 6479
subst 6457 798 6449 6478 6480
subst 6448 6450 6216 6456 6481
refl 800
law 6483
subst 6447 799 6216 6482 6484
subst 6214 6420 6218 6445 6485
subst 6214 6218 6070 6419 6486
refl 801
law 6488
subst 6213 800 6070 6487 6489
subst 6066 6071 6060 6212 6490
subst 6065 801 6060 6491 6489
+ 6054 6115
+ 6051 6493
+ 6049 6494
+ 64 6495
+ 17 6496
+ 17 6075
+ 6079 6498
+ 6076 6499
+ 6074 6500
+ 6072 6501
+ 127 6502
= 6503 1
+ 17 6495
+ 64 6505
+ 127 6501
+ 6072 6507
= 6508 6091
= 6507 1
+ 17 6494
+ 6049 6511
+ 127 6500
+ 6074 6513
= 6514 6098
= 6513 1
+ 17 6493
+ 6051 6517
+ 127 6499
+ 6076 6519
= 6520 6105
= 6519 1
+ 6054 6116
+ 127 6498
+ 6079 6524
= 6525 6112
refl 6523
law 6527
subst 6526 6116 6056 6123 6528
+ 127 6112
+ 6079 128
= 6530 6531
spec 6120 6054 6121
spec 6532 6115 6533
subst 6522 6523 6057 6529 6534
refl 6518
law 6536
subst 6521 6517 6057 6535 6537
+ 127 6105
+ 6076 128
= 6539 6540
spec 6120 6051 6121
spec 6541 6493 6542
subst 6516 6518 6058 6538 6543
refl 6512
law 6545
subst 6515 6511 6058 6544 6546
+ 127 6098
+ 6074 128
= 6548 6549
spec 6120 6049 6121
spec 6550 6494 6551
subst 6510 6512 6059 6547 6552
refl 6506
law 6554
subst 6509 6505 6059 6553 6555
+ 127 6091
+ 6072 128
= 6557 6558
spec 6120 64 6121
spec 6559 6495 6560
subst 6504 6506 6060 6556 6561
= 6046 128
= 6045 1
* 1 127
+ 1 6565
+ 51 6566
* 6567 6115
* 5 142
+ 5 6569
+ 51 6570
* 6571 6498
= 6572 1
+ 6049 6242
+ 64 6574
+ 6115 6575
+ 6074 6244
+ 6072 6577
+ 6498 6578
= 6579 1
+ 6054 6050
+ 6051 6581
+ 6049 6582
+ 64 6583
+ 5 6584
+ 6079 6075
+ 6076 6586
+ 6074 6587
+ 6072 6588
+ 17 6589
= 6590 1
+ 5 6583
+ 64 6592
+ 17 6588
+ 6072 6594
= 6595 6091
= 6594 1
+ 5 6582
+ 6049 6598
+ 17 6587
+ 6074 6600
= 6601 6098
= 6600 1
+ 5 6581
+ 6051 6604
+ 17 6586
+ 6076 6606
= 6607 6105
+ 17 6112
+ 6079 25
= 6609 6610
spec 5665 6054 5666
spec 6611 6050 6612
refl 6605
law 6614
subst 6608 6604 6493 6613 6615
+ 17 6105
+ 6076 25
= 6617 6618
spec 5665 6051 5666
spec 6619 6581 6620
subst 6603 6605 6494 6616 6621
refl 6599
law 6623
subst 6602 6598 6494 6622 6624
+ 17 6098
+ 6074 25
= 6626 6627
spec 5665 6049 5666
spec 6628 6582 6629
subst 6597 6599 6495 6625 6630
refl 6593
law 6632
subst 6596 6592 6495 6631 6633
+ 17 6091
+ 6072 25
= 6635 6636
spec 5665 64 5666
spec 6637 6583 6638
subst 6591 6593 6496 6634 6639
+ 6050 6575
+ 5 6641
+ 6075 6578
+ 17 6643
= 6644 25
= 6643 1
+ 6050 6574
+ 64 6647
+ 6075 6577
+ 6072 6649
= 6650 6091
= 6649 1
+ 6050 6242
+ 6049 6653
+ 6075 6244
+ 6074 6655
= 6656 6098
= 6655 1
+ 6050 6054
+ 6051 6659
+ 6075 6079
+ 6076 6661
= 6662 6105
spec 6131 6054 6132
refl 6660
law 6665
subst 6663 6659 6581 6664 6666
+ 6075 6105
+ 6076 6129
= 6668 6669
+ 5232 8
+ 5232 1
+ 5 6672
= 6671 6673
all 6674
spec 34 6050 1258
spec 6675 6051 6676
spec 6670 6054 6677
subst 6658 6660 6582 6667 6678
refl 6654
law 6680
subst 6657 6653 6582 6679 6681
+ 6075 6098
+ 6074 6129
= 6683 6684
spec 6675 6049 6676
spec 6685 6242 6686
subst 6652 6654 6583 6682 6687
refl 6648
law 6689
subst 6651 6647 6583 6688 6690
+ 6075 6091
+ 6072 6129
= 6692 6693
spec 6675 64 6676
spec 6694 6574 6695
subst 6646 6648 6584 6691 6696
refl 6642
law 6698
subst 6645 6641 6584 6697 6699
+ 6498 1
+ 17 6129
= 6701 6702
spec 5310 6050 5311
spec 6703 6575 6704
subst 6580 6642 6585 6700 6705
subst 6580 6585 6496 6640 6706
* 51 6115
* 6566 6115
+ 6708 6709
* 51 6498
* 6570 6498
+ 6711 6712
= 6713 1
+ 6115 6709
+ 6498 6712
= 6716 6701
= 6712 1
+ 6049 6054
+ 6449 6719
+ 6074 6079
+ 6451 6721
= 6722 1
+ 6051 6719
+ 64 6724
+ 6076 6721
+ 6072 6726
= 6727 6091
+ 6076 6098
+ 6074 6105
= 6729 6730
+ 6172 1
+ 5 6732
= 6175 6733
all 6734
spec 34 6051 1258
spec 6735 6049 6736
spec 6731 6054 6737
refl 6725
law 6739
subst 6728 6724 6574 6738 6740
spec 6454 6719 6455
subst 6723 6725 6575 6741 6742
* 6565 6115
+ 6459 6744
* 5 6498
* 6569 6498
+ 6746 6747
= 6748 1
+ 6449 6744
+ 6451 6747
= 6751 6452
= 6747 1
* 6565 5
* 6565 6050
+ 6754 6755
* 6569 17
* 6569 6075
+ 6757 6758
= 6759 1
+ 6049 6755
+ 6074 6758
= 6762 6098
= 6758 1
* 127 6050
* 1 6765
* 142 6075
* 5 6767
= 6768 59
= 6767 1
* 713 127
* 6043 142
= 6772 5911
refl 6771
law 6774
subst 6773 713 6050 6470 6775
= 1 6772
* 6043 1
* 142 657
= 6778 6779
all 5933
spec 86 127 1258
spec 6781 17 6782
spec 6780 127 6783
subst 6777 6771 6765 6784 6775
subst 6770 6771 6297 6776 6785
subst 6770 6297 6053 6311 6786
refl 6766
law 6788
subst 6769 6765 6053 6787 6789
* 6569 1
* 5 5919
= 6791 6792
spec 85 127 5916
spec 6793 6050 6794
subst 6764 6766 6054 6790 6795
refl 6761
law 6797
subst 6763 6755 6054 6796 6798
+ 1 6758
= 6759 6800
= 6757 1
* 1 163
* 5 161
= 6804 59
spec 6468 5 6469
refl 6803
law 6807
subst 6805 163 6048 6806 6808
spec 6793 5 6794
subst 6802 6803 6049 6809 6810
refl 6756
law 6812
subst 6801 6754 6049 6811 6813
subst 6760 6761 6719 6799 6814
* 6569 25
+ 6757 6791
= 6816 6817
* 17 240
* 6819 8
* 6819 5
* 6819 1
+ 6821 6822
= 6820 6823
all 6824
spec 74 6565 1258
spec 6825 5 6826
spec 6818 6050 6827
subst 6753 6756 6719 6815 6828
refl 6750
law 6830
subst 6752 6744 6719 6829 6831
+ 1 6747
= 6748 6833
refl 6745
law 6835
subst 6834 6459 6449 6464 6836
subst 6749 6750 6720 6832 6837
* 6570 1
+ 59 6791
= 6839 6840
spec 79 6565 5485
spec 6841 6115 6842
subst 6718 6745 6720 6838 6843
subst 6718 6720 6575 6743 6844
refl 6715
law 6846
subst 6717 6709 6575 6845 6847
+ 1 6712
= 6713 6849
= 6711 1
* 51 6050
+ 357 6852
* 51 6075
+ 2296 6854
= 6855 1
+ 5 6852
+ 17 6854
= 6858 25
spec 56 6050 1258
refl 6857
law 6861
subst 6859 6852 6050 6860 6862
+ 1 6854
= 6855 6864
spec 56 5 1258
refl 6853
law 6867
subst 6865 357 5 6866 6868
subst 6856 6857 6115 6863 6869
* 51 25
+ 2296 55
= 6871 6872
* 51 8
+ 357 55
= 6874 6875
all 6876
spec 74 51 1258
spec 6877 5 6878
spec 6873 6050 6879
subst 6851 6853 6115 6870 6880
refl 6710
law 6882
subst 6850 6708 6115 6881 6883
subst 6714 6715 6576 6848 6884
* 6571 1
+ 55 6839
= 6886 6887
spec 5577 6566 5578
spec 6888 6115 6889
subst 6573 6710 6576 6885 6890
subst 6573 6576 6496 6707 6891
* 6567 795
* 6571 6044
= 6894 6886
refl 6893
law 6896
subst 6895 795 6115 6474 6897
* 1 6044
= 6045 6899
= 922 1
+ 6566 51
+ 6570 51
= 6903 1
+ 51 6565
+ 1 6905
+ 5 356
+ 51 8
= 6907 6908
spec 34 1 1258
spec 33 51 6910
spec 6909 6565 6911
+ 6565 51
+ 1 6913
+ 6569 51
+ 5 6915
= 6916 8
+ 6569 1
+ 1 6569
= 6918 6919
spec 15 6565 1258
spec 6920 51 6921
refl 6914
law 6923
subst 6917 6913 6905 6922 6924
+ 6570 1
+ 5 6918
= 6926 6927
spec 22 6565 5353
spec 6928 51 6929
subst 6904 6914 6906 6925 6930
subst 6904 6906 6567 6912 6931
s 6566
= 1 6903
+ 6566 0
s 6935
+ 6570 0
s 6937
= 6938 208
add0 6566
law 6940
refl 6936
law 6942
subst 6939 6935 6566 6941 6943
addS 6566 0
law 6945
subst 6904 6936 6933 6944 6946
refl 6902
law 6948
subst 6934 6902 6933 6947 6949
= 922 208
= 246 1
* 6217 1
* 5554 5
= 6954 1
+ 55 657
+ 357 1634
= 6957 1
+ 1 657
+ 5 1634
= 6960 8
spec 6468 1 6469
refl 6959
law 6963
subst 6961 657 6565 6962 6964
+ 1 1634
= 6957 6966
refl 6956
law 6968
subst 6967 55 1 5978 6969
subst 6958 6959 6566 6965 6970
* 5554 1
+ 55 5919
= 6972 6973
spec 5577 127 5578
spec 6974 1 6975
subst 6955 6956 6566 6971 6976
= 246 64
refl 266
law 6979
subst 6978 261 6217 6442 6980
subst 6952 6953 6566 6977 6981
refl 794
law 6983
subst 6951 266 6566 6982 6984
subst 6901 6933 6902 6950 6985
subst 6901 6902 6567 6932 6986
refl 796
law 6988
subst 6900 794 6567 6987 6989
subst 6564 6893 6568 6898 6990
subst 6564 6568 6496 6892 6991
refl 797
law 6993
subst 6563 796 6496 6992 6994
subst 6047 6497 6060 6562 6995
subst 6047 6060 801 6492 6996
gen 6997
gen 6998
gen 6999
gen 7000
mp 806 6042 7001
intro 7002
imp 775 4741
all 7004
imp 7005 89
all 7006
imp 7007 89
imp 219 7008
all 7009
spec 7009 1 1258
spec 107 1 1258
mp 107 7011 7012
intro 7013
imp 278 4741
all 7015
imp 7016 89
all 7017
imp 7018 89
imp 234 7019
imp 7009 7020
all 7021
= 7 0
imp 7023 89
all 7024
imp 7025 89
imp 7026 784
all 7027
imp 7028 89
all 7029
imp 7030 89
imp 112 7031
ind 7009
* 6 127
s 7034
* 7035 1
* 294 0
s 7037
= 7036 7038
imp 7039 89
all 7040
imp 7041 89
imp 7026 7042
all 7043
spec 7029 0 1258
spec 196 1 1258
imp 112 201
imp 375 7047
= 429 17
imp 7049 89
all 7050
imp 7051 89
imp 123 1877
imp 7052 7053
all 7054
spec 140 208 1258
spec 7055 0 7056
spec 7048 1 7057
mp 7026 7058 1258
mp 112 7059 1648
mp 195 7046 7060
intro 7061
dne 7062
intro 7063
gen 7064
mp 7044 7045 7065
intro 7066
intro 7067
mp 7032 7033 7068
spec 4673 5 4674
mp 117 7070 4676
mp 234 7071 1258
mp 219 1258 7072
= 7 238
imp 7074 89
all 7075
imp 7076 89
* 4153 17
s 7078
= 4751 7079
imp 7080 89
all 7081
imp 7082 89
imp 7077 7083
all 7084
imp 7085 89
all 7086
imp 7087 89
* 740 5
= 7089 4969
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
= 128 127
imp 7096 89
all 7097
imp 7098 89
* 846 5
= 7100 4981
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 4732 7107
imp 4907 7108
imp 4151 7109
imp 4148 7110
imp 3730 380
imp 648 7112
all 7113
* 941 5
s 5007
= 7115 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 234 7123
imp 4278 7124
imp 7114 7125
imp 4197 7126
all 7127
= 356 376
imp 7129 89
all 7130
imp 7131 89
imp 728 495
imp 648 7133
all 7134
* 973 5
* 3416 1
s 7137
= 7136 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 234 7145
imp 735 7146
imp 7135 7147
imp 7132 7148
all 7149
all 7150
spec 756 127 1258
spec 7151 17 7152
spec 7128 17 7153
spec 7111 5 7154
mp 724 7155 1258
mp 731 7156 1258
spec 107 17 1258
mp 7099 7157 7158
mp 994 7159 1258
= 7 241
imp 7161 89
all 7162
imp 7163 89
* 5112 17
s 7165
= 5144 7166
imp 7167 89
all 7168
imp 7169 89
imp 7164 7170
all 7171
imp 7172 89
all 7173
imp 7174 89
= 7 486
imp 7176 89
all 7177
imp 7178 89
* 4422 1
* 4453 17
s 7181
= 7180 7182
imp 7183 89
all 7184
imp 7185 89
imp 7179 7186
all 7187
imp 7188 89
all 7189
imp 7190 89
* 142 7166
+ 7192 17
* 5112 7193
s 7194
= 5144 7195
imp 7196 89
all 7197
imp 7198 89
imp 7164 7199
all 7200
* 17 4969
+ 7202 1
spec 7189 7203 1258
* 973 1
= 7205 5
imp 7206 89
all 7207
imp 7208 89
s 5222
* 4805 7210
* 127 7210
+ 7212 5
* 4153 7213
s 7214
= 1 7195
* 5112 1
s 7217
* 142 7218
+ 7219 1
* 5112 7220
s 7221
* 5114 7218
= 7222 7223
* 4453 1
s 7225
* 5 7226
+ 7227 1
* 4453 7228
s 7229
* 4453 5
s 7231
* 7232 7226
= 7230 7233
all 7234
spec 767 4153 1258
spec 7235 127 7236
spec 7224 5 7237
refl 7215
law 7239
subst 7216 7215 7211 7238 7240
= 1 142
imp 7242 89
* 5114 7166
= 5144 7244
imp 7245 89
all 7246
imp 7247 89
* 4453 240
s 7249
= 7205 7250
imp 7251 89
all 7252
imp 7253 89
* 7250 5
= 7205 7255
imp 7256 89
all 7257
imp 7258 89
imp 7254 7259
= 5064 17
imp 7261 89
all 7262
imp 7263 89
= 5064 69
imp 7265 89
all 7266
imp 7267 89
imp 7264 7268
all 7269
* 208 485
s 7271
spec 668 7272 1258
spec 7270 4805 7273
spec 7260 7210 7274
= 7 240
imp 7276 89
all 7277
imp 7278 89
= 7180 7250
imp 7280 89
all 7281
imp 7282 89
imp 5141 7283
spec 7284 1 1258
spec 225 1 1258
spec 224 142 7286
spec 671 1 1258
spec 670 142 7288
mp 7164 7289 1258
mp 3563 7287 7290
mp 7243 7291 1258
mp 7279 7285 7292
mp 5148 7275 7293
mp 7248 1258 7294
intro 7295
* 4453 127
s 7297
* 7250 7298
= 7180 7299
imp 7300 89
all 7301
imp 7302 89
subst 1540 1 142 1258 1556
* 486 491
s 7305
* 7306 1
= 7307 5
imp 7308 89
all 7309
imp 7310 89
* 7210 4805
= 1 7244
* 5114 1
* 1 5114
= 7314 7315
spec 66 4805 1258
spec 7316 7210 7317
refl 7211
law 7319
subst 7313 7211 7312 7318 7320
* 3386 1
= 7322 7166
imp 7323 89
all 7324
imp 7325 89
= 7307 7298
imp 7327 89
all 7328
imp 7329 89
* 7298 5
= 7307 7331
imp 7332 89
all 7333
imp 7334 89
imp 7330 7335
* 1916 540
s 7337
* 7338 1
= 7339 17
imp 7340 89
all 7341
imp 7342 89
= 7339 69
imp 7344 89
all 7345
imp 7346 89
imp 7343 7347
all 7348
spec 668 3357 1258
spec 7349 7210 7350
spec 7336 4805 7351
* 3357 17
= 7353 7210
spec 7324 17 1258
mp 7354 7355 1258
intro 7356
mp 7326 7352 7357
subst 7311 7312 7211 7321 7358
subst 7303 142 1 7304 7359
mp 7248 1258 7360
intro 7361
mp 7243 7296 7362
intro 7363
dne 7364
subst 7209 7211 7215 7241 7365
intro 7366
gen 7367
mp 7201 7204 7368
intro 7369
mp 7191 1258 7370
intro 7371
gen 7372
mp 7092 1258 7373
intro 7374
dne 7375
mp 7175 1258 7376
intro 7377
gen 7378
mp 7095 7160 7379
intro 7380
dne 7381
mp 7088 1258 7382
intro 7383
gen 7384
mp 7007 7073 7385
intro 7386
dne 7387
intro 7388
intro 7389
gen 7390
mp 7022 7069 7391
mp 7010 7014 7392
intro 7393
intro 7394
gen 7395
gen 7396
mp 793 7003 7397
intro 7398
s 163
* 17 7400
+ 7401 5
* 127 7402
s 7403
= 7404 1
* 17 17
* 5 7406
* 1 7407
* 1 17
+ 7409 6072
+ 7408 7410
+ 51 7411
s 713
* 7413 7400
= 1 7414
= 7414 1
+ 51 6072
+ 51 7409
* 7417 7418
+ 51 6050
+ 51 6048
* 7420 7421
= 7422 1
+ 7408 6072
+ 7418 7424
* 5 6053
+ 7426 6050
+ 7421 7427
= 7428 1
+ 7409 7424
+ 51 7430
+ 6048 7427
+ 51 7432
= 7433 356
+ 7426 1
+ 6048 7435
+ 6048 1
+ 7426 7437
= 7436 7438
+ 6073 8
+ 6073 1
+ 5 7441
= 7440 7442
all 7443
spec 34 7409 1258
spec 7444 7408 7445
spec 7439 6072 7446
refl 7431
law 7448
subst 7434 7430 7411 7447 7449
+ 7421 1
+ 51 7437
= 7451 7452
+ 5573 1
= 7454 6908
all 7455
spec 23 51 1258
spec 7456 7409 7457
spec 7453 7424 7458
subst 7429 7431 7412 7450 7459
* 51 7418
* 6072 7418
+ 7461 7462
* 51 7421
* 6050 7421
+ 7464 7465
= 7466 1
+ 7418 7462
+ 7421 7465
= 7469 7451
= 7465 1
+ 6072 7408
+ 6050 1
+ 1 6050
= 7473 7474
spec 15 6072 1258
spec 7475 7408 7476
* 6072 7409
+ 6369 7478
* 6050 51
* 6050 6048
+ 7480 7481
= 7482 1
+ 6072 7478
+ 6050 7481
= 7485 7473
= 7481 1
* 1 7406
* 5 7488
* 5 6052
* 17 7490
= 7491 1
* 64 7406
spec 6378 7406 6379
* 59 7406
* 69 6052
* 1 6052
= 7496 7497
= 70 7409
spec 66 5 1258
spec 7499 1 7500
refl 7495
law 7502
subst 7498 59 64 7501 7503
= 1 7496
* 163 1
* 127 59
= 7506 7507
all 7508
spec 86 5 1258
spec 7509 1 7510
spec 84 7406 7511
subst 7505 7495 7489 7512 7503
subst 7492 7495 7493 7504 7513
subst 7492 7493 7408 7494 7514
* 17 7409
* 5 7516
* 127 6048
* 17 7518
= 7519 70
= 7518 1
* 7409 17
* 6048 1
* 5 657
= 7523 7524
spec 85 17 5916
spec 7525 17 7526
* 70 17
* 163 127
= 7529 6565
= 657 6565
spec 66 17 1258
spec 7531 1 7532
refl 7528
law 7534
subst 7530 70 7409 7533 7535
= 1 7529
spec 6308 1 6309
spec 7508 17 7538
subst 7537 7528 7516 7539 7535
subst 7521 7528 7522 7536 7540
subst 7521 7522 7488 7527 7541
refl 7517
law 7543
subst 7520 7516 7488 7542 7544
* 17 657
= 6396 7546
spec 7509 17 7510
spec 7547 7409 7548
subst 7487 7517 7489 7545 7549
subst 7487 7489 7408 7515 7550
refl 7484
law 7552
subst 7486 7478 7408 7551 7553
+ 1 7481
= 7482 7555
spec 53 6072 1258
refl 7479
law 7558
subst 7556 6369 6072 7557 7559
subst 7483 7484 7472 7554 7560
* 6050 356
+ 7480 6396
= 7562 7563
* 6075 8
* 6075 5
+ 7566 6302
= 7565 7567
all 7568
spec 74 6072 1258
spec 7569 51 7570
spec 7564 7409 7571
subst 7471 7479 7472 7561 7572
subst 7471 7472 7424 7477 7573
refl 7468
law 7575
subst 7470 7462 7424 7574 7576
+ 1 7465
= 7466 7578
= 7464 1
* 51 51
* 51 7409
+ 7581 7582
* 51 6048
+ 7581 7584
= 7585 1
+ 51 7582
+ 51 7584
= 7588 356
spec 56 7409 1258
refl 7587
law 7591
subst 7589 7582 7409 7590 7592
+ 1 7584
= 7585 7594
spec 56 51 1258
refl 7583
law 7597
subst 7595 7581 51 7596 7598
subst 7586 7587 7418 7593 7599
* 51 356
+ 7581 55
= 7601 7602
spec 6877 51 6878
spec 7603 7409 7604
subst 7580 7583 7418 7600 7605
refl 7463
law 7607
subst 7579 7461 7418 7606 7608
subst 7467 7468 7425 7577 7609
* 7420 1
+ 55 6396
= 7611 7612
spec 5577 6072 5578
spec 7613 7418 7614
subst 7423 7463 7425 7610 7615
subst 7423 7425 7412 7460 7616
* 7417 758
* 7420 7400
= 7619 7611
= 7400 1
+ 7409 51
+ 1 6048
= 7437 7623
spec 15 7409 1258
spec 7624 51 7625
s 7409
+ 6048 51
= 1 7628
= 7628 1
+ 7409 0
s 7631
+ 6048 0
s 7633
= 7634 208
add0 7409
law 7636
refl 7632
law 7638
subst 7635 7631 7409 7637 7639
addS 7409 0
law 7641
subst 7630 7632 7627 7640 7642
refl 7622
law 7644
subst 7629 7622 7627 7643 7645
= 7400 208
refl 758
law 7648
subst 7647 70 7409 7533 7649
subst 7621 7627 7622 7646 7650
subst 7621 7622 7418 7626 7651
refl 7618
law 7653
subst 7620 758 7418 7652 7654
* 1 7400
= 7414 7656
= 7413 1
+ 6072 51
spec 7475 51 7476
s 6072
+ 6050 51
= 1 7662
= 7662 1
+ 6072 0
s 7665
+ 6050 0
s 7667
= 7668 208
add0 6072
law 7670
refl 7666
law 7672
subst 7669 7665 6072 7671 7673
addS 6072 0
law 7675
subst 7664 7666 7661 7674 7676
refl 7659
law 7678
subst 7663 7659 7661 7677 7679
= 7413 208
spec 7531 5 7532
refl 763
law 7683
subst 7681 69 6072 7682 7684
subst 7658 7661 7659 7680 7685
subst 7658 7659 7417 7660 7686
refl 764
law 7688
subst 7657 763 7417 7687 7689
subst 7416 7618 7419 7655 7690
subst 7416 7419 7412 7617 7691
subst 7415 764 7412 7692 7689
+ 7411 51
+ 6048 6050
+ 7426 7695
+ 7696 51
= 7697 1
+ 51 7410
+ 7408 7699
+ 7426 356
+ 51 7435
= 7701 7702
* 17 6078
+ 7704 8
+ 7704 1
+ 5 7706
= 7705 7707
all 7708
spec 34 7408 1258
spec 7709 51 7710
spec 7703 7410 7711
+ 7410 51
+ 7408 7713
+ 7695 51
+ 7426 7715
= 7716 7435
= 7715 1
+ 7409 7417
+ 6048 356
= 7720 7452
spec 7444 51 7445
spec 7721 6072 7722
+ 7409 7659
+ 6048 7662
= 7725 7437
refl 7724
law 7727
subst 7726 7659 7417 7660 7728
+ 7695 1
+ 6048 7473
= 7730 7731
+ 6073 5
+ 7733 1
= 7734 7440
all 7735
spec 23 7409 1258
spec 7736 6072 7737
spec 7732 51 7738
subst 7718 7724 7719 7729 7739
subst 7718 7719 7699 7723 7740
refl 7714
law 7742
subst 7717 7713 7699 7741 7743
+ 7696 1
+ 7426 7730
= 7745 7746
+ 7704 5
+ 7748 1
= 7749 7705
all 7750
spec 23 7408 1258
spec 7751 7410 7752
spec 7747 51 7753
subst 7698 7714 7700 7744 7754
subst 7698 7700 7412 7712 7755
s 7411
= 1 7697
+ 7411 0
s 7759
+ 7696 0
s 7761
= 7762 208
add0 7411
law 7764
refl 7760
law 7766
subst 7763 7759 7411 7765 7767
addS 7411 0
law 7769
subst 7698 7760 7757 7768 7770
refl 7694
law 7772
subst 7758 7694 7757 7771 7773
= 7404 208
= 7403 1
* 1 6072
+ 7777 5
+ 1 7778
* 17 7779
* 5 6050
+ 7781 17
+ 5 7782
* 127 7783
= 7784 1
* 17 7778
+ 70 7786
* 127 7782
+ 163 7788
= 7789 1
+ 7409 7786
+ 6048 7788
= 7792 7437
= 7788 1
* 17 7777
+ 7795 69
* 127 7781
+ 7797 713
= 7798 1
+ 7408 69
+ 7426 713
= 7801 7435
refl 7800
law 7803
subst 7802 69 6072 7682 7804
+ 1 713
= 7798 7806
= 7797 1
* 17 6072
* 1 7809
* 5 6765
= 7811 59
= 6765 1
* 6072 17
spec 7547 17 7548
* 69 17
= 6771 6565
refl 7816
law 7818
subst 7817 69 6072 7682 7819
= 1 6771
* 713 1
* 127 70
= 7822 7823
spec 6308 5 6309
spec 7824 17 7825
subst 7821 7816 7809 7826 7819
subst 7813 7816 7814 7820 7827
subst 7813 7814 7407 7815 7828
refl 7810
law 7830
subst 7812 7809 7407 7829 7831
* 7409 6072
spec 7525 6072 7526
* 70 6072
* 163 6050
= 7836 6051
refl 7835
law 7838
subst 7837 70 7409 7533 7839
= 1 7836
spec 7508 6072 7538
subst 7841 7835 7795 7842 7839
subst 7808 7835 7833 7840 7843
subst 7808 7833 7810 7834 7844
subst 7808 7810 7408 7832 7845
refl 7796
law 7847
subst 7807 7795 7408 7846 7848
subst 7799 7800 7424 7805 7849
+ 7781 1
* 127 7851
+ 7797 657
= 7852 7853
spec 6275 7777 6276
spec 7854 5 7855
subst 7794 7796 7424 7850 7856
refl 7791
law 7858
subst 7793 7786 7424 7857 7859
+ 1 7788
= 7789 7861
refl 7787
law 7863
subst 7862 70 7409 7533 7864
subst 7790 7791 7430 7860 7865
spec 6275 1 6276
spec 5421 7778 7867
subst 7785 7787 7430 7866 7868
subst 7785 7430 7411 7447 7869
= 7403 657
= 7402 1
+ 7778 1
+ 7782 5
= 7874 1
+ 7777 13
+ 7781 8
+ 5 7851
= 7877 7878
* 17 6075
+ 7880 8
+ 7880 1
+ 5 7882
= 7881 7883
all 7884
spec 34 7777 1258
spec 7885 1 7886
spec 7879 5 7887
+ 7777 8
+ 7781 18
= 7890 7851
refl 7889
law 7892
subst 7891 8 13 5623 7893
+ 7782 1
+ 7781 25
= 7895 7896
+ 7880 5
+ 7898 1
= 7899 7881
all 7900
spec 23 7777 1258
spec 7901 5 7902
spec 7897 1 7903
subst 7875 7889 7876 7894 7904
subst 7875 7876 7779 7888 7905
= 7402 13
= 7401 1
* 5 7418
* 17 7421
= 7910 1
+ 5 7777
spec 4710 7777 4711
* 5 7409
+ 5405 7914
* 17 6048
+ 5408 7916
= 7917 1
+ 5 7914
+ 17 7916
= 7920 25
= 7916 1
* 64 17
spec 6378 17 6379
* 59 17
* 69 127
= 7926 6565
refl 7925
law 7928
subst 7927 59 64 7501 7929
= 1 7926
spec 84 17 7511
subst 7931 7925 7914 7932 7929
subst 7922 7925 7923 7930 7933
subst 7922 7923 7777 7924 7934
refl 7919
law 7936
subst 7921 7914 7777 7935 7937
+ 1 7916
= 7917 7939
refl 7915
law 7941
subst 7940 5405 5 5431 7942
subst 7918 7919 7912 7938 7943
spec 5438 7409 5439
subst 7911 7915 7912 7944 7945
subst 7911 7912 7778 7913 7946
= 7401 70
refl 759
law 7949
subst 7948 758 7418 7652 7950
subst 7908 7909 7778 7947 7951
refl 760
law 7953
subst 7907 759 7778 7952 7954
subst 7872 7873 7779 7906 7955
refl 761
law 7957
subst 7871 760 7779 7956 7958
subst 7776 7780 7411 7870 7959
refl 762
law 7961
subst 7775 761 7411 7960 7962
subst 7405 7757 7694 7774 7963
subst 7405 7694 7412 7756 7964
subst 7405 7412 764 7693 7965
gen 7966
gen 7967
gen 7968
mp 768 7399 7969
intro 7970
* 2416 5
* 3357 1
s 7973
= 7972 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
= 58 240
imp 7982 89
all 7983
spec 4150 208 1258
spec 460 1 1258
mp 460 7985 7986
= 128 142
imp 7988 89
all 7989
imp 7990 89
imp 892 201
imp 4035 7992
spec 7055 17 7056
spec 7993 127 7994
+ 208 5
= 7996 17
spec 773 5 1258
+ 6 17
= 7999 1
+ 51 13
+ 183 5
= 1 8002
= 8002 1
+ 51 17
+ 8005 5
= 8006 1
+ 51 18
= 8008 356
refl 6908
law 8010
subst 8009 8 13 5623 8011
+ 8005 1
+ 51 25
= 8013 8014
spec 7456 5 7457
spec 8015 1 8016
subst 8007 6908 8001 8012 8017
= 8002 13
= 183 1
+ 5 51
spec 4710 51 4711
+ 17 51
= 1 8023
= 8023 1
+ 5 0
s 8026
+ 17 0
s 8028
= 8029 208
add0 5
law 8031
refl 8027
law 8033
subst 8030 8026 5 8032 8034
addS 5 0
law 8036
subst 8025 8027 6 8035 8037
refl 8021
law 8039
subst 8024 8021 6 8038 8040
subst 8020 8021 5573 8022 8041
refl 7
law 8043
subst 8019 6 5573 8042 8044
subst 8004 7454 8001 8018 8045
subst 8003 7 8001 8046 8044
+ 356 5
spec 7456 1 7457
spec 7455 5 8049
= 7999 42
= 6 1
+ 1 51
spec 15 1 1258
spec 14 51 8054
= 1 8021
= 8021 1
s 1841
= 8027 208
add0 1
law 8060
refl 8058
law 8062
subst 8059 1841 1 8061 8063
addS 1 0
law 8065
subst 8057 8058 208 8064 8066
refl 8053
law 8068
subst 8056 8053 208 8067 8069
subst 8052 8053 356 8055 8070
refl 7996
law 8072
subst 8051 208 356 8071 8073
subst 8000 8048 8001 8050 8074
subst 8000 8001 7 8047 8075
subst 8000 7 17 1258 8076
mp 7997 7998 8077
intro 8078
mp 775 7995 8079
mp 7991 8080 1258
mp 4732 7987 8081
* 4300 5
s 7322
= 8083 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
* 2416 1
* 2415 2415
* 2415 8093
s 8094
= 8092 8095
imp 8096 89
all 8097
= 356 2415
imp 8099 89
all 8100
imp 8101 89
spec 711 736 1258
= 356 246
imp 8104 89
all 8105
imp 8106 89
imp 648 8107
imp 4915 8108
spec 655 183 1258
spec 8109 240 8110
mp 4911 8111 4946
mp 4197 8112 1258
mp 8102 8103 8113
* 241 491
s 8115
* 8116 5
s 7307
= 8117 8118
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
* 238 17
* 238 4299
* 8126 8127
+ 8128 5
* 4300 8129
= 8130 8084
imp 8131 89
all 8132
imp 8133 89
* 261 5
* 261 2415
* 8135 8136
+ 8137 1
spec 8123 8138 1258
* 2416 8138
* 3357 8137
s 8141
= 8140 8142
spec 8132 8137 1258
= 8130 1
* 2416 8137
+ 8146 8092
* 4300 8128
+ 8148 8083
= 8149 1
+ 8146 8095
* 4299 4299
* 4299 8152
s 8153
+ 8148 8154
= 8155 1
* 845 8137
s 8157
+ 8146 8158
* 3270 8128
s 8160
+ 8148 8161
= 8162 1
+ 2416 845
* 8164 8137
s 8165
+ 4300 3270
* 8167 8128
s 8168
* 1 8128
s 8170
= 8169 8171
= 1 3386
= 3386 1
+ 261 183
* 8175 485
s 8176
+ 238 261
* 8178 376
s 8179
= 8180 1
+ 2415 845
s 8182
= 1 8167
+ 4300 1
+ 4299 1
s 8186
= 8185 8187
spec 11 2415 1258
spec 8188 845 8189
refl 8164
law 8191
subst 8184 8164 8183 8190 8192
= 8180 208
* 8178 1
+ 249 266
= 8195 8196
+ 241 5
* 8198 1
* 241 1
+ 8200 59
= 8199 8201
all 8202
spec 80 261 1258
spec 8203 183 8204
spec 8197 485 8205
refl 8177
law 8207
subst 8194 8176 8182 8206 8208
subst 8181 8183 8164 8193 8209
* 1 376
s 8211
= 3386 8212
+ 261 17
s 8214
= 1 8178
addS 261 17
law 8217
refl 8175
law 8219
subst 8216 8175 8215 8218 8220
= 241 208
+ 238 127
= 1 8223
refl 8214
law 8225
subst 8224 8214 142 1258 8226
refl 238
law 8228
subst 8222 142 8214 8227 8229
subst 5585 8215 8175 8221 8230
refl 3357
law 8232
subst 8213 238 8175 8231 8233
subst 8174 8177 8164 8210 8234
subst 8173 3357 8164 8235 8233
refl 8166
law 8237
subst 8172 8164 3357 8236 8238
+ 8146 8157
s 8240
+ 8148 8160
s 8242
= 8243 208
= 1 8168
* 8167 1
* 4300 1
* 3270 1
+ 8247 8248
= 8246 8249
+ 8116 5
* 8251 1
* 8116 1
+ 8253 59
= 8252 8254
all 8255
spec 80 2416 1258
spec 8256 845 8257
spec 8250 8137 8258
refl 8165
law 8260
subst 8245 8165 8240 8259 8261
refl 8241
law 8263
subst 8244 8240 8165 8262 8264
addS 8146 8157
law 8266
subst 8163 8241 8166 8265 8267
subst 8163 8166 8142 8239 8268
+ 8148 208
= 8155 8270
= 1 8160
= 8160 1
* 183 8135
* 485 8136
* 8274 8275
* 376 8127
* 1 8277
= 8278 8153
* 261 8126
= 1 8280
= 8280 1
* 183 5
* 261 8283
* 261 17
* 238 8285
= 8286 249
refl 8284
law 8288
subst 8287 8283 485 1258 8289
+ 7781 6048
+ 6072 8291
+ 5 8292
= 1 8286
= 8286 1
+ 5 6072
* 6217 8296
* 5554 6055
= 8298 1
+ 8296 8291
+ 6055 1
+ 17 7473
= 8301 8302
spec 5310 6072 5311
spec 8303 8291 8304
* 51 8296
* 127 8296
+ 8306 8307
* 51 6055
* 142 6055
+ 8309 8310
= 8311 1
+ 8296 8307
+ 6055 8310
= 8314 8301
= 8310 1
+ 6048 7781
+ 1 6073
= 7441 8318
spec 15 6048 1258
spec 8319 7781 8320
* 127 6072
+ 163 8322
* 142 6050
+ 161 8324
= 8325 1
+ 6048 8322
+ 6073 8324
= 8328 7441
= 8324 1
* 5 713
* 17 6043
= 8332 70
refl 8331
law 8334
subst 8333 713 6050 6470 8335
* 6048 17
* 6073 1
* 17 5919
= 8338 8339
spec 7509 127 7510
spec 8340 17 8341
* 163 17
* 161 127
= 8344 6565
refl 8343
law 8346
subst 8345 163 6048 6806 8347
= 1 8344
* 161 1
* 142 70
= 8350 8351
spec 6781 5 6782
spec 8352 17 8353
subst 8349 8343 8322 8354 8347
subst 8330 8343 8337 8348 8355
subst 8330 8337 8331 8342 8356
subst 8330 8331 7781 8336 8357
refl 8327
law 8359
subst 8329 8322 7781 8358 8360
+ 1 8324
= 8325 8362
refl 8323
law 8364
subst 8363 163 6048 6806 8365
subst 8326 8327 8317 8361 8366
* 142 25
+ 161 5919
= 8368 8369
* 240 8
+ 5921 5570
= 8371 8372
all 8373
spec 74 127 1258
spec 8374 5 8375
spec 8370 6072 8376
subst 8316 8323 8317 8367 8377
subst 8316 8317 8291 8321 8378
refl 8313
law 8380
subst 8315 8307 8291 8379 8381
+ 1 8310
= 8311 8383
= 8309 1
* 51 6072
+ 357 8386
+ 2296 6852
= 8388 1
+ 5 8386
+ 17 6852
= 8391 25
spec 56 6072 1258
refl 8390
law 8394
subst 8392 8386 6072 8393 8395
+ 1 6852
= 8388 8397
refl 8387
law 8399
subst 8398 357 5 6866 8400
subst 8389 8390 8296 8396 8401
spec 6873 6072 6879
subst 8385 8387 8296 8402 8403
refl 8308
law 8405
subst 8384 8306 8296 8404 8406
subst 8312 8313 8300 8382 8407
spec 6974 8296 6975
subst 8299 8308 8300 8408 8409
subst 8299 8300 8293 8305 8410
* 6217 8283
* 5554 8285
= 8413 6972
= 8285 1
* 8005 5
* 6217 17
= 8417 1
+ 357 69
+ 2296 713
= 8420 1
+ 5 69
+ 17 713
= 8423 25
refl 8422
law 8425
subst 8424 69 6072 7682 8426
= 8420 7806
refl 8419
law 8429
subst 8428 357 5 6866 8430
subst 8421 8422 8296 8427 8431
= 6953 6956
spec 5577 17 5578
spec 8433 5 8434
subst 8418 8419 8296 8432 8435
= 8285 7409
= 261 1
spec 3839 51 3840
= 1 6424
= 6424 1
= 6429 208
add0 17
law 8443
refl 8029
law 8445
subst 8442 8028 17 8444 8446
addS 17 0
law 8448
subst 8441 8029 183 8447 8449
refl 8023
law 8451
subst 8440 8023 183 8450 8452
subst 8438 8023 8005 8439 8453
refl 8283
law 8455
subst 8437 183 8005 8454 8456
subst 8415 8416 8296 8436 8457
refl 8412
law 8459
subst 8414 8283 8296 8458 8460
* 1 8285
= 8286 8462
subst 8463 261 6217 6442 8289
subst 8295 8412 8297 8461 8464
subst 8295 8297 8293 8411 8465
subst 8294 8284 8293 8466 8289
+ 5 6048
* 8005 8468
+ 17 6073
* 6217 8470
= 8471 1
+ 6072 7781
+ 8468 8473
+ 6050 7880
+ 8470 8475
= 8476 1
+ 6048 8473
+ 5 8478
+ 6073 8475
+ 17 8480
= 8481 25
= 8480 1
+ 6072 8317
+ 6073 7880
+ 6050 8485
= 8486 7473
refl 8484
law 8488
subst 8487 8317 8291 8321 8489
+ 6073 7473
+ 6050 7441
= 8491 8492
+ 6188 8
+ 6188 1
+ 5 8495
= 8494 8496
all 8497
spec 34 6048 1258
spec 8498 6072 8499
spec 8493 7781 8500
subst 8483 8484 8292 8490 8501
refl 8479
law 8503
subst 8482 8478 8292 8502 8504
+ 8470 1
+ 17 7441
= 8506 8507
spec 5310 6048 5311
spec 8508 8473 8509
subst 8477 8479 8293 8505 8510
* 51 8468
* 17 8468
+ 8512 8513
* 51 8470
* 127 8470
+ 8515 8516
= 8517 1
+ 8468 8513
+ 8470 8516
= 8520 8506
= 8516 1
+ 69 7916
* 127 6073
+ 713 8524
= 8525 1
+ 6072 7916
+ 6050 8524
= 8528 7473
= 8524 1
* 6072 127
spec 7547 127 7548
* 713 142
= 8533 5911
refl 7926
law 8535
subst 8534 69 6072 7682 8536
= 1 8533
spec 7824 127 7825
subst 8538 7926 7916 8539 8536
subst 8530 7926 8531 8537 8540
subst 8530 8531 7781 8532 8541
refl 8527
law 8543
subst 8529 7916 7781 8542 8544
+ 1 8524
= 8525 8546
refl 8523
law 8548
subst 8547 69 6072 7682 8549
subst 8526 8527 8473 8545 8550
* 127 25
+ 713 657
= 8552 8553
spec 6275 5 6276
spec 8554 6048 8555
subst 8522 8523 8473 8551 8556
refl 8519
law 8558
subst 8521 8513 8473 8557 8559
+ 1 8516
= 8517 8561
= 8515 1
+ 357 7584
* 51 6073
+ 2296 8565
= 8566 1
+ 5 7584
+ 17 8565
= 8569 25
spec 56 6048 1258
refl 8568
law 8572
subst 8570 7584 6048 8571 8573
+ 1 8565
= 8566 8575
refl 8564
law 8577
subst 8576 357 5 6866 8578
subst 8567 8568 8468 8574 8579
spec 6873 6048 6879
subst 8563 8564 8468 8580 8581
refl 8514
law 8583
subst 8562 8512 8468 8582 8584
subst 8518 8519 8474 8560 8585
spec 8433 8468 8434
subst 8472 8514 8474 8586 8587
subst 8472 8474 8293 8511 8588
* 8005 8135
* 6217 8126
= 8591 6953
= 8126 1
* 6217 5
* 5554 17
= 8595 1
+ 357 163
+ 2296 161
= 8598 1
+ 5 163
+ 17 161
= 8601 25
refl 8600
law 8603
subst 8602 163 6048 6806 8604
+ 1 161
= 8598 8606
refl 8597
law 8608
subst 8607 357 5 6866 8609
subst 8599 8600 8468 8605 8610
spec 6974 5 6975
subst 8596 8597 8468 8611 8612
= 8126 7409
refl 8135
law 8615
subst 8614 261 6217 6442 8616
subst 8593 8594 8468 8613 8617
refl 8590
law 8619
subst 8592 8135 8468 8618 8620
* 1 8126
= 8280 8622
refl 8274
law 8624
subst 8623 183 8005 8454 8625
subst 8282 8590 8469 8621 8626
subst 8282 8469 8293 8589 8627
subst 8282 8293 8284 8467 8628
subst 8282 8284 2415 8290 8629
subst 8281 8274 2415 8630 8625
* 4299 1
= 8632 8153
= 1 8277
= 8277 1
* 485 261
* 8636 2415
* 376 238
* 8638 4299
* 1 4299
= 8639 8640
* 376 1
= 8642 8211
spec 66 485 1258
spec 8643 261 8644
refl 8637
law 8646
subst 8641 8636 2415 8645 8647
= 1 8639
* 8638 1
* 376 249
= 8650 8651
* 491 5
* 8653 1
* 491 59
= 8654 8655
all 8656
spec 86 485 1258
spec 8657 261 8658
spec 8652 2415 8659
subst 8649 8637 8275 8660 8647
subst 8635 8637 8093 8648 8661
refl 8275
law 8663
subst 8634 8275 8093 8662 8664
refl 8094
law 8666
subst 8633 8093 8275 8665 8667
subst 8279 2415 8274 8631 8668
* 8126 1
* 3270 8670
* 8280 8642
= 8671 8672
* 3316 59
* 491 1
* 246 8675
= 8674 8676
all 8677
* 241 17
* 8679 59
* 557 70
= 8680 8681
all 8682
all 8683
spec 719 183 1258
spec 8684 485 8685
spec 8678 8135 8686
spec 8673 8136 8687
subst 8273 8276 8094 8669 8688
refl 8157
law 8690
subst 8272 8157 8094 8689 8691
refl 8151
law 8693
subst 8271 8094 8157 8692 8694
subst 8156 8159 8142 8269 8695
+ 8148 1
= 8149 8697
refl 8147
law 8699
subst 8698 8092 8095 1258 8700
subst 8150 8151 8142 8696 8701
+ 8128 1
* 4300 8703
+ 8148 8247
= 8704 8705
* 8116 8
+ 8117 8253
= 8707 8708
all 8709
spec 74 2416 1258
spec 8710 8137 8711
spec 8706 1 8712
subst 8145 8147 8142 8702 8713
mp 8143 8144 8714
intro 8715
mp 8134 8139 8716
intro 8717
mp 8125 1258 8718
intro 8719
gen 8720
mp 8098 8114 8721
intro 8722
dne 8723
mp 8091 1258 8724
intro 8725
gen 8726
mp 7984 8082 8727
intro 8728
dne 8729
mp 7981 1258 8730
intro 8731
gen 8732
mp 233 1258 8733
intro 8734
dne 8735
intro 8736
intro 8737
intro 8738
intro 8739
gen 8740
gen 8741
gen 8742
gen 8743
mp 757 7971 8744
intro 8745
* 6043 69
= 8747 1
* 127 83
* 127 69
* 142 8750
= 8751 1
* 127 6377
* 161 163
= 1 8754
spec 8352 70 8353
refl 715
law 8757
subst 8755 715 8753 8756 8758
= 8751 5919
= 8750 1
* 17 163
= 1 8762
= 8762 1
= 8762 70
refl 6377
law 8766
subst 8765 70 7409 7533 8767
subst 8764 7914 7777 7935 8768
subst 8763 6377 7777 8769 8767
* 17 64
= 8322 1
* 1 69
= 8331 59
refl 8773
law 8775
subst 8774 69 6072 7682 8776
* 7409 5
spec 7525 5 7526
* 70 5
= 8343 7409
refl 8780
law 8782
subst 8781 70 7409 7533 8783
= 1 8343
spec 7508 5 7538
subst 8785 8780 8771 8786 8783
subst 8772 8780 8778 8784 8787
subst 8772 8778 8773 8779 8788
subst 8772 8773 7777 8777 8789
= 8750 657
refl 83
law 8792
subst 8791 59 64 7501 8793
subst 8761 8771 7777 8790 8794
subst 8761 7777 6377 8770 8795
refl 8749
law 8797
subst 8760 83 6377 8796 8798
subst 8752 8753 715 8759 8799
spec 6780 59 6783
subst 8748 8749 715 8800 8801
gen 8802
gen 8803
gen 8804
gen 8805
mp 720 8746 8806
intro 8807
spec 702 1 1258
mp 648 8809 1258
* 183 1
* 17 7406
s 8812
= 8811 8813
imp 8814 89
all 8815
imp 8816 89
s 59
* 6 8818
= 8819 706
spec 8815 8818 1258
s 64
* 208 8822
* 1 1
* 1 8824
s 8825
= 8823 8826
subst 1541 5 208 1258 1543
* 6 5
s 8829
* 389 8830
= 8831 1
+ 8824 8825
+ 8824 8833
+ 8824 8834
+ 1 8835
+ 1 8836
+ 1 8837
+ 51 8838
+ 51 8839
* 208 208
* 208 8841
s 8842
* 6 6
* 6 8844
s 8845
= 1 8846
= 8846 1
+ 8839 51
+ 704 705
+ 704 8850
+ 704 8851
+ 5 8852
+ 5 8853
+ 5 8854
+ 51 8855
+ 8856 51
= 8857 1
+ 8838 51
+ 51 8859
+ 8855 51
+ 51 8861
= 8862 356
= 8861 1
+ 51 8837
+ 1 8865
spec 6909 8837 6911
+ 8837 51
+ 1 8868
+ 8854 51
+ 5 8870
= 8871 8
= 8870 1
+ 51 8836
+ 1 8874
spec 6909 8836 6911
+ 8836 51
+ 1 8877
+ 8853 51
+ 5 8879
= 8880 8
= 8879 1
+ 51 8835
+ 1 8883
spec 6909 8835 6911
+ 8835 51
+ 1 8886
+ 8852 51
+ 5 8888
= 8889 8
= 8888 1
+ 51 8834
+ 8824 8892
+ 704 356
+ 704 1
+ 51 8895
= 8894 8896
+ 7406 8
+ 7406 1
+ 5 8899
= 8898 8900
all 8901
spec 34 8824 1258
spec 8902 51 8903
spec 8897 8834 8904
+ 8834 51
+ 8824 8906
+ 8851 51
+ 704 8908
= 8909 8895
= 8908 1
+ 51 8833
+ 8824 8912
spec 8897 8833 8904
+ 8833 51
+ 8824 8915
+ 8850 51
+ 704 8917
= 8918 8895
= 8917 1
+ 51 8825
+ 8824 8921
spec 8897 8825 8904
+ 8825 51
+ 8824 8924
+ 705 51
+ 704 8926
= 8927 8895
+ 705 1
+ 1 705
= 8929 8930
spec 15 8825 1258
spec 8931 51 8932
refl 8925
law 8934
subst 8928 8924 8921 8933 8935
+ 8850 1
+ 704 8929
= 8937 8938
+ 7406 5
+ 8940 1
= 8941 8898
all 8942
spec 23 8824 1258
spec 8943 8825 8944
spec 8939 51 8945
subst 8920 8925 8922 8936 8946
subst 8920 8922 8912 8923 8947
refl 8916
law 8949
subst 8919 8915 8912 8948 8950
+ 8851 1
+ 704 8937
= 8952 8953
spec 8943 8833 8944
spec 8954 51 8955
subst 8911 8916 8913 8951 8956
subst 8911 8913 8892 8914 8957
refl 8907
law 8959
subst 8910 8906 8892 8958 8960
+ 8852 1
+ 704 8952
= 8962 8963
spec 8943 8834 8944
spec 8964 51 8965
subst 8891 8907 8893 8961 8966
subst 8891 8893 8883 8905 8967
refl 8887
law 8969
subst 8890 8886 8883 8968 8970
+ 8853 1
+ 5 8962
= 8972 8973
spec 22 8835 5353
spec 8974 51 8975
subst 8882 8887 8884 8971 8976
subst 8882 8884 8874 8885 8977
refl 8878
law 8979
subst 8881 8877 8874 8978 8980
+ 8854 1
+ 5 8972
= 8982 8983
spec 22 8836 5353
spec 8984 51 8985
subst 8873 8878 8875 8981 8986
subst 8873 8875 8865 8876 8987
refl 8869
law 8989
subst 8872 8868 8865 8988 8990
+ 8855 1
+ 5 8982
= 8992 8993
spec 22 8837 5353
spec 8994 51 8995
subst 8864 8869 8866 8991 8996
subst 8864 8866 8839 8867 8997
refl 8860
law 8999
subst 8863 8859 8839 8998 9000
+ 8856 1
+ 51 8992
= 9002 9003
spec 7456 8838 7457
spec 9004 51 9005
subst 8858 8860 8840 9001 9006
s 8839
= 1 8857
+ 8839 0
s 9010
+ 8856 0
s 9012
= 9013 208
add0 8839
law 9015
refl 9011
law 9017
subst 9014 9010 8839 9016 9018
addS 8839 0
law 9020
subst 8858 9011 9008 9019 9021
refl 8849
law 9023
subst 9009 8849 9008 9022 9024
= 8846 208
= 8845 1
+ 1 8824
+ 1 9028
+ 51 9029
* 356 9030
+ 5 704
+ 5 9032
+ 51 9033
* 5573 9034
= 9035 1
+ 1 8834
+ 9030 9037
+ 5 8851
+ 9034 9039
= 9040 1
+ 9029 9037
+ 51 9042
+ 9033 9039
+ 51 9044
= 9045 356
= 9044 1
+ 9028 9037
+ 1 9048
+ 9032 9039
+ 5 9050
= 9051 8
= 9050 1
+ 8824 9037
+ 1 9054
+ 704 9039
+ 5 9056
= 9057 8
+ 704 8
+ 5 8895
= 9059 9060
spec 8902 1 8903
spec 9061 8834 9062
refl 9055
law 9064
subst 9058 9054 8836 9063 9065
+ 9032 1
= 9067 9060
spec 22 8824 5353
spec 9068 9037 9069
subst 9053 9055 8837 9066 9070
refl 9049
law 9072
subst 9052 9048 8837 9071 9073
+ 9033 1
+ 5 9067
= 9075 9076
spec 22 9028 5353
spec 9077 9037 9078
subst 9047 9049 8838 9074 9079
refl 9043
law 9081
subst 9046 9042 8838 9080 9082
+ 9034 1
+ 51 9075
= 9084 9085
spec 7456 9029 7457
spec 9086 9037 9087
subst 9041 9043 8839 9083 9088
* 51 9030
* 1 9030
+ 9090 9091
* 51 9034
* 5 9034
+ 9093 9094
= 9095 1
+ 9030 9091
+ 9034 9094
= 9098 9084
= 9094 1
* 1 9029
+ 52 9101
* 5 9033
+ 5405 9103
= 9104 1
+ 1 9101
+ 5 9103
= 9107 8
= 9103 1
* 1 9028
+ 8824 9110
* 5 9032
+ 704 9112
= 9113 8895
* 5 8
+ 704 59
= 9115 9116
spec 73 1 5459
spec 9117 8824 9118
refl 9111
law 9120
subst 9114 9110 8833 9119 9121
spec 9117 9028 9118
subst 9109 9111 8834 9122 9123
refl 9106
law 9125
subst 9108 9101 8834 9124 9126
+ 1 9103
= 9104 9128
refl 9102
law 9130
subst 9129 52 1 5467 9131
subst 9105 9106 9037 9127 9132
spec 5474 9029 5475
subst 9100 9102 9037 9133 9134
refl 9097
law 9136
subst 9099 9091 9037 9135 9137
+ 1 9094
= 9095 9139
= 9093 1
* 51 9029
+ 7581 9142
* 51 9033
+ 7581 9144
= 9145 1
+ 51 9142
+ 51 9144
= 9148 356
= 9144 1
* 51 9028
+ 55 9151
* 51 9032
+ 357 9153
= 9154 1
+ 1 9151
+ 5 9153
= 9157 8
= 9153 1
* 51 8824
+ 55 9160
* 51 704
+ 357 9162
= 9163 1
+ 1 9160
+ 5 9162
= 9166 8
spec 56 8824 1258
refl 9165
law 9169
subst 9167 9160 8824 9168 9170
+ 1 9162
= 9163 9172
refl 9161
law 9174
subst 9173 55 1 5978 9175
subst 9164 9165 9028 9171 9176
spec 6877 1 6878
spec 6876 8824 9178
subst 9159 9161 9028 9177 9179
refl 9156
law 9181
subst 9158 9151 9028 9180 9182
+ 1 9153
= 9154 9184
refl 9152
law 9186
subst 9185 55 1 5978 9187
subst 9155 9156 9029 9183 9188
spec 6876 9028 9178
subst 9150 9152 9029 9189 9190
refl 9147
law 9192
subst 9149 9142 9029 9191 9193
+ 1 9144
= 9145 9195
refl 9143
law 9197
subst 9196 7581 51 7596 9198
subst 9146 9147 9030 9194 9199
spec 7603 9029 7604
subst 9141 9143 9030 9200 9201
refl 9092
law 9203
subst 9140 9090 9030 9202 9204
subst 9096 9097 9038 9138 9205
spec 5577 1 5578
spec 5576 9030 9207
subst 9036 9092 9038 9206 9208
subst 9036 9038 8839 9089 9209
* 356 8841
* 5573 8844
= 9212 5574
= 8844 1
* 356 356
* 5573 5573
= 9216 1
+ 356 9028
spec 7455 9028 8049
* 1 356
+ 7601 9220
* 51 5573
* 5 5573
+ 9222 9223
= 9224 1
+ 356 9220
+ 5573 9223
= 9227 7454
= 9223 1
+ 52 8824
+ 5405 704
+ 1 704
= 9231 9232
refl 9230
law 9234
subst 9233 52 1 5467 9235
spec 5474 1 5475
subst 9229 9230 9028 9236 9237
refl 9226
law 9239
subst 9228 9220 9028 9238 9240
+ 1 9223
= 9224 9242
= 9222 1
+ 7581 357
= 9245 1
+ 51 55
+ 51 357
= 9248 356
refl 9247
law 9250
subst 9249 55 1 5978 9251
+ 1 357
= 9245 9253
refl 7602
law 9255
subst 9254 7581 51 7596 9256
subst 9246 9247 356 9252 9257
spec 7603 1 7604
subst 9244 7602 356 9258 9259
refl 9221
law 9261
subst 9243 7601 356 9260 9262
subst 9225 9226 9218 9241 9263
spec 5576 356 9207
subst 9217 9221 9218 9264 9265
subst 9217 9218 9030 9219 9266
* 356 208
* 5573 6
= 9269 5574
refl 9268
law 9271
subst 9270 208 356 8071 9272
* 1 6
= 8844 9274
refl 8841
law 9276
subst 9275 208 356 8071 9277
subst 9214 9268 9215 9273 9278
subst 9214 9215 9030 9267 9279
refl 9211
law 9281
subst 9213 8841 9030 9280 9282
* 1 8844
= 8845 9284
refl 8842
law 9286
subst 9285 208 356 8071 9287
subst 9027 9211 9031 9283 9288
subst 9027 9031 8839 9210 9289
refl 8843
law 9291
subst 9026 8842 8839 9290 9292
subst 8848 9008 8849 9025 9293
subst 8848 8849 8840 9007 9294
subst 8847 8843 8840 9295 9292
+ 51 356
+ 51 9028
* 9297 9298
+ 51 5573
+ 51 9032
* 9300 9301
= 9302 1
+ 1 9037
+ 51 9304
+ 9298 9305
+ 5 9039
+ 51 9307
+ 9301 9308
= 9309 1
+ 9028 9305
+ 51 9311
+ 9032 9308
+ 51 9313
= 9314 356
= 9313 1
+ 8824 9305
+ 1 9317
+ 704 9308
+ 5 9319
= 9320 8
= 9319 1
+ 8824 9304
+ 51 9323
+ 704 9307
+ 51 9325
= 9326 356
= 9325 1
spec 9061 9037 9062
subst 9328 9055 8837 9066 9329
refl 9324
law 9331
subst 9327 9323 8837 9330 9332
spec 8897 9304 8904
subst 9322 9324 8865 9333 9334
refl 9318
law 9336
subst 9321 9317 8865 9335 9337
spec 9068 9305 9069
subst 9316 9318 8866 9338 9339
subst 9316 8866 8839 8867 9340
refl 9312
law 9342
subst 9315 9311 8839 9341 9343
+ 9301 1
+ 51 9067
= 9345 9346
spec 7456 9028 7457
spec 9347 9305 9348
subst 9310 9312 8840 9344 9349
* 51 9298
* 356 9298
+ 9351 9352
* 51 9301
* 5573 9301
+ 9354 9355
= 9356 1
+ 9298 9352
+ 9301 9355
= 9359 9345
= 9355 1
+ 1 8833
+ 9298 9362
+ 5 8850
+ 9301 9364
= 9365 1
+ 9028 9362
+ 51 9367
+ 9032 9364
+ 51 9369
= 9370 356
= 9369 1
+ 8824 9362
+ 1 9373
+ 704 9364
+ 5 9375
= 9376 8
spec 9061 8833 9062
refl 9374
law 9379
subst 9377 9373 9037 9378 9380
spec 9068 9362 9069
subst 9372 9374 9304 9381 9382
refl 9368
law 9384
subst 9371 9367 9304 9383 9385
spec 9347 9362 9348
subst 9366 9368 9305 9386 9387
* 1 9298
+ 9351 9389
* 5 9301
+ 9354 9391
= 9392 1
+ 9298 9389
+ 9301 9391
= 9395 9345
= 9391 1
+ 52 9110
+ 5405 9112
= 9399 1
+ 1 9110
+ 5 9112
= 9402 8
refl 9401
law 9404
subst 9403 9110 8833 9119 9405
+ 1 9112
= 9399 9407
refl 9398
law 9409
subst 9408 52 1 5467 9410
subst 9400 9401 9362 9406 9411
spec 5474 9028 5475
subst 9397 9398 9362 9412 9413
refl 9394
law 9415
subst 9396 9389 9362 9414 9416
+ 1 9391
= 9392 9418
= 9354 1
+ 7581 9151
+ 7581 9153
= 9422 1
+ 51 9151
+ 51 9153
= 9425 356
refl 9424
law 9427
subst 9426 9151 9028 9180 9428
= 9422 9184
refl 9421
law 9431
subst 9430 7581 51 7596 9432
subst 9423 9424 9298 9429 9433
spec 7603 9028 7604
subst 9420 9421 9298 9434 9435
refl 9390
law 9437
subst 9419 9351 9298 9436 9438
subst 9393 9394 9363 9417 9439
spec 5576 9298 9207
subst 9361 9390 9363 9440 9441
subst 9361 9363 9305 9388 9442
refl 9358
law 9444
subst 9360 9352 9305 9443 9445
+ 1 9355
= 9356 9447
refl 9353
law 9449
subst 9448 9351 9298 9436 9450
subst 9357 9358 9306 9446 9451
* 9300 1
+ 55 5574
= 9453 9454
spec 5577 356 5578
spec 9455 9298 9456
subst 9303 9353 9306 9452 9457
subst 9303 9306 8840 9350 9458
* 208 1
s 9460
* 9297 9461
* 9300 8830
= 9463 9453
= 8830 1
+ 9028 51
+ 9032 51
= 9467 1
+ 51 8824
+ 1 9469
spec 6909 8824 6911
+ 8824 51
+ 1 9472
+ 704 51
+ 5 9474
= 9475 8
= 8895 9232
spec 15 8824 1258
spec 9477 51 9478
refl 9473
law 9480
subst 9476 9472 9469 9479 9481
spec 9068 51 9069
subst 9468 9473 9470 9482 9483
subst 9468 9470 9298 9471 9484
s 9028
= 1 9467
+ 9028 0
s 9488
+ 9032 0
s 9490
= 9491 208
add0 9028
law 9493
refl 9489
law 9495
subst 9492 9488 9028 9494 9496
addS 9028 0
law 9498
subst 9468 9489 9486 9497 9499
refl 9466
law 9501
subst 9487 9466 9486 9500 9502
= 8830 208
= 8829 1
* 356 1
* 5573 5
= 9507 1
+ 55 8824
+ 357 704
= 9510 9232
refl 9509
law 9512
subst 9511 55 1 5978 9513
spec 5576 1 9207
subst 9508 9509 9028 9514 9515
= 8829 64
refl 9460
law 9518
subst 9517 208 356 8071 9519
subst 9505 9506 9028 9516 9520
refl 9461
law 9522
subst 9504 9460 9028 9521 9523
subst 9465 9486 9466 9503 9524
subst 9465 9466 9298 9485 9525
refl 9462
law 9527
subst 9464 9461 9298 9526 9528
* 1 8830
= 8831 9530
s 208
= 389 1
+ 356 51
+ 5573 51
= 9535 1
+ 51 8053
+ 51 8021
= 9538 356
refl 9537
law 9540
subst 9539 8053 356 8055 9541
spec 7455 51 8049
subst 9536 9537 9297 9542 9543
s 356
= 1 9535
+ 356 0
s 9547
+ 5573 0
s 9549
= 9550 208
add0 356
law 9552
refl 9548
law 9554
subst 9551 9547 356 9553 9555
addS 356 0
law 9557
subst 9536 9548 9545 9556 9558
refl 9534
law 9560
subst 9546 9534 9545 9559 9561
= 389 208
refl 9532
law 9564
subst 9563 208 356 8071 9565
subst 9533 9545 9534 9562 9566
subst 9533 9534 9297 9544 9567
* 9532 9461
refl 9569
law 9570
subst 9531 9532 9297 9568 9571
subst 8832 9462 9299 9529 9572
subst 8832 9299 8840 9459 9573
subst 8832 8840 8843 9296 9574
subst 8827 208 5 8828 9575
mp 8820 8821 9576
intro 9577
mp 8817 1258 9578
intro 9579
gen 9580
mp 211 8810 9581
intro 9582
dne 9583
intro 9584
gen 9585
mp 712 8808 9586
intro 9587
spec 213 1 1258
imp 648 1643
spec 204 0 1258
spec 9590 1 9591
mp 648 9592 1258
mp 1642 9593 1565
intro 9594
mp 207 9589 9595
intro 9596
gen 9597
mp 703 9588 9598
intro 9599
= 8 261
imp 9601 89
all 9602
imp 9603 89
imp 9604 687
imp 648 9605
all 9606
imp 9607 691
imp 9608 89
imp 9609 89
imp 648 9610
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
imp 699 9615
all 9616
= 8 0
imp 9618 89
all 9619
imp 9620 89
imp 9621 687
imp 648 9622
all 9623
imp 9624 215
imp 9625 89
imp 9626 89
imp 648 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
ind 699
= 59 183
imp 9634 89
all 9635
imp 9636 89
imp 9621 9637
imp 648 9638
all 9639
imp 117 89
imp 9640 9641
imp 9642 89
imp 9643 89
imp 460 9644
imp 9645 89
spec 9630 208 1258
mp 460 1258 7986
= 356 0
imp 9649 89
all 9650
imp 9651 89
spec 196 0 1258
imp 123 648
imp 644 9654
all 9655
spec 140 51 1258
spec 9656 1 9657
spec 9655 0 9658
mp 648 9659 1258
mp 9621 9660 1258
mp 9652 9653 9661
intro 9662
dne 9663
intro 9664
intro 9665
gen 9666
mp 9640 1258 9667
mp 117 9668 4676
intro 9669
mp 9643 9648 9670
intro 9671
mp 9646 9647 9672
intro 9673
mp 9632 9633 9674
= 8 238
imp 9676 89
all 9677
imp 9678 89
imp 9679 687
imp 648 9680
all 9681
imp 892 89
imp 9682 9683
imp 9684 89
imp 9685 89
imp 648 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
* 5 183
= 356 9692
imp 9693 89
all 9694
imp 9695 89
* 17 261
= 59 9697
imp 9698 89
all 9699
imp 9700 89
imp 9604 9701
imp 648 9702
all 9703
= 128 9692
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
imp 9704 9709
imp 9710 89
imp 9711 89
imp 9696 9712
imp 9713 89
spec 9689 9274 1258
= 356 183
imp 9716 89
all 9717
imp 9718 89
spec 655 1 1258
spec 654 6 9720
mp 648 9721 1258
spec 460 5 1258
mp 9719 9722 9723
mp 9696 1258 9724
= 1 183
imp 9726 89
= 70 127
imp 9728 89
all 9729
imp 9730 89
= 70 163
imp 9732 89
all 9733
imp 9734 89
imp 9731 9735
spec 668 1 1258
spec 667 5 9737
spec 9736 183 9738
imp 728 384
imp 648 9740
spec 9741 1 1258
mp 648 9742 1258
spec 670 17 7288
spec 224 183 7286
mp 9604 9745 1258
mp 9727 9746 1258
mp 278 9744 9747
mp 683 9743 9748
mp 687 9739 9749
mp 9701 1258 9750
intro 9751
= 64 9692
spec 9699 5 1258
= 7409 9697
subst 1540 1 183 1258 1556
* 1 261
= 266 9757
spec 66 183 1258
spec 9758 5 9759
subst 9755 183 1 9756 9760
mp 9753 9754 9761
intro 9762
mp 9701 1258 9763
intro 9764
mp 9727 9752 9765
intro 9766
dne 9767
intro 9768
intro 9769
gen 9770
mp 9704 1258 9771
= 8 9692
imp 9773 89
all 9774
imp 9775 89
spec 1630 1 1631
spec 4856 9274 9777
mp 136 9778 1258
spec 678 1 1258
spec 677 6 9780
mp 9719 9781 9723
mp 9776 9779 9782
mp 9708 9772 9783
intro 9784
mp 9711 9725 9785
intro 9786
mp 9714 9715 9787
intro 9788
intro 9789
mp 136 1258 1258
intro 9791
intro 9792
mp 692 1258 9793
intro 9794
dne 9795
mp 136 9790 9796
intro 9797
mp 690 1258 1258
intro 9799
intro 9800
mp 692 1258 9801
intro 9802
dne 9803
mp 690 9798 9804
intro 9805
mp 693 1258 1258
intro 9807
intro 9808
mp 695 1258 9809
intro 9810
dne 9811
mp 693 9806 9812
intro 9813
mp 695 1258 4013
intro 9815
dne 9816
mp 648 9814 9817
intro 9818
mp 696 9819 1258
mp 9691 1258 9820
intro 9821
gen 9822
mp 698 1258 9823
intro 9824
dne 9825
intro 9826
gen 9827
mp 9617 9675 9828
gen 9829
mp 701 9600 9830
intro 9831
+ 5408 1
= 9833 69
imp 9834 89
all 9835
imp 9836 89
= 25 5408
imp 9838 89
all 9839
imp 9840 89
= 128 6262
imp 9842 89
all 9843
imp 9844 89
+ 6262 1
= 9846 5
imp 9847 89
all 9848
imp 9849 89
imp 9850 136
imp 9845 9851
spec 4857 5405 4858
spec 9852 59 9853
= 5 5405
imp 1517 136
spec 125 5 1258
spec 9856 5405 9857
= 1 5408
refl 5405
law 9860
subst 9859 5405 5 5431 9861
mp 9855 9858 9862
mp 9841 9854 9863
= 9846 163
imp 9865 89
all 9866
imp 9867 89
imp 648 9868
imp 7099 9869
= 162 1634
imp 9871 89
all 9872
imp 9873 89
imp 123 9874
imp 4907 9875
all 9876
= 1619 127
imp 9878 89
all 9879
imp 9880 89
* 240 17
+ 9882 1
= 9883 163
imp 9884 89
all 9885
imp 9886 89
imp 123 9887
imp 9881 9888
all 9889
all 9890
spec 172 5 1258
spec 9891 5 9892
spec 9877 51 9893
spec 9870 1 9894
mp 4048 9895 4050
mp 648 9896 1258
mp 9837 9864 9897
intro 9898
gen 9899
gen 9900
mp 679 9832 9901
intro 9902
+ 8023 1
= 9904 8021
imp 9905 89
all 9906
imp 9907 89
= 6140 18
imp 9909 89
all 9910
imp 9911 89
imp 9912 4854
all 9913
spec 181 5 1258
spec 9914 1 9915
spec 179 51 9916
= 184 8021
imp 9918 89
all 9919
imp 9920 89
= 9904 183
imp 9922 89
all 9923
imp 9924 89
+ 6424 1
= 9926 261
imp 9927 89
all 9928
imp 9929 89
= 9926 5
imp 9931 89
all 9932
imp 9933 89
imp 1877 9934
imp 9930 9935
+ 5586 1
= 9937 17
imp 9938 89
all 9939
imp 9940 89
= 9937 5
imp 9942 89
all 9943
imp 9944 89
imp 123 9945
imp 9941 9946
all 9947
spec 140 8021 1258
spec 9948 6 9949
spec 9936 8053 9950
= 8021 6
imp 8025 9934
spec 125 8021 1258
spec 9953 6 9954
refl 6
law 9956
subst 9726 6 5573 8042 9957
subst 8025 5573 6 9958 8022
mp 9952 9955 9959
mp 9925 9951 9960
= 7 8021
imp 9962 89
all 9963
imp 9964 89
= 429 183
imp 9966 89
all 9967
imp 9968 89
imp 201 1877
imp 9969 9970
spec 1890 208 1891
spec 9971 8053 9972
mp 188 9973 1258
= 208 8053
imp 8052 201
spec 125 208 1258
spec 9976 8053 9977
subst 8056 8053 356 8055 8069
subst 8052 356 8053 9979 8071
mp 9975 9978 9980
mp 9965 9974 9981
mp 9921 9961 9982
mp 9908 9917 9983
intro 9984
gen 9985
gen 9986
mp 672 9903 9987
intro 9988
= 5919 713
imp 9990 89
all 9991
imp 9992 89
* 127 64
= 9994 69
spec 9991 64 1258
* 142 6072
= 9997 1
* 657 5
* 1634 17
= 10000 7409
refl 9999
law 10002
subst 10001 657 17 1258 10003
= 1 10000
spec 6781 1 6782
spec 6307 5 10006
subst 10005 9999 9994 10007 10003
subst 9998 9999 69 10004 10008
mp 9995 9996 10009
intro 10010
mp 9993 1258 10011
intro 10012
gen 10013
mp 660 1258 10014
intro 10015
dne 10016
intro 10017
gen 10018
gen 10019
gen 10020
mp 669 9989 10021
intro 10022
+ 7581 1
= 10024 69
imp 10025 89
all 10026
imp 10027 89
= 356 7581
imp 10029 89
all 10030
imp 10031 89
= 10024 5
imp 10033 89
all 10034
imp 10035 89
imp 10036 648
imp 10032 10037
spec 9656 7581 9657
spec 10038 59 10039
= 51 7581
imp 1444 648
spec 125 51 1258
spec 10042 7581 10043
= 1 7581
refl 7581
law 10046
subst 10045 7581 51 7596 10047
mp 10041 10044 10048
mp 10032 10040 10049
= 10024 163
imp 10051 89
all 10052
imp 10053 89
imp 648 10054
imp 830 10055
= 4926 1634
imp 10057 89
all 10058
imp 10059 89
imp 123 10060
imp 724 10061
all 10062
spec 4941 5 4942
spec 10063 51 10064
spec 10056 1 10065
mp 644 10066 1258
mp 648 10067 1258
mp 10028 10050 10068
intro 10069
intro 10070
gen 10071
gen 10072
mp 656 10023 10073
intro 10074
= 429 1926
imp 10076 89
all 10077
imp 10078 89
+ 1931 127
= 17 10080
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
imp 10079 10085
imp 10086 89
imp 10087 89
imp 1923 10088
imp 10089 89
imp 10090 89
imp 371 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
all 10097
imp 10098 89
imp 10099 119
imp 1951 10100
all 10101
all 10102
imp 638 10103
all 10104
imp 375 504
all 10106
all 10107
= 239 358
imp 10109 89
all 10110
imp 10111 89
+ 363 142
= 17 10113
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
imp 10112 10118
imp 10119 89
imp 10120 89
imp 10108 10121
imp 10122 89
imp 10123 89
imp 371 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 10108 442
imp 10133 89
imp 10134 89
imp 371 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 119
imp 10132 10144
all 10145
all 10146
ind 638
imp 375 553
all 10149
all 10150
imp 10151 442
imp 10152 89
imp 10153 89
imp 371 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 10162 206
spec 455 17 1258
spec 10163 1 10164
mp 10143 10165 1258
subst 1540 1 0 10166 1556
spec 10163 5 10164
mp 10132 10168 1258
subst 1517 0 1 10167 10169
intro 10170
intro 10171
gen 10172
gen 10173
mp 10147 10148 10174
imp 2324 1970
all 10176
all 10177
= 429 3659
imp 10179 89
all 10180
imp 10181 89
+ 3664 127
= 17 10183
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
imp 10182 10188
imp 10189 89
imp 10190 89
imp 10178 10191
imp 10192 89
imp 10193 89
imp 371 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 587 385
imp 1069 10203
all 10204
= 17 208
imp 10205 10206
imp 10205 89
imp 10208 1517
imp 10209 89
imp 10207 10210
imp 10211 89
imp 10212 89
imp 10202 10213
imp 10214 89
imp 10215 89
all 10216
= 429 1977
imp 10218 89
all 10219
imp 10220 89
+ 1982 127
= 17 10222
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
imp 10221 10227
imp 10228 89
imp 10229 89
imp 1973 10230
imp 10231 89
imp 10232 89
imp 371 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 3865 2101
all 10242
all 10243
= 429 3848
imp 10245 89
all 10246
imp 10247 89
+ 3853 127
= 17 10249
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 10248 10254
imp 10255 89
imp 10256 89
imp 10244 10257
imp 10258 89
imp 10259 89
imp 371 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
imp 1069 385
imp 380 10269
all 10270
imp 10271 209
imp 10271 89
imp 10273 119
imp 10274 89
imp 10272 10275
imp 10276 89
imp 10277 89
imp 10268 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10241 10283
imp 490 2101
all 10285
all 10286
imp 10287 524
imp 10288 89
imp 10289 89
imp 371 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 539 2148
all 10299
all 10300
imp 10301 572
imp 10302 89
imp 10303 89
imp 371 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
imp 495 592
all 10313
imp 10314 209
imp 10314 89
imp 10316 119
imp 10317 89
imp 10315 10318
imp 10319 89
imp 10320 89
imp 10312 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10298 10326
all 10327
spec 609 127 1258
spec 10328 17 10329
spec 10284 5 10330
mp 1951 10331 1258
imp 10271 10206
imp 10273 1517
imp 10334 89
imp 10333 10335
imp 10336 89
imp 10337 89
imp 10268 10338
imp 10339 89
imp 10340 89
all 10341
= 239 1977
imp 10343 89
all 10344
imp 10345 89
+ 1982 142
= 17 10347
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 10346 10352
imp 10353 89
imp 10354 89
imp 1973 10355
imp 10356 89
imp 10357 89
imp 371 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 2043 89
imp 2104 10367
imp 10368 89
imp 10369 89
imp 371 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 2455 2148
all 10379
all 10380
* 1952 5
s 10382
= 429 10383
imp 10384 89
all 10385
imp 10386 89
* 1 10383
+ 10388 127
= 17 10389
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
imp 10387 10394
imp 10395 89
imp 10396 89
imp 10381 10397
imp 10398 89
imp 10399 89
imp 371 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 2183 209
imp 2198 119
imp 10410 89
imp 10409 10411
imp 10412 89
imp 10413 89
imp 10408 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 10378 10419
imp 490 2148
all 10421
all 10422
imp 10423 524
imp 10424 89
imp 10425 89
imp 371 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
= 59 2607
imp 10435 89
all 10436
imp 10437 89
imp 10438 386
all 10439
imp 10440 406
imp 10440 89
imp 10442 420
imp 10443 89
imp 10441 10444
imp 10445 89
imp 307 10446
imp 539 10447
all 10448
all 10449
imp 10450 572
imp 10451 89
imp 10452 89
imp 371 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 544 592
all 10462
imp 10463 209
imp 10463 89
imp 10465 119
imp 10466 89
imp 10464 10467
imp 10468 89
imp 10469 89
imp 10461 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 10434 10475
all 10476
spec 609 142 1258
spec 10477 127 10478
spec 10420 5 10479
mp 10366 10480 1258
= 127 17
mp 10334 1258 1258
intro 10483
intro 10484
mp 10336 1258 10485
intro 10486
dne 10487
mp 10273 10488 1258
subst 5221 17 1 10489 5228
= 239 3848
imp 10491 89
all 10492
imp 10493 89
+ 3853 142
= 17 10495
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
imp 10494 10500
imp 10501 89
imp 10502 89
imp 10244 10503
imp 10504 89
imp 10505 89
imp 371 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
= 1974 10383
imp 10515 89
all 10516
imp 10517 89
+ 10388 240
= 17 10519
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 10518 10524
imp 10525 89
imp 10526 89
imp 10381 10527
imp 10528 89
imp 10529 89
imp 371 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10408 1517
imp 10538 10539
= 184 2088
imp 10541 89
all 10542
imp 10543 89
imp 10544 10447
all 10545
all 10546
* 2044 5
s 10548
= 239 10549
imp 10550 89
all 10551
imp 10552 89
* 1 10549
+ 10554 142
= 17 10555
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 10553 10560
imp 10561 89
imp 10562 89
imp 10547 10563
imp 10564 89
imp 10565 89
imp 371 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
= 429 10549
imp 10575 89
all 10576
imp 10577 89
+ 10554 127
= 17 10579
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
imp 10578 10584
imp 10585 89
imp 10586 89
imp 10547 10587
imp 10588 89
imp 10589 89
imp 371 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10598 119
imp 10574 10599
all 10600
spec 10601 5 1258
spec 10540 1 10602
mp 10514 10603 1258
mp 10268 10604 1258
subst 1517 1 17 10490 10605
= 127 6
imp 10271 10607
= 127 5
imp 10273 10609
imp 10610 89
imp 10608 10611
mp 10610 1258 1258
intro 10613
intro 10614
mp 10612 1258 10615
intro 10616
dne 10617
mp 10273 10618 1258
subst 4506 5 17 10606 10619
mp 10482 1258 10620
intro 10621
mp 10333 1258 1258
intro 10623
intro 10624
mp 10336 1258 10625
intro 10626
dne 10627
mp 10271 10628 1258
subst 5221 17 208 10629 5228
= 183 208
subst 10631 5 1 10605 9957
subst 8020 208 17 10630 10632
mp 10608 1258 1258
intro 10634
intro 10635
mp 10612 1258 10636
intro 10637
dne 10638
mp 10271 10639 1258
subst 4506 6 17 10633 10640
mp 10482 1258 10641
intro 10642
mp 10273 10622 10643
intro 10644
dne 10645
intro 10646
mp 10337 1258 1258
intro 10648
intro 10649
mp 10339 1258 10650
intro 10651
dne 10652
mp 10337 10647 10653
intro 10654
mp 10268 1258 1258
intro 10656
intro 10657
mp 10339 1258 10658
intro 10659
dne 10660
mp 10268 10655 10661
intro 10662
mp 10340 10663 1258
mp 10482 1258 10664
intro 10665
gen 10666
mp 10342 10481 10667
intro 10668
dne 10669
intro 10670
mp 10212 1258 1258
intro 10672
intro 10673
mp 10214 1258 10674
intro 10675
dne 10676
mp 10212 10671 10677
intro 10678
mp 10202 1258 1258
intro 10680
intro 10681
mp 10214 1258 10682
intro 10683
dne 10684
mp 10202 10679 10685
intro 10686
mp 10215 10687 1258
mp 37 1258 10688
intro 10689
gen 10690
mp 10217 10332 10691
intro 10692
dne 10693
intro 10694
intro 10695
gen 10696
gen 10697
intro 10698
gen 10699
mp 10105 10175 10700
gen 10701
mp 640 10075 10702
intro 10703
imp 10217 89
= 127 208
imp 10271 10706
= 127 1
imp 10273 10708
imp 10709 89
imp 10707 10710
imp 10711 89
imp 10712 89
imp 10268 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
s 8679
= 7 10719
imp 10720 89
all 10721
imp 10722 89
* 1 10719
+ 10724 5
= 127 10725
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
imp 10723 10730
imp 10731 89
imp 10732 89
all 10733
imp 2216 89
all 10735
imp 10736 89
all 10737
spec 483 5 1258
spec 10738 1 10739
spec 481 127 10740
= 142 208
imp 2183 10742
imp 2198 4506
imp 10744 89
imp 10743 10745
imp 10746 89
imp 10747 89
imp 10408 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
spec 10751 1 1258
= 142 364
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 362 10759
imp 10760 89
= 485 300
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 298 10766
imp 10767 89
= 485 399
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
imp 397 10773
imp 10774 89
imp 1963 10775
= 485 413
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
imp 412 10781
imp 10782 89
imp 1965 10783
imp 10784 89
imp 10776 10785
imp 10786 89
imp 10768 10787
imp 2324 10788
all 10789
all 10790
= 184 3659
imp 10792 89
all 10793
imp 10794 89
+ 3664 17
= 142 10796
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
imp 10795 10801
imp 10802 89
imp 10803 89
imp 10791 10804
imp 10805 89
imp 10806 89
imp 10761 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
spec 10266 17 1258
= 356 2297
imp 10814 89
all 10815
imp 10816 89
+ 2302 0
= 127 10818
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 10817 10823
imp 10824 89
* 391 142
s 10826
= 390 10827
imp 10828 89
all 10829
imp 10830 89
* 1 10827
+ 10832 6
= 240 10833
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 10831 10838
imp 10839 89
imp 546 10840
= 7 10827
imp 10842 89
all 10843
imp 10844 89
+ 10832 5
= 240 10846
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 10845 10851
imp 10852 89
imp 548 10853
imp 10854 89
imp 10841 10855
imp 10856 89
imp 1001 10857
imp 539 10858
all 10859
all 10860
imp 10861 10733
imp 10862 89
imp 10863 89
imp 10825 10864
imp 10865 89
spec 10810 5 1258
mp 10825 1258 1258
= 429 1952
imp 10869 89
all 10870
imp 10871 89
imp 1961 592
all 10873
* 1029 240
s 10875
= 390 10876
imp 10877 89
all 10878
imp 10879 89
* 1 10876
+ 10881 6
= 485 10882
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 10880 10887
imp 10888 89
imp 10874 10889
imp 10874 89
= 7 10876
imp 10892 89
all 10893
imp 10894 89
+ 10881 5
= 485 10896
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 10895 10901
imp 10902 89
imp 10891 10903
imp 10904 89
imp 10890 10905
imp 10906 89
imp 3355 10907
imp 10872 10908
* 391 485
s 10910
= 390 10911
imp 10912 89
all 10913
imp 10914 89
* 1 10911
+ 10916 6
= 376 10917
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
imp 10915 10922
imp 10923 89
imp 2094 10924
= 7 10911
imp 10926 89
all 10927
imp 10928 89
+ 10916 5
= 376 10930
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
imp 10929 10935
imp 10936 89
imp 2096 10937
imp 10938 89
imp 10925 10939
imp 10940 89
imp 859 10941
imp 2048 10942
all 10943
spec 10944 5 1258
spec 10909 1 10945
= 3582 1916
imp 10947 89
all 10948
imp 10949 89
imp 3602 1877
imp 3892 10951
spec 1890 485 1891
spec 10952 486 10953
mp 539 10954 1258
spec 117 485 1258
mp 10950 10955 10956
mp 1920 10946 10957
mp 1001 10958 1258
intro 10959
intro 10960
gen 10961
gen 10962
mp 10861 1258 10963
mp 10732 10964 1258
intro 10965
mp 10863 10868 10966
intro 10967
mp 10866 10867 10968
intro 10969
mp 10812 10813 10970
intro 10971
mp 10268 1258 10972
* 1924 17
s 10974
= 390 10975
imp 10976 89
all 10977
imp 10978 89
* 1 10975
+ 10980 6
= 127 10981
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
imp 10979 10986
imp 10987 89
= 239 10975
imp 10989 89
all 10990
imp 10991 89
+ 10980 142
= 127 10993
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 10992 10998
imp 10999 89
* 1975 127
s 11001
= 1974 11002
imp 11003 89
all 11004
imp 11005 89
* 1 11002
+ 11007 240
= 142 11008
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 11006 11013
imp 11014 89
= 7 11002
imp 11016 89
all 11017
imp 11018 89
+ 11007 5
= 142 11020
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
imp 11019 11025
imp 11026 89
imp 11027 4506
imp 11015 11028
* 2028 142
s 11030
= 184 11031
imp 11032 89
all 11033
imp 11034 89
* 1 11031
+ 11036 17
= 240 11037
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
imp 11035 11042
imp 11043 89
= 7 11031
imp 11045 89
all 11046
imp 11047 89
+ 11036 5
= 240 11049
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
imp 11048 11054
imp 11055 89
imp 11056 119
imp 11044 11057
all 11058
imp 3355 119
imp 3343 11060
all 11061
all 11062
= 376 329
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 327 11068
imp 11069 89
= 376 341
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
imp 340 11075
imp 11076 89
imp 11077 119
imp 11070 11078
all 11079
all 11080
all 11081
spec 354 17 1258
spec 11082 5 11083
spec 11063 238 11084
spec 11059 127 11085
spec 11029 208 11086
mp 11000 11087 1258
imp 10271 10988
= 7 10975
imp 11090 89
all 11091
imp 11092 89
+ 10980 5
= 127 11094
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
imp 11093 11099
imp 11100 89
imp 10273 11101
imp 11102 89
imp 11089 11103
= 1974 241
imp 11105 89
all 11106
imp 11107 89
= 2105 486
imp 11109 89
all 11110
imp 11111 89
* 486 127
s 11113
= 7 11114
imp 11115 89
all 11116
imp 11117 89
* 1 11114
+ 11119 5
= 142 11120
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
imp 11118 11125
imp 11126 89
= 390 11002
imp 11128 89
all 11129
imp 11130 89
+ 11007 6
= 142 11132
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
imp 11131 11137
imp 11138 89
imp 2183 11139
imp 2198 11027
imp 11141 89
imp 11140 11142
imp 11143 89
imp 11127 11144
imp 11112 11145
imp 1920 10858
all 11147
spec 11148 142 1258
spec 11146 1 11149
spec 107 238 1258
mp 11108 11150 11151
mp 10732 11152 1258
mp 11089 1258 1258
intro 11154
intro 11155
mp 11104 11153 11156
intro 11157
dne 11158
mp 10271 11159 1258
mp 10988 11088 11160
intro 11161
mp 10707 1258 11162
spec 11029 1 11086
mp 11000 11164 1258
mp 11102 1258 1258
intro 11166
intro 11167
mp 11104 11153 11168
intro 11169
dne 11170
mp 10273 11171 1258
mp 11101 11165 11172
intro 11173
mp 10709 11163 11174
intro 11175
mp 10712 10973 11176
intro 11177
mp 10715 10754 11178
intro 11179
mp 10753 1258 11180
intro 11181
gen 11182
mp 10734 10741 11183
intro 11184
dne 11185
intro 11186
mp 523 1258 1258
intro 11188
intro 11189
mp 525 1258 11190
intro 11191
dne 11192
mp 523 11187 11193
intro 11194
mp 507 1258 1258
intro 11196
intro 11197
mp 525 1258 11198
intro 11199
dne 11200
mp 507 11195 11201
intro 11202
mp 526 1258 1258
intro 11204
intro 11205
mp 528 1258 11206
intro 11207
dne 11208
mp 526 11203 11209
intro 11210
mp 528 1258 3062
intro 11212
dne 11213
mp 371 11211 11214
intro 11215
mp 529 11216 1258
mp 10718 1258 11217
intro 11218
gen 11219
mp 531 1258 11220
intro 11221
dne 11222
mp 10705 1258 11223
intro 11224
gen 11225
mp 534 1258 11226
intro 11227
dne 11228
intro 11229
gen 11230
gen 11231
gen 11232
mp 610 10704 11233
intro 11234
imp 316 89
all 11236
+ 807 5
= 11238 17
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
imp 340 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
* 208 5
spec 472 11249 1258
spec 11248 17 11250
imp 348 89
all 11252
imp 11253 89
spec 11252 1 1258
= 11238 240
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
imp 340 11260
imp 11261 89
imp 11262 348
* 737 1
+ 11264 5
= 11265 485
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
imp 2006 11270
imp 11271 89
imp 11272 2015
all 11273
= 309 376
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
imp 298 11279
imp 11280 89
= 376 300
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 298 11286
imp 11287 89
imp 11281 11288
all 11289
all 11290
spec 477 127 1258
spec 11291 17 11292
spec 11274 5 11293
spec 11263 1 11294
mp 316 11295 1258
mp 307 11255 11296
intro 11297
mp 11254 1258 11298
intro 11299
gen 11300
mp 11237 11251 11301
intro 11302
dne 11303
gen 11304
gen 11305
gen 11306
mp 484 11235 11307
intro 11308
mp 298 1258 1258
intro 11310
intro 11311
mp 315 1258 11312
intro 11313
dne 11314
mp 298 1258 11315
mp 313 1258 1258
intro 11317
intro 11318
mp 315 1258 11319
intro 11320
dne 11321
spec 331 1 1258
= 240 1
+ 4791 17
= 11325 42
= 807 328
spec 66 294 1258
spec 11327 1 11328
refl 309
law 11330
subst 11326 308 299 11329 11331
= 1 11325
subst 11333 309 142 1258 11331
subst 11324 309 300 11332 11334
mp 301 11323 11335
intro 11336
mp 333 1258 11337
intro 11338
gen 11339
mp 312 11322 11340
intro 11341
dne 11342
mp 304 11316 11343
intro 11344
intro 11345
gen 11346
gen 11347
gen 11348
gen 11349
mp 478 11309 11350
intro 11351
= 279 183
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
imp 278 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 471 11362
all 11363
= 7 183
imp 11365 89
all 11366
imp 11367 89
+ 8811 5
= 11369 0
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
imp 11368 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
ind 471
+ 58 0
= 11381 0
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
imp 460 11386
imp 11387 89
spec 11377 0 1258
* 208 0
+ 11390 0
= 11391 0
spec 11383 0 1258
* 6 0
+ 11394 0
= 11395 1
mul0 208
law 11397
add0 11390
law 11399
subst 11396 11390 0 11398 11400
mp 11392 11393 11401
intro 11402
mp 11385 9648 11403
intro 11404
mp 11388 11389 11405
intro 11406
mp 11379 11380 11407
+ 249 5
= 11409 261
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
imp 7077 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
mp 465 1258 1258
intro 11420
intro 11421
mp 467 1258 11422
intro 11423
dne 11424
+ 8200 5
= 11426 238
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
imp 7164 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
= 6 261
imp 11437 89
= 2340 238
imp 11439 89
all 11440
imp 11441 89
+ 249 183
= 11443 261
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 11442 11448
imp 11449 89
spec 11434 6 1258
imp 8020 89
= 1030 5
imp 11453 89
all 11454
imp 11455 89
imp 11452 11456
imp 1877 11457
spec 225 6 1258
spec 11458 261 11459
mp 4056 11460 1258
mp 11438 11461 1258
mp 11442 1258 11462
+ 266 6
= 11464 183
spec 11445 1 1258
+ 246 183
= 11467 1
s 279
+ 246 17
s 11470
= 11471 208
refl 11469
law 11473
subst 11472 279 17 1258 11474
addS 266 5
law 11476
subst 11468 11469 183 11475 11477
mp 11465 11466 11478
intro 11479
mp 11447 11463 11480
intro 11481
mp 11450 11451 11482
intro 11483
mp 11436 1258 11484
intro 11485
+ 249 0
= 11487 261
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
imp 4915 11492
imp 11493 89
spec 11434 0 1258
spec 460 127 1258
mp 4915 1258 11496
* 261 208
+ 11498 0
= 11499 183
spec 11489 208 1258
* 238 6
+ 11502 0
= 11503 1
+ 266 261
+ 246 238
= 11506 1
+ 64 1
+ 64 183
= 11508 11509
= 1 238
subst 9726 6 261 1258 9957
refl 261
law 11513
subst 11511 261 6 11512 11514
+ 58 6
refl 11516
law 11517
subst 11510 6 261 11515 11518
subst 11507 11464 183 11478 11519
mulS 261 1
law 11521
add0 11498
law 11523
subst 11504 11498 11505 11522 11524
subst 11504 11505 183 11520 11525
mp 11500 11501 11526
intro 11527
mp 11491 11497 11528
intro 11529
mp 11494 11495 11530
intro 11531
mp 11436 1258 11532
intro 11533
mp 11438 11486 11534
intro 11535
dne 11536
mp 11436 1258 11537
intro 11538
gen 11539
mp 464 11425 11540
intro 11541
dne 11542
intro 11543
mp 278 1258 1258
intro 11545
intro 11546
mp 467 1258 11547
intro 11548
dne 11549
mp 278 11544 11550
mp 11419 1258 11551
intro 11552
gen 11553
mp 470 1258 11554
intro 11555
dne 11556
intro 11557
gen 11558
mp 11364 11408 11559
gen 11560
mp 473 11352 11561
intro 11562
imp 112 460
spec 190 0 1258
spec 11564 1 11565
mp 112 11566 1648
gen 11567
mp 461 11563 11568
intro 11569
= 17 0
= 239 2297
imp 11572 89
all 11573
imp 11574 89
+ 2302 142
= 127 11576
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
imp 11575 11581
imp 11582 89
imp 2310 10708
imp 11583 11584
= 184 2259
imp 11586 89
all 11587
imp 11588 89
+ 2264 17
= 142 11590
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 11589 11595
imp 11596 89
= 7 2259
imp 11598 89
all 11599
imp 11600 89
+ 2264 5
= 142 11602
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
imp 11601 11607
imp 11608 89
imp 11609 119
imp 11597 11610
all 11611
= 485 329
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
imp 327 11617
imp 11618 89
= 485 341
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
imp 340 11624
imp 11625 89
imp 11626 119
imp 11619 11627
all 11628
all 11629
all 11630
spec 354 5 1258
spec 11631 1 11632
spec 352 0 11633
spec 11612 17 11634
spec 11585 0 11635
mp 441 11636 1258
mp 371 11637 1258
intro 11638
mp 441 1258 1258
intro 11640
intro 11641
mp 443 1258 11642
intro 11643
dne 11644
mp 441 11639 11645
intro 11646
mp 428 1258 1258
intro 11648
intro 11649
mp 443 1258 11650
intro 11651
dne 11652
mp 428 11647 11653
intro 11654
mp 444 1258 1258
intro 11656
intro 11657
mp 446 1258 11658
intro 11659
dne 11660
mp 444 11655 11661
intro 11662
mp 446 1258 3062
intro 11664
dne 11665
mp 371 11663 11666
intro 11667
mp 447 11668 1258
mp 11571 1258 11669
intro 11670
gen 11671
mp 449 1258 11672
intro 11673
dne 11674
mp 1515 1258 11675
intro 11676
gen 11677
mp 452 1258 11678
intro 11679
dne 11680
intro 11681
gen 11682
gen 11683
mp 456 11570 11684
intro 11685
+ 807 17
= 11687 240
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
imp 327 11692
imp 11693 89
+ 4968 127
= 11695 485
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
imp 4772 11700
imp 11701 89
= 7 4122
imp 11703 89
all 11704
imp 11705 89
+ 4968 5
= 11707 485
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
imp 11706 11712
imp 11713 89
imp 11714 1517
imp 11702 11715
+ 4980 17
= 11717 376
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
imp 4157 11722
imp 11723 89
= 7 4153
imp 11725 89
all 11726
imp 11727 89
+ 4980 5
= 11729 376
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
imp 11728 11734
imp 11735 89
imp 11736 119
imp 11724 11737
all 11738
= 267 491
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
imp 265 11744
imp 11745 89
= 279 491
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
imp 278 11751
imp 11752 89
imp 11753 119
imp 11746 11754
all 11755
all 11756
spec 291 142 1258
spec 11757 293 11758
spec 11739 5 11759
spec 11716 1 11760
+ 4127 5
= 485 11762
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
imp 11706 11767
imp 11768 89
imp 11769 11714
+ 5002 5
= 11771 376
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
imp 850 11776
imp 11777 89
imp 859 11778
all 11779
= 491 300
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
imp 298 11785
imp 11786 89
= 309 491
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
imp 298 11792
imp 11793 89
imp 11787 11794
all 11795
all 11796
spec 320 142 1258
spec 11797 127 11798
spec 11780 17 11799
spec 11770 5 11800
mp 336 11801 1258
mp 11694 11761 11802
spec 11770 1 11800
mp 348 11804 1258
mp 11262 11803 11805
intro 11806
intro 11807
gen 11808
gen 11809
gen 11810
gen 11811
gen 11812
mp 355 11686 11813
intro 11814
mp 306 1258 11312
intro 11816
dne 11817
mp 298 1258 11818
spec 11689 1 1258
= 11325 1
subst 11821 300 142 4709 11332
mp 310 11820 11822
intro 11823
mp 11691 1258 11824
intro 11825
gen 11826
mp 303 4699 11827
intro 11828
dne 11829
mp 313 11819 11830
intro 11831
intro 11832
gen 11833
gen 11834
gen 11835
gen 11836
mp 321 11815 11837
intro 11838
imp 251 89
all 11840
= 247 11470
= 5357 3838
= 142 127
imp 11843 11844
= 5587 13
= 240 5
imp 11846 11847
all 11848
spec 46 127 1258
spec 11849 17 11850
spec 11845 246 11851
+ 8679 142
= 11853 1
= 485 1
+ 8200 127
+ 8679 127
= 11856 11857
= 429 241
imp 11859 89
all 11860
imp 11861 89
= 239 486
imp 11863 89
all 11864
imp 11865 89
+ 557 127
= 11867 485
+ 8200 142
= 11869 485
imp 11870 219
imp 11868 11871
imp 11866 11872
= 1974 1916
imp 11874 89
all 11875
imp 11876 89
+ 3658 142
= 11878 376
* 486 1
+ 11880 240
= 11881 376
imp 11882 219
imp 11879 11883
imp 11877 11884
all 11885
= 2105 1952
imp 11887 89
all 11888
imp 11889 89
+ 3847 240
= 11891 491
* 1916 1
+ 11893 17
= 11894 491
imp 11895 219
imp 11892 11896
imp 11890 11897
all 11898
all 11899
= 239 2044
imp 11901 89
all 11902
imp 11903 89
+ 10382 127
= 11905 540
* 1952 1
+ 11907 17
= 11908 540
imp 11909 219
imp 11906 11910
imp 11904 11911
all 11912
all 11913
all 11914
= 247 1957
= 250 1957
imp 11917 219
imp 11916 11918
imp 245 11919
all 11920
all 11921
all 11922
all 11923
spec 259 240 1258
spec 11924 142 11925
spec 11915 17 11926
spec 11900 127 11927
spec 11886 1 11928
spec 11873 5 11929
mp 11862 11930 1258
mp 251 11931 1258
mp 248 11932 1258
mp 123 1521 11933
= 1974 486
imp 11935 89
all 11936
imp 11937 89
= 11853 485
= 11856 485
imp 11940 683
imp 11939 11941
imp 11938 11942
= 2105 1916
imp 11944 89
all 11945
imp 11946 89
+ 3658 240
= 11948 376
+ 11880 142
= 11950 376
imp 11951 219
imp 11949 11952
imp 11947 11953
all 11954
= 2152 1952
imp 11956 89
all 11957
imp 11958 89
+ 3847 485
= 11960 491
imp 11961 11896
imp 11959 11962
all 11963
all 11964
spec 11915 127 11926
spec 11965 17 11966
spec 11955 5 11967
spec 11943 1 11968
mp 245 11969 1258
mp 248 11970 1258
mp 251 11971 1258
mp 219 11934 11972
subst 1541 5 1 11973 1543
subst 1540 1 5 11974 1556
refl 11470
law 11976
subst 11858 5 1 11975 11977
= 1 11867
refl 250
law 11980
subst 11979 250 240 1258 11981
subst 11855 250 11470 11978 11982
subst 11854 240 11470 11983 1258
mp 11842 11852 11984
mp 10482 1258 11985
intro 11986
gen 11987
mp 11841 1258 11988
intro 11989
dne 11990
mp 37 1258 11991
intro 11992
gen 11993
mp 270 1258 11994
intro 11995
dne 11996
intro 11997
mp 283 1258 1258
intro 11999
intro 12000
mp 285 1258 12001
intro 12002
dne 12003
mp 283 11998 12004
intro 12005
mp 285 1258 11547
intro 12007
dne 12008
mp 278 12006 12009
intro 12010
mp 286 12011 1258
intro 12012
mp 271 1258 1258
intro 12014
intro 12015
mp 273 1258 12016
intro 12017
dne 12018
mp 271 12013 12019
intro 12020
mp 265 1258 1258
intro 12022
intro 12023
mp 273 1258 12024
intro 12025
dne 12026
mp 265 12021 12027
intro 12028
mp 274 12029 1258
intro 12030
intro 12031
gen 12032
gen 12033
gen 12034
gen 12035
mp 292 11839 12036
intro 12037
s 11853
+ 12039 1
= 12040 11853
imp 12041 89
all 12042
imp 12043 89
spec 196 247 1258
+ 11867 1
= 12046 11853
imp 12047 89
all 12048
imp 12049 89
= 12040 11867
imp 12051 89
all 12052
imp 12053 89
+ 11113 240
s 12055
+ 12056 1
* 486 17
+ 12058 142
= 12057 12059
imp 12060 89
all 12061
imp 12062 89
+ 12059 1
= 12064 5
imp 12065 89
all 12066
imp 12067 89
= 12057 5
imp 12069 89
all 12070
imp 12071 89
imp 12068 12072
imp 12063 12073
* 1916 142
+ 12075 485
s 12076
+ 12077 1
= 12078 17
imp 12079 89
all 12080
imp 12081 89
= 12078 5
imp 12083 89
all 12084
imp 12085 89
imp 123 12086
imp 12082 12087
all 12088
s 247
spec 140 12090 1258
spec 12089 250 12091
spec 12074 247 12092
+ 8679 241
+ 12094 1
= 12095 11867
imp 12096 89
all 12097
imp 12098 89
= 12040 12094
imp 12100 89
all 12101
imp 12102 89
+ 11113 486
= 12057 12104
imp 12105 89
all 12106
imp 12107 89
+ 12104 1
= 12109 5
imp 12110 89
all 12111
imp 12112 89
imp 12113 12072
imp 12108 12114
spec 12089 11506 12091
spec 12115 250 12116
+ 8679 238
+ 12118 1
= 12119 12094
imp 12120 89
all 12121
imp 12122 89
= 12040 12118
imp 12124 89
all 12125
imp 12126 89
+ 11113 241
= 12057 12128
imp 12129 89
all 12130
imp 12131 89
+ 12128 1
= 12133 5
imp 12134 89
all 12135
imp 12136 89
imp 12137 12072
imp 12132 12138
+ 246 261
spec 12089 12140 12091
spec 12139 11506 12141
= 12090 12140
= 12039 1
imp 12144 12072
spec 125 12090 1258
spec 12145 12140 12146
= 1 12118
addS 246 127
law 12149
refl 12140
law 12151
subst 12148 12140 12090 12150 12152
mp 12143 12147 12153
mp 12127 12142 12154
+ 8679 1
= 12156 8679
imp 12157 89
all 12158
imp 12159 89
+ 11113 1
= 12161 11113
imp 12162 89
all 12163
imp 12164 89
= 1974 5
imp 12166 89
all 12167
imp 12168 89
+ 11113 5
= 12133 12170
imp 12171 89
all 12172
imp 12173 89
imp 12169 12174
imp 12165 12175
+ 12075 1
= 12177 12075
imp 12178 89
all 12179
imp 12180 89
+ 12075 17
+ 12182 1
+ 12075 5
= 12183 12184
imp 12185 89
all 12186
imp 12187 89
imp 123 12188
imp 12181 12189
all 12190
+ 2914 1
= 12192 127
imp 12193 89
all 12194
imp 12195 89
+ 2914 17
+ 12197 1
= 12198 150
imp 12199 89
all 12200
imp 12201 89
imp 123 12202
imp 12196 12203
all 12204
all 12205
spec 159 246 1258
spec 12206 246 12207
spec 12191 261 12208
spec 12176 238 12209
spec 107 246 1258
mp 12160 12210 12211
mp 245 12212 1258
mp 12123 12155 12213
mp 12103 12117 12214
+ 557 1
= 12216 11867
imp 12217 89
all 12218
imp 12219 89
= 12095 557
imp 12221 89
all 12222
imp 12223 89
= 12109 12058
imp 12225 89
all 12226
imp 12227 89
+ 12058 1
= 12229 5
imp 12230 89
all 12231
imp 12232 89
imp 12233 12113
imp 12228 12234
+ 12075 1916
+ 12236 1
= 12237 17
imp 12238 89
all 12239
imp 12240 89
= 12237 5
imp 12242 89
all 12243
imp 12244 89
imp 123 12245
imp 12241 12246
all 12247
spec 140 11506 1258
spec 12248 249 12249
spec 12235 250 12250
* 241 183
+ 12252 1
= 12253 557
imp 12254 89
all 12255
imp 12256 89
= 12095 12252
imp 12258 89
all 12259
imp 12260 89
* 486 261
= 12109 12262
imp 12263 89
all 12264
imp 12265 89
+ 12262 1
= 12267 5
imp 12268 89
all 12269
imp 12270 89
imp 12271 12113
imp 12266 12272
spec 12248 11502 12249
spec 12273 249 12274
= 11506 11502
= 12094 1
imp 12277 12113
spec 125 11506 1258
spec 12278 11502 12279
= 1 12252
mulS 238 5
law 12282
refl 11502
law 12284
subst 12281 11502 11506 12283 12285
mp 12276 12280 12286
mp 12261 12275 12287
= 12267 3658
imp 12289 89
all 12290
imp 12291 89
imp 1877 12292
imp 11112 12293
= 2152 1916
imp 12295 89
all 12296
imp 12297 89
* 1916 17
+ 12299 1
= 12300 3847
imp 12301 89
all 12302
imp 12303 89
imp 123 12304
imp 12298 12305
all 12306
= 2813 127
imp 12308 89
all 12309
imp 12310 89
* 1952 17
+ 12312 1
= 12313 163
imp 12314 89
all 12315
imp 12316 89
imp 123 12317
imp 12311 12318
all 12319
all 12320
spec 172 238 1258
spec 12321 238 12322
spec 12307 6 12323
spec 12294 1 12324
mp 11108 12325 11151
mp 201 12326 1258
mp 12257 12288 12327
mp 12224 12251 12328
= 250 250
spec 12218 17 1258
mp 12330 12331 11981
intro 12332
mp 12220 12329 12333
mp 12099 12215 12334
mp 12054 12093 12335
= 250 247
= 11867 1
imp 12338 12068
spec 125 250 1258
spec 12339 247 12340
= 1 11853
refl 247
law 12343
subst 12342 247 240 1258 12344
subst 12338 240 247 12345 1258
mp 12337 12341 12346
mp 12050 12336 12347
mp 12044 12045 12348
intro 12349
imp 219 89
spec 236 1 1258
spec 235 5 12352
mp 12351 12353 1258
mp 201 12350 12354
intro 12355
dne 12356
intro 12357
intro 12358
intro 12359
gen 12360
gen 12361
gen 12362
gen 12363
gen 12364
gen 12365
mp 260 12038 12366
intro 12367
imp 1540 89
spec 224 5 7286
imp 691 683
spec 221 5 1258
spec 12371 1 12372
mp 215 12373 1258
mp 219 12370 12374
spec 9856 1 9857
subst 1540 1 5 1258 1556
mp 119 12376 12377
mp 123 1258 12378
intro 12379
mp 12369 12375 12380
intro 12381
gen 12382
gen 12383
mp 237 12368 12384
intro 12385
spec 1890 1 1891
spec 7054 5 12387
spec 2696 1 2697
mp 123 12389 1258
mp 202 12390 1258
mp 201 12388 12391
mp 219 12392 1258
mp 1864 1865 12393
intro 12394
dne 12395
intro 12396
intro 12397
gen 12398
gen 12399
mp 230 12386 12400
intro 12401
mp 207 9589 1258
= 239 127
imp 12404 89
all 12405
imp 12406 89
spec 12405 1 1258
+ 238 5
= 12409 1
= 1 148
refl 150
law 12412
subst 12411 150 17 1258 12413
subst 5221 17 150 12414 5228
= 12409 143
+ 51 3838
+ 127 208
+ 142 6
= 1 12419
= 12419 1
+ 127 356
+ 142 5573
= 12423 1
+ 51 128
+ 51 3645
= 12426 356
spec 5812 1 5813
refl 12425
law 12429
subst 12427 128 3838 12428 12430
+ 142 356
+ 51 143
= 12432 12433
spec 5824 51 5825
spec 12434 1 12435
subst 12424 12425 12417 12431 12436
= 12419 143
refl 12418
law 12439
subst 12438 208 356 8071 12440
subst 12421 12422 12417 12437 12441
subst 12420 12418 12417 12442 12440
+ 6217 1
+ 5554 5
= 12445 1
+ 5554 1
= 12447 12433
spec 7456 127 7457
spec 12448 1 12449
subst 12446 12425 12417 12431 12450
= 12409 13
refl 429
law 12453
subst 12452 261 6217 6442 12454
subst 12410 12444 12417 12451 12455
subst 12410 12417 12418 12443 12456
subst 12416 208 5 8828 12457
subst 12410 150 17 12415 12458
mp 7049 12408 12459
intro 12460
mp 12407 1258 12461
intro 12462
gen 12463
mp 211 12403 12464
intro 12465
dne 12466
mp 7052 1258 12467
intro 12468
= 127 128
= 1 6428
refl 8028
law 12472
subst 12471 8028 17 8444 12473
subst 12470 0 1 1565 12474
subst 10708 25 5 1258 12475
mp 37 1258 12476
intro 12477
dne 12478
mp 7052 1258 12479
intro 12480
mp 207 12469 12481
intro 12482
dne 12483
mp 7052 1258 12484
intro 12485
gen 12486
mp 122 1258 12487
intro 12488
dne 12489
intro 12490
intro 12491
gen 12492
gen 12493
mp 226 12402 12494
intro 12495
imp 201 89
= 8 183
imp 12498 89
all 12499
imp 12500 89
imp 12497 12501
all 12502
imp 221 12503
all 12504
imp 112 89
imp 12506 9621
all 12507
ind 221
mp 112 1258 1648
intro 12510
dne 12511
intro 12512
gen 12513
mp 12508 12509 12514
= 25 261
imp 12516 89
all 12517
imp 12518 89
spec 190 1 1258
spec 189 17 12520
imp 9683 728
spec 12522 1 1258
= 239 6
imp 12524 89
all 12525
imp 12526 89
imp 892 12527
spec 190 17 1258
spec 12528 1 12529
mp 136 12530 1258
subst 1887 208 5 8828 12531
mp 7052 1258 12532
intro 12533
mp 691 12523 12534
mp 683 12521 12535
subst 9679 208 5 8828 12536
mp 12519 1258 12537
intro 12538
gen 12539
mp 211 12403 12540
intro 12541
dne 12542
mp 12501 1258 12543
intro 12544
spec 112 6 1258
subst 9604 0 1 1565 12546
mp 12501 1258 12547
intro 12548
mp 207 12545 12549
intro 12550
dne 12551
intro 12552
gen 12553
intro 12554
gen 12555
mp 12505 12515 12556
mp 222 12496 12557
intro 12558
= 208 0
imp 12560 89
= 6 208
imp 12562 89
all 12563
imp 12564 89
imp 12561 12565
imp 213 12566
all 12567
= 0 0
imp 12569 89
= 0 208
imp 12571 89
all 12572
imp 12573 89
imp 12570 12574
ind 213
mp 12569 1258 1651
intro 12577
dne 12578
intro 12579
mp 12575 12576 12580
= 208 208
spec 12563 1 1258
refl 208
law 12584
mp 12582 12583 12585
intro 12586
intro 12587
intro 12588
gen 12589
mp 12568 12581 12590
mp 214 12559 12591
intro 12592
mp 201 12388 1258
spec 125 1 1258
spec 124 5 12595
subst 1541 5 1 1258 1543
mp 1540 12596 12597
mp 219 12594 12598
mp 1864 1865 12599
intro 12600
intro 12601
gen 12602
gen 12603
mp 205 12593 12604
intro 12605
nz 1
law 12607
+ 5 208
= 12609 8026
+ 1 6
= 12611 1841
= 6 0
imp 12612 12613
+ 1 183
= 12615 13
= 183 5
imp 12616 12617
all 12618
spec 46 208 1258
spec 12619 0 12620
spec 12614 5 12621
+ 17 6
= 12623 1
= 1 8028
refl 8026
law 12626
subst 12625 8026 5 8032 12627
subst 8004 5 8026 12628 1258
+ 17 5573
= 12630 1
+ 17 356
= 12632 8014
spec 5665 51 5666
spec 12633 1 12634
subst 12631 6908 8001 8012 12635
= 12623 25
refl 12609
law 12638
subst 12637 208 356 8071 12639
subst 12624 6907 8001 12636 12640
subst 12624 8001 7 8047 12641
subst 12624 7 8026 12629 12642
mp 12610 12622 12643
mp 12560 12608 12644
mp 89 1258 12645
intro 12646
gen 12647
mp 194 1258 12648
intro 12649
dne 12650
intro 12651
gen 12652
mp 197 12606 12653
intro 12654
spec 9967 1 1258
+ 261 5
= 12657 208
= 1 150
refl 25
law 12660
subst 12659 25 5 1258 12661
subst 1541 5 25 12662 1543
= 12657 1
+ 51 42
s 25
s 150
= 1 12667
= 12667 1
+ 42 51
+ 5 127
+ 12671 51
= 12672 1
+ 1 8005
spec 6909 17 6911
+ 1 8023
+ 5 6424
= 12677 8
refl 12676
law 12679
subst 12678 8023 8005 8439 12680
+ 12671 1
= 12682 5663
spec 22 17 5353
spec 12683 51 12684
subst 12673 12676 12674 12681 12685
subst 12673 12674 12665 12675 12686
s 42
= 1 12672
+ 42 0
s 12690
+ 12671 0
s 12692
= 12693 208
add0 42
law 12695
refl 12691
law 12697
subst 12694 12690 42 12696 12698
addS 42 0
law 12700
subst 12673 12691 12688 12699 12701
refl 12670
law 12703
subst 12689 12670 12688 12702 12704
= 12667 208
spec 3839 1 3840
refl 12666
law 12708
subst 12706 25 42 12707 12709
subst 12669 12688 12670 12705 12710
subst 12669 12670 12665 12687 12711
subst 12668 12666 12665 12712 12709
+ 6217 5
= 12714 1
+ 51 150
= 12716 356
refl 8014
law 12718
subst 12717 25 42 12707 12719
= 12444 12425
spec 7456 17 7457
spec 12721 1 12722
subst 12715 8014 12665 12720 12723
= 12657 13
refl 184
law 12726
subst 12725 183 8005 8454 12727
subst 12664 8013 12665 12724 12728
subst 12664 12665 12666 12713 12729
subst 12658 25 5 12663 12730
mp 185 12656 12731
intro 12732
mp 9969 1258 12733
intro 12734
gen 12735
mp 122 1258 12736
intro 12737
dne 12738
intro 12739
gen 12740
gen 12741
mp 191 12655 12742
intro 12743
spec 145 1 1258
+ 128 5
= 12746 18
= 6140 128
= 3645 127
imp 12748 12749
= 3511 8
= 3510 5
imp 12751 12752
all 12753
spec 40 128 1258
spec 12754 17 12755
spec 12750 5 12756
+ 3645 17
= 12758 1
+ 1 12671
+ 148 5
= 1 12761
= 12761 1
+ 17 142
+ 12764 5
= 12765 1
+ 5 3838
spec 32 127 5681
+ 17 3645
= 12769 25
refl 5663
law 12771
subst 12770 128 3838 12428 12772
+ 12764 1
+ 17 143
= 12774 12775
spec 5310 127 5311
spec 12776 1 12777
subst 12766 5663 12767 12773 12778
subst 12766 12767 12760 12768 12779
= 12761 13
spec 5812 5 5813
refl 174
law 12783
subst 12781 150 12671 12782 12784
subst 12763 12682 12760 12780 12785
subst 12762 174 12760 12786 12784
+ 3838 5
+ 5 142
+ 12789 17
= 12790 1
+ 1 150
+ 5 148
= 12793 8
refl 12792
law 12795
subst 12794 150 12671 12782 12796
+ 12789 1
= 12798 5833
spec 22 127 5353
spec 12799 5 12800
subst 12791 12792 12760 12797 12801
= 12758 42
refl 12746
law 12804
subst 12803 128 3838 12428 12805
subst 12759 12788 12760 12802 12806
subst 12759 12760 174 12787 12807
subst 12759 174 18 1258 12808
mp 12747 12757 12809
mp 129 12745 12810
intro 12811
mp 147 1258 12812
intro 12813
gen 12814
mp 177 1258 12815
intro 12816
dne 12817
intro 12818
gen 12819
gen 12820
gen 12821
mp 182 12744 12822
intro 12823
* 240 127
+ 12825 1
= 12826 161
imp 12827 89
all 12828
imp 12829 89
* 485 142
+ 12831 1
= 12832 12825
imp 12833 89
all 12834
imp 12835 89
+ 6048 5919
+ 12825 12837
= 12838 161
spec 12834 12837 1258
+ 6073 64
+ 12831 12841
= 12842 6565
= 1 5190
refl 812
law 12845
subst 12844 812 142 1258 12846
subst 4706 142 812 12847 4708
* 5190 5
+ 6073 12849
+ 12831 12850
* 5190 1
= 12851 12852
= 1 3645
refl 128
law 12855
subst 12854 128 17 1258 12856
subst 5221 17 128 12857 5228
= 12851 1
+ 6048 6188
+ 5234 12860
+ 64 12861
* 812 128
* 5190 3645
= 1 12864
= 12864 1
+ 5 240
* 12867 3838
+ 17 485
* 12869 12789
= 12870 1
+ 64 6048
+ 5234 6188
+ 12872 12873
+ 6072 6073
* 142 485
+ 5253 12876
+ 12875 12877
= 12878 1
+ 6048 12873
+ 64 12880
+ 6073 12877
+ 6072 12882
= 12883 6091
+ 6073 5280
+ 5253 7441
= 12885 12886
spec 8498 5234 8499
spec 12887 6188 12888
refl 12881
law 12890
subst 12884 12880 12861 12889 12891
+ 12875 1
+ 6072 7441
= 12893 12894
spec 6208 6048 6209
spec 12895 12873 12896
subst 12879 12881 12862 12892 12897
* 5 3838
* 240 3838
+ 12899 12900
* 17 12789
* 485 12789
+ 12902 12903
= 12904 1
+ 12872 12900
+ 12875 12903
= 12907 12893
= 12903 1
+ 5570 12825
+ 5892 12831
= 12911 1
+ 5234 12825
+ 5253 12831
= 12914 5280
spec 5899 127 5900
refl 12913
law 12917
subst 12915 12825 6188 12916 12918
+ 1 12831
= 12911 12920
refl 12910
law 12922
subst 12921 5570 5234 5901 12923
subst 12912 12913 12873 12919 12924
* 485 8
+ 5892 5898
= 12926 12927
* 376 8
* 376 5
+ 12930 8642
= 12929 12931
all 12932
spec 74 240 1258
spec 12933 1 12934
spec 12928 127 12935
subst 12909 12910 12873 12925 12936
refl 12906
law 12938
subst 12908 12900 12873 12937 12939
+ 1 12903
= 12904 12941
= 12902 1
+ 59 6048
+ 69 6073
= 12945 8318
refl 12944
law 12947
subst 12946 59 64 7501 12948
spec 5422 1 5423
spec 72 127 12950
subst 12943 12944 12872 12949 12951
refl 12901
law 12953
subst 12942 12899 12872 12952 12954
subst 12905 12906 12874 12940 12955
* 12869 1
+ 70 5898
= 12957 12958
* 150 1
+ 657 59
= 12960 12961
all 12962
spec 80 5 1258
spec 12963 240 12964
spec 12959 3838 12965
subst 12871 12901 12874 12956 12966
subst 12871 12874 12862 12898 12967
* 12867 128
* 12869 3645
= 12970 12957
refl 12969
law 12972
subst 12971 128 3838 12428 12973
* 1 3645
= 12864 12975
spec 5516 5 5517
refl 12863
law 12978
subst 12976 812 12867 12977 12979
subst 12866 12969 12868 12974 12980
subst 12866 12868 12862 12968 12981
subst 12865 12863 12862 12982 12979
+ 5234 6048
+ 64 12984
+ 6188 12985
+ 5253 6073
+ 6072 12987
+ 12876 12988
= 12989 1
+ 6188 12984
+ 64 12991
+ 12876 12987
+ 6072 12993
= 12994 6091
= 12993 1
+ 6188 6048
+ 5234 12997
+ 12876 6073
+ 5253 12999
= 13000 5280
+ 12876 1
+ 1 12876
= 13002 13003
spec 15 6188 1258
spec 13004 6048 13005
refl 12998
law 13007
subst 13001 12997 12860 13006 13008
+ 12876 5280
+ 5253 13002
= 13010 13011
* 240 376
+ 13013 8
+ 13013 1
+ 5 13015
= 13014 13016
all 13017
spec 34 6188 1258
spec 13018 5234 13019
spec 13012 6048 13020
subst 12996 12998 12861 13009 13021
refl 12992
law 13023
subst 12995 12991 12861 13022 13024
+ 12876 6091
+ 6072 13002
= 13026 13027
spec 13018 64 13019
spec 13028 12984 13029
subst 12990 12992 12862 13025 13030
* 812 1
+ 6048 13032
+ 6188 13033
+ 12876 12850
= 13035 13002
= 12850 1
+ 64 5234
+ 6048 13038
+ 6072 5253
+ 6073 13040
= 13041 1
+ 6048 5234
+ 64 13043
+ 6073 5253
+ 6072 13045
= 13046 6091
spec 8319 5234 8320
refl 13044
law 13049
subst 13047 13043 12984 13048 13050
+ 6073 6091
= 13052 12894
spec 8498 64 8499
spec 13053 5234 13054
subst 13042 13044 12985 13051 13055
= 12850 7441
= 12849 1
* 12867 1
* 12869 5
= 13060 1
+ 59 5570
+ 69 5892
= 13063 1
+ 64 5570
+ 6072 5892
= 13066 6091
refl 13065
law 13068
subst 13067 5570 5234 5901 13069
= 13063 5905
refl 13062
law 13072
subst 13071 59 64 7501 13073
subst 13064 13065 13038 13070 13074
spec 12959 1 12965
subst 13061 13062 13038 13075 13076
= 12849 64
refl 13032
law 13079
subst 13078 812 12867 12977 13080
subst 13058 13059 13038 13077 13081
refl 13033
law 13083
subst 13057 13032 13038 13082 13084
subst 13037 13039 12985 13056 13085
refl 13034
law 13087
subst 13036 13033 12985 13086 13088
+ 1 12850
= 12851 13090
+ 12825 13033
refl 13092
law 13093
subst 13091 12825 6188 12916 13094
subst 12859 13034 12986 13089 13095
subst 12859 12986 12862 13031 13096
subst 12859 12862 12863 12983 13097
subst 12853 128 17 12858 13098
subst 12843 812 142 12848 13099
mp 12839 12840 13100
intro 13101
mp 12836 1258 13102
intro 13103
gen 13104
mp 131 1258 13105
intro 13106
dne 13107
mp 12830 1258 13108
intro 13109
gen 13110
mp 146 1258 13111
intro 13112
dne 13113
intro 13114
intro 13115
gen 13116
gen 13117
gen 13118
gen 13119
mp 173 12824 13120
intro 13121
+ 240 127
+ 13123 1
= 13124 148
imp 13125 89
all 13126
imp 13127 89
+ 485 142
+ 13129 1
= 13130 13123
imp 13131 89
all 13132
imp 13133 89
+ 13123 8
= 13135 148
spec 13132 8 1258
+ 13129 18
= 13138 3838
+ 5190 1
= 13138 13140
= 13138 1
+ 127 240
+ 5 13143
+ 1 13144
+ 812 128
+ 5190 3645
= 1 13147
= 13147 1
+ 12867 3838
+ 12869 12789
= 13151 1
+ 1 13143
+ 5 13153
spec 32 13143 5681
+ 240 3838
+ 5 13156
+ 485 12789
+ 17 13158
= 13159 25
= 13158 1
+ 1 13123
+ 5 13129
= 13163 8
spec 5516 127 5517
refl 13162
law 13166
subst 13164 13123 13143 13165 13167
+ 485 8
+ 5 3567
= 13169 13170
+ 376 8
+ 5 3582
= 13172 13173
all 13174
spec 34 240 1258
spec 13175 1 13176
spec 13171 127 13177
subst 13161 13162 13153 13168 13178
refl 13157
law 13180
subst 13160 13156 13153 13179 13181
+ 12869 1
+ 17 3567
= 13183 13184
spec 5310 240 5311
spec 13185 3838 13186
subst 13152 13157 13154 13182 13187
subst 13152 13154 13145 13155 13188
+ 12867 128
+ 12869 3645
= 13191 13183
refl 13190
law 13193
subst 13192 128 3838 12428 13194
+ 1 3645
= 13147 13196
refl 13146
law 13198
subst 13197 812 12867 12977 13199
subst 13149 13190 13150 13195 13200
subst 13149 13150 13145 13189 13201
subst 13148 13146 13145 13202 13199
+ 13143 13
+ 142 485
+ 13205 5363
= 13206 1
+ 1 12867
+ 127 13208
+ 5 12869
+ 142 13210
= 13211 1
+ 127 12867
+ 1 13213
+ 142 12869
+ 5 13215
= 13216 8
+ 142 25
= 13218 12775
spec 5824 5 5825
spec 13219 240 13220
refl 13214
law 13222
subst 13217 13213 13144 13221 13223
spec 5834 12867 5835
subst 13212 13214 13145 13224 13225
+ 240 13
+ 127 13227
+ 485 5363
+ 142 13229
= 13230 143
= 13229 1
+ 1 812
+ 5 5190
= 13234 8
refl 13233
law 13236
subst 13235 812 12867 12977 13237
spec 13171 5 13177
subst 13232 13233 13208 13238 13239
refl 13228
law 13241
subst 13231 13227 13208 13240 13242
+ 13205 1
+ 142 3567
= 13244 13245
+ 812 1
= 13247 5821
all 13248
spec 23 127 1258
spec 13249 240 13250
spec 13246 13 13251
subst 13207 13228 13209 13243 13252
subst 13207 13209 13145 13226 13253
+ 13143 8
+ 13205 18
= 13256 13244
refl 13255
law 13258
subst 13257 8 13 5623 13259
+ 1 18
= 13138 13261
refl 13135
law 13263
subst 13262 13123 13143 13165 13264
subst 13142 13255 13204 13260 13265
subst 13142 13204 13145 13254 13266
subst 13142 13145 13146 13203 13267
subst 13141 128 17 12858 13268
subst 13139 812 142 12848 13269
mp 13136 13137 13270
intro 13271
mp 13134 1258 13272
intro 13273
gen 13274
mp 131 1258 13275
intro 13276
dne 13277
mp 13128 1258 13278
intro 13279
gen 13280
mp 146 1258 13281
intro 13282
dne 13283
intro 13284
intro 13285
gen 13286
gen 13287
gen 13288
gen 13289
mp 160 13122 13290
intro 13291
= 5832 17
spec 9879 8 1258
+ 240 18
= 13295 1
= 13295 13
= 1 3510
subst 13298 3645 127 1258 3652
refl 127
law 13300
subst 7242 127 3645 13299 13301
+ 1 12789
+ 3510 5
= 1 13304
= 13304 1
+ 3835 5
= 13307 1
+ 5 5357
spec 32 142 5681
+ 17 812
= 13311 25
spec 5588 1 5589
refl 5833
law 13314
subst 13312 143 5357 13313 13315
+ 3835 1
+ 17 1619
= 13317 13318
spec 5310 142 5311
spec 13319 1 13320
subst 13308 5833 13309 13316 13321
subst 13308 13309 13303 13310 13322
= 13304 13
spec 5588 5 5589
refl 6140
law 13326
subst 13324 3645 12789 13325 13327
subst 13306 12798 13303 13323 13328
subst 13305 6140 13303 13329 13327
+ 142 13
+ 240 5363
= 13332 1
+ 5 3510
= 13334 8
refl 13196
law 13336
subst 13335 3645 12789 13325 13337
all 13171
spec 34 142 1258
spec 13339 1 13340
spec 5823 5 13341
subst 13333 13196 13303 13338 13342
= 13295 1619
refl 5832
law 13345
subst 13344 8 13 5623 13346
subst 13296 13331 13303 13343 13347
subst 13296 13303 6140 13330 13348
subst 13297 3645 127 13302 13349
subst 13296 128 17 12858 13350
mp 13293 13294 13351
intro 13352
mp 9881 1258 13353
intro 13354
gen 13355
mp 131 1258 13356
intro 13357
dne 13358
mp 4854 1258 13359
intro 13360
gen 13361
mp 131 1258 13362
intro 13363
dne 13364
intro 13365
intro 13366
gen 13367
gen 13368
gen 13369
mp 141 13292 13370
intro 13371
= 8026 1
spec 121 0 1258
= 8028 1
subst 13375 5 1 1258 8032
mp 13373 13374 13376
intro 13377
intro 13378
gen 13379
gen 13380
mp 126 13372 13381
intro 13382
= 8053 208
spec 115 51 1258
= 1 6
subst 13386 208 356 8071 12585
subst 8057 356 208 13387 8055
mp 13384 13385 13388
intro 13389
gen 13390
mp 118 13383 13391
intro 13392
spec 110 1 1258
spec 3 1 1258
mp 3 13394 13395
intro 13396
gen 13397
mp 113 13393 13398
intro 13399
= 1841 1
spec 105 0 1258
mp 13401 13402 8061
intro 13403
gen 13404
mp 108 13400 13405
intro 13406
* 1 0
= 13408 0
spec 100 0 1258
mul0 1
law 13411
mp 13409 13410 13412
intro 13413
gen 13414
mp 103 13407 13415
intro 13416
spec 95 1 1258
mp 56 13418 5978
intro 13419
gen 13420
mp 98 13417 13421
intro 13422
spec 90 51 1258
mp 53 13424 5467
intro 13425
gen 13426
mp 93 13423 13427
intro 13428
* 69 208
* 5 208
* 17 13431
= 13430 13432
imp 84 13433
all 13434
* 59 0
* 5 13408
= 13436 13437
ind 84
* 69 0
= 13440 1
* 5 0
= 1665 70
= 1 13442
refl 13408
law 13445
subst 13444 13408 0 13412 13446
refl 13442
law 13448
subst 13443 0 13408 13447 13449
= 1 1665
mul0 5
law 13452
subst 13451 13442 0 13453 13449
subst 1642 13442 13437 13450 13454
mul0 59
law 13456
subst 13441 0 13437 13455 13457
mp 13438 13439 13458
* 713 6
= 13460 1
+ 82 69
* 713 5
+ 13463 713
= 13464 1
+ 83 69
+ 8750 713
= 13467 1
+ 59 5
* 17 13469
+ 69 17
* 127 13471
= 13472 657
* 17 6
= 1 13474
mulS 5 1
law 13476
refl 13431
law 13478
subst 13475 13431 13469 13477 13479
refl 13470
law 13481
subst 13473 13469 13431 13480 13482
= 1 13472
+ 69 1
* 127 13485
+ 8750 657
= 13486 13487
spec 6275 59 6276
spec 13488 5 13489
subst 13484 13470 13466 13490 13482
subst 13468 13470 13432 13483 13491
= 13464 7806
refl 13462
law 13494
subst 13493 82 83 1258 13495
subst 13465 13466 13432 13492 13496
mulS 69 1
law 13498
subst 13461 13462 13432 13497 13499
intro 13500
gen 13501
mp 13435 13459 13502
gen 13503
gen 13504
mp 87 13429 13505
intro 13506
+ 127 17
* 13508 5
= 13509 1
* 1 18
* 5 13508
= 13512 1
+ 7409 64
+ 6048 6072
= 13515 1
+ 70 64
+ 163 6072
= 13518 1600
spec 66 1 1258
spec 65 5 13520
refl 13517
law 13522
subst 13519 64 59 13521 13523
+ 1 6072
= 13515 13525
spec 65 17 13520
refl 13514
law 13528
subst 13526 7409 70 13527 13529
subst 13516 13517 77 13524 13530
* 5 128
+ 6048 59
= 13532 13533
spec 73 17 5459
spec 13534 5 13535
subst 13513 13514 77 13531 13536
* 13508 1
* 1 13508
= 13538 13539
spec 66 18 1258
spec 13540 1 13541
subst 13510 13511 77 13537 13542
gen 13543
gen 13544
gen 13545
mp 81 13507 13546
intro 13547
* 17 12609
* 17 208
+ 69 13550
= 13549 13551
imp 72 13552
all 13553
* 5 1841
+ 59 13442
= 13555 13556
ind 72
* 17 8026
= 13559 1
= 69 1
+ 59 0
+ 69 0
= 13563 13485
refl 13562
law 13565
subst 13564 0 13442 13454 13566
= 1 13563
add0 59
law 13569
subst 13568 13562 59 13570 13566
subst 13561 13562 13556 13567 13571
= 13559 70
refl 13555
law 13574
subst 13573 1841 1 8061 13575
subst 13560 59 13556 13572 13576
mp 13557 13558 13577
* 127 12623
= 13579 1
* 17 9
s 18
* 127 13582
= 13583 1
+ 68 17
* 127 18
+ 13586 127
= 13587 1
+ 71 17
+ 713 163
+ 13590 127
= 13591 1
+ 70 17
+ 69 13593
+ 163 127
+ 713 13595
+ 713 1
= 13596 13597
* 127 6
= 1 13599
mulS 17 1
law 13601
refl 13550
law 13603
subst 13600 13550 13593 13602 13604
refl 13594
law 13606
subst 13598 13593 13550 13605 13607
+ 13590 1
+ 713 1600
= 13609 13610
+ 6043 5
+ 13612 1
+ 6043 8
= 13613 13614
all 13615
spec 23 69 1258
spec 13616 70 13617
spec 13611 17 13618
subst 13592 13594 13551 13608 13619
= 13587 3838
refl 13585
law 13622
subst 13621 68 71 1258 13623
subst 13588 13589 13551 13620 13624
mulS 17 8
law 13626
subst 13584 13585 13551 13625 13627
= 13579 657
addS 5 1
law 13630
refl 13549
law 13632
subst 13629 12609 9 13631 13633
subst 13580 13581 13551 13628 13634
intro 13635
gen 13636
mp 13554 13578 13637
gen 13638
gen 13639
mp 75 13548 13640
intro 13641
= 13431 11249
imp 65 13643
all 13644
= 13408 48
ind 65
= 13442 1
subst 1585 48 0 1583 1587
subst 13648 0 48 13649 13412
mp 13646 13647 13650
= 13474 1
= 13471 1
+ 64 5
* 6 17
= 1 13655
spec 62 1 1258
spec 61 5 13657
refl 11249
law 13659
subst 13656 11249 13654 13658 13660
= 13471 42
refl 13469
law 13663
subst 13662 59 64 1258 13664
subst 13653 13654 11249 13661 13665
subst 13652 13469 11249 13666 13477
intro 13667
gen 13668
mp 13645 13651 13669
gen 13670
mp 67 13642 13671
intro 13672
* 6 208
+ 13431 208
= 13674 13675
imp 61 13676
all 13677
+ 13408 0
= 11390 13679
ind 61
= 11394 1
+ 13442 0
= 1 13683
add0 13408
law 13685
refl 13679
law 13687
subst 13684 13679 13408 13686 13688
subst 1642 13408 13679 13689 13447
subst 13682 0 13679 13690 11398
mp 13680 13681 13691
* 183 6
= 13693 1
+ 8283 183
= 13695 1
+ 60 6
+ 69 5
+ 13698 183
= 13699 1
+ 60 5
s 13701
+ 13698 17
s 13703
= 13704 1
+ 13469 1
s 13706
+ 13471 5
s 13708
= 13709 1
+ 13469 208
+ 13471 6
= 13712 12611
refl 13711
law 13714
subst 13713 13469 13431 13480 13715
= 1 13712
addS 13469 1
law 13718
subst 13717 13711 13707 13719 13715
subst 13710 13711 13675 13716 13720
= 13704 208
+ 13698 1
+ 13485 5
= 13723 13724
+ 795 1
+ 13597 5
= 13726 13727
all 13728
spec 29 59 1258
spec 13729 1 13730
spec 13725 5 13731
refl 13702
law 13733
subst 13722 13701 13706 13732 13734
subst 13705 13707 13675 13721 13735
addS 60 5
law 13737
subst 13700 13702 13675 13736 13738
= 13695 12615
subst 13740 58 60 1258 11518
subst 13696 13697 13675 13739 13741
mulS 6 1
law 13743
subst 13694 11516 13675 13742 13744
intro 13745
gen 13746
mp 13678 13692 13747
gen 13748
mp 63 13673 13749
intro 13750
* 51 208
= 13752 208
imp 56 13753
all 13754
= 1741 0
ind 56
mp 13756 13757 1821
* 51 6
= 13759 1
+ 55 51
+ 357 51
= 13762 1
+ 55 0
s 13764
+ 357 0
s 13766
= 13767 1
s 55
= 358 208
refl 13769
law 13771
subst 13770 55 1 1258 13772
= 13767 208
add0 55
law 13775
refl 13765
law 13777
subst 13774 13764 55 13776 13778
subst 13768 13769 208 13773 13779
addS 55 0
law 13781
subst 13763 13765 208 13780 13782
mulS 51 1
law 13784
subst 13760 13761 208 13783 13785
intro 13786
gen 13787
mp 13755 13758 13788
mp 57 13751 13789
intro 13790
= 5405 1
+ 13408 1
+ 13442 5
= 13794 1
= 13794 13
refl 13793
law 13797
subst 13796 13408 0 13412 13798
subst 13795 2 1 13395 13799
mulS 1 0
law 13801
subst 13792 13793 1 13800 13802
gen 13803
mp 54 13791 13804
intro 13805
* 0 208
= 13807 0
imp 49 13808
all 13809
* 0 0
= 13811 0
ind 49
mul0 0
law 13814
mp 13812 13813 13815
* 0 6
= 13817 1
+ 48 0
+ 1584 0
= 13820 1
add0 48
law 13822
subst 13821 48 0 1258 13823
mulS 0 1
law 13825
subst 13818 13819 0 13824 13826
intro 13827
gen 13828
mp 13810 13816 13829
mp 50 13806 13830
intro 13831
= 128 25
imp 13833 10482
= 143 8
= 142 5
imp 13835 13836
all 13837
spec 40 17 1258
spec 13838 5 13839
spec 13834 1 13840
= 150 1
= 12671 1
spec 14 5 8054
subst 13843 13 8 13844 1258
subst 13842 42 8 13845 12707
mp 36 13841 13846
intro 13847
gen 13848
gen 13849
gen 13850
mp 47 13832 13851
intro 13852
+ 17 208
= 13854 12609
imp 13855 37
imp 38 13856
all 13857
= 8026 1841
imp 13859 119
ind 38
subst 13375 1841 1 8061 1258
subst 1517 8026 1 13862 12628
intro 13863
mp 13860 13861 13864
= 12666 9
inj 25 8
law 13867
+ 127 6
= 13869 1
subst 13870 12609 9 13631 1258
= 1 13869
addS 17 1
law 13873
refl 13854
law 13875
subst 13872 13854 12666 13874 13876
subst 12669 13854 9 13871 13877
mp 13866 13868 13878
mp 36 1258 13879
intro 13880
intro 13881
gen 13882
mp 13858 13865 13883
gen 13884
gen 13885
mp 41 13853 13886
intro 13887
+ 127 18
= 13889 1
+ 13508 5
= 13891 1
+ 5363 1
+ 17 127
+ 13894 1
= 13895 6118
spec 5310 17 5311
spec 13896 1 13897
= 13891 13
spec 3839 5 3840
refl 19
law 13901
subst 13899 18 5363 13900 13902
subst 13892 13893 31 13898 13903
= 1 13891
+ 13508 1
= 13906 6117
spec 6142 5 6143
spec 13907 1 13908
subst 13905 19 20 13909 13902
subst 13890 19 31 13904 13910
gen 13911
gen 13912
gen 13913
mp 35 13888 13914
intro 13915
+ 17 13
+ 150 17
= 1 13918
spec 6142 1 6143
spec 5309 5 13920
refl 26
law 13922
subst 13919 26 13917 13921 13923
= 13889 128
refl 20
law 13926
subst 13925 8 13 5623 13927
subst 13890 13917 26 13924 13928
subst 13892 20 26 13929 13909
gen 13930
gen 13931
gen 13932
mp 30 13916 13933
intro 13934
+ 18 208
+ 17 12609
= 13936 13937
imp 21 13938
all 13939
+ 8 0
+ 5 1841
= 13941 13942
ind 21
+ 18 0
= 13945 1
= 18 25
= 1 8026
refl 1841
law 13949
subst 13948 1841 1 8061 13950
refl 8
law 13952
subst 13947 1 1841 13951 13953
add0 8
law 13955
subst 13946 8 13942 13954 13956
mp 13943 13944 13957
+ 13508 6
= 13959 1
s 19
s 13891
= 13962 1
s 20
s 13889
= 13965 1
+ 17 9
+ 127 13582
= 13968 128
= 1 12623
subst 13970 12609 9 13631 12639
refl 13967
law 13972
subst 13969 9 12609 13971 13973
= 1 13968
addS 17 8
law 13976
subst 13975 13967 13964 13977 13973
subst 13966 13967 13937 13974 13978
= 13962 208
refl 13961
law 13981
subst 13980 19 20 1258 13982
subst 13963 13964 13937 13979 13983
addS 18 1
law 13985
subst 13960 13961 13937 13984 13986
intro 13987
gen 13988
mp 13940 13958 13989
gen 13990
gen 13991
mp 24 13935 13992
intro 13993
= 12609 7996
imp 14 13995
all 13996
= 1841 2
ind 14
+ 0 5
= 1 14000
refl 2
law 14002
subst 14001 2 1 13395 14003
subst 13373 1 2 14004 8061
mp 13998 13999 14005
= 13582 1
s 13
= 1 7999
spec 11 1 1258
spec 10 5 14010
subst 14009 7996 14008 14011 8073
= 13582 208
refl 9
law 14014
subst 14013 8 13 1258 14015
subst 14007 14008 7996 14012 14016
subst 12624 9 7996 14017 13631
intro 14018
gen 14019
mp 13997 14006 14020
gen 14021
mp 16 13994 14022
intro 14023
+ 6 208
s 12609
= 14025 14026
imp 10 14027
all 14028
+ 208 0
= 14030 8058
ind 10
+ 6 0
= 14033 1
subst 12562 1 1841 13951 12585
add0 208
law 14036
subst 14034 208 8058 14035 14037
mp 14031 14032 14038
+ 183 6
= 14040 1
s 7
s 8002
= 14043 1
s 9
s 13582
= 14046 208
refl 14045
law 14048
subst 14047 9 12609 13971 14049
= 14043 208
refl 14042
law 14052
subst 14051 7 9 1258 14053
subst 14044 14045 14026 14050 14054
addS 6 1
law 14056
subst 14041 14042 14026 14055 14057
intro 14058
gen 14059
mp 14029 14039 14060
gen 14061
mp 12 14024 14062
intro 14063
+ 0 208
= 14065 208
imp 3 14066
all 14067
= 1838 0
ind 3
mp 14069 14070 1840
+ 0 6
= 14072 1
s 2
s 14000
= 14075 208
refl 14074
law 14077
subst 14076 2 1 1258 14078
addS 0 1
law 14080
subst 14073 14074 208 14079 14081
intro 14082
gen 14083
mp 14068 14071 14084
mp 4 14064 14085"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 7 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (Nat.succ n4))) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n4)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = (Nat.succ (Nat.succ 0)))) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (Nat.succ n4)))))) ∧ (((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = (Nat.succ (Nat.succ 0)))) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → False) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n4)))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) + n0)))))))) → (n0 = (Nat.succ 0)))) :=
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
