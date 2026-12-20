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
= 23 0
imp 24 8
all 25
imp 26 8
s 4
+ 28 2
v n3
* 22 30
s 31
= 29 32
imp 33 8
all 34
imp 35 8
v n4
* 2 32
+ 38 4
= 37 39
imp 40 8
all 41
imp 42 8
imp 43 8
imp 36 44
imp 45 8
* 4 2
= 47 0
imp 48 8
all 49
imp 50 8
= 47 30
imp 52 8
all 53
imp 54 8
= 2 1
imp 55 56
imp 51 57
all 58
s 28
+ 60 2
s 22
* 62 30
s 63
= 61 64
imp 65 8
all 66
imp 67 8
* 2 64
+ 69 28
= 37 70
imp 71 8
all 72
imp 73 8
imp 74 8
imp 68 75
imp 76 8
imp 59 77
imp 59 8
= 29 64
imp 80 8
all 81
imp 82 8
+ 69 4
= 37 84
imp 85 8
all 86
imp 87 8
imp 88 8
imp 83 89
imp 90 8
imp 79 91
imp 92 8
imp 78 93
imp 94 8
imp 46 95
imp 27 96
all 97
all 98
s 30
+ 100 2
= 101 6
imp 102 8
all 103
imp 104 8
+ 13 30
= 12 106
imp 107 8
all 108
imp 109 8
imp 110 8
imp 105 111
imp 112 8
imp 113 8
imp 99 114
imp 115 8
imp 116 8
imp 21 117
imp 118 8
imp 119 8
all 120
imp 121 8
imp 122 8
all 123
imp 124 8
= 2 0
imp 125 126
all 127"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 8 6
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
+ 114 17
+ 120 1
+ 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
* 114 17
+ 133 1
* 99 5
= 134 135
imp 136 76
all 137
imp 138 76
imp 95 139
imp 119 140
all 141
all 142
all 143
all 144
s 17
+ 146 1
= 147 6
imp 148 76
all 149
imp 150 76
imp 95 151
all 152
all 153
= 7 5
imp 155 76
all 156
imp 157 76
imp 158 76
all 159
= 1 0
imp 161 76
s 1
= 5 163
imp 164 76
all 165
imp 166 76
imp 162 167
all 168
imp 95 76
= 8 17
imp 171 76
all 172
imp 173 76
imp 170 174
all 175
all 176
imp 91 76
= 147 5
imp 179 76
all 180
imp 181 76
imp 178 182
imp 95 183
all 184
all 185
imp 174 91
imp 95 187
all 188
all 189
= 7 17
imp 191 76
all 192
imp 193 76
imp 170 194
all 195
all 196
s 114
+ 198 1
v n5
s 200
= 199 201
imp 202 76
all 203
imp 204 76
* 198 5
+ 206 99
= 207 200
* 198 1
+ 209 17
= 210 200
imp 211 174
imp 208 212
imp 205 213
all 214
all 215
all 216
all 217
all 218
all 219
s 99
= 147 221
imp 222 76
all 223
imp 224 76
* 221 1
+ 226 17
= 227 114
imp 228 76
all 229
imp 230 76
imp 231 76
imp 225 232
imp 233 76
= 7 221
imp 235 76
all 236
imp 237 76
+ 226 5
= 239 114
imp 240 76
all 241
imp 242 76
imp 243 76
imp 238 244
imp 245 76
imp 246 91
imp 234 247
all 248
all 249
all 250
all 251
* 146 99
s 253
= 7 254
imp 255 76
all 256
imp 257 76
* 1 254
+ 259 5
= 114 260
imp 261 76
all 262
imp 263 76
imp 264 76
imp 258 265
imp 266 76
* 254 1
+ 268 5
= 269 114
imp 270 76
all 271
imp 272 76
imp 273 76
imp 258 274
imp 275 76
imp 267 276
all 277
all 278
all 279
all 280
* 221 114
s 282
= 147 283
imp 284 76
all 285
imp 286 76
* 1 283
+ 288 17
= 200 289
imp 290 76
all 291
imp 292 76
imp 293 76
imp 287 294
imp 295 76
= 7 283
imp 297 76
all 298
imp 299 76
+ 288 5
= 200 301
imp 302 76
all 303
imp 304 76
imp 305 76
imp 300 306
imp 307 76
imp 308 91
imp 296 309
all 310
all 311
all 312
all 313
all 314
s 0
+ 316 1
* 316 5
s 318
= 317 319
imp 320 76
all 321
imp 322 76
* 1 319
+ 324 0
= 17 325
imp 326 76
all 327
imp 328 76
imp 329 76
imp 323 330
imp 331 76
= 147 0
imp 333 76
all 334
imp 335 76
v n7
= 52 337
imp 338 76
all 339
imp 340 76
= 52 99
imp 342 76
all 343
imp 344 76
= 1 316
imp 345 346
imp 341 347
all 348
s 6
+ 350 1
s 146
* 352 99
s 353
= 351 354
imp 355 76
all 356
imp 357 76
* 1 354
+ 359 6
= 114 360
imp 361 76
all 362
imp 363 76
imp 364 76
imp 358 365
imp 366 76
imp 349 367
imp 349 76
= 7 354
imp 370 76
all 371
imp 372 76
+ 359 5
= 114 374
imp 375 76
all 376
imp 377 76
imp 378 76
imp 373 379
imp 380 76
imp 369 381
imp 382 76
imp 368 383
imp 384 76
imp 267 385
imp 336 386
all 387
all 388
+ 221 1
= 390 319
imp 391 76
all 392
imp 393 76
+ 324 99
= 17 395
imp 396 76
all 397
imp 398 76
imp 399 76
imp 394 400
imp 401 76
imp 402 76
imp 389 403
imp 404 76
imp 405 76
imp 332 406
imp 407 76
imp 408 76
all 409
imp 410 76
imp 411 76
all 412
imp 413 76
imp 414 161
all 415
all 416
= 317 6
imp 418 76
all 419
imp 420 76
all 421
= 239 17
imp 423 76
all 424
imp 425 76
imp 426 76
imp 238 427
imp 428 76
imp 429 76
all 430
imp 431 76
all 432
all 433
imp 276 267
all 435
all 436
all 437
all 438
imp 267 76
all 440
imp 441 76
all 442
all 443
all 444
v n6
s 446
= 147 447
imp 448 76
all 449
imp 450 76
v n8
= 52 452
imp 453 76
all 454
imp 455 76
imp 456 347
all 457
imp 458 367
imp 458 76
imp 460 381
imp 461 76
imp 459 462
imp 463 76
imp 267 464
imp 451 465
all 466
all 467
s 198
* 469 5
s 470
= 390 471
imp 472 76
all 473
imp 474 76
* 1 471
+ 476 99
= 17 477
imp 478 76
all 479
imp 480 76
imp 481 76
imp 475 482
imp 483 76
imp 484 76
imp 468 485
imp 486 76
imp 487 76
imp 332 488
imp 489 76
imp 490 76
all 491
imp 492 76
imp 493 76
all 494
imp 495 76
= 147 337
imp 497 76
all 498
imp 499 76
v n9
= 52 501
imp 502 76
all 503
imp 504 76
imp 505 347
all 506
imp 507 367
imp 507 76
imp 509 381
imp 510 76
imp 508 511
imp 512 76
imp 267 513
imp 500 514
all 515
all 516
* 201 5
s 518
= 390 519
imp 520 76
all 521
imp 522 76
* 1 519
+ 524 99
= 17 525
imp 526 76
all 527
imp 528 76
imp 529 76
imp 523 530
imp 531 76
imp 532 76
imp 517 533
imp 534 76
imp 535 76
imp 332 536
imp 537 76
imp 538 76
all 539
imp 540 76
imp 541 76
all 542
imp 543 76
= 52 200
imp 545 76
all 546
imp 547 76
= 52 114
imp 549 76
all 550
imp 551 76
imp 552 346
imp 548 553
all 554
imp 555 164
imp 555 76
imp 557 91
imp 558 76
imp 556 559
imp 560 76
imp 561 76
imp 544 562
imp 563 76
imp 564 76
all 565
imp 566 76
imp 496 567
all 568
all 569
all 570
= 199 519
imp 572 76
all 573
imp 574 76
+ 524 114
= 17 576
imp 577 76
all 578
imp 579 76
imp 580 76
imp 575 581
imp 582 76
imp 583 76
imp 517 584
imp 585 76
imp 586 76
imp 332 587
imp 588 76
imp 589 76
all 590
imp 591 76
imp 592 76
all 593
imp 594 76
imp 544 91
imp 595 596
all 597
all 598
all 599
all 600
= 52 446
imp 602 76
all 603
imp 604 76
imp 605 347
all 606
imp 607 367
imp 607 76
imp 609 381
imp 610 76
imp 608 611
imp 612 76
imp 267 613
imp 336 614
all 615
all 616
imp 332 76
imp 617 618
imp 619 76
imp 620 76
imp 332 621
imp 622 76
imp 623 76
all 624
imp 625 76
imp 626 76
all 627
imp 628 76
all 629
= 52 0
imp 631 76
all 632
imp 633 76
imp 634 347
all 635
imp 636 367
imp 636 76
imp 638 381
imp 639 76
imp 637 640
imp 641 76
imp 267 642
imp 336 643
all 644
all 645
imp 646 618
imp 647 76
imp 648 76
imp 332 649
imp 650 76
imp 651 76
all 652
imp 653 76
imp 654 76
all 655
imp 656 76
imp 646 403
imp 658 76
imp 659 76
imp 332 660
imp 661 76
imp 662 76
all 663
imp 664 76
imp 665 76
all 666
imp 667 76
= 199 319
imp 669 76
all 670
imp 671 76
+ 324 114
= 17 673
imp 674 76
all 675
imp 676 76
imp 677 76
imp 672 678
imp 679 76
imp 680 76
imp 646 681
imp 682 76
imp 683 76
imp 332 684
imp 685 76
imp 686 76
all 687
imp 688 76
imp 689 76
all 690
imp 691 76
imp 668 91
imp 692 693
all 694
imp 500 643
all 696
all 697
imp 698 584
imp 699 76
imp 700 76
imp 332 701
imp 702 76
imp 703 76
all 704
imp 705 76
imp 706 76
all 707
imp 708 76
imp 698 533
imp 710 76
imp 711 76
imp 332 712
imp 713 76
imp 714 76
all 715
imp 716 76
imp 717 76
all 718
imp 719 76
imp 720 91
imp 709 721
all 722
all 723
hyp
spec 600 0 725
spec 724 0 726
spec 695 1 727
spec 694 0 728
mp 668 729 725
spec 629 0 725
mp 657 730 731
intro 732
gen 733
intro 734
= 0 325
imp 736 76
all 737
imp 738 76
imp 739 76
imp 323 740
imp 741 76
= 0 260
imp 743 76
all 744
imp 745 76
imp 746 76
imp 258 747
imp 748 76
imp 548 347
all 750
= 0 360
imp 752 76
all 753
imp 754 76
imp 755 76
imp 358 756
imp 757 76
imp 751 758
imp 751 76
= 0 374
imp 761 76
all 762
imp 763 76
imp 764 76
imp 373 765
imp 766 76
imp 760 767
imp 768 76
imp 759 769
imp 770 76
imp 749 771
imp 336 772
all 773
all 774
imp 742 76
imp 775 776
imp 777 76
imp 778 76
imp 742 779
imp 780 76
imp 781 76
all 782
imp 783 76
spec 627 0 725
* 316 0
s 786
= 317 787
imp 788 76
all 789
imp 790 76
* 1 787
+ 792 0
= 0 793
imp 794 76
all 795
imp 796 76
imp 797 76
imp 791 798
imp 799 76
* 146 0
s 801
= 7 802
imp 803 76
all 804
imp 805 76
* 1 802
+ 807 5
= 0 808
imp 809 76
all 810
imp 811 76
imp 812 76
imp 806 813
imp 814 76
imp 552 347
all 816
* 352 0
s 818
= 351 819
imp 820 76
all 821
imp 822 76
* 1 819
+ 824 6
= 0 825
imp 826 76
all 827
imp 828 76
imp 829 76
imp 823 830
imp 831 76
imp 817 832
imp 817 76
= 7 819
imp 835 76
all 836
imp 837 76
+ 824 5
= 0 839
imp 840 76
all 841
imp 842 76
imp 843 76
imp 838 844
imp 845 76
imp 834 846
imp 847 76
imp 833 848
imp 849 76
imp 815 850
imp 336 851
all 852
all 853
imp 800 76
imp 854 855
imp 856 76
imp 857 76
imp 800 858
imp 859 76
spec 782 0 725
+ 316 0
= 862 787
spec 789 0 725
= 862 1
= 1 787
= 787 163
mul0 316
law 868
refl 787
law 870
subst 867 786 0 869 871
subst 866 787 316 872 871
add0 316
law 874
subst 865 316 787 873 875
mp 863 864 876
intro 877
mp 791 725 878
* 0 787
+ 880 0
= 0 881
spec 795 0 725
= 1 881
= 881 1
+ 0 0
add0 0
law 887
+ 1 0
= 881 889
= 880 1
* 0 316
spec 49 316 725
= 880 48
refl 880
law 895
subst 894 787 316 872 896
subst 891 892 0 893 897
refl 881
law 899
subst 890 880 0 898 900
subst 885 886 0 888 901
subst 884 881 0 902 900
mp 882 883 903
intro 904
mp 797 879 905
intro 906
mp 800 725 907
= 147 17
imp 909 76
all 910
imp 911 76
spec 159 5 725
= 2 17
imp 914 76
all 915
imp 916 76
= 390 0
imp 918 76
all 919
imp 920 76
= 390 5
imp 922 76
all 923
imp 924 76
imp 84 925
imp 921 926
= 199 17
imp 928 76
all 929
imp 930 76
= 199 5
imp 932 76
all 933
imp 934 76
imp 95 935
imp 931 936
all 937
spec 112 6 725
spec 938 0 939
spec 927 5 940
mp 336 941 725
spec 84 5 725
mp 917 942 943
mp 912 913 944
intro 945
dne 946
intro 947
intro 948
gen 949
gen 950
mp 854 725 951
mp 800 952 907
intro 953
mp 857 908 954
intro 955
mp 860 861 956
intro 957
mp 784 785 958
intro 959
gen 960
mp 630 735 961
intro 962
s 337
= 147 964
imp 965 76
all 966
imp 967 76
imp 968 514
all 969
all 970
s 201
* 972 5
s 973
= 199 974
imp 975 76
all 976
imp 977 76
* 1 974
+ 979 114
= 17 980
imp 981 76
all 982
imp 983 76
imp 984 76
imp 978 985
imp 986 76
imp 987 76
imp 971 988
imp 989 76
imp 990 76
imp 332 991
imp 992 76
imp 993 76
all 994
imp 995 76
imp 996 76
all 997
imp 998 76
= 390 974
imp 1000 76
all 1001
imp 1002 76
+ 979 99
= 17 1004
imp 1005 76
all 1006
imp 1007 76
imp 1008 76
imp 1003 1009
imp 1010 76
imp 1011 76
imp 971 1012
imp 1013 76
imp 1014 76
imp 332 1015
imp 1016 76
imp 1017 76
all 1018
imp 1019 76
imp 1020 76
all 1021
imp 1022 76
imp 1023 91
imp 999 1024
all 1025
all 1026
imp 599 1027
all 1028
imp 336 465
all 1030
all 1031
imp 1032 681
imp 1033 76
imp 1034 76
imp 332 1035
imp 1036 76
imp 1037 76
all 1038
imp 1039 76
imp 1040 76
all 1041
imp 1042 76
imp 1032 403
imp 1044 76
imp 1045 76
imp 332 1046
imp 1047 76
imp 1048 76
all 1049
imp 1050 76
imp 1051 76
all 1052
imp 1053 76
imp 1054 91
imp 1043 1055
all 1056
all 1057
ind 599
= 17 1
= 1 5
imp 336 514
all 1062
all 1063
imp 1064 403
imp 1065 76
imp 1066 76
imp 332 1067
imp 1068 76
imp 1069 76
all 1070
imp 1071 76
imp 1072 76
all 1073
imp 1074 76
imp 1075 161
spec 416 17 725
spec 1076 1 1077
mp 1054 1078 725
refl 1
law 1080
subst 1061 1 0 1079 1081
spec 1076 5 1077
mp 1043 1083 725
subst 1060 0 1 1082 1084
intro 1085
intro 1086
gen 1087
gen 1088
mp 1058 1059 1089
= 147 452
imp 1091 76
all 1092
imp 1093 76
v n10
= 52 1095
imp 1096 76
all 1097
imp 1098 76
imp 1099 347
all 1100
imp 1101 367
imp 1101 76
imp 1103 381
imp 1104 76
imp 1102 1105
imp 1106 76
imp 267 1107
imp 1094 1108
all 1109
all 1110
* 447 5
s 1112
= 390 1113
imp 1114 76
all 1115
imp 1116 76
* 1 1113
+ 1118 99
= 17 1119
imp 1120 76
all 1121
imp 1122 76
imp 1123 76
imp 1117 1124
imp 1125 76
imp 1126 76
imp 1111 1127
imp 1128 76
imp 1129 76
imp 332 1130
imp 1131 76
imp 1132 76
all 1133
imp 1134 76
imp 1135 76
all 1136
imp 1137 76
imp 548 346
imp 605 1139
all 1140
= 17 163
imp 1141 1142
imp 1141 76
imp 1144 1060
imp 1145 76
imp 1143 1146
imp 1147 76
imp 1148 76
imp 1138 1149
imp 1150 76
imp 1151 76
all 1152
s 452
= 147 1154
imp 1155 76
all 1156
imp 1157 76
imp 1158 1108
all 1159
all 1160
s 447
* 1162 5
s 1163
= 390 1164
imp 1165 76
all 1166
imp 1167 76
* 1 1164
+ 1169 99
= 17 1170
imp 1171 76
all 1172
imp 1173 76
imp 1174 76
imp 1168 1175
imp 1176 76
imp 1177 76
imp 1161 1178
imp 1179 76
imp 1180 76
imp 332 1181
imp 1182 76
imp 1183 76
all 1184
imp 1185 76
imp 1186 76
all 1187
imp 1188 76
= 147 501
imp 1190 76
all 1191
imp 1192 76
v n11
= 52 1194
imp 1195 76
all 1196
imp 1197 76
imp 1198 347
all 1199
imp 1200 367
imp 1200 76
imp 1202 381
imp 1203 76
imp 1201 1204
imp 1205 76
imp 267 1206
imp 1193 1207
all 1208
all 1209
* 964 5
s 1211
= 390 1212
imp 1213 76
all 1214
imp 1215 76
* 1 1212
+ 1217 99
= 17 1218
imp 1219 76
all 1220
imp 1221 76
imp 1222 76
imp 1216 1223
imp 1224 76
imp 1225 76
imp 1210 1226
imp 1227 76
imp 1228 76
imp 332 1229
imp 1230 76
imp 1231 76
all 1232
imp 1233 76
imp 1234 76
all 1235
imp 1236 76
imp 605 346
imp 341 1238
all 1239
imp 1240 164
imp 1240 76
imp 1242 91
imp 1243 76
imp 1241 1244
imp 1245 76
imp 1246 76
imp 1237 1247
imp 1248 76
imp 1249 76
all 1250
imp 1251 76
imp 1189 1252
imp 451 1207
all 1254
all 1255
imp 1256 485
imp 1257 76
imp 1258 76
imp 332 1259
imp 1260 76
imp 1261 76
all 1262
imp 1263 76
imp 1264 76
all 1265
imp 1266 76
v n12
= 52 1268
imp 1269 76
all 1270
imp 1271 76
imp 1272 347
all 1273
imp 1274 367
imp 1274 76
imp 1276 381
imp 1277 76
imp 1275 1278
imp 1279 76
imp 267 1280
imp 500 1281
all 1282
all 1283
imp 1284 533
imp 1285 76
imp 1286 76
imp 332 1287
imp 1288 76
imp 1289 76
all 1290
imp 1291 76
imp 1292 76
all 1293
imp 1294 76
imp 456 553
all 1296
imp 1297 164
imp 1297 76
imp 1299 91
imp 1300 76
imp 1298 1301
imp 1302 76
imp 1303 76
imp 1295 1304
imp 1305 76
imp 1306 76
all 1307
imp 1308 76
imp 1267 1309
all 1310
spec 570 99 725
spec 1311 17 1312
spec 1253 5 1313
mp 999 1314 725
imp 1240 1142
imp 1242 1060
imp 1317 76
imp 1316 1318
imp 1319 76
imp 1320 76
imp 1237 1321
imp 1322 76
imp 1323 76
all 1324
= 199 1164
imp 1326 76
all 1327
imp 1328 76
+ 1169 114
= 17 1330
imp 1331 76
all 1332
imp 1333 76
imp 1334 76
imp 1329 1335
imp 1336 76
imp 1337 76
imp 1161 1338
imp 1339 76
imp 1340 76
imp 332 1341
imp 1342 76
imp 1343 76
all 1344
imp 1345 76
imp 1346 76
all 1347
imp 1348 76
s 501
= 147 1350
imp 1351 76
all 1352
imp 1353 76
imp 1354 1207
all 1355
all 1356
s 964
* 1358 5
s 1359
= 390 1360
imp 1361 76
all 1362
imp 1363 76
* 1 1360
+ 1365 99
= 17 1366
imp 1367 76
all 1368
imp 1369 76
imp 1370 76
imp 1364 1371
imp 1372 76
imp 1373 76
imp 1357 1374
imp 1375 76
imp 1376 76
imp 332 1377
imp 1378 76
imp 1379 76
all 1380
imp 1381 76
imp 1382 76
all 1383
imp 1384 76
= 147 1095
imp 1386 76
all 1387
imp 1388 76
imp 1389 1281
all 1390
all 1391
* 1154 5
s 1393
= 390 1394
imp 1395 76
all 1396
imp 1397 76
* 1 1394
+ 1399 99
= 17 1400
imp 1401 76
all 1402
imp 1403 76
imp 1404 76
imp 1398 1405
imp 1406 76
imp 1407 76
imp 1392 1408
imp 1409 76
imp 1410 76
imp 332 1411
imp 1412 76
imp 1413 76
all 1414
imp 1415 76
imp 1416 76
all 1417
imp 1418 76
imp 341 346
imp 456 1420
all 1421
imp 1422 164
imp 1422 76
imp 1424 91
imp 1425 76
imp 1423 1426
imp 1427 76
imp 1428 76
imp 1419 1429
imp 1430 76
imp 1431 76
all 1432
imp 1433 76
imp 1385 1434
imp 451 1281
all 1436
all 1437
imp 1438 485
imp 1439 76
imp 1440 76
imp 332 1441
imp 1442 76
imp 1443 76
all 1444
imp 1445 76
imp 1446 76
all 1447
imp 1448 76
v n13
= 52 1450
imp 1451 76
all 1452
imp 1453 76
imp 1454 347
all 1455
imp 1456 367
imp 1456 76
imp 1458 381
imp 1459 76
imp 1457 1460
imp 1461 76
imp 267 1462
imp 500 1463
all 1464
all 1465
imp 1466 533
imp 1467 76
imp 1468 76
imp 332 1469
imp 1470 76
imp 1471 76
all 1472
imp 1473 76
imp 1474 76
all 1475
imp 1476 76
imp 505 553
all 1478
imp 1479 164
imp 1479 76
imp 1481 91
imp 1482 76
imp 1480 1483
imp 1484 76
imp 1485 76
imp 1477 1486
imp 1487 76
imp 1488 76
all 1489
imp 1490 76
imp 1449 1491
all 1492
spec 570 114 725
spec 1493 99 1494
spec 1435 5 1495
mp 1349 1496 725
= 99 17
= 114 1
= 1 99
mp 1317 725 725
intro 1501
intro 1502
mp 1319 725 1503
intro 1504
dne 1505
mp 1242 1506 725
refl 17
law 1508
subst 1500 17 1 1507 1509
= 199 1212
imp 1511 76
all 1512
imp 1513 76
+ 1217 114
= 17 1515
imp 1516 76
all 1517
imp 1518 76
imp 1519 76
imp 1514 1520
imp 1521 76
imp 1522 76
imp 1210 1523
imp 1524 76
imp 1525 76
imp 332 1526
imp 1527 76
imp 1528 76
all 1529
imp 1530 76
imp 1531 76
all 1532
imp 1533 76
+ 201 1
= 1535 1394
imp 1536 76
all 1537
imp 1538 76
+ 1399 200
= 17 1540
imp 1541 76
all 1542
imp 1543 76
imp 1544 76
imp 1539 1545
imp 1546 76
imp 1547 76
imp 1392 1548
imp 1549 76
imp 1550 76
imp 332 1551
imp 1552 76
imp 1553 76
all 1554
imp 1555 76
imp 1556 76
all 1557
imp 1558 76
imp 1419 1060
imp 1559 1560
= 147 1194
imp 1562 76
all 1563
imp 1564 76
imp 1565 1463
all 1566
all 1567
* 1350 5
s 1569
= 199 1570
imp 1571 76
all 1572
imp 1573 76
* 1 1570
+ 1575 114
= 17 1576
imp 1577 76
all 1578
imp 1579 76
imp 1580 76
imp 1574 1581
imp 1582 76
imp 1583 76
imp 1568 1584
imp 1585 76
imp 1586 76
imp 332 1587
imp 1588 76
imp 1589 76
all 1590
imp 1591 76
imp 1592 76
all 1593
imp 1594 76
= 390 1570
imp 1596 76
all 1597
imp 1598 76
+ 1575 99
= 17 1600
imp 1601 76
all 1602
imp 1603 76
imp 1604 76
imp 1599 1605
imp 1606 76
imp 1607 76
imp 1568 1608
imp 1609 76
imp 1610 76
imp 332 1611
imp 1612 76
imp 1613 76
all 1614
imp 1615 76
imp 1616 76
all 1617
imp 1618 76
imp 1619 91
imp 1595 1620
all 1621
spec 1622 5 725
spec 1561 1 1623
mp 1534 1624 725
mp 1237 1625 725
subst 1060 1 17 1510 1626
= 99 6
imp 1240 1628
= 99 5
imp 1242 1630
imp 1631 76
imp 1629 1632
mp 1631 725 725
intro 1634
intro 1635
mp 1633 725 1636
intro 1637
dne 1638
mp 1242 1639 725
subst 1499 5 17 1627 1640
mp 1498 725 1641
intro 1642
= 146 1
mp 1316 725 725
intro 1645
intro 1646
mp 1319 725 1647
intro 1648
dne 1649
mp 1240 1650 725
subst 1500 17 163 1651 1509
= 146 163
refl 6
law 1654
subst 1653 5 1 1626 1655
subst 1644 163 17 1652 1656
mp 1629 725 725
intro 1658
intro 1659
mp 1633 725 1660
intro 1661
dne 1662
mp 1240 1663 725
subst 1499 6 17 1657 1664
mp 1498 725 1665
intro 1666
mp 1242 1643 1667
intro 1668
dne 1669
intro 1670
mp 1320 725 725
intro 1672
intro 1673
mp 1322 725 1674
intro 1675
dne 1676
mp 1320 1671 1677
intro 1678
mp 1237 725 725
intro 1680
intro 1681
mp 1322 725 1682
intro 1683
dne 1684
mp 1237 1679 1685
intro 1686
mp 1323 1687 725
mp 1498 725 1688
intro 1689
gen 1690
mp 1325 1497 1691
intro 1692
dne 1693
intro 1694
mp 1148 725 725
intro 1696
intro 1697
mp 1150 725 1698
intro 1699
dne 1700
mp 1148 1695 1701
intro 1702
mp 1138 725 725
intro 1704
intro 1705
mp 1150 725 1706
intro 1707
dne 1708
mp 1138 1703 1709
intro 1710
mp 1151 1711 725
mp 37 725 1712
intro 1713
gen 1714
mp 1153 1315 1715
intro 1716
dne 1717
intro 1718
intro 1719
gen 1720
gen 1721
intro 1722
gen 1723
mp 1029 1090 1724
gen 1725
mp 601 963 1726
intro 1727
imp 1153 76
= 99 163
imp 1240 1730
= 99 1
imp 1242 1732
imp 1733 76
imp 1731 1734
imp 1735 76
imp 1736 76
imp 1237 1737
imp 1738 76
imp 1739 76
all 1740
imp 1741 76
* 201 17
s 1743
= 7 1744
imp 1745 76
all 1746
imp 1747 76
* 1 1744
+ 1749 5
= 99 1750
imp 1751 76
all 1752
imp 1753 76
imp 1754 76
imp 1748 1755
imp 1756 76
imp 1757 76
all 1758
= 200 260
imp 1760 76
all 1761
imp 1762 76
imp 1763 76
imp 258 1764
imp 1765 76
imp 1766 76
all 1767
imp 1768 76
all 1769
spec 444 5 725
spec 1770 1 1771
spec 442 99 1772
= 114 163
imp 1422 1774
imp 1424 1499
imp 1776 76
imp 1775 1777
imp 1778 76
imp 1779 76
imp 1419 1780
imp 1781 76
imp 1782 76
all 1783
imp 1784 76
spec 1783 1 725
= 114 325
imp 1787 76
all 1788
imp 1789 76
imp 1790 76
imp 323 1791
imp 1792 76
= 446 260
imp 1794 76
all 1795
imp 1796 76
imp 1797 76
imp 258 1798
imp 1799 76
= 446 360
imp 1801 76
all 1802
imp 1803 76
imp 1804 76
imp 358 1805
imp 1806 76
imp 1101 1807
= 446 374
imp 1809 76
all 1810
imp 1811 76
imp 1812 76
imp 373 1813
imp 1814 76
imp 1103 1815
imp 1816 76
imp 1808 1817
imp 1818 76
imp 1800 1819
imp 1094 1820
all 1821
all 1822
= 147 1113
imp 1824 76
all 1825
imp 1826 76
+ 1118 17
= 114 1828
imp 1829 76
all 1830
imp 1831 76
imp 1832 76
imp 1827 1833
imp 1834 76
imp 1835 76
imp 1823 1836
imp 1837 76
imp 1838 76
imp 1793 1839
imp 1840 76
imp 1841 76
all 1842
imp 1843 76
spec 1235 17 725
* 316 17
s 1846
= 317 1847
imp 1848 76
all 1849
imp 1850 76
* 1 1847
+ 1852 0
= 99 1853
imp 1854 76
all 1855
imp 1856 76
imp 1857 76
imp 1851 1858
imp 1859 76
* 146 114
s 1861
= 7 1862
imp 1863 76
all 1864
imp 1865 76
* 1 1862
+ 1867 5
= 200 1868
imp 1869 76
all 1870
imp 1871 76
imp 1872 76
imp 1866 1873
imp 1874 76
* 352 114
s 1876
= 351 1877
imp 1878 76
all 1879
imp 1880 76
* 1 1877
+ 1882 6
= 200 1883
imp 1884 76
all 1885
imp 1886 76
imp 1887 76
imp 1881 1888
imp 1889 76
imp 507 1890
= 7 1877
imp 1892 76
all 1893
imp 1894 76
+ 1882 5
= 200 1896
imp 1897 76
all 1898
imp 1899 76
imp 1900 76
imp 1895 1901
imp 1902 76
imp 509 1903
imp 1904 76
imp 1891 1905
imp 1906 76
imp 1875 1907
imp 500 1908
all 1909
all 1910
imp 1911 1758
imp 1912 76
imp 1913 76
imp 1860 1914
imp 1915 76
spec 1842 5 725
mp 1860 725 725
= 390 1154
imp 1919 76
all 1920
imp 1921 76
* 221 200
s 1923
= 7 1924
imp 1925 76
all 1926
imp 1927 76
* 1 1924
+ 1929 5
= 446 1930
imp 1931 76
all 1932
imp 1933 76
imp 1934 76
imp 1928 1935
imp 1936 76
imp 1099 553
all 1938
s 221
* 1940 200
s 1941
= 351 1942
imp 1943 76
all 1944
imp 1945 76
* 1 1942
+ 1947 6
= 446 1948
imp 1949 76
all 1950
imp 1951 76
imp 1952 76
imp 1946 1953
imp 1954 76
imp 1939 1955
imp 1939 76
= 7 1942
imp 1958 76
all 1959
imp 1960 76
+ 1947 5
= 446 1962
imp 1963 76
all 1964
imp 1965 76
imp 1966 76
imp 1961 1967
imp 1968 76
imp 1957 1969
imp 1970 76
imp 1956 1971
imp 1972 76
imp 1937 1973
imp 1922 1974
* 146 446
s 1976
= 7 1977
imp 1978 76
all 1979
imp 1980 76
* 1 1977
+ 1982 5
= 337 1983
imp 1984 76
all 1985
imp 1986 76
imp 1987 76
imp 1981 1988
imp 1989 76
* 352 446
s 1991
= 351 1992
imp 1993 76
all 1994
imp 1995 76
* 1 1992
+ 1997 6
= 337 1998
imp 1999 76
all 2000
imp 2001 76
imp 2002 76
imp 1996 2003
imp 2004 76
imp 1200 2005
= 7 1992
imp 2007 76
all 2008
imp 2009 76
+ 1997 5
= 337 2011
imp 2012 76
all 2013
imp 2014 76
imp 2015 76
imp 2010 2016
imp 2017 76
imp 1202 2018
imp 2019 76
imp 2006 2020
imp 2021 76
imp 1990 2022
imp 1354 2023
all 2024
spec 2025 5 725
spec 1975 1 2026
+ 337 1
= 2028 964
imp 2029 76
all 2030
imp 2031 76
= 390 452
imp 2033 76
all 2034
imp 2035 76
+ 452 1
= 2037 5
imp 2038 76
all 2039
imp 2040 76
imp 2041 925
imp 2036 2042
spec 938 446 939
spec 2043 447 2044
mp 500 2045 725
spec 89 446 725
mp 2032 2046 2047
mp 968 2027 2048
mp 1875 2049 725
intro 2050
intro 2051
gen 2052
gen 2053
mp 1911 725 2054
mp 1757 2055 725
intro 2056
mp 1913 1918 2057
intro 2058
mp 1916 1917 2059
intro 2060
mp 1844 1845 2061
intro 2062
mp 1237 725 2063
* 972 17
s 2065
= 351 2066
imp 2067 76
all 2068
imp 2069 76
* 1 2066
+ 2071 6
= 99 2072
imp 2073 76
all 2074
imp 2075 76
imp 2076 76
imp 2070 2077
imp 2078 76
= 199 2066
imp 2080 76
all 2081
imp 2082 76
+ 2071 114
= 99 2084
imp 2085 76
all 2086
imp 2087 76
imp 2088 76
imp 2083 2089
imp 2090 76
* 1162 99
s 2092
= 1535 2093
imp 2094 76
all 2095
imp 2096 76
* 1 2093
+ 2098 200
= 114 2099
imp 2100 76
all 2101
imp 2102 76
imp 2103 76
imp 2097 2104
imp 2105 76
= 7 2093
imp 2107 76
all 2108
imp 2109 76
+ 2098 5
= 114 2111
imp 2112 76
all 2113
imp 2114 76
imp 2115 76
imp 2110 2116
imp 2117 76
imp 2118 1499
imp 2106 2119
* 1358 114
s 2121
= 147 2122
imp 2123 76
all 2124
imp 2125 76
* 1 2122
+ 2127 17
= 200 2128
imp 2129 76
all 2130
imp 2131 76
imp 2132 76
imp 2126 2133
imp 2134 76
= 7 2122
imp 2136 76
all 2137
imp 2138 76
+ 2127 5
= 200 2140
imp 2141 76
all 2142
imp 2143 76
imp 2144 76
imp 2139 2145
imp 2146 76
imp 2147 91
imp 2135 2148
all 2149
= 147 1924
imp 2151 76
all 2152
imp 2153 76
+ 1929 17
= 446 2155
imp 2156 76
all 2157
imp 2158 76
imp 2159 76
imp 2154 2160
imp 2161 76
imp 1937 91
imp 2162 2163
all 2164
all 2165
= 337 289
imp 2167 76
all 2168
imp 2169 76
imp 2170 76
imp 287 2171
imp 2172 76
= 337 301
imp 2174 76
all 2175
imp 2176 76
imp 2177 76
imp 300 2178
imp 2179 76
imp 2180 91
imp 2173 2181
all 2182
all 2183
all 2184
spec 314 17 725
spec 2185 5 2186
spec 2166 198 2187
spec 2150 99 2188
spec 2120 163 2189
mp 2091 2190 725
imp 1240 2079
= 7 2066
imp 2193 76
all 2194
imp 2195 76
+ 2071 5
= 99 2197
imp 2198 76
all 2199
imp 2200 76
imp 2201 76
imp 2196 2202
imp 2203 76
imp 1242 2204
imp 2205 76
imp 2192 2206
= 1535 201
imp 2208 76
all 2209
imp 2210 76
+ 447 1
= 2212 447
imp 2213 76
all 2214
imp 2215 76
* 447 99
s 2217
= 7 2218
imp 2219 76
all 2220
imp 2221 76
* 1 2218
+ 2223 5
= 114 2224
imp 2225 76
all 2226
imp 2227 76
imp 2228 76
imp 2222 2229
imp 2230 76
= 351 2093
imp 2232 76
all 2233
imp 2234 76
+ 2098 6
= 114 2236
imp 2237 76
all 2238
imp 2239 76
imp 2240 76
imp 2235 2241
imp 2242 76
imp 1422 2243
imp 1424 2118
imp 2245 76
imp 2244 2246
imp 2247 76
imp 2231 2248
imp 2216 2249
imp 968 1908
all 2251
spec 2252 114 725
spec 2250 1 2253
spec 79 198 725
mp 2211 2254 2255
mp 1757 2256 725
mp 2192 725 725
intro 2258
intro 2259
mp 2207 2257 2260
intro 2261
dne 2262
mp 1240 2263 725
mp 2079 2191 2264
intro 2265
mp 1731 725 2266
spec 2120 1 2189
mp 2091 2268 725
mp 2205 725 725
intro 2270
intro 2271
mp 2207 2257 2272
intro 2273
dne 2274
mp 1242 2275 725
mp 2204 2269 2276
intro 2277
mp 1733 2267 2278
intro 2279
mp 1736 2064 2280
intro 2281
mp 1739 1786 2282
intro 2283
mp 1785 725 2284
intro 2285
gen 2286
mp 1759 1773 2287
intro 2288
dne 2289
intro 2290
mp 484 725 725
intro 2292
intro 2293
mp 486 725 2294
intro 2295
dne 2296
mp 484 2291 2297
intro 2298
mp 468 725 725
intro 2300
intro 2301
mp 486 725 2302
intro 2303
dne 2304
mp 468 2299 2305
intro 2306
mp 487 725 725
intro 2308
intro 2309
mp 489 725 2310
intro 2311
dne 2312
mp 487 2307 2313
intro 2314
mp 332 725 725
intro 2316
intro 2317
mp 489 725 2318
intro 2319
dne 2320
mp 332 2315 2321
intro 2322
mp 490 2323 725
mp 1742 725 2324
intro 2325
gen 2326
mp 492 725 2327
intro 2328
dne 2329
mp 1729 725 2330
intro 2331
gen 2332
mp 495 725 2333
intro 2334
dne 2335
intro 2336
gen 2337
gen 2338
gen 2339
mp 571 1728 2340
intro 2341
imp 276 76
all 2343
* 283 1
+ 2345 5
= 2346 17
imp 2347 76
all 2348
imp 2349 76
imp 2350 76
imp 300 2351
imp 2352 76
imp 2353 76
all 2354
imp 2355 76
* 163 5
spec 433 2357 725
spec 2356 17 2358
imp 308 76
all 2360
imp 2361 76
spec 2360 1 725
= 2346 200
imp 2364 76
all 2365
imp 2366 76
imp 2367 76
imp 300 2368
imp 2369 76
imp 2370 308
* 146 200
s 2372
= 7 2373
imp 2374 76
all 2375
imp 2376 76
* 2373 1
+ 2378 5
= 2379 446
imp 2380 76
all 2381
imp 2382 76
imp 2383 76
imp 2377 2384
imp 2385 76
* 1 2373
+ 2387 5
= 446 2388
imp 2389 76
all 2390
imp 2391 76
imp 2392 76
imp 2377 2393
imp 2394 76
imp 2386 2395
all 2396
= 269 337
imp 2398 76
all 2399
imp 2400 76
imp 2401 76
imp 258 2402
imp 2403 76
= 337 260
imp 2405 76
all 2406
imp 2407 76
imp 2408 76
imp 258 2409
imp 2410 76
imp 2404 2411
all 2412
all 2413
spec 438 99 725
spec 2414 17 2415
spec 2397 5 2416
spec 2371 1 2417
mp 276 2418 725
mp 267 2363 2419
intro 2420
mp 2362 725 2421
intro 2422
gen 2423
mp 2344 2359 2424
intro 2425
dne 2426
gen 2427
gen 2428
gen 2429
mp 445 2342 2430
intro 2431
mp 258 725 725
intro 2433
intro 2434
mp 275 725 2435
intro 2436
dne 2437
mp 258 725 2438
mp 273 725 725
intro 2440
intro 2441
mp 275 725 2442
intro 2443
dne 2444
spec 291 1 725
= 200 1
* 283 5
+ 2448 17
= 2449 42
= 2345 288
spec 59 254 725
spec 2451 1 2452
refl 269
law 2454
subst 2450 268 259 2453 2455
= 1 2449
subst 2457 269 114 725 2455
subst 2447 269 260 2456 2458
mp 261 2446 2459
intro 2460
mp 293 725 2461
intro 2462
gen 2463
mp 272 2445 2464
intro 2465
dne 2466
mp 264 2439 2467
intro 2468
intro 2469
gen 2470
gen 2471
gen 2472
gen 2473
mp 439 2432 2474
intro 2475
= 239 146
imp 2477 76
all 2478
imp 2479 76
imp 2480 76
imp 238 2481
imp 2482 76
imp 2483 76
all 2484
imp 2485 76
imp 432 2486
all 2487
= 7 146
imp 2489 76
all 2490
imp 2491 76
* 146 1
+ 2493 5
= 2494 0
imp 2495 76
all 2496
imp 2497 76
imp 2498 76
imp 2492 2499
imp 2500 76
imp 2501 76
all 2502
imp 2503 76
ind 432
+ 51 0
= 2506 0
imp 2507 76
all 2508
imp 2509 76
imp 2510 76
imp 421 2511
imp 2512 76
spec 2502 0 725
spec 421 1 725
mp 421 725 2515
* 163 0
+ 2517 0
= 2518 0
spec 2508 0 725
* 6 0
+ 2521 0
= 2522 1
mul0 163
law 2524
add0 2517
law 2526
subst 2523 2517 0 2525 2527
mp 2519 2520 2528
intro 2529
mp 2510 2516 2530
intro 2531
mp 2513 2514 2532
intro 2533
mp 2504 2505 2534
= 7 198
imp 2536 76
all 2537
imp 2538 76
+ 209 5
= 2540 221
imp 2541 76
all 2542
imp 2543 76
imp 2544 76
imp 2539 2545
imp 2546 76
imp 2547 76
all 2548
imp 2549 76
mp 426 725 725
intro 2551
intro 2552
mp 428 725 2553
intro 2554
dne 2555
= 7 201
imp 2557 76
all 2558
imp 2559 76
* 201 1
+ 2561 5
= 2562 198
imp 2563 76
all 2564
imp 2565 76
imp 2566 76
imp 2560 2567
imp 2568 76
imp 2569 76
all 2570
imp 2571 76
= 6 221
imp 2573 76
+ 352 1
= 2575 198
imp 2576 76
all 2577
imp 2578 76
+ 209 146
= 2580 221
imp 2581 76
all 2582
imp 2583 76
imp 2584 76
imp 2579 2585
imp 2586 76
spec 2570 6 725
= 147 198
imp 2589 76
all 2590
imp 2591 76
imp 1644 76
+ 1940 1
= 2594 5
imp 2595 76
all 2596
imp 2597 76
imp 2593 2598
imp 925 2599
spec 185 6 725
spec 2600 221 2601
mp 2592 2602 725
mp 2574 2603 725
mp 2579 725 2604
+ 226 6
= 2606 146
spec 2582 1 725
+ 206 146
= 2609 1
s 239
+ 206 17
s 2612
= 2613 163
refl 2611
law 2615
subst 2614 239 17 725 2616
addS 226 5
law 2618
subst 2610 2611 146 2617 2619
mp 2607 2608 2620
intro 2621
mp 2584 2605 2622
intro 2623
mp 2587 2588 2624
intro 2625
mp 2572 725 2626
intro 2627
= 317 198
imp 2629 76
all 2630
imp 2631 76
+ 209 0
= 2633 221
imp 2634 76
all 2635
imp 2636 76
imp 2637 76
imp 2632 2638
imp 2639 76
spec 2570 0 725
spec 421 99 725
mp 2632 725 2642
* 221 163
+ 2644 0
= 2645 146
spec 2635 163 725
* 198 6
+ 2648 0
= 2649 1
+ 226 221
+ 206 198
= 2652 1
+ 57 1
+ 57 146
= 2654 2655
= 1 198
= 1 146
subst 2658 6 221 725 1655
refl 221
law 2660
subst 2657 221 6 2659 2661
+ 51 6
refl 2663
law 2664
subst 2656 6 221 2662 2665
subst 2653 2606 146 2620 2666
mulS 221 1
law 2668
add0 2644
law 2670
subst 2650 2644 2651 2669 2671
subst 2650 2651 146 2667 2672
mp 2646 2647 2673
intro 2674
mp 2637 2643 2675
intro 2676
mp 2640 2641 2677
intro 2678
mp 2572 725 2679
intro 2680
mp 2574 2628 2681
intro 2682
dne 2683
mp 2572 725 2684
intro 2685
gen 2686
mp 425 2556 2687
intro 2688
dne 2689
intro 2690
mp 238 725 725
intro 2692
intro 2693
mp 428 725 2694
intro 2695
dne 2696
mp 238 2691 2697
mp 2550 725 2698
intro 2699
gen 2700
mp 431 725 2701
intro 2702
dne 2703
intro 2704
gen 2705
mp 2488 2535 2706
gen 2707
mp 434 2476 2708
intro 2709
imp 84 421
spec 153 0 725
spec 2711 1 2712
spec 84 1 725
mp 84 2713 2714
gen 2715
mp 422 2710 2716
intro 2717
= 5 0
= 17 0
= 199 1847
imp 2721 76
all 2722
imp 2723 76
+ 1852 114
= 99 2725
imp 2726 76
all 2727
imp 2728 76
imp 2729 76
imp 2724 2730
imp 2731 76
= 7 1847
imp 2733 76
all 2734
imp 2735 76
+ 1852 5
= 99 2737
imp 2738 76
all 2739
imp 2740 76
imp 2741 76
imp 2736 2742
imp 2743 76
imp 2744 1732
imp 2732 2745
* 316 99
s 2747
= 147 2748
imp 2749 76
all 2750
imp 2751 76
* 1 2748
+ 2753 17
= 114 2754
imp 2755 76
all 2756
imp 2757 76
imp 2758 76
imp 2752 2759
imp 2760 76
= 7 2748
imp 2762 76
all 2763
imp 2764 76
+ 2753 5
= 114 2766
imp 2767 76
all 2768
imp 2769 76
imp 2770 76
imp 2765 2771
imp 2772 76
imp 2773 91
imp 2761 2774
all 2775
= 446 289
imp 2777 76
all 2778
imp 2779 76
imp 2780 76
imp 287 2781
imp 2782 76
= 446 301
imp 2784 76
all 2785
imp 2786 76
imp 2787 76
imp 300 2788
imp 2789 76
imp 2790 91
imp 2783 2791
all 2792
all 2793
all 2794
spec 314 5 725
spec 2795 1 2796
spec 312 0 2797
spec 2776 17 2798
spec 2746 0 2799
mp 402 2800 725
mp 332 2801 725
intro 2802
mp 402 725 725
intro 2804
intro 2805
mp 404 725 2806
intro 2807
dne 2808
mp 402 2803 2809
intro 2810
mp 389 725 725
intro 2812
intro 2813
mp 404 725 2814
intro 2815
dne 2816
mp 389 2811 2817
intro 2818
mp 405 725 725
intro 2820
intro 2821
mp 407 725 2822
intro 2823
dne 2824
mp 405 2819 2825
intro 2826
mp 407 725 2318
intro 2828
dne 2829
mp 332 2827 2830
intro 2831
mp 408 2832 725
mp 2720 725 2833
intro 2834
gen 2835
mp 410 725 2836
intro 2837
dne 2838
mp 2719 725 2839
intro 2840
gen 2841
mp 413 725 2842
intro 2843
dne 2844
intro 2845
gen 2846
gen 2847
mp 417 2718 2848
intro 2849
+ 2345 17
= 2851 200
imp 2852 76
all 2853
imp 2854 76
imp 2855 76
imp 287 2856
imp 2857 76
* 198 200
s 2859
= 390 2860
imp 2861 76
all 2862
imp 2863 76
* 2860 1
+ 2865 99
= 2866 446
imp 2867 76
all 2868
imp 2869 76
imp 2870 76
imp 2864 2871
imp 2872 76
= 7 2860
imp 2874 76
all 2875
imp 2876 76
+ 2865 5
= 2878 446
imp 2879 76
all 2880
imp 2881 76
imp 2882 76
imp 2877 2883
imp 2884 76
imp 2885 1060
imp 2873 2886
* 201 446
s 2888
= 147 2889
imp 2890 76
all 2891
imp 2892 76
* 2889 1
+ 2894 17
= 2895 337
imp 2896 76
all 2897
imp 2898 76
imp 2899 76
imp 2893 2900
imp 2901 76
= 7 2889
imp 2903 76
all 2904
imp 2905 76
+ 2894 5
= 2907 337
imp 2908 76
all 2909
imp 2910 76
imp 2911 76
imp 2906 2912
imp 2913 76
imp 2914 91
imp 2902 2915
all 2916
= 227 452
imp 2918 76
all 2919
imp 2920 76
imp 2921 76
imp 225 2922
imp 2923 76
= 239 452
imp 2925 76
all 2926
imp 2927 76
imp 2928 76
imp 238 2929
imp 2930 76
imp 2931 91
imp 2924 2932
all 2933
all 2934
spec 251 114 725
spec 2935 253 2936
spec 2917 5 2937
spec 2887 1 2938
* 1 2860
+ 2940 5
= 446 2941
imp 2942 76
all 2943
imp 2944 76
imp 2945 76
imp 2877 2946
imp 2947 76
imp 2948 2885
* 1977 1
+ 2950 5
= 2951 337
imp 2952 76
all 2953
imp 2954 76
imp 2955 76
imp 1981 2956
imp 2957 76
imp 1990 2958
all 2959
= 452 260
imp 2961 76
all 2962
imp 2963 76
imp 2964 76
imp 258 2965
imp 2966 76
= 269 452
imp 2968 76
all 2969
imp 2970 76
imp 2971 76
imp 258 2972
imp 2973 76
imp 2967 2974
all 2975
all 2976
spec 280 114 725
spec 2977 99 2978
spec 2960 17 2979
spec 2949 5 2980
mp 296 2981 725
mp 2858 2939 2982
spec 2949 1 2980
mp 308 2984 725
mp 2370 2983 2985
intro 2986
intro 2987
gen 2988
gen 2989
gen 2990
gen 2991
gen 2992
mp 315 2850 2993
intro 2994
mp 266 725 2435
intro 2996
dne 2997
mp 258 725 2998
mp 264 725 725
intro 3000
intro 3001
mp 266 725 3002
intro 3003
dne 3004
spec 2853 1 725
= 2449 1
= 1 200
refl 114
law 3009
subst 3008 114 260 725 3010
subst 3007 260 114 3011 2456
mp 270 3006 3012
intro 3013
mp 2855 725 3014
intro 3015
gen 3016
mp 263 3005 3017
intro 3018
dne 3019
mp 273 2999 3020
intro 3021
intro 3022
gen 3023
gen 3024
gen 3025
gen 3026
mp 281 2995 3027
intro 3028
imp 211 76
all 3030
= 207 2612
+ 1 114
+ 1 99
= 3033 3034
= 114 99
imp 3035 3036
+ 1 200
= 3038 13
= 200 5
imp 3039 3040
all 3041
spec 46 99 725
spec 3042 17 3043
spec 3037 206 3044
+ 1743 114
= 3046 1
= 446 1
+ 2561 99
+ 1743 99
= 3049 3050
= 1 17
= 8 99
imp 3053 76
all 3054
imp 3055 76
imp 3056 1060
imp 108 3057
spec 189 5 725
spec 3058 1 3059
= 390 201
imp 3061 76
all 3062
imp 3063 76
= 199 447
imp 3065 76
all 3066
imp 3067 76
+ 518 99
= 3069 446
+ 2561 114
= 3071 446
imp 3072 174
imp 3070 3073
imp 3068 3074
= 1535 964
imp 3076 76
all 3077
imp 3078 76
+ 1112 114
= 3080 337
* 447 1
+ 3082 200
= 3083 337
imp 3084 174
imp 3081 3085
imp 3079 3086
all 3087
= 2212 1154
imp 3089 76
all 3090
imp 3091 76
+ 1211 200
= 3093 452
* 964 1
+ 3095 17
= 3096 452
imp 3097 174
imp 3094 3098
imp 3092 3099
all 3100
all 3101
= 199 1350
imp 3103 76
all 3104
imp 3105 76
+ 1393 99
= 3107 501
* 1154 1
+ 3109 17
= 3110 501
imp 3111 174
imp 3108 3112
imp 3106 3113
all 3114
all 3115
all 3116
= 207 1095
= 210 1095
imp 3119 174
imp 3118 3120
imp 205 3121
all 3122
all 3123
all 3124
all 3125
spec 219 200 725
spec 3126 114 3127
spec 3117 17 3128
spec 3102 99 3129
spec 3088 1 3130
spec 3075 5 3131
mp 3064 3132 725
mp 211 3133 725
mp 208 3134 725
mp 95 3060 3135
= 1535 447
imp 3137 76
all 3138
imp 3139 76
= 3046 446
= 3049 446
imp 3142 3056
imp 3141 3143
imp 3140 3144
= 2212 964
imp 3146 76
all 3147
imp 3148 76
+ 1112 200
= 3150 337
+ 3082 114
= 3152 337
imp 3153 174
imp 3151 3154
imp 3149 3155
all 3156
+ 964 1
= 3158 1154
imp 3159 76
all 3160
imp 3161 76
+ 1211 446
= 3163 452
imp 3164 3098
imp 3162 3165
all 3166
all 3167
spec 3117 99 3128
spec 3168 17 3169
spec 3157 5 3170
spec 3145 1 3171
mp 205 3172 725
mp 208 3173 725
mp 211 3174 725
mp 174 3136 3175
refl 5
law 3177
subst 3052 5 1 3176 3178
subst 1061 1 5 3179 1081
refl 2612
law 3181
subst 3051 5 1 3180 3182
= 1 3069
refl 210
law 3185
subst 3184 210 200 725 3186
subst 3048 210 2612 3183 3187
subst 3047 200 2612 3188 725
mp 3032 3045 3189
mp 1498 725 3190
intro 3191
gen 3192
mp 3031 725 3193
intro 3194
dne 3195
mp 37 725 3196
intro 3197
gen 3198
mp 230 725 3199
intro 3200
dne 3201
intro 3202
mp 243 725 725
intro 3204
intro 3205
mp 245 725 3206
intro 3207
dne 3208
mp 243 3203 3209
intro 3210
mp 245 725 2694
intro 3212
dne 3213
mp 238 3211 3214
intro 3215
mp 246 3216 725
intro 3217
mp 231 725 725
intro 3219
intro 3220
mp 233 725 3221
intro 3222
dne 3223
mp 231 3218 3224
intro 3225
mp 225 725 725
intro 3227
intro 3228
mp 233 725 3229
intro 3230
dne 3231
mp 225 3226 3232
intro 3233
mp 234 3234 725
intro 3235
intro 3236
gen 3237
gen 3238
gen 3239
gen 3240
mp 252 3029 3241
intro 3242
s 3046
+ 3244 1
= 3245 3046
imp 3246 76
all 3247
imp 3248 76
spec 159 207 725
+ 3069 1
= 3251 3046
imp 3252 76
all 3253
imp 3254 76
= 3245 3069
imp 3256 76
all 3257
imp 3258 76
+ 2217 200
s 3260
+ 3261 1
* 447 17
+ 3263 114
= 3262 3264
imp 3265 76
all 3266
imp 3267 76
+ 3264 1
= 3269 5
imp 3270 76
all 3271
imp 3272 76
= 3262 5
imp 3274 76
all 3275
imp 3276 76
imp 3273 3277
imp 3268 3278
* 964 114
+ 3280 446
s 3281
+ 3282 1
= 3283 17
imp 3284 76
all 3285
imp 3286 76
= 3283 5
imp 3288 76
all 3289
imp 3290 76
imp 95 3291
imp 3287 3292
all 3293
s 207
spec 112 3295 725
spec 3294 210 3296
spec 3279 207 3297
+ 1743 201
+ 3299 1
= 3300 3069
imp 3301 76
all 3302
imp 3303 76
= 3245 3299
imp 3305 76
all 3306
imp 3307 76
+ 2217 447
= 3262 3309
imp 3310 76
all 3311
imp 3312 76
+ 3309 1
= 3314 5
imp 3315 76
all 3316
imp 3317 76
imp 3318 3277
imp 3313 3319
spec 3294 2652 3296
spec 3320 210 3321
+ 1743 198
+ 3323 1
= 3324 3299
imp 3325 76
all 3326
imp 3327 76
= 3245 3323
imp 3329 76
all 3330
imp 3331 76
+ 2217 201
= 3262 3333
imp 3334 76
all 3335
imp 3336 76
+ 3333 1
= 3338 5
imp 3339 76
all 3340
imp 3341 76
imp 3342 3277
imp 3337 3343
+ 206 221
spec 3294 3345 3296
spec 3344 2652 3346
= 3295 3345
= 3244 1
imp 3349 3277
spec 97 3295 725
spec 3350 3345 3351
= 1 3323
addS 206 99
law 3354
refl 3345
law 3356
subst 3353 3345 3295 3355 3357
mp 3348 3352 3358
mp 3332 3347 3359
+ 1743 1
= 3361 1743
imp 3362 76
all 3363
imp 3364 76
+ 2217 1
= 3366 2217
imp 3367 76
all 3368
imp 3369 76
= 1535 5
imp 3371 76
all 3372
imp 3373 76
+ 2217 5
= 3338 3375
imp 3376 76
all 3377
imp 3378 76
imp 3374 3379
imp 3370 3380
+ 3280 1
= 3382 3280
imp 3383 76
all 3384
imp 3385 76
+ 3280 17
+ 3387 1
+ 3280 5
= 3388 3389
imp 3390 76
all 3391
imp 3392 76
imp 95 3393
imp 3386 3394
all 3395
* 1154 200
+ 3397 1
= 3398 99
imp 3399 76
all 3400
imp 3401 76
+ 3397 17
+ 3403 1
= 3404 122
imp 3405 76
all 3406
imp 3407 76
imp 95 3408
imp 3402 3409
all 3410
all 3411
spec 131 206 725
spec 3412 206 3413
spec 3396 221 3414
spec 3381 198 3415
spec 79 206 725
mp 3365 3416 3417
mp 205 3418 725
mp 3328 3360 3419
mp 3308 3322 3420
+ 518 1
= 3422 3069
imp 3423 76
all 3424
imp 3425 76
= 3300 518
imp 3427 76
all 3428
imp 3429 76
= 3314 3263
imp 3431 76
all 3432
imp 3433 76
+ 3263 1
= 3435 5
imp 3436 76
all 3437
imp 3438 76
imp 3439 3318
imp 3434 3440
+ 3280 964
+ 3442 1
= 3443 17
imp 3444 76
all 3445
imp 3446 76
= 3443 5
imp 3448 76
all 3449
imp 3450 76
imp 95 3451
imp 3447 3452
all 3453
spec 112 2652 725
spec 3454 209 3455
spec 3441 210 3456
* 201 146
+ 3458 1
= 3459 518
imp 3460 76
all 3461
imp 3462 76
= 3300 3458
imp 3464 76
all 3465
imp 3466 76
* 447 221
= 3314 3468
imp 3469 76
all 3470
imp 3471 76
+ 3468 1
= 3473 5
imp 3474 76
all 3475
imp 3476 76
imp 3477 3318
imp 3472 3478
spec 3454 2648 3455
spec 3479 209 3480
= 2652 2648
= 3299 1
imp 3483 3318
spec 97 2652 725
spec 3484 2648 3485
= 1 3458
mulS 198 5
law 3488
refl 2648
law 3490
subst 3487 2648 2652 3489 3491
mp 3482 3486 3492
mp 3467 3481 3493
= 3473 1112
imp 3495 76
all 3496
imp 3497 76
imp 925 3498
imp 2216 3499
= 3158 964
imp 3501 76
all 3502
imp 3503 76
* 964 17
+ 3505 1
= 3506 1211
imp 3507 76
all 3508
imp 3509 76
imp 95 3510
imp 3504 3511
all 3512
+ 1154 1
= 3514 99
imp 3515 76
all 3516
imp 3517 76
* 1154 17
+ 3519 1
= 3520 135
imp 3521 76
all 3522
imp 3523 76
imp 95 3524
imp 3518 3525
all 3526
all 3527
spec 144 198 725
spec 3528 198 3529
spec 3513 6 3530
spec 3500 1 3531
mp 2211 3532 2255
mp 182 3533 725
mp 3463 3494 3534
mp 3430 3457 3535
= 210 210
spec 3424 17 725
mp 3537 3538 3186
intro 3539
mp 3426 3536 3540
mp 3304 3421 3541
mp 3259 3298 3542
= 210 207
= 3069 1
imp 3545 3273
spec 97 210 725
spec 3546 207 3547
= 1 3046
refl 207
law 3550
subst 3549 207 200 725 3551
subst 3545 200 207 3552 725
mp 3544 3548 3553
mp 3255 3543 3554
mp 3249 3250 3555
intro 3556
imp 174 76
spec 196 1 725
spec 195 5 3559
mp 3558 3560 725
mp 182 3557 3561
intro 3562
dne 3563
intro 3564
intro 3565
intro 3566
gen 3567
gen 3568
gen 3569
gen 3570
gen 3571
gen 3572
mp 220 3243 3573
intro 3574
imp 1061 76
spec 185 1 725
spec 184 5 3577
imp 108 76
imp 3579 3056
spec 176 5 725
spec 3580 1 3581
mp 170 3582 725
mp 174 3578 3583
imp 1060 108
spec 97 5 725
spec 3585 1 3586
subst 1061 1 5 725 1081
mp 91 3587 3588
mp 95 725 3589
intro 3590
mp 3576 3584 3591
intro 3592
gen 3593
gen 3594
mp 197 3575 3595
intro 3596
= 390 17
imp 3598 76
all 3599
imp 3600 76
imp 95 925
imp 3601 3602
spec 938 1 939
spec 3603 5 3604
imp 1060 76
imp 3606 925
imp 108 3607
spec 185 5 725
spec 3608 1 3609
mp 95 3610 725
mp 178 3611 725
mp 182 3605 3612
mp 174 3613 725
mp 912 913 3614
intro 3615
dne 3616
intro 3617
intro 3618
gen 3619
gen 3620
mp 190 3597 3621
intro 3622
spec 168 1 725
mp 162 3624 725
= 199 99
imp 3626 76
all 3627
imp 3628 76
spec 3627 1 725
+ 198 5
= 3631 1
= 1 120
refl 122
law 3634
subst 3633 122 17 725 3635
subst 1500 17 122 3636 1509
= 3631 115
subst 3052 5 163 725 3178
+ 316 3034
+ 99 163
+ 114 6
= 1 3642
= 3642 1
+ 99 317
+ 316 5
+ 114 3646
= 3647 1
+ 316 100
+ 114 5
+ 316 3650
= 3651 317
= 115 3033
spec 15 99 725
spec 3653 1 3654
refl 3649
law 3656
subst 3652 100 3034 3655 3657
+ 114 317
+ 316 115
= 3659 3660
+ 200 8
+ 200 1
+ 5 3663
= 3662 3664
all 3665
spec 34 99 725
spec 3666 316 3667
spec 3661 1 3668
subst 3648 3649 3640 3658 3669
= 3642 115
= 6 1
+ 1 316
spec 15 1 725
spec 14 316 3674
+ 5 316
= 1 3676
= 3676 1
s 889
+ 5 0
s 3680
= 3681 163
add0 1
law 3683
refl 3679
law 3685
subst 3682 889 1 3684 3686
addS 1 0
law 3688
subst 3678 3679 163 3687 3689
refl 3673
law 3691
subst 3677 3673 163 3690 3692
subst 3672 3673 317 3675 3693
refl 3641
law 3695
subst 3671 163 317 3694 3696
subst 3644 3645 3640 3670 3697
subst 3643 3641 3640 3698 3696
+ 316 99
+ 3700 1
+ 316 114
+ 3702 5
= 3703 1
+ 3702 1
= 3705 3660
+ 3646 1
+ 316 8
= 3707 3708
all 3709
spec 23 316 725
spec 3710 99 3711
spec 3706 1 3712
subst 3704 3649 3640 3658 3713
= 3631 13
= 198 1
+ 99 316
spec 3653 316 3654
+ 114 316
= 1 3719
= 3719 1
+ 99 0
s 3722
+ 114 0
s 3724
= 3725 163
add0 99
law 3727
refl 3723
law 3729
subst 3726 3722 99 3728 3730
addS 99 0
law 3732
subst 3721 3723 221 3731 3733
refl 3717
law 3735
subst 3720 3717 221 3734 3736
subst 3716 3717 3700 3718 3737
refl 390
law 3739
subst 3715 221 3700 3738 3740
subst 3632 3701 3640 3714 3741
subst 3632 3640 3641 3699 3742
subst 3638 163 5 3639 3743
subst 3632 122 17 3637 3744
mp 3598 3630 3745
intro 3746
mp 3629 725 3747
intro 3748
gen 3749
mp 166 3625 3750
intro 3751
dne 3752
mp 3601 725 3753
intro 3754
= 99 100
subst 1061 1 0 725 1081
= 1 3722
+ 17 0
add0 17
law 3760
refl 3759
law 3762
subst 3758 3759 17 3761 3763
subst 3756 0 1 3757 3764
subst 1732 25 5 725 3765
mp 37 725 3766
intro 3767
dne 3768
mp 3601 725 3769
intro 3770
mp 162 3755 3771
intro 3772
dne 3773
mp 3601 725 3774
intro 3775
gen 3776
mp 94 725 3777
intro 3778
dne 3779
intro 3780
intro 3781
gen 3782
gen 3783
mp 186 3623 3784
intro 3785
imp 182 76
= 8 146
imp 3788 76
all 3789
imp 3790 76
imp 3787 3791
all 3792
imp 176 3793
all 3794
imp 84 76
= 8 0
imp 3797 76
all 3798
imp 3799 76
imp 3796 3800
all 3801
ind 176
mp 84 725 2714
intro 3804
dne 3805
intro 3806
gen 3807
mp 3802 3803 3808
= 25 221
imp 3810 76
all 3811
imp 3812 76
= 8 198
imp 3814 76
all 3815
imp 3816 76
spec 153 1 725
spec 152 17 3818
= 115 5
imp 3820 76
all 3821
imp 3822 76
imp 3823 76
= 8 114
imp 3825 76
all 3826
imp 3827 76
imp 3824 3828
spec 3829 1 725
= 199 6
imp 3831 76
all 3832
imp 3833 76
imp 3823 3834
spec 153 17 725
spec 3835 1 3836
mp 108 3837 725
subst 935 163 5 3639 3838
mp 3601 725 3839
intro 3840
mp 3579 3830 3841
mp 3056 3819 3842
subst 3817 163 5 3639 3843
mp 3813 725 3844
intro 3845
gen 3846
mp 166 3625 3847
intro 3848
dne 3849
mp 3791 725 3850
intro 3851
= 8 221
imp 3853 76
all 3854
imp 3855 76
spec 84 6 725
subst 3856 0 1 3757 3857
mp 3791 725 3858
intro 3859
mp 162 3852 3860
intro 3861
dne 3862
intro 3863
gen 3864
intro 3865
gen 3866
mp 3795 3809 3867
mp 177 3786 3868
intro 3869
= 163 0
imp 3871 76
= 6 163
imp 3873 76
all 3874
imp 3875 76
imp 3872 3876
imp 168 3877
all 3878
= 0 0
imp 3880 76
= 0 163
imp 3882 76
all 3883
imp 3884 76
imp 3881 3885
ind 168
refl 0
law 3888
mp 3880 725 3889
intro 3890
dne 3891
intro 3892
mp 3886 3887 3893
= 163 163
spec 3874 1 725
refl 163
law 3897
mp 3895 3896 3898
intro 3899
intro 3900
intro 3901
gen 3902
mp 3879 3894 3903
mp 169 3870 3904
intro 3905
nz 1
law 3907
+ 5 163
= 3909 3680
+ 1 6
= 3911 889
= 6 0
imp 3912 3913
+ 1 146
= 3915 13
= 146 5
imp 3916 3917
all 3918
spec 46 163 725
spec 3919 0 3920
spec 3914 5 3921
+ 17 6
= 3923 1
+ 146 5
= 3925 1
= 1 3759
add0 5
law 3928
refl 3680
law 3930
subst 3927 3680 5 3929 3931
subst 3926 5 3680 3932 725
+ 316 13
= 1 3925
+ 316 17
+ 3936 5
= 3937 1
+ 316 18
= 3939 317
= 25 42
spec 15 5 725
spec 3941 1 3942
refl 3708
law 3944
subst 3940 8 13 3943 3945
+ 3936 1
+ 316 25
= 3947 3948
spec 3710 5 3711
spec 3949 1 3950
subst 3938 3708 3934 3946 3951
= 3925 13
spec 3941 316 3942
+ 17 316
= 1 3955
= 3955 1
s 3759
= 3958 163
refl 3681
law 3960
subst 3959 3680 5 3929 3961
addS 5 0
law 3963
subst 3957 3681 6 3962 3964
refl 3676
law 3966
subst 3956 3676 6 3965 3967
subst 1644 3676 3646 3954 3968
refl 7
law 3970
subst 3953 6 3646 3969 3971
subst 3926 3707 3934 3952 3972
subst 3935 7 3934 3973 3971
+ 5 317
+ 17 3646
= 3976 1
+ 17 317
= 3978 3948
+ 99 8
+ 5 100
= 3980 3981
all 3982
spec 34 5 725
spec 3983 316 3984
spec 3979 1 3985
subst 3977 3708 3934 3946 3986
= 3923 25
refl 3909
law 3989
subst 3988 163 317 3694 3990
subst 3924 3975 3934 3987 3991
subst 3924 3934 7 3974 3992
subst 3924 7 3680 3933 3993
mp 3910 3922 3994
mp 3871 3908 3995
mp 76 725 3996
intro 3997
gen 3998
mp 157 725 3999
intro 4000
dne 4001
intro 4002
gen 4003
mp 160 3906 4004
intro 4005
= 390 146
imp 4007 76
all 4008
imp 4009 76
spec 4008 1 725
+ 221 5
= 4012 163
= 1 122
refl 25
law 4015
subst 4014 25 5 725 4016
subst 3052 5 25 4017 3178
= 4012 1
+ 316 42
s 25
s 122
= 1 4022
= 4022 1
+ 42 316
+ 5 99
+ 4026 316
= 4027 1
+ 1 3936
= 3975 3708
spec 34 1 725
spec 33 316 4031
spec 4030 17 4032
+ 1 3955
+ 5 3717
= 4035 8
= 100 3034
spec 15 17 725
spec 4037 316 4038
refl 4034
law 4040
subst 4036 3955 3936 4039 4041
+ 4026 1
= 4043 3981
spec 23 1 725
spec 22 17 4045
spec 4044 316 4046
subst 4028 4034 4029 4042 4047
subst 4028 4029 4020 4033 4048
s 42
= 1 4027
+ 42 0
s 4052
+ 4026 0
s 4054
= 4055 163
add0 42
law 4057
refl 4053
law 4059
subst 4056 4052 42 4058 4060
addS 42 0
law 4062
subst 4028 4053 4050 4061 4063
refl 4025
law 4065
subst 4051 4025 4050 4064 4066
= 4022 163
spec 4037 1 4038
refl 4021
law 4070
subst 4068 25 42 4069 4071
subst 4024 4050 4025 4067 4072
subst 4024 4025 4020 4049 4073
subst 4023 4021 4020 4074 4071
+ 3700 5
= 4076 1
+ 316 122
= 4078 317
refl 3948
law 4080
subst 4079 25 42 4069 4081
= 3701 3649
spec 3710 17 3711
spec 4083 1 4084
subst 4077 3948 4020 4082 4085
= 4012 13
= 221 1
= 1 3717
= 3717 1
= 3723 163
refl 3958
law 4092
subst 4091 3759 17 3761 4093
addS 17 0
law 4095
subst 4090 3958 146 4094 4096
refl 3955
law 4098
subst 4089 3955 146 4097 4099
subst 4088 3955 3936 4039 4100
refl 147
law 4102
subst 4087 146 3936 4101 4103
subst 4019 3947 4020 4086 4104
subst 4019 4020 4021 4075 4105
subst 4013 25 5 4018 4106
mp 148 4011 4107
intro 4108
mp 4010 725 4109
intro 4110
gen 4111
mp 94 725 4112
intro 4113
dne 4114
intro 4115
gen 4116
gen 4117
mp 154 4006 4118
intro 4119
* 200 99
+ 4121 1
= 4122 133
imp 4123 76
all 4124
imp 4125 76
* 446 114
+ 4127 1
= 4128 4121
imp 4129 76
all 4130
imp 4131 76
* 5 99
* 114 1
+ 4133 4134
+ 4121 4135
= 4136 133
spec 4130 4135 725
* 17 114
+ 4139 57
+ 4127 4140
* 1 99
= 4141 4142
+ 200 5
+ 446 17
= 1 4145
refl 4144
law 4147
subst 4146 4144 114 725 4148
subst 3008 114 4144 4149 3010
* 4145 5
+ 4139 4151
+ 4127 4152
* 4145 1
= 4153 4154
= 1 3650
refl 100
law 4157
subst 4156 100 17 725 4158
subst 1500 17 100 4159 1509
= 4153 1
* 1 200
* 99 200
+ 4133 4163
+ 4162 4164
+ 57 4165
* 4144 100
* 4145 3650
= 1 4168
= 4168 1
+ 5 200
* 4171 3034
+ 17 446
+ 5 114
* 4173 4174
= 4175 1
+ 57 4133
+ 4162 4163
+ 4177 4178
* 5 17
+ 4180 4139
* 5 446
* 114 446
+ 4182 4183
+ 4181 4184
= 4185 1
+ 4133 4178
+ 57 4187
+ 4139 4184
+ 4180 4189
+ 4180 1
= 4190 4191
+ 4182 1
+ 4139 4193
+ 4139 1
+ 4182 4195
= 4194 4196
+ 4163 8
+ 4163 1
+ 5 4199
= 4198 4200
all 4201
spec 34 4133 725
spec 4202 4162 4203
spec 4197 4163 4204
refl 4188
law 4206
subst 4192 4187 4165 4205 4207
+ 4181 1
+ 4180 4195
= 4209 4210
* 17 99
+ 4212 5
+ 4213 1
+ 4212 8
= 4214 4215
all 4216
spec 23 57 725
spec 4217 4133 4218
spec 4211 4178 4219
subst 4186 4188 4166 4208 4220
* 5 3034
* 200 3034
+ 4222 4223
* 17 4174
* 446 4174
+ 4225 4226
= 4227 1
+ 4177 4223
+ 4181 4226
= 4230 4209
= 4226 1
* 200 1
+ 4233 4121
* 446 5
+ 4235 4127
= 4236 1
+ 4162 4121
+ 4182 4127
= 4239 4193
* 446 1
* 1 446
= 4241 4242
spec 59 200 725
spec 4243 99 4244
refl 4238
law 4246
subst 4240 4121 4163 4245 4247
+ 1 4127
= 4236 4249
spec 4243 1 4244
refl 4234
law 4252
subst 4250 4233 4162 4251 4253
subst 4237 4238 4178 4248 4254
* 446 8
+ 4235 4241
= 4256 4257
* 337 8
* 337 5
* 337 1
+ 4260 4261
= 4259 4262
all 4263
spec 67 200 725
spec 4264 1 4265
spec 4258 99 4266
subst 4232 4234 4178 4255 4267
refl 4229
law 4269
subst 4231 4223 4178 4268 4270
+ 1 4226
= 4227 4272
= 4225 1
+ 52 4133
+ 62 4139
+ 1 4139
= 4276 4277
* 1 17
= 63 4279
spec 59 5 725
spec 4280 1 4281
refl 4275
law 4283
subst 4278 52 57 4282 4284
* 99 8
* 99 1
+ 135 4287
= 4286 4288
all 4289
spec 67 5 725
spec 4290 1 4291
spec 65 99 4292
subst 4274 4275 4177 4285 4293
refl 4224
law 4295
subst 4273 4222 4177 4294 4296
subst 4228 4229 4179 4271 4297
* 4173 1
+ 63 4241
= 4299 4300
* 122 1
+ 4287 52
= 4302 4303
all 4304
spec 73 5 725
spec 4305 200 4306
spec 4301 3034 4307
subst 4176 4224 4179 4298 4308
subst 4176 4179 4166 4221 4309
* 4171 100
* 4173 3650
= 4312 4299
refl 4311
law 4314
subst 4313 100 3034 3655 4315
* 1 3650
= 4168 4317
+ 446 1
+ 1 446
= 4319 4320
spec 15 200 725
spec 4321 5 4322
refl 4167
law 4324
subst 4318 4144 4171 4323 4325
subst 4170 4311 4172 4316 4326
subst 4170 4172 4166 4310 4327
subst 4169 4167 4166 4328 4325
+ 4162 4133
+ 57 4330
+ 4163 4331
+ 4182 4139
+ 4180 4333
+ 4183 4334
= 4335 1
+ 4163 4330
+ 57 4337
+ 4183 4333
+ 4180 4339
= 4340 4191
= 4339 1
+ 4163 4133
+ 4162 4343
+ 4183 4139
+ 4182 4345
= 4346 4193
+ 4183 1
+ 1 4183
= 4348 4349
spec 15 4163 725
spec 4350 4133 4351
refl 4344
law 4353
subst 4347 4343 4164 4352 4354
+ 4183 4193
+ 4182 4348
= 4356 4357
* 200 337
+ 4359 8
+ 4359 1
+ 5 4361
= 4360 4362
all 4363
spec 34 4163 725
spec 4364 4162 4365
spec 4358 4133 4366
subst 4342 4344 4165 4355 4367
refl 4338
law 4369
subst 4341 4337 4165 4368 4370
+ 4183 4191
+ 4180 4348
= 4372 4373
spec 4364 57 4365
spec 4374 4330 4375
subst 4336 4338 4166 4371 4376
* 4144 1
+ 4133 4378
+ 4163 4379
+ 4183 4152
= 4381 4348
= 4152 1
+ 57 4162
+ 4133 4384
+ 4180 4182
+ 4139 4386
= 4387 1
+ 4133 4162
+ 57 4389
+ 4139 4182
+ 4180 4391
= 4392 4191
= 4195 4277
spec 15 4133 725
spec 4394 4162 4395
refl 4390
law 4397
subst 4393 4389 4330 4396 4398
+ 4139 4191
= 4400 4210
spec 4202 57 4203
spec 4401 4162 4402
subst 4388 4390 4331 4399 4403
= 4152 4195
= 4151 1
* 4171 1
* 4173 5
= 4408 1
+ 52 4233
+ 62 4235
= 4411 1
+ 57 4233
+ 4180 4235
= 4414 4191
refl 4413
law 4416
subst 4415 4233 4162 4251 4417
+ 1 4235
= 4411 4419
refl 4410
law 4421
subst 4420 52 57 4282 4422
subst 4412 4413 4384 4418 4423
spec 4301 1 4307
subst 4409 4410 4384 4424 4425
= 4151 57
refl 4378
law 4428
subst 4427 4144 4171 4323 4429
subst 4406 4407 4384 4426 4430
refl 4379
law 4432
subst 4405 4378 4384 4431 4433
subst 4383 4385 4331 4404 4434
refl 4380
law 4436
subst 4382 4379 4331 4435 4437
+ 1 4152
= 4153 4439
+ 4121 4379
refl 4441
law 4442
subst 4440 4121 4163 4245 4443
subst 4161 4380 4332 4438 4444
subst 4161 4332 4166 4377 4445
subst 4161 4166 4167 4329 4446
subst 4155 100 17 4160 4447
subst 4143 4144 114 4150 4448
mp 4137 4138 4449
intro 4450
mp 4132 725 4451
intro 4452
gen 4453
mp 103 725 4454
intro 4455
dne 4456
mp 4126 725 4457
intro 4458
gen 4459
mp 118 725 4460
intro 4461
dne 4462
intro 4463
intro 4464
gen 4465
gen 4466
gen 4467
gen 4468
mp 145 4120 4469
intro 4470
+ 200 99
+ 4472 1
= 4473 120
imp 4474 76
all 4475
imp 4476 76
+ 446 114
+ 4478 1
= 4479 4472
imp 4480 76
all 4481
imp 4482 76
+ 4472 8
= 4484 120
spec 4481 8 725
+ 4478 18
= 4487 3034
+ 4145 1
= 4487 4489
= 4487 1
+ 99 200
+ 5 4492
+ 1 4493
+ 4144 100
+ 4145 3650
= 1 4496
= 4496 1
+ 4171 3034
+ 4173 4174
= 4500 1
+ 1 4492
+ 5 4502
spec 3983 1 3984
spec 32 4492 4504
+ 200 3034
+ 5 4506
+ 446 4174
+ 17 4508
= 4509 25
= 4508 1
+ 1 4472
+ 5 4478
= 4513 8
spec 4321 99 4322
refl 4512
law 4516
subst 4514 4472 4492 4515 4517
+ 446 8
+ 5 4319
= 4519 4520
+ 337 8
+ 5 2028
= 4522 4523
all 4524
spec 34 200 725
spec 4525 1 4526
spec 4521 99 4527
subst 4511 4512 4502 4518 4528
refl 4507
law 4530
subst 4510 4506 4502 4529 4531
+ 4173 1
+ 17 4319
= 4533 4534
+ 122 1
= 4536 3980
all 4537
spec 23 5 725
spec 4538 200 4539
spec 4535 3034 4540
subst 4501 4507 4503 4532 4541
subst 4501 4503 4494 4505 4542
+ 4171 100
+ 4173 3650
= 4545 4533
refl 4544
law 4547
subst 4546 100 3034 3655 4548
+ 1 3650
= 4496 4550
refl 4495
law 4552
subst 4551 4144 4171 4323 4553
subst 4498 4544 4499 4549 4554
subst 4498 4499 4494 4543 4555
subst 4497 4495 4494 4556 4553
+ 4492 13
+ 114 446
+ 5 17
+ 4559 4560
= 4561 1
+ 1 4171
+ 99 4563
+ 5 4173
+ 114 4565
= 4566 1
+ 99 4171
+ 1 4568
+ 114 4173
+ 5 4570
= 4571 8
+ 114 25
+ 17 115
= 4573 4574
spec 3666 5 3667
spec 4575 200 4576
refl 4569
law 4578
subst 4572 4568 4493 4577 4579
+ 114 8
+ 5 115
= 4581 4582
spec 3666 1 3667
spec 4583 4171 4584
subst 4567 4569 4494 4580 4585
+ 200 13
+ 99 4587
+ 446 4560
+ 114 4589
= 4590 115
= 4589 1
+ 1 4144
+ 5 4145
= 4594 8
refl 4593
law 4596
subst 4595 4144 4171 4323 4597
spec 4521 5 4527
subst 4592 4593 4563 4598 4599
refl 4588
law 4601
subst 4591 4587 4563 4600 4602
+ 4559 1
+ 114 4319
= 4604 4605
+ 4144 1
= 4607 3662
all 4608
spec 23 99 725
spec 4609 200 4610
spec 4606 13 4611
subst 4562 4588 4564 4603 4612
subst 4562 4564 4494 4586 4613
+ 4492 8
+ 4559 18
= 4616 4604
refl 4615
law 4618
subst 4617 8 13 3943 4619
+ 1 18
= 4487 4621
refl 4484
law 4623
subst 4622 4472 4492 4515 4624
subst 4491 4615 4558 4620 4625
subst 4491 4558 4494 4614 4626
subst 4491 4494 4495 4557 4627
subst 4490 100 17 4160 4628
subst 4488 4144 114 4150 4629
mp 4485 4486 4630
intro 4631
mp 4483 725 4632
intro 4633
gen 4634
mp 103 725 4635
intro 4636
dne 4637
mp 4477 725 4638
intro 4639
gen 4640
mp 118 725 4641
intro 4642
dne 4643
intro 4644
intro 4645
gen 4646
gen 4647
gen 4648
gen 4649
mp 132 4471 4650
intro 4651
= 115 17
imp 4653 76
all 4654
imp 4655 76
= 3663 99
imp 4657 76
all 4658
imp 4659 76
= 4581 17
spec 4658 8 725
+ 200 18
= 4663 1
= 4663 13
= 1 114
+ 200 17
= 1 4667
refl 3650
law 4669
subst 4668 3650 99 725 4670
refl 99
law 4672
subst 4666 99 3650 4671 4673
+ 1 4174
+ 3650 1
+ 4667 5
= 1 4677
= 4677 1
+ 4174 1
+ 17 200
+ 4681 5
= 4682 1
+ 5 3033
spec 32 114 4504
+ 17 4144
= 4686 25
= 3663 3038
spec 15 114 725
spec 4688 1 4689
refl 4582
law 4691
subst 4687 115 3033 4690 4692
+ 4681 1
+ 17 3663
= 4694 4695
spec 4538 114 4539
spec 4696 1 4697
subst 4683 4582 4684 4693 4698
subst 4683 4684 4675 4685 4699
= 4677 13
spec 4688 5 4689
refl 4676
law 4703
subst 4701 3650 4174 4702 4704
subst 4679 4680 4675 4700 4705
subst 4678 4676 4675 4706 4704
+ 114 13
+ 200 4560
= 4709 1
+ 5 4667
= 4711 8
refl 4550
law 4713
subst 4712 3650 4174 4702 4714
all 4521
spec 34 114 725
spec 4716 1 4717
spec 3665 5 4718
subst 4710 4550 4675 4715 4719
= 4663 3663
refl 4581
law 4722
subst 4721 8 13 3943 4723
subst 4664 4708 4675 4720 4724
subst 4664 4675 4676 4707 4725
subst 4665 3650 99 4674 4726
subst 4664 100 17 4160 4727
mp 4661 4662 4728
intro 4729
mp 4660 725 4730
intro 4731
gen 4732
mp 103 725 4733
intro 4734
dne 4735
mp 4656 725 4736
intro 4737
gen 4738
mp 103 725 4739
intro 4740
dne 4741
intro 4742
intro 4743
gen 4744
gen 4745
gen 4746
mp 113 4652 4747
intro 4748
= 3680 1
spec 93 0 725
= 3759 1
subst 4752 5 1 725 3929
mp 4750 4751 4753
intro 4754
intro 4755
gen 4756
gen 4757
mp 98 4749 4758
intro 4759
= 3673 163
spec 87 316 725
= 1 6
subst 4763 163 317 3694 3898
subst 3678 317 163 4764 3675
mp 4761 4762 4765
intro 4766
gen 4767
mp 90 4760 4768
intro 4769
spec 82 1 725
spec 3 1 725
mp 3 4771 4772
intro 4773
gen 4774
mp 85 4770 4775
intro 4776
= 889 1
spec 77 0 725
mp 4778 4779 3684
intro 4780
gen 4781
mp 80 4777 4782
intro 4783
+ 99 17
* 4785 5
= 4786 1
* 1 18
* 5 4785
= 4789 1
+ 4279 57
+ 4133 4180
= 4792 1
+ 63 57
+ 135 4180
+ 135 1
= 4795 4796
spec 59 1 725
spec 58 5 4798
refl 4794
law 4800
subst 4797 57 52 4799 4801
+ 1 4180
= 4792 4803
spec 58 17 4798
refl 4791
law 4806
subst 4804 4279 63 4805 4807
subst 4793 4794 70 4802 4808
* 5 100
+ 4133 52
= 4810 4811
spec 67 1 725
spec 66 17 4813
spec 4812 5 4814
subst 4790 4791 70 4809 4815
* 4785 1
* 1 4785
= 4817 4818
spec 59 18 725
spec 4819 1 4820
subst 4787 4788 70 4816 4821
gen 4822
gen 4823
gen 4824
mp 74 4784 4825
intro 4826
* 17 3909
* 17 163
+ 62 4829
= 4828 4830
imp 65 4831
all 4832
* 5 889
* 5 0
+ 52 4835
= 4834 4836
ind 65
* 17 3680
= 4839 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 4843 4844
* 17 0
= 1 4846
mul0 5
law 4848
refl 4835
law 4850
subst 4847 4835 0 4849 4851
refl 4842
law 4853
subst 4845 0 4835 4852 4854
= 1 4843
add0 52
law 4857
subst 4856 4842 52 4858 4854
subst 4841 4842 4836 4855 4859
= 4839 63
refl 4834
law 4862
subst 4861 889 1 3684 4863
subst 4840 52 4836 4860 4864
mp 4837 4838 4865
* 99 3923
= 4867 1
* 17 9
s 18
* 99 4870
= 4871 1
+ 61 17
* 99 18
+ 4874 99
= 4875 1
+ 64 17
* 99 17
+ 4878 135
+ 4879 99
= 4880 1
+ 63 17
+ 62 4882
+ 135 99
+ 4878 4884
+ 4878 1
= 4885 4886
* 99 6
= 1 4888
mulS 17 1
law 4890
refl 4829
law 4892
subst 4889 4829 4882 4891 4893
refl 4883
law 4895
subst 4887 4882 4829 4894 4896
+ 4879 1
+ 4878 4796
= 4898 4899
* 114 99
+ 4901 5
+ 4902 1
+ 4901 8
= 4903 4904
all 4905
spec 23 62 725
spec 4906 63 4907
spec 4900 17 4908
subst 4881 4883 4830 4897 4909
= 4875 3034
refl 4873
law 4912
subst 4911 61 64 725 4913
subst 4876 4877 4830 4910 4914
mulS 17 8
law 4916
subst 4872 4873 4830 4915 4917
= 4867 4287
addS 5 1
law 4920
refl 4828
law 4922
subst 4919 3909 9 4921 4923
subst 4868 4869 4830 4918 4924
intro 4925
gen 4926
mp 4833 4866 4927
gen 4928
gen 4929
mp 68 4827 4930
intro 4931
* 5 163
= 4933 2357
imp 58 4934
all 4935
* 1 0
= 4937 48
ind 58
= 4835 1
* 0 5
= 1 4941
spec 49 1 725
refl 48
law 4944
subst 4942 48 0 4943 4945
mul0 1
law 4947
subst 4940 0 48 4946 4948
mp 4938 4939 4949
* 17 6
= 4951 1
+ 52 5
+ 62 17
= 4954 1
+ 57 5
* 6 17
= 1 4957
spec 55 1 725
spec 54 5 4959
refl 2357
law 4961
subst 4958 2357 4956 4960 4962
= 4954 42
refl 4953
law 4965
subst 4964 52 57 725 4966
subst 4955 4956 2357 4963 4967
mulS 5 1
law 4969
subst 4952 4953 2357 4968 4970
intro 4971
gen 4972
mp 4936 4950 4973
gen 4974
mp 60 4932 4975
intro 4976
* 6 163
+ 4933 163
= 4978 4979
imp 54 4980
all 4981
+ 4937 0
= 2517 4983
ind 54
= 2521 1
= 0 1
+ 4835 0
= 1 4988
add0 4937
law 4990
refl 4983
law 4992
subst 4989 4983 4937 4991 4993
= 1 4835
refl 4937
law 4996
subst 4995 4937 0 4948 4997
subst 4987 4937 4983 4994 4998
subst 4986 0 4983 4999 2525
mp 4984 4985 5000
* 146 6
= 5002 1
* 146 5
+ 5004 146
= 5005 1
+ 53 6
+ 62 5
+ 5008 146
= 5009 1
+ 53 5
s 5011
+ 5008 17
s 5013
= 5014 1
+ 4953 1
s 5016
+ 4954 5
s 5018
= 5019 1
+ 4953 163
+ 4954 6
= 5022 3911
= 1 4951
refl 4933
law 5025
subst 5024 4933 4953 4970 5026
refl 5021
law 5028
subst 5023 4953 4933 5027 5029
= 1 5022
addS 4953 1
law 5032
subst 5031 5021 5017 5033 5029
subst 5020 5021 4979 5030 5034
= 5014 163
+ 5008 1
+ 4844 5
= 5037 5038
+ 4878 5
+ 5040 1
+ 4886 5
= 5041 5042
all 5043
spec 29 52 725
spec 5044 1 5045
spec 5039 5 5046
refl 5012
law 5048
subst 5036 5011 5016 5047 5049
subst 5015 5017 4979 5035 5050
addS 53 5
law 5052
subst 5010 5012 4979 5051 5053
= 5005 3915
subst 5055 51 53 725 2665
subst 5006 5007 4979 5054 5056
mulS 6 1
law 5058
subst 5003 2663 4979 5057 5059
intro 5060
gen 5061
mp 4982 5001 5062
gen 5063
mp 56 4977 5064
intro 5065
* 0 163
= 5067 0
imp 49 5068
all 5069
* 0 0
= 5071 0
ind 49
mul0 0
law 5074
mp 5072 5073 5075
* 0 6
= 5077 1
+ 48 0
+ 4941 0
= 5080 1
add0 48
law 5082
subst 5081 48 0 725 5083
mulS 0 1
law 5085
subst 5078 5079 0 5084 5086
intro 5087
gen 5088
mp 5070 5076 5089
mp 50 5066 5090
intro 5091
= 100 25
imp 5093 1498
= 115 8
= 114 5
imp 5095 5096
all 5097
spec 40 17 725
spec 5098 5 5099
spec 5094 1 5100
= 122 1
= 4026 1
spec 14 5 3674
subst 5103 13 8 5104 725
subst 5102 42 8 5105 4069
mp 36 5101 5106
intro 5107
gen 5108
gen 5109
gen 5110
mp 47 5092 5111
intro 5112
+ 17 163
= 5114 3909
imp 5115 37
imp 38 5116
all 5117
= 3680 889
imp 5119 91
ind 38
subst 4752 889 1 3684 725
subst 1060 3680 1 5122 3932
intro 5123
mp 5120 5121 5124
= 4021 9
inj 25 8
law 5127
+ 99 6
= 5129 1
subst 5130 3909 9 4921 725
= 1 5129
addS 17 1
law 5133
refl 5114
law 5135
subst 5132 5114 4021 5134 5136
subst 4024 5114 9 5131 5137
mp 5126 5128 5138
mp 36 725 5139
intro 5140
intro 5141
gen 5142
mp 5118 5125 5143
gen 5144
gen 5145
mp 41 5113 5146
intro 5147
+ 99 18
= 5149 1
+ 4785 5
= 5151 1
+ 4560 1
+ 17 99
+ 5154 1
+ 17 100
= 5155 5156
spec 4538 17 4539
spec 5157 1 5158
= 5151 13
spec 4037 5 4038
refl 19
law 5162
subst 5160 18 4560 5161 5163
subst 5152 5153 31 5159 5164
= 1 5151
+ 4785 1
+ 99 25
= 5167 5168
= 4676 4581
all 5170
spec 23 17 725
spec 5171 5 5172
spec 5169 1 5173
subst 5166 19 20 5174 5163
subst 5150 19 31 5165 5175
gen 5176
gen 5177
gen 5178
mp 35 5148 5179
intro 5180
+ 17 13
+ 122 17
= 1 5183
spec 5171 1 5172
spec 4537 5 5185
refl 26
law 5187
subst 5184 26 5182 5186 5188
= 5149 100
refl 20
law 5191
subst 5190 8 13 3943 5192
subst 5150 5182 26 5189 5193
subst 5152 20 26 5194 5174
gen 5195
gen 5196
gen 5197
mp 30 5181 5198
intro 5199
+ 18 163
+ 17 3909
= 5201 5202
imp 21 5203
all 5204
+ 8 0
+ 5 889
= 5206 5207
ind 21
+ 18 0
= 5210 1
= 18 25
= 1 3680
refl 889
law 5214
subst 5213 889 1 3684 5215
refl 8
law 5217
subst 5212 1 889 5216 5218
add0 8
law 5220
subst 5211 8 5207 5219 5221
mp 5208 5209 5222
+ 4785 6
= 5224 1
s 19
s 5151
= 5227 1
s 20
s 5149
= 5230 1
+ 17 9
+ 99 4870
= 5233 100
= 1 3923
subst 5235 3909 9 4921 3990
refl 5232
law 5237
subst 5234 9 3909 5236 5238
= 1 5233
addS 17 8
law 5241
subst 5240 5232 5229 5242 5238
subst 5231 5232 5202 5239 5243
= 5227 163
refl 5226
law 5246
subst 5245 19 20 725 5247
subst 5228 5229 5202 5244 5248
addS 18 1
law 5250
subst 5225 5226 5202 5249 5251
intro 5252
gen 5253
mp 5205 5223 5254
gen 5255
gen 5256
mp 24 5200 5257
intro 5258
+ 163 5
= 3909 5260
imp 14 5261
all 5262
= 889 2
ind 14
+ 0 5
= 1 5266
refl 2
law 5268
subst 5267 2 1 4772 5269
subst 4750 1 2 5270 3684
mp 5264 5265 5271
= 4870 1
s 13
+ 6 17
= 1 5275
spec 11 1 725
spec 10 5 5277
refl 5260
law 5279
subst 5276 5260 5274 5278 5280
= 4870 163
refl 9
law 5283
subst 5282 8 13 725 5284
subst 5273 5274 5260 5281 5285
subst 3924 9 5260 5286 4921
intro 5287
gen 5288
mp 5263 5272 5289
gen 5290
mp 16 5259 5291
intro 5292
+ 6 163
s 3909
= 5294 5295
imp 10 5296
all 5297
+ 163 0
= 5299 3679
ind 10
+ 6 0
= 5302 1
subst 3873 1 889 5216 3898
add0 163
law 5305
subst 5303 163 3679 5304 5306
mp 5300 5301 5307
+ 146 6
= 5309 1
s 7
s 3925
= 5312 1
s 9
s 4870
= 5315 163
refl 5314
law 5317
subst 5316 9 3909 5236 5318
= 5312 163
refl 5311
law 5321
subst 5320 7 9 725 5322
subst 5313 5314 5295 5319 5323
addS 6 1
law 5325
subst 5310 5311 5295 5324 5326
intro 5327
gen 5328
mp 5298 5308 5329
gen 5330
mp 12 5293 5331
intro 5332
+ 0 163
= 5334 163
imp 3 5335
all 5336
= 886 0
ind 3
mp 5338 5339 888
+ 0 6
= 5341 1
s 2
s 5266
= 5344 163
refl 5343
law 5346
subst 5345 2 1 725 5347
addS 0 1
law 5349
subst 5342 5343 163 5348 5350
intro 5351
gen 5352
mp 5337 5340 5353
mp 4 5333 5354"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = 0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = 0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (Nat.succ n4))) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = 0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n4)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = 0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = 0)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = 0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (Nat.succ n4)))))) ∧ (((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = 0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → False) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n4)))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + n0)))))))) → (n0 = 0))) :=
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
