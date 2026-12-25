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
v n2
+ 3 1
* 2 4
s 5
v n0
+ 6 7
= 8 4
bot
imp 9 10
all 11
imp 12 10
= 7 0
imp 13 14
+ 4 7
= 16 5
imp 17 10
all 18
imp 19 10
v n5
+ 21 1
v n3
+ 22 23
* 2 22
= 24 25
+ 2 7
v n1
* 1 28
s 29
= 27 30
imp 31 10
all 32
imp 33 10
* 7 30
+ 35 1
= 3 36
imp 37 10
all 38
imp 39 10
imp 40 10
imp 34 41
imp 42 10
s 3
+ 44 7
v n10
+ 46 1
* 2 47
= 45 48
imp 49 10
all 50
imp 51 10
s 28
+ 53 7
* 44 23
s 55
= 54 56
imp 57 10
all 58
imp 59 10
v n4
* 7 56
+ 62 28
= 61 63
imp 64 10
all 65
imp 66 10
imp 67 10
imp 60 68
imp 69 10
* 44 28
s 71
+ 72 7
s 44
* 74 23
s 75
= 73 76
imp 77 10
all 78
imp 79 10
* 7 76
+ 81 71
= 61 82
imp 83 10
all 84
imp 85 10
imp 86 10
imp 80 87
imp 88 10
imp 70 89
imp 52 90
all 91
all 92
s 21
+ 94 7
v n8
+ 96 1
* 2 97
s 98
* 99 28
s 100
= 95 101
imp 102 10
all 103
imp 104 10
* 7 101
+ 106 21
= 3 107
imp 108 10
all 109
imp 110 10
imp 111 10
imp 105 112
imp 113 10
imp 114 10
imp 93 115
imp 116 10
imp 117 10
imp 43 118
imp 119 10
imp 120 10
all 121
imp 122 10
imp 123 10
all 124
imp 125 10
= 45 47
imp 127 10
all 128
imp 129 10
imp 130 90
all 131
all 132
s 61
+ 134 7
s 97
* 136 28
s 137
= 135 138
imp 139 10
all 140
imp 141 10
* 7 138
+ 143 61
= 3 144
imp 145 10
all 146
imp 147 10
imp 148 10
imp 142 149
imp 150 10
imp 151 10
imp 133 152
imp 153 10
imp 154 10
imp 43 155
imp 156 10
imp 157 10
all 158
imp 159 10
imp 160 10
all 161
imp 162 10
= 45 96
imp 164 10
all 165
imp 166 10
imp 167 90
all 168
all 169
s 23
+ 171 7
v n6
s 173
* 174 28
s 175
= 172 176
imp 177 10
all 178
imp 179 10
* 7 176
+ 181 23
= 3 182
imp 183 10
all 184
imp 185 10
imp 186 10
imp 180 187
imp 188 10
imp 189 10
imp 170 190
imp 191 10
imp 192 10
imp 43 193
imp 194 10
imp 195 10
all 196
imp 197 10
imp 198 10
all 199
imp 200 10
* 28 7
* 202 61
= 203 3
imp 204 10
imp 201 205
imp 206 10
imp 207 10
imp 163 208
imp 209 10
imp 210 10
imp 126 211
imp 212 10
imp 213 10
imp 26 214
imp 215 10
imp 216 10
all 217
imp 218 10
imp 219 10
all 220
imp 221 10
imp 222 10
all 223
imp 224 10
imp 225 10
all 226
imp 227 10
imp 20 228
imp 229 10
imp 15 230
imp 231 10
* 2 7
= 233 28
imp 234 10
all 235
imp 236 10
imp 232 237
all 238
all 239"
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
= 0 0
imp 186 231
+ 127 112
v n5
= 233 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
v n10
= 169 253
imp 254 89
all 255
imp 256 89
* 168 112
s 258
= 7 259
imp 260 89
all 261
imp 262 89
* 1 259
+ 264 5
= 127 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
* 168 5
s 273
+ 274 1
s 168
* 276 112
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 272 291
imp 257 292
all 293
all 294
s 234
+ 296 1
v n8
s 298
* 299 5
s 300
= 297 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 234
= 17 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
imp 314 89
imp 295 315
imp 316 89
imp 317 89
imp 252 318
imp 319 89
imp 320 89
all 321
imp 322 89
imp 323 89
all 324
imp 325 89
v n9
= 169 327
imp 328 89
all 329
imp 330 89
imp 331 292
all 332
all 333
s 127
+ 335 1
v n7
s 337
* 338 5
s 339
= 336 340
imp 341 89
all 342
imp 343 89
* 1 340
+ 345 127
= 17 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 344 351
imp 352 89
imp 353 89
imp 334 354
imp 355 89
imp 356 89
imp 252 357
imp 358 89
imp 359 89
all 360
imp 361 89
imp 362 89
all 363
imp 364 89
= 169 298
imp 366 89
all 367
imp 368 89
imp 369 292
all 370
all 371
s 112
+ 373 1
v n6
s 375
* 376 5
s 377
= 374 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 112
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 391 89
imp 372 392
imp 393 89
imp 394 89
imp 252 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
* 59 0
= 404 17
imp 405 89
imp 403 406
imp 407 89
imp 408 89
imp 365 409
imp 410 89
imp 411 89
imp 326 412
imp 413 89
imp 414 89
imp 235 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 204 429
imp 430 89
imp 232 431
imp 432 89
imp 186 433
all 434
all 435
= 169 0
imp 437 89
all 438
imp 439 89
imp 440 292
all 441
all 442
imp 252 89
imp 443 444
imp 445 89
imp 446 89
imp 252 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
+ 51 1
= 456 6
imp 457 89
all 458
imp 459 89
all 460
= 456 17
imp 462 89
all 463
imp 464 89
= 456 5
imp 466 89
all 467
imp 468 89
= 456 69
imp 470 89
all 471
imp 472 89
imp 469 473
imp 465 474
all 475
all 476
* 112 1
= 478 17
imp 479 89
all 480
imp 481 89
= 478 69
imp 483 89
all 484
imp 485 89
imp 482 486
all 487
all 488
all 489
imp 173 108
all 491
all 492
= 25 69
imp 494 89
all 495
imp 496 89
imp 469 497
all 498
all 499
= 8 112
imp 501 89
all 502
imp 503 89
= 59 17
imp 505 89
all 506
imp 507 89
imp 504 508
imp 469 509
all 510
imp 121 89
imp 511 512
imp 513 89
imp 514 89
imp 469 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
all 521
= 7 373
imp 523 89
all 524
imp 525 89
* 373 1
+ 527 5
= 528 17
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
all 536
imp 537 89
all 538
all 539
* 259 1
+ 541 5
= 542 127
imp 543 89
all 544
imp 545 89
imp 546 89
imp 263 547
imp 548 89
imp 549 272
all 550
all 551
all 552
all 553
imp 272 89
all 555
imp 556 89
all 557
all 558
all 559
imp 469 197
all 561
* 5 5
* 5 563
s 564
= 58 565
imp 566 89
all 567
imp 568 89
imp 469 569
all 570
* 112 17
* 572 59
* 148 70
= 573 574
all 575
all 576
all 577
all 578
= 456 127
imp 580 89
all 581
imp 582 89
= 8 127
imp 584 89
all 585
imp 586 89
= 59 234
imp 588 89
all 589
imp 590 89
imp 587 591
imp 469 592
all 593
= 25 112
imp 595 89
all 596
imp 597 89
= 7 17
imp 599 89
all 600
imp 601 89
* 168 234
s 603
* 604 5
* 373 234
s 606
* 607 1
s 608
= 605 609
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 602 616
imp 598 617
imp 594 618
imp 583 619
all 620
all 621
all 622
all 623
s 70
* 5 625
+ 626 1
* 17 627
s 628
s 69
* 630 625
= 629 631
all 632
all 633
all 634
= 59 112
imp 636 89
all 637
imp 638 89
imp 204 639
imp 469 640
all 641
= 7 112
imp 643 89
all 644
imp 645 89
* 6 127
s 647
* 648 1
* 373 127
s 650
* 651 17
s 652
= 649 653
imp 654 89
all 655
imp 656 89
imp 646 657
all 658
imp 659 89
all 660
imp 661 89
imp 642 662
imp 465 663
all 664
all 665
s 527
+ 572 5
* 667 668
+ 17 669
* 1 668
+ 671 17
* 672 373
+ 673 5
= 670 674
all 675
all 676
all 677
all 678
= 169 651
imp 680 89
all 681
imp 682 89
* 1 651
+ 684 17
= 234 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 683 690
imp 691 89
* 651 1
= 693 5
imp 694 89
all 695
imp 696 89
+ 234 5
= 698 685
imp 699 89
all 700
imp 701 89
imp 702 89
imp 683 703
imp 704 89
imp 697 705
imp 692 706
all 707
all 708
all 709
all 710
all 711
= 456 112
imp 713 89
all 714
imp 715 89
= 59 127
imp 717 89
all 718
imp 719 89
imp 504 720
imp 469 721
all 722
= 5 685
imp 724 89
all 725
imp 726 89
imp 727 89
imp 683 728
imp 729 89
= 169 234
imp 731 89
all 732
imp 733 89
* 168 375
s 735
= 7 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 5
= 337 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
= 112 742
imp 750 89
all 751
imp 752 89
imp 753 89
imp 740 754
imp 755 89
imp 749 756
imp 734 757
all 758
all 759
imp 760 89
imp 730 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 504 766
imp 723 767
imp 716 768
all 769
all 770
all 771
all 772
imp 272 587
all 774
all 775
all 776
all 777
imp 200 602
all 779
all 780
= 336 296
imp 782 89
all 783
imp 784 89
* 335 5
+ 786 112
= 787 234
* 335 1
+ 789 17
= 790 234
imp 791 204
imp 788 792
imp 785 793
all 794
all 795
all 796
all 797
all 798
all 799
= 169 373
imp 801 89
all 802
imp 803 89
+ 527 17
= 805 127
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
= 528 127
imp 813 89
all 814
imp 815 89
imp 816 89
imp 526 817
imp 818 89
imp 819 104
imp 812 820
all 821
all 822
all 823
all 824
imp 272 549
all 826
all 827
all 828
all 829
= 7 651
imp 831 89
all 832
imp 833 89
+ 684 5
= 234 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 834 840
imp 841 89
imp 842 104
imp 692 843
all 844
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 749 868
imp 734 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 511 876
imp 469 877
all 878
all 879
all 880
all 881
s 786
= 374 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 375
imp 897 89
all 898
imp 899 89
* 168 337
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 298 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 272
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 298
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 327 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 749
imp 734 948
all 949
all 950
= 169 112
imp 952 89
all 953
imp 954 89
= 234 861
imp 956 89
all 957
imp 958 89
imp 959 89
imp 859 960
imp 961 89
imp 962 749
imp 955 963
imp 951 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
imp 900 292
all 973
all 974
imp 896 89
imp 975 976
imp 977 89
imp 978 89
imp 252 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 376
imp 988 89
all 989
imp 990 89
imp 991 292
all 992
all 993
* 335 112
s 995
+ 996 1
s 335
* 998 5
s 999
= 997 1000
imp 1001 89
all 1002
imp 1003 89
* 1 1000
+ 1005 995
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1004 1011
imp 1012 89
imp 1013 89
imp 994 1014
imp 1015 89
imp 1016 89
imp 252 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 987 1025
all 1026
all 1027
imp 987 89
all 1029
imp 1030 89
all 1031
+ 234 112
= 1033 375
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 292
all 1040
all 1041
s 327
* 1043 5
s 1044
= 297 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 234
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
imp 252 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 336 301
imp 1071 89
all 1072
imp 1073 89
+ 306 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 295 1083
imp 1084 89
imp 1085 89
imp 252 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 338 1
= 1097 375
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 375 1
= 1104 337
imp 1105 89
all 1106
imp 1107 89
+ 327 112
= 1109 253
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 292
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 297 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 234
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
imp 252 1139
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
imp 1152 292
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 336 1159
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
imp 252 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 298
= 1185 17
imp 1186 89
imp 403 1187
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
imp 403 1215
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
= 297 340
imp 1235 89
all 1236
imp 1237 89
+ 345 234
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 334 1247
imp 1248 89
imp 1249 89
imp 252 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 336 239
imp 1259 89
all 1260
imp 1261 89
+ 244 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 443 1271
imp 1272 89
imp 1273 89
imp 252 1274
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
imp 403 1285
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
= 374 239
imp 1318 89
all 1319
imp 1320 89
+ 244 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 443 1330
imp 1331 89
imp 1332 89
imp 252 1333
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
= 374 1000
imp 1345 89
all 1346
imp 1347 89
+ 1005 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 994 1357
imp 1358 89
imp 1359 89
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 337
imp 1369 89
all 1370
imp 1371 89
imp 1372 292
all 1373
all 1374
* 296 5
s 1376
= 374 1377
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
imp 252 1394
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
= 336 1377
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
imp 252 1429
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
imp 403 1096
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
+ 373 17
= 1455 127
= 297 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 234
imp 1463 89
all 1464
imp 1465 89
+ 337 112
= 1467 298
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 292
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 297 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 234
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
imp 252 1495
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
imp 1507 292
all 1508
all 1509
s 253
* 1511 5
s 1512
= 336 1513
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
imp 252 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 234
= 1539 17
imp 1540 89
imp 403 1541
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
= 297 335
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 336 234
imp 1574 89
all 1575
imp 1576 89
+ 338 112
= 1578 298
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 292
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 336 1589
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
imp 252 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 403 1615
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
s 296
+ 1643 1
= 1644 335
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 299
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 292
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 297 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 234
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
imp 252 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 234 127
* 59 1686
= 1687 17
imp 1688 89
imp 403 1689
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
imp 785 1712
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
imp 987 469
all 1725
all 1726
= 374 17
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
imp 598 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 336 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 375 112
= 1771 337
= 297 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 234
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
imp 252 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 336 1045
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
imp 252 1812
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
= 233 127
imp 365 1288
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
= 336 373
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 374 127
imp 1908 89
all 1909
imp 1910 89
+ 376 112
= 1912 337
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 292
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 336 1923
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
imp 252 1940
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
+ 998 1
= 1973 373
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 374 335
imp 1979 89
all 1980
imp 1981 89
= 1912 338
= 297 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 234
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
imp 252 1999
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
= 17 0
imp 1648 2043
* 59 375
= 2045 17
imp 2046 89
imp 403 2047
imp 2048 89
imp 2049 89
imp 1614 2050
imp 2051 89
imp 2052 89
imp 1685 2053
imp 2054 89
imp 2055 89
imp 1650 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 785 2070
imp 2071 89
imp 2044 2072
imp 2073 89
= 17 8
imp 1642 2075
imp 1568 2076
imp 2074 2077
all 2078
all 2079
all 2080
all 2081
all 2082
= 18 112
= 336 17
imp 2085 89
all 2086
imp 2087 89
imp 2088 191
= 25 127
imp 2090 89
all 2091
imp 2092 89
= 1033 337
imp 1796 1735
imp 2095 89
imp 2096 89
imp 2094 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2093 2111
imp 2112 89
imp 2089 2113
imp 2114 89
imp 1869 2115
imp 2084 2116
all 2117
all 2118
all 2119
all 2120
* 236 112
s 2122
s 2123
+ 2124 1
= 2125 373
imp 2126 89
all 2127
imp 2128 89
imp 2129 1461
= 374 2123
imp 2131 89
all 2132
imp 2133 89
* 236 375
s 2135
= 1912 2136
* 236 1035
s 2138
= 169 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 292
all 2144
all 2145
* 236 327
s 2147
s 2148
* 2149 5
s 2150
= 297 2151
imp 2152 89
all 2153
imp 2154 89
* 1 2151
+ 2156 234
= 17 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2155 2162
imp 2163 89
imp 2164 89
imp 2146 2165
imp 2166 89
imp 2167 89
imp 252 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 1948 1544
imp 2177 89
imp 2178 89
imp 2176 2179
imp 2180 89
imp 2181 89
imp 2137 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2134 2196
imp 2197 89
imp 2130 2198
imp 2199 89
+ 112 51
* 236 2201
s 2202
+ 2203 1
= 2204 2201
imp 2205 89
all 2206
imp 2207 89
imp 2208 191
+ 2201 1
= 2210 2202
imp 2211 89
all 2212
imp 2213 89
+ 375 51
+ 2215 112
* 236 2215
= 2216 2217
+ 1035 51
* 236 2219
= 169 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 292
all 2225
all 2226
+ 327 51
* 236 2228
s 2229
* 2230 5
s 2231
= 297 2232
imp 2233 89
all 2234
imp 2235 89
* 1 2232
+ 2237 234
= 17 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2236 2243
imp 2244 89
imp 2245 89
imp 2227 2246
imp 2247 89
imp 2248 89
imp 252 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
= 169 2219
imp 2258 89
all 2259
imp 2260 89
imp 2261 292
all 2262
all 2263
s 2228
* 2265 5
s 2266
= 336 2267
imp 2268 89
all 2269
imp 2270 89
* 1 2267
+ 2272 127
= 17 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2271 2278
imp 2279 89
imp 2280 89
imp 2264 2281
imp 2282 89
imp 2283 89
imp 252 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 1618
imp 2293 89
imp 2294 89
imp 2257 2295
imp 2296 89
imp 2297 89
imp 2218 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2214 2312
imp 2313 89
imp 2209 2314
imp 2315 89
* 236 5
= 1 2317
imp 2316 2318
imp 2200 2319
all 2320
all 2321
all 2322
imp 2129 191
imp 2176 1951
imp 2325 89
imp 2326 89
imp 2137 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2134 2341
imp 2342 89
imp 2324 2343
imp 2344 89
imp 2345 89
all 2346
* 236 127
s 2348
s 2349
+ 2350 1
= 2351 17
imp 2352 89
all 2353
imp 2354 89
imp 2355 191
= 25 2349
imp 2357 89
all 2358
imp 2359 89
* 236 337
s 2361
= 1033 2362
* 236 1156
s 2364
= 169 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 292
all 2370
all 2371
* 236 253
s 2373
s 2374
* 2375 5
s 2376
= 297 2377
imp 2378 89
all 2379
imp 2380 89
* 1 2377
+ 2382 234
= 17 2383
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 2381 2388
imp 2389 89
imp 2390 89
imp 2372 2391
imp 2392 89
imp 2393 89
imp 252 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 1735
imp 2403 89
imp 2404 89
imp 2363 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2360 2419
imp 2420 89
imp 2356 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
s 2317
hyp
spec 2041 2427 2428
spec 2426 6 2429
* 236 1
= 2431 17
imp 2432 89
all 2433
imp 2434 89
= 2431 5
spec 2433 1 2428
= 1 17
imp 2208 1461
imp 2292 1544
imp 2440 89
imp 2441 89
imp 2257 2442
imp 2443 89
imp 2444 89
imp 2218 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2214 2459
imp 2460 89
imp 2439 2461
imp 2462 89
= 2351 335
imp 2464 89
all 2465
imp 2466 89
imp 2467 1461
= 336 2349
imp 2469 89
all 2470
imp 2471 89
= 1578 2362
imp 1614 1544
imp 2474 89
imp 2475 89
imp 2402 2476
imp 2477 89
imp 2478 89
imp 2473 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2472 2493
imp 2494 89
imp 2468 2495
imp 2496 89
+ 127 51
* 236 2498
s 2499
+ 2500 1
= 2501 2498
imp 2502 89
all 2503
imp 2504 89
imp 2505 191
+ 2498 1
= 2507 2499
imp 2508 89
all 2509
imp 2510 89
+ 337 51
+ 2512 112
* 236 2512
= 2513 2514
+ 1156 51
* 236 2516
= 169 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 292
all 2522
all 2523
+ 253 51
* 236 2525
s 2526
* 2527 5
s 2528
= 297 2529
imp 2530 89
all 2531
imp 2532 89
* 1 2529
+ 2534 234
= 17 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2533 2540
imp 2541 89
imp 2542 89
imp 2524 2543
imp 2544 89
imp 2545 89
imp 252 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
= 169 2516
imp 2555 89
all 2556
imp 2557 89
imp 2558 292
all 2559
all 2560
s 2525
* 2562 5
s 2563
= 336 2564
imp 2565 89
all 2566
imp 2567 89
* 1 2564
+ 2569 127
= 17 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2568 2575
imp 2576 89
imp 2577 89
imp 2561 2578
imp 2579 89
imp 2580 89
imp 252 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 1618
imp 2590 89
imp 2591 89
imp 2554 2592
imp 2593 89
imp 2594 89
imp 2515 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2511 2609
imp 2610 89
imp 2506 2611
imp 2612 89
imp 2613 2318
imp 2497 2614
* 236 234
s 2616
s 2617
+ 2618 1
= 2619 296
imp 2620 89
all 2621
imp 2622 89
imp 2623 1461
= 297 2617
imp 2625 89
all 2626
imp 2627 89
+ 299 112
* 236 298
s 2630
= 2629 2631
* 236 1119
s 2633
= 169 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 292
all 2639
all 2640
s 2139
* 2642 5
s 2643
= 297 2644
imp 2645 89
all 2646
imp 2647 89
* 1 2644
+ 2649 234
= 17 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2648 2655
imp 2656 89
imp 2657 89
imp 2641 2658
imp 2659 89
imp 2660 89
imp 252 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
= 336 1660
imp 2670 89
all 2671
imp 2672 89
+ 1665 127
= 17 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 2673 2679
imp 2680 89
imp 2681 89
imp 1657 2682
imp 2683 89
imp 2684 89
imp 252 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 1544
imp 2694 89
imp 2695 89
imp 2669 2696
imp 2697 89
imp 2698 89
imp 2632 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2628 2713
imp 2714 89
imp 2624 2715
imp 2716 89
+ 234 51
* 236 2718
s 2719
+ 2720 1
= 2721 2718
imp 2722 89
all 2723
imp 2724 89
imp 2725 191
+ 2718 1
= 2727 2719
imp 2728 89
all 2729
imp 2730 89
+ 298 51
+ 2732 112
* 236 2732
= 2733 2734
+ 1119 51
* 236 2736
= 169 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 292
all 2742
all 2743
s 2220
* 2745 5
s 2746
= 297 2747
imp 2748 89
all 2749
imp 2750 89
* 1 2747
+ 2752 234
= 17 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2751 2758
imp 2759 89
imp 2760 89
imp 2744 2761
imp 2762 89
imp 2763 89
imp 252 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
= 169 2736
imp 2773 89
all 2774
imp 2775 89
imp 2776 292
all 2777
all 2778
s 2219
* 2780 5
s 2781
= 336 2782
imp 2783 89
all 2784
imp 2785 89
* 1 2782
+ 2787 127
= 17 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2786 2793
imp 2794 89
imp 2795 89
imp 2779 2796
imp 2797 89
imp 2798 89
imp 252 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 1618
imp 2808 89
imp 2809 89
imp 2772 2810
imp 2811 89
imp 2812 89
imp 2735 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2731 2827
imp 2828 89
imp 2726 2829
imp 2830 89
imp 2831 2318
imp 2717 2832
all 2833
spec 2322 17 2428
spec 2834 1 2835
spec 2615 5 2836
mp 2345 2837 2428
mp 2463 2838 2428
refl 5
law 2840
subst 2438 5 2431 2839 2841
mp 2436 2437 2842
intro 2843
mp 2435 2428 2844
intro 2845
gen 2846
mp 2347 2430 2847
intro 2848
dne 2849
intro 2850
gen 2851
gen 2852
intro 2853
+ 5 5
* 236 17
= 1 2856
= 2856 1
+ 51 51
* 2859 5
* 2859 17
= 2861 1
+ 238 238
* 51 17
+ 2864 2864
= 2865 1
+ 5 238
+ 17 2864
= 2868 25
spec 56 5 2428
refl 2867
law 2871
subst 2869 238 5 2870 2872
+ 1 2864
= 2865 2874
refl 2863
law 2876
subst 2875 238 5 2870 2877
subst 2866 2867 2855 2873 2878
* 2859 1
+ 55 55
= 2880 2881
+ 51 5
* 2883 1
+ 55 59
= 2884 2885
all 2886
spec 80 51 2428
spec 2887 51 2888
spec 2882 5 2889
subst 2862 2863 2855 2879 2890
* 1 17
= 2856 2892
= 1 2859
= 2859 1
+ 51 0
s 2896
= 2897 193
add0 51
law 2899
refl 2897
law 2901
subst 2898 2896 51 2900 2902
addS 51 0
law 2904
subst 2895 2897 236 2903 2905
refl 2859
law 2907
subst 2894 2859 236 2906 2908
refl 2317
law 2910
subst 2893 236 2859 2909 2911
subst 2858 2860 2855 2891 2912
subst 2857 2317 2855 2913 2911
= 2125 112
imp 2915 89
all 2916
imp 2917 89
imp 2918 1461
= 113 2123
imp 2920 89
all 2921
imp 2922 89
= 1771 2136
imp 2176 1823
imp 2925 89
imp 2926 89
imp 2924 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2923 2941
imp 2942 89
imp 2919 2943
imp 2944 89
s 2124
+ 2946 1
= 2947 373
imp 2948 89
all 2949
imp 2950 89
imp 2951 191
= 374 2124
imp 2953 89
all 2954
imp 2955 89
s 2136
= 1912 2957
= 169 2642
imp 2959 89
all 2960
imp 2961 89
imp 2962 292
all 2963
all 2964
s 2149
* 2966 5
s 2967
= 297 2968
imp 2969 89
all 2970
imp 2971 89
* 1 2968
+ 2973 234
= 17 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2972 2979
imp 2980 89
imp 2981 89
imp 2965 2982
imp 2983 89
imp 2984 89
imp 252 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 1951
imp 2994 89
imp 2995 89
imp 2958 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 2956 3010
imp 3011 89
imp 2952 3012
imp 3013 89
s 2350
+ 3015 1
= 3016 335
imp 3017 89
all 3018
imp 3019 89
imp 3020 1461
= 336 2350
imp 3022 89
all 3023
imp 3024 89
s 2362
= 1578 3026
s 2365
= 169 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 292
all 3033
all 3034
s 2375
* 3036 5
s 3037
= 297 3038
imp 3039 89
all 3040
imp 3041 89
* 1 3038
+ 3043 234
= 17 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3042 3049
imp 3050 89
imp 3051 89
imp 3035 3052
imp 3053 89
imp 3054 89
imp 252 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 2476
imp 3064 89
imp 3065 89
imp 3027 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3025 3080
imp 3081 89
imp 3021 3082
imp 3083 89
= 2351 127
imp 3085 89
all 3086
imp 3087 89
imp 3088 2043
= 128 2349
imp 3090 89
all 3091
imp 3092 89
= 1467 2362
imp 1538 2050
imp 3095 89
imp 3096 89
imp 2402 3097
imp 3098 89
imp 3099 89
imp 3094 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3093 3114
imp 3115 89
imp 3089 3116
imp 3117 89
imp 2467 191
imp 2402 1621
imp 3120 89
imp 3121 89
imp 2473 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 2472 3136
imp 3137 89
imp 3119 3138
imp 3139 89
= 5 25
imp 3140 3141
imp 3118 3142
imp 3084 3143
s 2618
+ 3145 1
= 3146 296
imp 3147 89
all 3148
imp 3149 89
imp 3150 2043
= 297 2618
imp 3152 89
all 3153
imp 3154 89
s 2631
= 2629 3156
s 2634
= 169 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 292
all 3163
all 3164
s 2642
* 3166 5
s 3167
= 297 3168
imp 3169 89
all 3170
imp 3171 89
* 1 3168
+ 3173 234
= 17 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3172 3179
imp 3180 89
imp 3181 89
imp 3165 3182
imp 3183 89
imp 3184 89
imp 252 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 2693 2050
imp 3194 89
imp 3195 89
imp 3193 3196
imp 3197 89
imp 3198 89
imp 3157 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3155 3213
imp 3214 89
imp 3151 3215
imp 3216 89
= 2619 234
imp 3218 89
all 3219
imp 3220 89
imp 3221 1461
+ 234 1
= 3223 2617
imp 3224 89
all 3225
imp 3226 89
+ 298 112
= 3228 2631
= 336 1478
imp 3230 89
all 3231
imp 3232 89
+ 1483 127
= 17 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 3233 3239
imp 3240 89
imp 3241 89
imp 1475 3242
imp 3243 89
imp 3244 89
imp 252 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 1544
imp 3254 89
imp 3255 89
imp 2669 3256
imp 3257 89
imp 3258 89
imp 3229 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3227 3273
imp 3274 89
imp 3222 3275
imp 3276 89
imp 2623 191
imp 2693 1618
imp 3279 89
imp 3280 89
imp 2669 3281
imp 3282 89
imp 3283 89
imp 2632 3284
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
imp 2628 3298
imp 3299 89
imp 3278 3300
imp 3301 89
imp 3302 2075
imp 3277 3303
imp 3217 3304
all 3305
s 2957
+ 3307 1
= 3308 376
imp 3309 89
all 3310
imp 3311 89
imp 3312 2043
+ 376 1
= 3314 2957
imp 3315 89
all 3316
imp 3317 89
+ 1043 112
= 3319 2149
* 236 1148
s 3321
s 3322
= 169 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 292
all 3328
all 3329
s 3028
* 3331 5
s 3332
= 297 3333
imp 3334 89
all 3335
imp 3336 89
* 1 3333
+ 3338 234
= 17 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 3337 3344
imp 3345 89
imp 3346 89
imp 3330 3347
imp 3348 89
imp 3349 89
imp 252 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
s 1148
= 169 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 292
all 3364
all 3365
s 1157
* 3367 5
s 3368
= 336 3369
imp 3370 89
all 3371
imp 3372 89
* 1 3369
+ 3374 127
= 17 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3373 3380
imp 3381 89
imp 3382 89
imp 3366 3383
imp 3384 89
imp 3385 89
imp 252 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 2050
imp 3395 89
imp 3396 89
imp 3358 3397
imp 3398 89
imp 3399 89
imp 3320 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3318 3414
imp 3415 89
imp 3313 3416
imp 3417 89
+ 2957 1
= 3419 375
imp 3420 89
all 3421
imp 3422 89
imp 3423 1461
= 1104 2136
imp 3425 89
all 3426
imp 3427 89
= 1109 2148
= 169 3322
imp 3430 89
all 3431
imp 3432 89
imp 3433 292
all 3434
all 3435
* 3028 5
s 3437
= 297 3438
imp 3439 89
all 3440
imp 3441 89
* 1 3438
+ 3443 234
= 17 3444
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
imp 3442 3449
imp 3450 89
imp 3451 89
imp 3436 3452
imp 3453 89
imp 3454 89
imp 252 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 1184 1544
imp 3464 89
imp 3465 89
imp 3463 3466
imp 3467 89
imp 3468 89
imp 3429 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3428 3483
imp 3484 89
imp 3424 3485
imp 3486 89
= 3419 376
imp 3488 89
all 3489
imp 3490 89
imp 3491 191
= 3314 2136
imp 3493 89
all 3494
imp 3495 89
= 3319 2148
imp 3394 1618
imp 3498 89
imp 3499 89
imp 3463 3500
imp 3501 89
imp 3502 89
imp 3497 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3496 3517
imp 3518 89
imp 3492 3519
imp 3520 89
imp 3521 2075
imp 3487 3522
imp 3418 3523
all 3524
all 3525
s 3026
+ 3527 1
= 3528 335
imp 3529 89
all 3530
imp 3531 89
imp 3532 2043
= 336 3026
imp 3534 89
all 3535
imp 3536 89
= 1578 2375
* 236 1111
s 3539
s 3540
= 169 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 292
all 3546
all 3547
s 3158
* 3549 5
s 3550
= 297 3551
imp 3552 89
all 3553
imp 3554 89
* 1 3551
+ 3556 234
= 17 3557
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3555 3562
imp 3563 89
imp 3564 89
imp 3548 3565
imp 3566 89
imp 3567 89
imp 252 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 2053
imp 3577 89
imp 3578 89
imp 3538 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3537 3593
imp 3594 89
imp 3533 3595
imp 3596 89
+ 3026 1
= 3598 127
imp 3599 89
all 3600
imp 3601 89
imp 3602 1461
= 128 2362
imp 3604 89
all 3605
imp 3606 89
= 1467 2374
= 169 3540
imp 3609 89
all 3610
imp 3611 89
imp 3612 292
all 3613
all 3614
* 3158 5
s 3616
= 297 3617
imp 3618 89
all 3619
imp 3620 89
* 1 3617
+ 3622 234
= 17 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3621 3628
imp 3629 89
imp 3630 89
imp 3615 3631
imp 3632 89
imp 3633 89
imp 252 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 1547
imp 3643 89
imp 3644 89
imp 3608 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3607 3659
imp 3660 89
imp 3603 3661
imp 3662 89
= 3598 335
imp 3664 89
all 3665
imp 3666 89
imp 3667 191
= 336 2362
imp 3669 89
all 3670
imp 3671 89
= 1578 2374
imp 3642 1621
imp 3674 89
imp 3675 89
imp 3673 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3672 3690
imp 3691 89
imp 3668 3692
imp 3693 89
imp 3694 2075
imp 3663 3695
imp 3597 3696
all 3697
all 3698
all 3699
s 2856
spec 2082 3701 2428
spec 3700 17 3702
spec 3526 1 3703
spec 3306 5 3704
spec 3144 5 3705
= 3016 5
imp 3707 89
all 3708
imp 3709 89
imp 3710 1461
= 8 2350
imp 3712 89
all 3713
imp 3714 89
= 233 3026
imp 365 1544
imp 3717 89
imp 3718 89
imp 3063 3719
imp 3720 89
imp 3721 89
imp 3716 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3715 3736
imp 3737 89
imp 3711 3738
imp 3739 89
+ 17 51
= 2201 1
+ 51 17
= 1 373
= 373 1
+ 1 112
= 113 3746
spec 15 17 2428
spec 3747 51 3748
= 1 2201
+ 17 0
s 3751
+ 112 0
s 3753
= 3754 193
add0 17
law 3756
refl 3752
law 3758
subst 3755 3751 17 3757 3759
addS 17 0
law 3761
subst 3742 3752 168 3760 3762
refl 3741
law 3764
subst 3750 3741 168 3763 3765
subst 3745 3741 3743 3749 3766
refl 168
law 3768
subst 3744 168 3743 3767 3769
subst 3742 3743 168 3770 3749
= 7 2498
imp 3772 89
all 3773
imp 3774 89
imp 3775 1461
= 2507 5
imp 3777 89
all 3778
imp 3779 89
= 2513 127
imp 2589 1544
imp 3782 89
imp 3783 89
imp 1258 3784
imp 3785 89
imp 3786 89
imp 3781 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3780 3801
imp 3802 89
imp 3776 3803
imp 3804 89
* 236 3741
s 3701
= 2202 1
+ 17 17
+ 51 3809
+ 51 3810
= 1 2124
= 2124 1
+ 3810 51
+ 112 112
+ 51 3815
+ 3816 51
= 3817 1
+ 3809 51
+ 51 3819
+ 3815 51
+ 51 3821
= 3822 456
= 3821 1
+ 17 3743
+ 112 456
+ 51 113
= 3826 3827
+ 127 8
+ 5 128
= 3829 3830
all 3831
spec 34 17 2428
spec 3832 51 3833
spec 3828 17 3834
+ 17 3741
+ 112 2201
= 3837 113
refl 3836
law 3839
subst 3838 3741 3743 3749 3840
+ 3815 1
+ 112 113
= 3842 3843
+ 127 5
+ 3845 1
= 3846 3829
all 3847
spec 23 17 2428
spec 3848 17 3849
spec 3844 51 3850
subst 3824 3836 3825 3841 3851
subst 3824 3825 3810 3835 3852
refl 3820
law 3854
subst 3823 3819 3810 3853 3855
+ 3816 1
+ 51 3842
= 3857 3858
+ 2883 1
+ 51 8
= 3860 3861
all 3862
spec 23 51 2428
spec 3863 3809 3864
spec 3859 51 3865
subst 3818 3820 3811 3856 3866
s 3810
= 1 3817
+ 3810 0
s 3870
+ 3816 0
s 3872
= 3873 193
add0 3810
law 3875
refl 3871
law 3877
subst 3874 3870 3810 3876 3878
addS 3810 0
law 3880
subst 3818 3871 3868 3879 3881
refl 3814
law 3883
subst 3869 3814 3868 3882 3884
= 2124 193
= 2123 1
s 3809
= 1 3821
+ 3809 0
s 3890
+ 3815 0
s 3892
= 3893 193
add0 3809
law 3895
refl 3891
law 3897
subst 3894 3890 3809 3896 3898
addS 3809 0
law 3900
subst 3824 3891 3888 3899 3901
refl 3819
law 3903
subst 3889 3819 3888 3902 3904
= 2123 193
= 2122 1
* 2859 112
= 3908 1
* 51 112
+ 3910 3910
= 3911 1
+ 112 3910
= 3913 113
spec 56 17 2428
refl 2868
law 3916
subst 3914 2864 17 3915 3917
+ 1 3910
= 3911 3919
refl 2865
law 3921
subst 3920 2864 17 3915 3922
subst 3912 2868 3809 3918 3923
spec 2882 17 2889
subst 3909 2865 3809 3924 3925
* 1 112
= 2122 3927
refl 2856
law 3929
subst 3928 236 2859 2909 3930
subst 3907 2861 3809 3926 3931
refl 3701
law 3933
subst 3906 2856 3809 3932 3934
subst 3887 3888 3819 3905 3935
subst 3887 3819 3810 3853 3936
refl 3807
law 3938
subst 3886 3701 3810 3937 3939
subst 3813 3868 3814 3885 3940
subst 3813 3814 3811 3867 3941
subst 3812 3807 3811 3942 3939
* 2859 3743
+ 51 112
* 2859 3945
= 3946 1
+ 3743 3743
+ 3945 3945
= 3949 1
+ 51 3825
+ 112 3945
+ 51 3952
= 3953 456
refl 3951
law 3955
subst 3954 3825 3810 3835 3956
+ 3945 1
= 3958 3827
spec 3863 17 3864
spec 3959 3743 3960
subst 3950 3951 3811 3957 3961
* 51 3743
+ 3963 3963
* 51 3945
+ 3965 3965
= 3966 1
+ 3743 3963
+ 3945 3965
= 3969 3958
= 3965 1
* 51 51
+ 3972 2864
+ 3972 3910
= 3974 1
+ 51 2864
+ 51 3910
= 3977 456
refl 3976
law 3979
subst 3978 2864 17 3915 3980
= 3974 3919
spec 56 51 2428
refl 3973
law 3984
subst 3982 3972 51 3983 3985
subst 3975 3976 3743 3981 3986
* 51 456
+ 3972 55
= 3988 3989
* 51 8
+ 238 55
= 3991 3992
all 3993
spec 74 51 2428
spec 3994 51 3995
spec 3990 17 3996
subst 3971 3973 3743 3987 3997
refl 3968
law 3999
subst 3970 3963 3743 3998 4000
+ 1 3965
= 3966 4002
refl 3964
law 4004
subst 4003 3963 3743 3998 4005
subst 3967 3968 3948 4001 4006
spec 2882 3743 2889
subst 3947 3964 3948 4007 4008
subst 3947 3948 3811 3962 4009
* 2859 3741
* 2859 2201
= 4012 2880
refl 4011
law 4014
subst 4013 3741 3743 3749 4015
* 1 2201
= 2202 4017
refl 3806
law 4019
subst 4018 236 2859 2909 4020
subst 3808 4011 3944 4016 4021
subst 3808 3944 3811 4010 4022
subst 3808 3811 3807 3943 4023
subst 3805 3806 3807 4024 2428
subst 3740 3741 168 3771 4025
mp 3014 3706 4026
+ 168 17
= 4028 3701
+ 373 112
= 4030 2123
imp 3088 191
imp 1538 1618
imp 4033 89
imp 4034 89
imp 2402 4035
imp 4036 89
imp 4037 89
imp 3094 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 3093 4052
imp 4053 89
imp 4032 4054
imp 4055 89
imp 3140 4056
imp 4031 4057
+ 335 5
= 4059 2349
= 2619 17
imp 4061 89
all 4062
imp 4063 89
imp 4064 191
= 25 2617
imp 4066 89
all 4067
imp 4068 89
= 1033 2631
imp 2669 1735
imp 4071 89
imp 4072 89
imp 4070 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4069 4087
imp 4088 89
imp 4065 4089
imp 4090 89
imp 3302 4091
imp 4060 4092
all 4093
= 18 2617
= 3419 112
imp 4096 89
all 4097
imp 4098 89
imp 4099 191
= 113 2136
imp 4101 89
all 4102
imp 4103 89
= 1771 2148
imp 3463 1848
imp 4106 89
imp 4107 89
imp 4105 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4104 4122
imp 4123 89
imp 4100 4124
imp 4125 89
= 3419 17
imp 4127 89
all 4128
imp 4129 89
imp 4130 191
= 25 2136
imp 4132 89
all 4133
imp 4134 89
= 1033 2148
imp 3463 1735
imp 4137 89
imp 4138 89
imp 4136 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4135 4153
imp 4154 89
imp 4131 4155
imp 4156 89
imp 4126 4157
imp 4095 4158
all 4159
all 4160
spec 2120 3701 2428
spec 4161 168 4162
spec 4094 17 4163
spec 4058 5 4164
= 4030 1
= 1 2123
subst 4167 3701 3810 3937 3934
+ 3743 17
spec 3959 17 3960
= 4030 3746
refl 4028
law 4172
subst 4171 168 3743 3767 4173
subst 4166 4169 3810 4170 4174
subst 4166 3810 3701 4168 4175
mp 4029 4165 4176
mp 2200 4177 2428
mp 2945 4027 4178
mp 2200 4179 2428
subst 104 2855 2317 2914 4180
intro 4181
intro 4182
gen 4183
gen 4184
gen 4185
mp 2323 2854 4186
intro 4187
= 374 340
imp 4189 89
all 4190
imp 4191 89
+ 345 112
= 17 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4192 4198
imp 4199 89
imp 4200 89
imp 334 4201
imp 4202 89
imp 4203 89
imp 252 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
spec 1031 112 2428
= 297 112
imp 4216 89
all 4217
imp 4218 89
imp 4219 1461
= 113 234
imp 4221 89
all 4222
imp 4223 89
= 1771 298
imp 1503 1823
imp 4226 89
imp 4227 89
imp 4225 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4224 4242
imp 4243 89
imp 4220 4244
imp 4245 89
= 3314 127
imp 4247 89
all 4248
imp 4249 89
imp 4250 2043
= 128 375
imp 4252 89
all 4253
imp 4254 89
= 1467 327
= 297 1159
imp 4257 89
all 4258
imp 4259 89
+ 1164 234
= 17 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 4260 4266
imp 4267 89
imp 4268 89
imp 1155 4269
imp 4270 89
imp 4271 89
imp 252 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 3097
imp 4281 89
imp 4282 89
imp 4256 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4255 4297
imp 4298 89
imp 4251 4299
imp 4300 89
= 1097 234
imp 4302 89
all 4303
imp 4304 89
= 112 0
imp 4305 4306
= 3223 337
imp 4308 89
all 4309
imp 4310 89
= 3228 253
* 59 337
= 4313 17
imp 4314 89
imp 403 4315
imp 4316 89
imp 4317 89
imp 3253 4318
imp 4319 89
imp 4320 89
imp 1147 4321
imp 4322 89
imp 4323 89
imp 4312 4324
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
imp 4335 89
all 4336
imp 4337 89
imp 4311 4338
imp 4339 89
imp 4307 4340
imp 4341 89
* 64 112
= 4343 17
+ 127 234
= 4345 375
+ 234 375
= 4347 337
= 3314 1513
imp 4349 89
all 4350
imp 4351 89
+ 1518 375
= 17 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 4352 4358
imp 4359 89
imp 4360 89
imp 1510 4361
imp 4362 89
imp 4363 89
imp 252 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
= 374 1045
imp 4373 89
all 4374
imp 4375 89
+ 1050 112
= 17 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 4376 4382
imp 4383 89
imp 4384 89
imp 1042 4385
imp 4386 89
imp 4387 89
imp 252 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
= 1095 112
+ 299 1
= 4398 375
imp 4399 89
all 4400
imp 4401 89
imp 4402 1102
= 1104 298
imp 4404 89
all 4405
imp 4406 89
= 1109 1035
v n16
= 169 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 292
all 4414
all 4415
* 3359 5
s 4417
= 297 4418
imp 4419 89
all 4420
imp 4421 89
* 1 4418
+ 4423 234
= 17 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4422 4429
imp 4430 89
imp 4431 89
imp 4416 4432
imp 4433 89
imp 4434 89
imp 252 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 1193
imp 4444 89
imp 4445 89
imp 4408 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4407 4460
imp 4461 89
imp 4403 4462
imp 4463 89
imp 4397 4464
imp 4396 4465
imp 1094 4466
imp 4372 4467
imp 4348 4468
+ 375 337
= 4470 298
= 1097 1478
imp 4472 89
all 4473
imp 4474 89
+ 1483 337
= 17 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4475 4481
imp 4482 89
imp 4483 89
imp 1475 4484
imp 4485 89
imp 4486 89
imp 252 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
= 374 1513
imp 4496 89
all 4497
imp 4498 89
+ 1518 112
= 17 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 4499 4505
imp 4506 89
imp 4507 89
imp 1510 4508
imp 4509 89
imp 4510 89
imp 252 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
= 1539 127
+ 1043 1
= 4521 337
imp 4522 89
all 4523
imp 4524 89
= 234 0
imp 4525 4526
+ 337 1
= 4528 327
imp 4529 89
all 4530
imp 4531 89
+ 253 112
= 4533 1156
v n17
= 169 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 292
all 4540
all 4541
s 1111
* 4543 5
s 4544
= 297 4545
imp 4546 89
all 4547
imp 4548 89
* 1 4545
+ 4550 234
= 17 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 4549 4556
imp 4557 89
imp 4558 89
imp 4542 4559
imp 4560 89
imp 4561 89
imp 252 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
= 336 1122
imp 4571 89
all 4572
imp 4573 89
+ 1127 127
= 17 4575
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 4574 4580
imp 4581 89
imp 4582 89
imp 1118 4583
imp 4584 89
imp 4585 89
imp 252 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
* 59 327
= 4595 17
imp 4596 89
imp 403 4597
imp 4598 89
imp 4599 89
imp 4594 4600
imp 4601 89
imp 4602 89
imp 4570 4603
imp 4604 89
imp 4605 89
imp 4534 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4532 4620
imp 4621 89
imp 4527 4622
imp 4623 89
imp 4520 4624
imp 4519 4625
imp 1820 4626
imp 4495 4627
imp 4471 4628
all 4629
+ 337 298
= 4631 327
= 374 1478
imp 4633 89
all 4634
imp 4635 89
+ 1483 112
= 17 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4636 4642
imp 4643 89
imp 4644 89
imp 1475 4645
imp 4646 89
imp 4647 89
imp 252 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
+ 1511 1
= 4657 298
imp 4658 89
all 4659
imp 4660 89
= 375 0
imp 4661 4662
+ 298 1
= 4664 253
imp 4665 89
all 4666
imp 4667 89
+ 1035 112
= 4669 1119
v n18
= 169 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 292
all 4676
all 4677
s 4409
* 4679 5
s 4680
= 297 4681
imp 4682 89
all 4683
imp 4684 89
* 1 4681
+ 4686 234
= 17 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4685 4692
imp 4693 89
imp 4694 89
imp 4678 4695
imp 4696 89
imp 4697 89
imp 252 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
= 336 4418
imp 4707 89
all 4708
imp 4709 89
+ 4423 127
= 17 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4710 4716
imp 4717 89
imp 4718 89
imp 4416 4719
imp 4720 89
imp 4721 89
imp 252 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
* 59 253
= 4731 17
imp 4732 89
imp 403 4733
imp 4734 89
imp 4735 89
imp 4730 4736
imp 4737 89
imp 4738 89
imp 4706 4739
imp 4740 89
imp 4741 89
imp 4670 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4668 4756
imp 4757 89
imp 4663 4758
imp 4759 89
imp 2046 4760
imp 4656 4761
imp 1538 4762
imp 4280 4763
imp 4632 4764
all 4765
all 4766
+ 1476 1
= 4768 327
imp 4769 89
all 4770
imp 4771 89
= 337 0
imp 4772 4773
+ 327 1
= 4775 1035
imp 4776 89
all 4777
imp 4778 89
+ 1156 112
= 4780 1148
v n19
= 169 4782
imp 4783 89
all 4784
imp 4785 89
imp 4786 292
all 4787
all 4788
s 4535
* 4790 5
s 4791
= 297 4792
imp 4793 89
all 4794
imp 4795 89
* 1 4792
+ 4797 234
= 17 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4796 4803
imp 4804 89
imp 4805 89
imp 4789 4806
imp 4807 89
imp 4808 89
imp 252 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
= 336 4545
imp 4818 89
all 4819
imp 4820 89
+ 4550 127
= 17 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4821 4827
imp 4828 89
imp 4829 89
imp 4542 4830
imp 4831 89
imp 4832 89
imp 252 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
* 59 1035
= 4842 17
imp 4843 89
imp 403 4844
imp 4845 89
imp 4846 89
imp 4841 4847
imp 4848 89
imp 4849 89
imp 4817 4850
imp 4851 89
imp 4852 89
imp 4781 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4779 4867
imp 4868 89
imp 4774 4869
imp 4870 89
imp 4314 4871
imp 403 4872
imp 3253 4873
imp 1147 4874
imp 4312 4875
all 4876
all 4877
all 4878
+ 1157 1
= 4880 253
imp 4881 89
all 4882
imp 4883 89
imp 4884 1102
+ 253 1
= 4886 1156
imp 4887 89
all 4888
imp 4889 89
+ 1119 112
= 4891 1111
v n20
= 169 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 292
all 4898
all 4899
s 4671
* 4901 5
s 4902
= 297 4903
imp 4904 89
all 4905
imp 4906 89
* 1 4903
+ 4908 234
= 17 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4907 4914
imp 4915 89
imp 4916 89
imp 4900 4917
imp 4918 89
imp 4919 89
imp 252 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
= 336 4681
imp 4929 89
all 4930
imp 4931 89
+ 4686 127
= 17 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 4932 4938
imp 4939 89
imp 4940 89
imp 4678 4941
imp 4942 89
imp 4943 89
imp 252 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 1190
imp 4953 89
imp 4954 89
imp 4928 4955
imp 4956 89
imp 4957 89
imp 4892 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4890 4972
imp 4973 89
imp 4885 4974
imp 4975 89
imp 1096 4976
imp 403 4977
imp 1184 4978
imp 4443 4979
imp 4408 4980
all 4981
all 4982
all 4983
all 4984
= 1033 1156
+ 1120 1
= 4987 375
imp 4988 89
all 4989
imp 4990 89
imp 4991 1102
= 1104 1119
imp 4993 89
all 4994
imp 4995 89
= 1109 4409
v n21
= 169 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 292
all 5003
all 5004
s 4782
* 5006 5
s 5007
= 297 5008
imp 5009 89
all 5010
imp 5011 89
* 1 5008
+ 5013 234
= 17 5014
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
imp 5012 5019
imp 5020 89
imp 5021 89
imp 5005 5022
imp 5023 89
imp 5024 89
imp 252 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 1193
imp 5034 89
imp 5035 89
imp 4997 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 4996 5050
imp 5051 89
imp 4992 5052
imp 5053 89
imp 1096 5054
imp 403 5055
imp 1094 5056
imp 4570 5057
imp 4986 5058
all 5059
all 5060
all 5061
all 5062
all 5063
spec 1225 375 2428
spec 5064 127 5065
spec 4985 112 5066
spec 4879 234 5067
spec 4767 17 5068
spec 4630 1 5069
spec 4469 5 5070
= 4347 1
+ 375 234
= 1 5073
+ 1 375
= 1104 5075
spec 15 234 2428
spec 5076 127 5077
refl 1686
law 5079
subst 5074 1686 4345 5078 5080
subst 5072 1686 375 2428 5081
mp 4346 5071 5082
mp 1070 5083 2428
mp 4212 5084 2428
mp 1094 5085 2428
* 5 17
* 5087 127
= 5088 1
* 59 112
= 1686 375
imp 1101 4306
imp 1184 4318
imp 5093 89
imp 5094 89
imp 1147 5095
imp 5096 89
imp 5097 89
imp 1110 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 1108 5112
imp 5113 89
imp 5092 5114
imp 5115 89
= 4398 337
imp 5117 89
all 5118
imp 5119 89
imp 5120 1102
= 4528 298
imp 5122 89
all 5123
imp 5124 89
= 4533 1035
imp 4594 1190
imp 5127 89
imp 5128 89
imp 4443 5129
imp 5130 89
imp 5131 89
imp 5126 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5125 5146
imp 5147 89
imp 5121 5148
imp 5149 89
= 5073 337
= 374 301
imp 5152 89
all 5153
imp 5154 89
+ 306 112
= 17 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5155 5161
imp 5162 89
imp 5163 89
imp 295 5164
imp 5165 89
imp 5166 89
imp 252 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
* 70 127
= 5176 112
imp 5175 5177
imp 1070 5178
imp 4372 5179
imp 5151 5180
imp 5150 5181
= 4521 298
imp 5183 89
all 5184
imp 5185 89
imp 5186 4526
= 4664 327
imp 5188 89
all 5189
imp 5190 89
= 4669 1156
imp 4730 4600
imp 5193 89
imp 5194 89
imp 4570 5195
imp 5196 89
imp 5197 89
imp 5192 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5191 5212
imp 5213 89
imp 5187 5214
imp 5215 89
+ 337 375
= 5217 298
imp 4396 4520
imp 1538 5219
imp 4495 5220
imp 5218 5221
imp 5216 5222
all 5223
= 4657 327
imp 5225 89
all 5226
imp 5227 89
imp 5228 4662
= 4775 253
imp 5230 89
all 5231
imp 5232 89
= 4780 1119
imp 4841 4736
imp 5235 89
imp 5236 89
imp 4706 5237
imp 5238 89
imp 5239 89
imp 5234 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5233 5254
imp 5255 89
imp 5229 5256
imp 5257 89
+ 298 337
= 5259 327
imp 4519 2046
imp 3253 5261
imp 4280 5262
imp 5260 5263
imp 5258 5264
all 5265
all 5266
= 4768 253
imp 5268 89
all 5269
imp 5270 89
imp 5271 4773
= 4886 1035
imp 5273 89
all 5274
imp 5275 89
= 4891 1148
imp 4952 4847
imp 5278 89
imp 5279 89
imp 4817 5280
imp 5281 89
imp 5282 89
imp 5277 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5276 5297
imp 5298 89
imp 5272 5299
imp 5300 89
imp 403 4314
imp 1184 5302
imp 1147 5303
imp 1110 5304
imp 5301 5305
all 5306
all 5307
all 5308
= 4880 1035
imp 5310 89
all 5311
imp 5312 89
imp 5313 1102
+ 1035 1
= 5315 1156
imp 5316 89
all 5317
imp 5318 89
+ 1148 112
= 5320 1111
= 336 4792
imp 5322 89
all 5323
imp 5324 89
+ 4797 127
= 17 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5325 5331
imp 5332 89
imp 5333 89
imp 4789 5334
imp 5335 89
imp 5336 89
imp 252 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 1190
imp 5346 89
imp 5347 89
imp 4928 5348
imp 5349 89
imp 5350 89
imp 5321 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5319 5365
imp 5366 89
imp 5314 5367
imp 5368 89
imp 4594 1443
imp 4443 5370
imp 5126 5371
imp 5369 5372
all 5373
all 5374
all 5375
all 5376
imp 4570 1444
imp 4986 5378
imp 5054 5379
all 5380
all 5381
all 5382
all 5383
all 5384
spec 1453 375 2428
spec 5385 234 5386
spec 5377 112 5387
spec 5309 127 5388
spec 5267 17 5389
spec 5224 5 5390
spec 5182 1 5391
mp 5116 5392 2428
mp 5091 5393 2428
mp 1070 5394 2428
mp 1094 5395 2428
mp 4212 5396 2428
* 5 112
* 1 5398
* 69 127
= 1 5400
= 5400 1
* 5087 1
* 5 70
= 5403 5404
spec 86 1 2428
spec 85 5 5406
spec 5405 112 5407
* 1 127
= 5400 5409
= 70 2892
spec 66 5 2428
spec 5411 1 5412
refl 5090
law 5414
subst 5410 59 64 5413 5415
subst 5402 4343 5399 5408 5416
subst 5401 5090 5399 5417 5415
subst 5089 5399 5090 5418 5408
subst 5089 5090 17 5397 5419
mp 4344 5086 5420
mp 4342 2428 5421
intro 5422
gen 5423
mp 4214 4215 5424
intro 5425
dne 5426
mp 4301 2428 5427
intro 5428
gen 5429
mp 4214 4215 5430
intro 5431
dne 5432
mp 4246 2428 5433
intro 5434
gen 5435
mp 4214 4215 5436
intro 5437
dne 5438
intro 5439
intro 5440
gen 5441
gen 5442
gen 5443
gen 5444
mp 2121 4188 5445
intro 5446
s 376
+ 5448 1
= 5449 296
imp 5450 89
all 5451
imp 5452 89
imp 5453 4306
= 297 376
imp 5455 89
all 5456
imp 5457 89
= 2629 1043
= 297 3369
imp 5460 89
all 5461
imp 5462 89
+ 3374 234
= 17 5464
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 5463 5469
imp 5470 89
imp 5471 89
imp 3366 5472
imp 5473 89
imp 5474 89
imp 252 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 2693 4318
imp 5484 89
imp 5485 89
imp 5483 5486
imp 5487 89
imp 5488 89
imp 5459 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5458 5503
imp 5504 89
imp 5454 5505
imp 5506 89
imp 5453 191
imp 5483 3281
imp 5509 89
imp 5510 89
imp 5459 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5458 5525
imp 5526 89
imp 5508 5527
imp 5528 89
= 112 1
imp 5529 5530
imp 5507 5531
s 338
+ 5533 1
= 5534 376
imp 5535 89
all 5536
imp 5537 89
imp 5538 1461
= 3314 338
imp 5540 89
all 5541
imp 5542 89
= 3319 1511
= 169 4543
imp 5545 89
all 5546
imp 5547 89
imp 5548 292
all 5549
all 5550
s 1120
* 5552 5
s 5553
= 297 5554
imp 5555 89
all 5556
imp 5557 89
* 1 5554
+ 5559 234
= 17 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 5558 5565
imp 5566 89
imp 5567 89
imp 5551 5568
imp 5569 89
imp 5570 89
imp 252 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 3394 1544
imp 5580 89
imp 5581 89
imp 5579 5582
imp 5583 89
imp 5584 89
imp 5544 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5543 5599
imp 5600 89
imp 5539 5601
imp 5602 89
imp 5538 191
imp 5579 3500
imp 5605 89
imp 5606 89
imp 5544 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5543 5621
imp 5622 89
imp 5604 5623
imp 5624 89
imp 5625 104
imp 5603 5626
all 5627
s 299
+ 5629 1
= 5630 112
imp 5631 89
all 5632
imp 5633 89
imp 5634 1461
= 113 299
imp 5636 89
all 5637
imp 5638 89
= 1771 1476
= 169 4679
imp 5641 89
all 5642
imp 5643 89
imp 5644 292
all 5645
all 5646
s 3359
* 5648 5
s 5649
= 297 5650
imp 5651 89
all 5652
imp 5653 89
* 1 5650
+ 5655 234
= 17 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5654 5661
imp 5662 89
imp 5663 89
imp 5647 5664
imp 5665 89
imp 5666 89
imp 252 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 1823
imp 5676 89
imp 5677 89
imp 5640 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5639 5692
imp 5693 89
imp 5635 5694
imp 5695 89
imp 5634 191
imp 5675 1848
imp 5698 89
imp 5699 89
imp 5640 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5639 5714
imp 5715 89
imp 5697 5716
imp 5717 89
imp 5718 104
imp 5696 5719
all 5720
all 5721
spec 1874 335 2428
spec 5722 373 5723
spec 5628 17 5724
spec 5532 8 5725
mp 2074 5726 2428
= 3314 234
imp 5728 89
all 5729
imp 5730 89
imp 5731 2043
= 3223 375
imp 5733 89
all 5734
imp 5735 89
= 3228 327
imp 3253 2050
imp 5738 89
imp 5739 89
imp 4280 5740
imp 5741 89
imp 5742 89
imp 5737 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5736 5757
imp 5758 89
imp 5732 5759
imp 5760 89
= 3314 296
imp 5762 89
all 5763
imp 5764 89
imp 5765 191
= 297 375
imp 5767 89
all 5768
imp 5769 89
= 2629 327
imp 4280 3281
imp 5772 89
imp 5773 89
imp 5771 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5770 5788
imp 5789 89
imp 5766 5790
imp 5791 89
= 25 0
imp 5453 5793
+ 375 127
* 59 5795
= 5796 17
imp 5797 89
imp 403 5798
imp 5799 89
imp 5800 89
imp 2693 5801
imp 5802 89
imp 5803 89
imp 5483 5804
imp 5805 89
imp 5806 89
imp 5459 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5458 5821
imp 5822 89
imp 5794 5823
imp 5824 89
imp 5792 5825
imp 5761 5826
imp 1101 1461
imp 1147 3466
imp 5829 89
imp 5830 89
imp 1110 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 1108 5845
imp 5846 89
imp 5828 5847
imp 5848 89
= 1097 376
imp 5850 89
all 5851
imp 5852 89
imp 5853 191
= 3314 337
imp 5855 89
all 5856
imp 5857 89
= 3319 253
imp 1147 3500
imp 5860 89
imp 5861 89
imp 5859 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5858 5876
imp 5877 89
imp 5854 5878
imp 5879 89
imp 5538 216
imp 3394 1692
imp 5882 89
imp 5883 89
imp 5579 5884
imp 5885 89
imp 5886 89
imp 5544 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5543 5901
imp 5902 89
imp 5881 5903
imp 5904 89
imp 5880 5905
imp 5849 5906
all 5907
= 4398 112
imp 5909 89
all 5910
imp 5911 89
imp 5912 1461
= 113 298
imp 5914 89
all 5915
imp 5916 89
= 1771 1035
imp 4443 1823
imp 5919 89
imp 5920 89
imp 5918 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5917 5935
imp 5936 89
imp 5913 5937
imp 5938 89
= 4398 373
imp 5940 89
all 5941
imp 5942 89
imp 5943 191
= 374 298
imp 5945 89
all 5946
imp 5947 89
= 1912 1035
imp 4443 1951
imp 5950 89
imp 5951 89
imp 5949 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5948 5966
imp 5967 89
imp 5944 5968
imp 5969 89
= 5630 373
imp 5971 89
all 5972
imp 5973 89
imp 5974 216
= 374 299
imp 5976 89
all 5977
imp 5978 89
= 1912 1476
imp 5675 2010
imp 5981 89
imp 5982 89
imp 5980 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5979 5997
imp 5998 89
imp 5975 5999
imp 6000 89
imp 5970 6001
imp 5939 6002
all 6003
all 6004
spec 2036 127 2428
spec 6005 112 6006
spec 5908 5 6007
spec 5827 1 6008
mp 1568 6009 2428
mp 1642 6010 2428
mp 1716 5727 6011
intro 6012
intro 6013
intro 6014
gen 6015
gen 6016
gen 6017
gen 6018
gen 6019
mp 2083 5447 6020
intro 6021
s 373
+ 6023 1
= 6024 17
imp 6025 89
all 6026
imp 6027 89
imp 6028 191
= 25 373
imp 6030 89
all 6031
imp 6032 89
= 1033 376
= 297 1923
imp 6035 89
all 6036
imp 6037 89
+ 1928 234
= 17 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6038 6044
imp 6045 89
imp 6046 89
imp 1920 6047
imp 6048 89
imp 6049 89
imp 252 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6058 1735
imp 6059 89
imp 6060 89
imp 6034 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6033 6075
imp 6076 89
imp 6029 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
all 6082
imp 2041 6083
all 6084
imp 465 191
imp 5793 89
all 6087
imp 6088 89
= 1033 0
= 297 239
imp 6091 89
all 6092
imp 6093 89
+ 244 234
= 17 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6094 6100
imp 6101 89
imp 6102 89
imp 443 6103
imp 6104 89
imp 6105 89
imp 252 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 1735
imp 6115 89
imp 6116 89
imp 6090 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6089 6131
imp 6132 89
imp 6086 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
all 6138
ind 2041
imp 469 231
imp 216 89
all 6142
imp 6143 89
= 233 0
imp 6114 412
imp 6146 89
imp 6147 89
imp 6145 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6144 6162
imp 6163 89
imp 6141 6164
imp 6165 89
spec 6136 0 2428
imp 469 6166
spec 435 0 2428
spec 6168 1 6169
= 0 1
imp 6171 89
imp 6172 469
imp 97 6173
spec 210 0 2428
spec 6174 1 6175
spec 97 1 2428
mp 97 6176 6177
refl 0
law 6179
subst 191 0 1 2428 6180
mp 191 2428 6181
intro 6182
mp 6172 6178 6183
mp 469 6170 6184
mp 6166 6167 6185
intro 6186
mp 6138 2428 6187
intro 6188
imp 469 1231
imp 6114 1880
imp 6191 89
imp 6192 89
imp 6145 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6144 6207
imp 6208 89
imp 6190 6209
imp 6210 89
spec 6136 51 2428
= 1 5
refl 1
law 6214
subst 6213 1 0 2428 6215
spec 1312 0 2428
subst 6211 0 1 6216 6217
mp 6211 6212 6218
intro 6219
mp 6138 2428 6220
intro 6221
mp 192 6189 6222
intro 6223
dne 6224
gen 6225
mp 6139 6140 6226
spec 198 1 2428
mp 192 6228 2428
= 1973 112
imp 6230 89
all 6231
imp 6232 89
imp 6233 191
= 113 335
imp 6235 89
all 6236
imp 6237 89
= 1771 338
imp 2007 1848
imp 6240 89
imp 6241 89
imp 6239 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6238 6256
imp 6257 89
imp 6234 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 2115 89
all 6264
= 297 17
imp 6266 89
all 6267
imp 6268 89
imp 6269 191
= 25 234
imp 6271 89
all 6272
imp 6273 89
= 1033 298
imp 1503 1735
imp 6276 89
imp 6277 89
imp 6275 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6274 6292
imp 6293 89
imp 6270 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
spec 6299 1 2428
= 1644 127
imp 6301 89
all 6302
imp 6303 89
imp 6304 191
= 128 296
imp 6306 89
all 6307
imp 6308 89
= 1467 299
imp 1685 4035
imp 6311 89
imp 6312 89
imp 6310 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6309 6327
imp 6328 89
imp 6305 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
= 297 373
imp 6335 89
all 6336
imp 6337 89
imp 6338 191
= 374 234
imp 6340 89
all 6341
imp 6342 89
= 1912 298
imp 1503 1951
imp 6345 89
imp 6346 89
imp 6344 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6343 6361
imp 6362 89
imp 6339 6363
imp 6364 89
imp 6365 89
all 6366
= 3314 17
imp 6368 89
all 6369
imp 6370 89
imp 6371 191
= 25 375
imp 6373 89
all 6374
imp 6375 89
= 1033 327
imp 4280 1735
imp 6378 89
imp 6379 89
imp 6377 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6376 6394
imp 6395 89
imp 6372 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
spec 6401 6 2428
= 5449 234
imp 6403 89
all 6404
imp 6405 89
imp 6406 191
= 3223 376
imp 6408 89
all 6409
imp 6410 89
= 3228 1043
imp 3253 1618
imp 6413 89
imp 6414 89
imp 5483 6415
imp 6416 89
imp 6417 89
imp 6412 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6411 6432
imp 6433 89
imp 6407 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6304 216
imp 1538 1692
imp 6441 89
imp 6442 89
imp 1685 6443
imp 6444 89
imp 6445 89
imp 6310 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 6309 6460
imp 6461 89
imp 6440 6462
imp 6463 89
spec 6437 8 2428
= 5449 5
imp 6466 89
all 6467
imp 6468 89
= 18 0
imp 6469 6470
= 8 376
imp 6472 89
all 6473
imp 6474 89
= 233 1043
* 59 5073
= 6477 17
imp 6478 89
imp 403 6479
imp 6480 89
imp 6481 89
imp 365 6482
imp 6483 89
imp 6484 89
imp 5483 6485
imp 6486 89
imp 6487 89
imp 6476 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6475 6502
imp 6503 89
imp 6471 6504
imp 6505 89
= 1 127
refl 112
law 6508
subst 6507 112 168 2428 6509
= 3314 335
imp 6511 89
all 6512
imp 6513 89
imp 6514 191
= 336 375
imp 6516 89
all 6517
imp 6518 89
= 1578 327
imp 4280 1621
imp 6521 89
imp 6522 89
imp 6520 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6519 6537
imp 6538 89
imp 6515 6539
imp 6540 89
= 5449 335
imp 6542 89
all 6543
imp 6544 89
imp 6545 5793
= 336 376
imp 6547 89
all 6548
imp 6549 89
= 1578 1043
imp 1614 5801
imp 6552 89
imp 6553 89
imp 5483 6554
imp 6555 89
imp 6556 89
imp 6551 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6550 6571
imp 6572 89
imp 6546 6573
imp 6574 89
imp 6541 6575
imp 4301 6576
imp 4305 1461
imp 1147 3256
imp 6579 89
imp 6580 89
imp 4312 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 4311 6595
imp 6596 89
imp 6578 6597
imp 6598 89
= 1097 296
imp 6600 89
all 6601
imp 6602 89
imp 6603 191
= 297 337
imp 6605 89
all 6606
imp 6607 89
= 2629 253
imp 1147 3281
imp 6610 89
imp 6611 89
imp 6609 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6608 6626
imp 6627 89
imp 6604 6628
imp 6629 89
= 5534 296
imp 6631 89
all 6632
imp 6633 89
imp 6634 216
= 297 338
imp 6636 89
all 6637
imp 6638 89
= 2629 1511
imp 2693 1692
imp 6641 89
imp 6642 89
imp 5579 6643
imp 6644 89
imp 6645 89
imp 6640 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6639 6660
imp 6661 89
imp 6635 6662
imp 6663 89
imp 6630 6664
imp 6599 6665
all 6666
spec 6005 17 6006
spec 6667 5 6668
spec 6577 1 6669
mp 4246 6670 2428
mp 6365 6671 2428
subst 6506 168 112 6510 6672
mp 6464 6465 6673
intro 6674
mp 6439 2428 6675
intro 6676
gen 6677
mp 6367 6402 6678
intro 6679
dne 6680
mp 6334 2428 6681
intro 6682
gen 6683
mp 6265 6300 6684
intro 6685
dne 6686
mp 6263 2428 6687
intro 6688
gen 6689
mp 196 6229 6690
intro 6691
dne 6692
mp 6082 2428 6693
intro 6694
+ 276 1
= 6696 5
imp 6697 89
all 6698
imp 6699 89
imp 6700 1231
= 8 168
imp 6702 89
all 6703
imp 6704 89
= 233 296
= 169 1511
imp 6707 89
all 6708
imp 6709 89
imp 6710 292
all 6711
all 6712
* 5629 5
s 6714
= 297 6715
imp 6716 89
all 6717
imp 6718 89
* 1 6715
+ 6720 234
= 17 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6719 6726
imp 6727 89
imp 6728 89
imp 6713 6729
imp 6730 89
imp 6731 89
imp 252 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 1880
imp 6741 89
imp 6742 89
imp 6706 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6705 6757
imp 6758 89
imp 6701 6759
imp 6760 89
spec 6080 51 2428
= 6024 5
imp 6763 89
all 6764
imp 6765 89
imp 6766 1231
= 8 373
imp 6768 89
all 6769
imp 6770 89
= 233 376
imp 6058 1880
imp 6773 89
imp 6774 89
imp 6772 6775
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
imp 6786 89
all 6787
imp 6788 89
imp 6771 6789
imp 6790 89
imp 6767 6791
imp 6792 89
spec 1312 6 2428
subst 6793 0 1 6216 6794
mp 6761 6762 6795
intro 6796
mp 6082 2428 6797
intro 6798
mp 192 6695 6799
intro 6800
dne 6801
gen 6802
intro 6803
gen 6804
mp 6085 6227 6805
mp 2042 6022 6806
intro 6807
imp 1765 89
= 112 17
imp 6810 89
= 17 112
imp 6812 89
imp 5530 89
= 336 5
imp 6815 89
all 6816
imp 6817 89
imp 6814 6818
imp 853 6819
spec 210 17 2428
spec 6820 112 6821
= 297 5
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
= 8 234
imp 6828 89
all 6829
imp 6830 89
imp 6827 6831
spec 1316 112 2428
spec 6832 17 6833
mp 6809 6834 2428
mp 1770 6822 6835
= 1 112
refl 17
law 6838
subst 6837 17 112 2428 6839
mp 6810 2428 6840
intro 6841
mp 6813 6836 6842
imp 1648 6470
imp 1614 6482
imp 6845 89
imp 6846 89
imp 1685 6847
imp 6848 89
imp 6849 89
imp 1650 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 785 6864
imp 6865 89
imp 6844 6866
imp 6867 89
imp 1572 1461
imp 1503 2476
imp 6870 89
imp 6871 89
imp 1579 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 1577 6886
imp 6887 89
imp 6869 6888
imp 6889 89
imp 1460 2043
imp 1503 3097
imp 6892 89
imp 6893 89
imp 1468 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 1466 6908
imp 6909 89
imp 6891 6910
imp 6911 89
= 4059 234
imp 5731 4306
imp 4280 4321
imp 6915 89
imp 6916 89
imp 5737 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 5736 6931
imp 6932 89
imp 6914 6933
imp 6934 89
= 113 0
imp 5453 6936
+ 337 127
* 59 6938
= 6939 17
imp 6940 89
imp 403 6941
imp 6942 89
imp 6943 89
imp 2693 6944
imp 6945 89
imp 6946 89
imp 5483 6947
imp 6948 89
imp 6949 89
imp 5459 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 5458 6964
imp 6965 89
imp 6937 6966
imp 6967 89
imp 5792 6968
imp 6935 6969
imp 6913 6970
+ 296 17
= 6972 375
imp 6973 5907
all 6974
+ 376 17
= 6976 337
imp 5120 1461
imp 4594 1544
imp 6979 89
imp 6980 89
imp 4443 6981
imp 6982 89
imp 6983 89
imp 5126 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 5125 6998
imp 6999 89
imp 6978 7000
imp 7001 89
= 4398 338
imp 7003 89
all 7004
imp 7005 89
imp 7006 191
= 1097 298
imp 7008 89
all 7009
imp 7010 89
+ 1511 112
= 7012 1035
= 336 5554
imp 7014 89
all 7015
imp 7016 89
+ 5559 127
= 17 7018
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
imp 7017 7023
imp 7024 89
imp 7025 89
imp 5551 7026
imp 7027 89
imp 7028 89
imp 252 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 1618
imp 7038 89
imp 7039 89
imp 4443 7040
imp 7041 89
imp 7042 89
imp 7013 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7011 7057
imp 7058 89
imp 7007 7059
imp 7060 89
= 5630 338
imp 7062 89
all 7063
imp 7064 89
imp 7065 216
= 1097 299
imp 7067 89
all 7068
imp 7069 89
= 7012 1476
imp 7037 1692
imp 7072 89
imp 7073 89
imp 5675 7074
imp 7075 89
imp 7076 89
imp 7071 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7070 7091
imp 7092 89
imp 7066 7093
imp 7094 89
imp 7061 7095
imp 7002 7096
imp 6977 7097
all 7098
all 7099
= 1455 298
= 4521 127
imp 7102 89
all 7103
imp 7104 89
imp 7105 1461
= 128 327
imp 7107 89
all 7108
imp 7109 89
= 1467 1156
imp 4570 1547
imp 7112 89
imp 7113 89
imp 7111 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7110 7128
imp 7129 89
imp 7106 7130
imp 7131 89
= 4521 335
imp 7133 89
all 7134
imp 7135 89
imp 7136 191
= 336 327
imp 7138 89
all 7139
imp 7140 89
= 1578 1156
imp 4570 1621
imp 7143 89
imp 7144 89
imp 7142 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7141 7159
imp 7160 89
imp 7137 7161
imp 7162 89
+ 1921 1
= 7164 335
imp 7165 89
all 7166
imp 7167 89
imp 7168 216
= 336 1043
imp 7170 89
all 7171
imp 7172 89
= 1578 1157
= 169 4790
imp 7175 89
all 7176
imp 7177 89
imp 7178 292
all 7179
all 7180
s 4543
* 7182 5
s 7183
= 297 7184
imp 7185 89
all 7186
imp 7187 89
* 1 7184
+ 7189 234
= 17 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7188 7195
imp 7196 89
imp 7197 89
imp 7181 7198
imp 7199 89
imp 7200 89
imp 252 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 1695
imp 7210 89
imp 7211 89
imp 7174 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 7173 7226
imp 7227 89
imp 7169 7228
imp 7229 89
imp 7163 7230
imp 7132 7231
imp 7101 7232
all 7233
all 7234
all 7235
spec 1723 127 2428
spec 7236 112 7237
spec 7100 1 7238
spec 6975 17 7239
spec 6971 5 7240
mp 1908 7241 2428
mp 6912 7242 2428
mp 6890 7243 2428
mp 6868 2428 7244
intro 7245
gen 7246
mp 1910 6843 7247
intro 7248
dne 7249
mp 2031 2428 7250
intro 7251
imp 1648 191
imp 1685 1621
imp 7254 89
imp 7255 89
imp 1650 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 785 7270
imp 7271 89
imp 7253 7272
imp 7273 89
= 1 18
= 13 51
= 374 112
imp 7277 89
all 7278
imp 7279 89
imp 7280 1231
= 113 112
imp 7282 89
all 7283
imp 7284 89
= 1771 375
imp 1820 1288
imp 7287 89
imp 7288 89
imp 1070 7289
imp 7290 89
imp 7291 89
imp 7286 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7285 7306
imp 7307 89
imp 7281 7308
imp 7309 89
imp 7280 1461
imp 1070 1823
imp 7312 89
imp 7313 89
imp 7286 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7285 7328
imp 7329 89
imp 7311 7330
imp 7331 89
= 336 127
imp 7333 89
all 7334
imp 7335 89
imp 7336 2043
= 128 127
imp 7338 89
all 7339
imp 7340 89
= 1467 337
imp 1796 3097
imp 7343 89
imp 7344 89
imp 7342 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 7341 7359
imp 7360 89
imp 7337 7361
imp 7362 89
imp 7336 191
imp 1796 4035
imp 7365 89
imp 7366 89
imp 7342 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7341 7381
imp 7382 89
imp 7364 7383
imp 7384 89
= 17 1
imp 7385 7386
imp 7363 7387
= 297 234
imp 7389 89
all 7390
imp 7391 89
imp 7392 1461
= 3223 234
imp 7394 89
all 7395
imp 7396 89
= 3228 298
imp 1503 3256
imp 7399 89
imp 7400 89
imp 7398 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7397 7415
imp 7416 89
imp 7393 7417
imp 7418 89
imp 7392 191
imp 1503 6415
imp 7421 89
imp 7422 89
imp 7398 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7397 7437
imp 7438 89
imp 7420 7439
imp 7440 89
imp 7441 104
imp 7419 7442
all 7443
= 3314 112
imp 7445 89
all 7446
imp 7447 89
imp 7448 1461
= 113 375
imp 7450 89
all 7451
imp 7452 89
= 1771 327
imp 4280 1823
imp 7455 89
imp 7456 89
imp 7454 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7453 7471
imp 7472 89
imp 7449 7473
imp 7474 89
imp 7448 191
imp 4280 1848
imp 7477 89
imp 7478 89
imp 7454 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7453 7493
imp 7494 89
imp 7476 7495
imp 7496 89
imp 7497 104
imp 7475 7498
all 7499
all 7500
spec 1874 17 2428
spec 7501 17 7502
spec 7444 5 7503
spec 7388 51 7504
= 7 127
imp 7506 89
all 7507
imp 7508 89
imp 7509 2043
= 1467 127
imp 1258 3097
imp 7512 89
imp 7513 89
imp 7511 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 853 7528
imp 7529 89
imp 7510 7530
imp 7531 89
subst 7532 112 17 2428 2428
mp 7332 7505 7533
spec 1901 17 2428
mp 7310 7534 7535
subst 2438 5 51 7536 2841
= 456 51
imp 1642 191
imp 1572 7539
imp 6398 191
imp 6371 7541
all 7542
spec 1760 112 2428
spec 7543 168 7544
spec 7540 1 7545
= 7 335
imp 7547 89
all 7548
imp 7549 89
subst 6507 112 17 2428 6509
spec 92 168 2428
subst 7550 17 112 7551 7552
mp 1906 7546 7553
mp 1972 7554 2428
subst 6213 1 0 7555 6215
subst 7538 0 1 7556 2900
subst 7276 51 5 7537 7557
refl 8
law 7559
subst 7275 8 51 7558 7560
imp 7550 1231
= 1578 127
imp 1614 1288
imp 7564 89
imp 7565 89
imp 1258 7566
imp 7567 89
imp 7568 89
imp 7563 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 6818 7583
imp 7584 89
imp 7562 7585
imp 7586 89
= 373 193
subst 7588 17 112 7551 3769
spec 1901 168 2428
subst 7587 168 373 7589 7590
subst 7274 51 8 7561 7591
mp 2031 2428 7592
intro 7593
mp 6811 7252 7594
intro 7595
dne 7596
mp 2031 2428 7597
intro 7598
= 13 0
imp 1460 191
imp 1503 4035
imp 7602 89
imp 7603 89
imp 1468 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 1466 7618
imp 7619 89
imp 7601 7620
imp 7621 89
imp 7622 191
imp 1460 7623
spec 7543 17 7544
spec 7624 5 7625
mp 1765 7626 2428
mp 1844 7627 2428
subst 2438 5 0 7628 2841
= 2 0
= 113 373
imp 7631 89
all 7632
imp 7633 89
imp 853 6826
imp 1460 7635
= 3314 5
imp 7637 89
all 7638
imp 7639 89
imp 108 7640
imp 6371 7641
all 7642
spec 125 373 2428
spec 7643 17 7644
spec 7636 168 7645
mp 1765 7646 2428
spec 102 17 2428
mp 7634 7647 7648
mp 1906 7546 7649
mp 1972 7650 2428
subst 6213 1 0 7651 6215
add0 0
law 7653
subst 7630 0 1 7652 7654
subst 7600 0 5 7629 7655
subst 7275 8 0 7656 7560
= 1644 5
imp 7658 89
all 7659
imp 7660 89
imp 7661 231
= 8 296
imp 7663 89
all 7664
imp 7665 89
= 233 299
imp 1685 412
imp 7668 89
imp 7669 89
imp 7667 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7666 7684
imp 7685 89
imp 7662 7686
imp 7687 89
imp 7661 7688
spec 435 373 2428
spec 7689 168 7690
= 1644 6
imp 7692 89
all 7693
imp 7694 89
imp 6826 7695
spec 175 373 2428
spec 7696 17 7697
mp 1765 7698 2428
mp 1977 7691 7699
subst 7274 0 8 7657 7700
mp 2031 2428 7701
intro 7702
mp 6809 7599 7703
intro 7704
dne 7705
intro 7706
intro 7707
gen 7708
gen 7709
gen 7710
gen 7711
mp 2037 6808 7712
intro 7713
spec 1031 1 2428
= 169 17
imp 7716 89
all 7717
imp 7718 89
imp 7719 1231
= 25 17
imp 7721 89
all 7722
imp 7723 89
= 1033 234
imp 1094 1288
imp 7726 89
imp 7727 89
imp 326 7728
imp 7729 89
imp 7730 89
imp 7725 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7724 7745
imp 7746 89
imp 7720 7747
imp 7748 89
* 52 51
= 7750 1
+ 5 0
= 7752 5
= 3751 17
= 1283 5
imp 7755 7310
imp 1341 7756
imp 1437 7757
imp 1437 7758
imp 7754 7759
= 3753 112
= 297 378
imp 7762 89
all 7763
imp 7764 89
+ 383 234
= 17 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7765 7771
imp 7772 89
imp 7773 89
imp 372 7774
imp 7775 89
imp 7776 89
imp 252 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
= 336 378
imp 7786 89
all 7787
imp 7788 89
+ 383 127
= 17 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7789 7795
imp 7796 89
imp 7797 89
imp 372 7798
imp 7799 89
imp 7800 89
imp 252 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7336 1231
imp 1538 1288
imp 7811 89
imp 7812 89
imp 1796 7813
imp 7814 89
imp 7815 89
imp 7342 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
imp 7341 7830
imp 7831 89
imp 7810 7832
imp 7833 89
imp 1284 7834
imp 1341 7835
imp 7809 7836
imp 7785 7837
imp 7761 7838
all 7839
+ 127 0
= 7841 127
imp 7392 1231
imp 3253 1288
imp 7844 89
imp 7845 89
imp 1503 7846
imp 7847 89
imp 7848 89
imp 7398 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7397 7863
imp 7864 89
imp 7843 7865
imp 7866 89
imp 1284 7867
imp 1341 7868
imp 365 7869
imp 1258 7870
imp 7842 7871
all 7872
all 7873
= 3314 375
imp 7875 89
all 7876
imp 7877 89
imp 7878 1231
= 1104 375
imp 7880 89
all 7881
imp 7882 89
= 1109 327
imp 1184 1288
imp 7885 89
imp 7886 89
imp 4280 7887
imp 7888 89
imp 7889 89
imp 7884 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7883 7904
imp 7905 89
imp 7879 7906
imp 7907 89
imp 1284 7908
imp 403 7909
imp 1094 7910
imp 326 7911
imp 7725 7912
all 7913
all 7914
all 7915
= 1097 337
imp 7917 89
all 7918
imp 7919 89
imp 7920 1102
= 4528 337
imp 7922 89
all 7923
imp 7924 89
= 4533 253
imp 1147 5129
imp 7927 89
imp 7928 89
imp 7926 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 7925 7943
imp 7944 89
imp 7921 7945
imp 7946 89
imp 1096 7947
imp 403 7948
imp 1820 7949
imp 1070 7950
imp 7286 7951
all 7952
all 7953
all 7954
all 7955
imp 1096 4464
imp 403 7957
imp 1094 7958
imp 1796 7959
imp 2094 7960
all 7961
all 7962
all 7963
all 7964
all 7965
spec 1225 5 2428
spec 7966 5 7967
spec 7956 51 7968
spec 7916 0 7969
spec 7874 1 7970
spec 7840 1 7971
spec 7760 51 7972
add0 5
law 7974
mp 7753 7973 7975
mp 987 7976 2428
mp 987 7977 2428
mp 455 7978 2428
* 5 51
* 7980 51
= 7981 1
spec 53 1 2428
= 7981 52
refl 7750
law 7985
subst 7984 52 1 7983 7986
subst 7982 52 1 7983 7987
mp 7751 7979 7988
mp 7749 2428 7989
intro 7990
gen 7991
mp 1030 7715 7992
intro 7993
dne 7994
gen 7995
mp 1902 7714 7996
intro 7997
imp 5175 89
all 7999
spec 1031 127 2428
= 127 112
imp 403 89
all 8003
spec 1031 17 2428
= 234 127
= 69 193
imp 8007 89
all 8008
= 59 0
imp 8010 89
spec 198 59 2428
= 0 59
imp 469 6172
spec 189 0 2428
spec 8014 59 8015
= 456 148
imp 8017 89
all 8018
imp 8019 89
imp 469 8020
imp 716 8021
spec 476 5 2428
spec 8022 1 8023
imp 4519 469
spec 1726 375 2428
spec 8025 5 8026
mp 1820 8027 2428
mp 465 8024 8028
imp 4212 469
spec 1726 112 2428
spec 8030 1 8031
mp 403 8032 2428
mp 469 8029 8033
mp 473 8016 8034
= 1 69
refl 59
law 8037
subst 8036 59 0 2428 8038
mp 8013 8035 8039
intro 8040
mp 8011 8012 8041
= 375 234
* 375 193
* 234 193
= 8044 8045
* 337 193
= 8047 8044
= 337 375
imp 8048 8049
* 298 193
= 8051 221
= 298 5
imp 8052 8053
all 8054
spec 229 375 2428
spec 8055 234 8056
spec 8050 1 8057
* 337 1
* 375 1
= 8059 8060
* 337 572
= 8062 1
* 69 375
* 234 69
* 572 337
= 8066 1
= 127 1
* 69 234
* 572 375
= 8070 1
* 17 234
* 5 8072
* 375 572
= 1 8074
= 8074 1
* 234 5087
* 17 112
* 375 8078
= 8079 1
* 234 17
* 5 8081
* 375 112
* 17 8083
= 8084 70
* 1 375
= 8060 8086
spec 66 234 2428
spec 8087 17 8088
refl 8082
law 8090
subst 8085 8081 8072 8089 8091
* 5 234
* 8093 17
* 17 375
* 8095 1
* 17 8060
= 8096 8097
* 148 1
* 112 59
= 8099 8100
all 8101
spec 86 5 2428
spec 8102 234 8103
spec 8098 17 8104
* 234 5
* 8106 17
* 375 17
* 8108 112
= 8109 3927
spec 8087 5 8088
refl 8107
law 8112
subst 8110 8106 8093 8111 8113
= 1 8109
* 8108 1
* 375 70
= 8116 8117
* 337 5
* 8119 1
* 337 59
= 8120 8121
all 8122
spec 86 234 2428
spec 8123 5 8124
spec 8118 17 8125
subst 8115 8107 8077 8126 8113
subst 8080 8107 8094 8114 8127
subst 8080 8094 8082 8105 8128
subst 8080 8082 8073 8092 8129
= 8074 8060
= 478 3927
spec 66 17 2428
spec 8132 5 8133
refl 8065
law 8135
subst 8131 69 5087 8134 8136
subst 8076 8077 8073 8130 8137
subst 8075 8065 8073 8138 8136
* 5087 234
* 8078 1
* 17 478
= 8141 8142
spec 8102 17 8103
spec 8143 234 8144
= 8070 8086
refl 8069
law 8147
subst 8146 69 5087 8134 8148
subst 8071 8140 8073 8145 8149
subst 8071 8073 8065 8139 8150
= 1 8070
= 3314 1478
imp 8153 89
all 8154
imp 8155 89
+ 1483 375
= 17 8157
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 8156 8162
imp 8163 89
imp 8164 89
imp 1475 8165
imp 8166 89
imp 8167 89
imp 252 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
= 6938 298
+ 298 234
= 8178 327
= 1097 1159
imp 8180 89
all 8181
imp 8182 89
+ 1164 337
= 17 8184
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
imp 8183 8189
imp 8190 89
imp 8191 89
imp 1155 8192
imp 8193 89
imp 8194 89
imp 252 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
* 478 375
= 8204 127
imp 5175 8205
imp 8176 8206
imp 8203 8207
imp 8179 8208
imp 5258 8209
+ 327 375
= 8211 253
= 4398 1122
imp 8213 89
all 8214
imp 8215 89
+ 1127 298
= 17 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8216 8222
imp 8223 89
imp 8224 89
imp 1118 8225
imp 8226 89
imp 8227 89
imp 252 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
= 4313 234
imp 4396 8237
imp 1184 8238
imp 8236 8239
imp 8212 8240
imp 5301 8241
all 8242
= 298 0
imp 5313 8244
* 59 1156
= 8246 17
imp 8247 89
imp 403 8248
imp 8249 89
imp 8250 89
imp 5345 8251
imp 8252 89
imp 8253 89
imp 4928 8254
imp 8255 89
imp 8256 89
imp 5321 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 5319 8271
imp 8272 89
imp 8245 8273
imp 8274 89
+ 253 337
= 8276 1035
imp 4519 1186
imp 4594 8278
imp 4443 8279
imp 8277 8280
imp 8275 8281
all 8282
all 8283
= 4987 1156
imp 8285 89
all 8286
imp 8287 89
= 327 0
imp 8288 8289
+ 1156 1
= 8291 1119
imp 8292 89
all 8293
imp 8294 89
+ 1111 112
= 8296 4409
= 336 4903
imp 8298 89
all 8299
imp 8300 89
+ 4908 127
= 17 8302
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 8301 8307
imp 8308 89
imp 8309 89
imp 4900 8310
imp 8311 89
imp 8312 89
imp 252 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
* 59 1119
= 8322 17
imp 8323 89
imp 403 8324
imp 8325 89
imp 8326 89
imp 8321 8327
imp 8328 89
imp 8329 89
imp 5033 8330
imp 8331 89
imp 8332 89
imp 8297 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8295 8347
imp 8348 89
imp 8290 8349
imp 8350 89
imp 403 4596
imp 4730 8352
imp 4570 8353
imp 5192 8354
imp 8351 8355
all 8356
all 8357
all 8358
+ 3359 1
= 8360 1119
imp 8361 89
all 8362
imp 8363 89
imp 8364 1102
+ 1119 1
= 8366 1148
imp 8367 89
all 8368
imp 8369 89
+ 4409 112
= 8371 4535
v n22
= 169 8373
imp 8374 89
all 8375
imp 8376 89
imp 8377 292
all 8378
all 8379
s 4893
* 8381 5
s 8382
= 297 8383
imp 8384 89
all 8385
imp 8386 89
* 1 8383
+ 8388 234
= 17 8389
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
imp 8387 8394
imp 8395 89
imp 8396 89
imp 8380 8397
imp 8398 89
imp 8399 89
imp 252 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
= 336 5008
imp 8409 89
all 8410
imp 8411 89
+ 5013 127
= 17 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 8412 8418
imp 8419 89
imp 8420 89
imp 5005 8421
imp 8422 89
imp 8423 89
imp 252 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8432 1190
imp 8433 89
imp 8434 89
imp 8408 8435
imp 8436 89
imp 8437 89
imp 8372 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 8370 8452
imp 8453 89
imp 8365 8454
imp 8455 89
imp 4841 1443
imp 4706 8457
imp 5234 8458
imp 8456 8459
all 8460
all 8461
all 8462
all 8463
+ 4543 1
= 8465 375
imp 8466 89
all 8467
imp 8468 89
imp 8469 1102
= 1104 1111
imp 8471 89
all 8472
imp 8473 89
= 1109 4671
v n23
= 169 8476
imp 8477 89
all 8478
imp 8479 89
imp 8480 292
all 8481
all 8482
s 4998
* 8484 5
s 8485
= 297 8486
imp 8487 89
all 8488
imp 8489 89
* 1 8486
+ 8491 234
= 17 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 8490 8497
imp 8498 89
imp 8499 89
imp 8483 8500
imp 8501 89
imp 8502 89
imp 252 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 8511 1193
imp 8512 89
imp 8513 89
imp 8475 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 8474 8528
imp 8529 89
imp 8470 8530
imp 8531 89
= 1033 1148
imp 4817 1444
imp 8533 8534
imp 8532 8535
all 8536
all 8537
all 8538
all 8539
all 8540
spec 1453 298 2428
spec 8541 337 8542
spec 8464 234 8543
spec 8359 127 8544
spec 8284 112 8545
spec 8243 17 8546
spec 8210 5 8547
mp 5216 8548 2428
mp 8177 8549 2428
mp 8176 8550 2428
mp 1796 8551 2428
mp 365 8552 2428
subst 8152 8069 112 8553 8148
subst 8068 8069 8065 8151 8554
imp 5186 4662
imp 4570 4739
imp 8557 89
imp 8558 89
imp 5192 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 5191 8573
imp 8574 89
imp 8556 8575
imp 8576 89
imp 5228 4773
imp 4706 4850
imp 8579 89
imp 8580 89
imp 5234 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 5233 8595
imp 8596 89
imp 8578 8597
imp 8598 89
* 478 337
= 8600 127
imp 5175 8601
imp 8176 8602
imp 8203 8603
imp 8179 8604
imp 8599 8605
imp 5271 8244
imp 4952 8251
imp 8608 89
imp 8609 89
imp 4817 8610
imp 8611 89
imp 8612 89
imp 5277 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 5276 8627
imp 8628 89
imp 8607 8629
imp 8630 89
= 1185 234
imp 4396 8632
imp 1184 8633
imp 8236 8634
imp 8212 8635
imp 8631 8636
all 8637
imp 5313 8289
imp 5345 8327
imp 8640 89
imp 8641 89
imp 4928 8642
imp 8643 89
imp 8644 89
imp 5321 8645
imp 8646 89
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 5319 8659
imp 8660 89
imp 8639 8661
imp 8662 89
imp 4519 4596
imp 4594 8664
imp 4443 8665
imp 8277 8666
imp 8663 8667
all 8668
all 8669
= 253 0
imp 8288 8671
* 59 1148
= 8673 17
imp 8674 89
imp 403 8675
imp 8676 89
imp 8677 89
imp 8321 8678
imp 8679 89
imp 8680 89
imp 5033 8681
imp 8682 89
imp 8683 89
imp 8297 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8295 8698
imp 8699 89
imp 8672 8700
imp 8701 89
imp 403 4732
imp 4730 8703
imp 4570 8704
imp 5192 8705
imp 8702 8706
all 8707
all 8708
all 8709
spec 8464 375 8543
spec 8710 127 8711
spec 8670 112 8712
spec 8638 17 8713
spec 8606 5 8714
mp 8577 8715 2428
mp 8177 8716 2428
mp 8176 8717 2428
mp 1796 8718 2428
mp 365 8719 2428
subst 8067 112 8065 8555 8720
* 5 8095
= 1 8066
* 5087 375
spec 8143 375 8144
* 1 337
= 8066 8726
refl 8064
law 8728
subst 8727 69 5087 8134 8729
subst 8067 8724 8722 8725 8730
subst 8723 8064 8722 8731 8729
* 375 5087
* 337 8078
= 8734 1
* 5 8108
* 337 112
* 17 8737
= 8738 70
= 8059 8726
spec 66 375 2428
spec 8740 17 8741
refl 8736
law 8743
subst 8739 8108 8095 8742 8744
* 5 375
* 8746 17
* 17 337
* 8748 1
* 17 8059
= 8749 8750
spec 8102 375 8103
spec 8751 17 8752
* 375 5
* 8754 17
* 337 17
* 8756 112
= 8757 3927
spec 8740 5 8741
refl 8755
law 8760
subst 8758 8754 8746 8759 8761
= 1 8757
* 8756 1
* 337 70
= 8764 8765
* 298 5
* 8767 1
* 298 59
= 8768 8769
all 8770
spec 86 375 2428
spec 8771 5 8772
spec 8766 17 8773
subst 8763 8755 8733 8774 8761
subst 8735 8755 8747 8762 8775
subst 8735 8747 8736 8753 8776
subst 8735 8736 8722 8745 8777
= 8062 8059
* 375 69
refl 8780
law 8781
subst 8779 69 5087 8134 8782
subst 8063 8733 8722 8778 8783
subst 8063 8722 8064 8732 8784
subst 8063 8064 8065 8721 8785
subst 8061 69 193 2428 8786
mp 8046 8058 8787
mp 8043 2428 8788
intro 8789
gen 8790
mp 8009 8042 8791
intro 8792
dne 8793
mp 8006 2428 8794
intro 8795
gen 8796
mp 8004 8005 8797
intro 8798
dne 8799
mp 8002 2428 8800
intro 8801
gen 8802
mp 8000 8001 8803
intro 8804
dne 8805
mp 6810 2428 8806
intro 8807
gen 8808
mp 8000 8001 8809
intro 8810
dne 8811
mp 37 2428 8812
intro 8813
gen 8814
mp 1769 6835 8815
intro 8816
dne 8817
mp 104 2428 8818
intro 8819
spec 7624 1 7625
mp 1765 8821 2428
mp 1869 8822 2428
subst 6213 1 0 8823 6215
subst 7386 0 1 8824 7628
mp 104 2428 8825
intro 8826
mp 6809 8820 8827
intro 8828
dne 8829
intro 8830
intro 8831
gen 8832
gen 8833
gen 8834
gen 8835
mp 1875 7998 8836
intro 8837
mp 1732 2428 2428
intro 8839
intro 8840
mp 1755 2428 8841
intro 8842
dne 8843
mp 1731 8844 2428
intro 8845
intro 8846
gen 8847
gen 8848
gen 8849
mp 1761 8838 8850
intro 8851
imp 1368 469
all 8853
imp 1726 8854
all 8855
imp 1341 469
all 8857
ind 1726
spec 1343 1 2428
mp 1341 8860 2428
subst 6213 1 51 8861 6215
spec 460 0 2428
subst 469 51 1 8862 8863
intro 8864
gen 8865
mp 8858 8859 8866
= 169 338
imp 8868 89
all 8869
imp 8870 89
imp 8871 292
all 8872
all 8873
* 1643 5
s 8875
= 374 8876
imp 8877 89
all 8878
imp 8879 89
* 1 8876
+ 8881 112
= 17 8882
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
imp 8880 8887
imp 8888 89
imp 8889 89
imp 8874 8890
imp 8891 89
imp 8892 89
imp 252 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
= 5 527
imp 8902 89
imp 403 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 8901 8908
spec 1412 5 2428
spec 8909 1 8910
mp 1368 8911 2428
subst 2438 5 1403 2428 2841
= 456 373
imp 8914 89
all 8915
imp 8916 89
= 456 335
imp 8918 89
all 8919
imp 8920 89
= 456 786
imp 8922 89
all 8923
imp 8924 89
imp 469 8925
imp 8921 8926
spec 476 168 2428
spec 8927 1 8928
spec 460 17 2428
mp 8917 8929 8930
imp 403 469
spec 8932 1 2428
mp 1402 8933 2428
mp 469 8931 8934
subst 469 1403 5 8913 8935
intro 8936
mp 1404 2428 2428
intro 8938
intro 8939
mp 1406 2428 8940
intro 8941
dne 8942
mp 1404 8937 8943
intro 8944
mp 1402 2428 2428
intro 8946
intro 8947
mp 1406 2428 8948
intro 8949
dne 8950
mp 1402 8945 8951
intro 8952
mp 1407 8953 2428
mp 465 2428 8954
intro 8955
gen 8956
mp 1409 8912 8957
intro 8958
dne 8959
intro 8960
gen 8961
intro 8962
gen 8963
mp 8856 8867 8964
mp 1727 8852 8965
intro 8966
imp 5453 6470
imp 2693 6482
imp 8969 89
imp 8970 89
imp 5483 8971
imp 8972 89
imp 8973 89
imp 5459 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 5458 8988
imp 8989 89
imp 8968 8990
imp 8991 89
+ 112 17
= 8993 0
imp 5538 8994
* 59 5217
= 8996 17
imp 8997 89
imp 403 8998
imp 8999 89
imp 9000 89
imp 3394 9001
imp 9002 89
imp 9003 89
imp 5579 9004
imp 9005 89
imp 9006 89
imp 5544 9007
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
imp 5543 9021
imp 9022 89
imp 8995 9023
imp 9024 89
imp 7065 6145
* 59 5259
= 9027 17
imp 9028 89
imp 403 9029
imp 9030 89
imp 9031 89
imp 7037 9032
imp 9033 89
imp 9034 89
imp 5675 9035
imp 9036 89
imp 9037 89
imp 7071 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 9049 89
all 9050
imp 9051 89
imp 7070 9052
imp 9053 89
imp 9026 9054
imp 9055 89
* 296 1
* 377 9057
* 9058 233
* 338 17
= 9059 9060
* 299 112
s 9062
+ 9063 1
= 9064 6715
imp 9065 89
all 9066
imp 9067 89
+ 6720 9062
= 17 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 9068 9074
imp 9075 89
imp 9076 89
imp 6713 9077
imp 9078 89
imp 9079 89
imp 252 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
* 1043 127
s 9089
+ 9090 1
= 9091 1923
imp 9092 89
all 9093
imp 9094 89
+ 1928 9089
= 17 9096
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
imp 9095 9101
imp 9102 89
imp 9103 89
imp 1920 9104
imp 9105 89
imp 9106 89
imp 252 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
* 1511 234
s 9116
+ 9117 1
= 9118 1589
imp 9119 89
all 9120
imp 9121 89
+ 1594 9116
= 17 9123
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 9122 9128
imp 9129 89
imp 9130 89
imp 1586 9131
imp 9132 89
imp 9133 89
imp 252 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
+ 376 296
= 9143 338
+ 338 376
= 9145 299
* 1476 375
s 9147
+ 9148 1
= 9149 1660
imp 9150 89
all 9151
imp 9152 89
+ 1665 9147
= 17 9154
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
imp 9153 9159
imp 9160 89
imp 9161 89
imp 1657 9162
imp 9163 89
imp 9164 89
imp 252 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
= 374 1923
imp 9174 89
all 9175
imp 9176 89
+ 1928 112
= 17 9178
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
imp 9177 9183
imp 9184 89
imp 9185 89
imp 1920 9186
imp 9187 89
imp 9188 89
imp 252 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
* 9060 1
* 9198 1686
= 9199 9062
= 7164 299
imp 9201 89
all 9202
imp 9203 89
= 1686 0
imp 9204 9205
= 4398 1043
imp 9207 89
all 9208
imp 9209 89
+ 1476 112
= 9211 1157
= 336 5650
imp 9213 89
all 9214
imp 9215 89
+ 5655 127
= 17 9217
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
imp 9216 9222
imp 9223 89
imp 9224 89
imp 5647 9225
imp 9226 89
imp 9227 89
imp 252 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
+ 327 298
* 59 9237
= 9238 17
imp 9239 89
imp 403 9240
imp 9241 89
imp 9242 89
imp 9236 9243
imp 9244 89
imp 9245 89
imp 7209 9246
imp 9247 89
imp 9248 89
imp 9212 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9210 9263
imp 9264 89
imp 9206 9265
imp 9266 89
imp 9200 9267
imp 9197 9268
imp 9142 9269
imp 9173 9270
imp 9146 9271
+ 299 338
= 9273 1043
* 1157 337
s 9275
+ 9276 1
= 9277 3369
imp 9278 89
all 9279
imp 9280 89
+ 3374 9275
= 17 9282
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
imp 9281 9287
imp 9288 89
imp 9289 89
imp 3366 9290
imp 9291 89
imp 9292 89
imp 252 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
= 374 1589
imp 9302 89
all 9303
imp 9304 89
+ 1594 112
= 17 9306
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 9305 9311
imp 9312 89
imp 9313 89
imp 1586 9314
imp 9315 89
imp 9316 89
imp 252 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
= 6477 9089
+ 1587 1
= 9327 1043
imp 9328 89
all 9329
imp 9330 89
= 5073 0
imp 9331 9332
= 4521 1511
imp 9334 89
all 9335
imp 9336 89
+ 1157 112
= 9338 1120
= 169 4901
imp 9340 89
all 9341
imp 9342 89
imp 9343 292
all 9344
all 9345
s 4679
* 9347 5
s 9348
= 297 9349
imp 9350 89
all 9351
imp 9352 89
* 1 9349
+ 9354 234
= 17 9355
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
imp 9353 9360
imp 9361 89
imp 9362 89
imp 9346 9363
imp 9364 89
imp 9365 89
imp 252 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
= 336 7184
imp 9375 89
all 9376
imp 9377 89
+ 7189 127
= 17 9379
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 9378 9384
imp 9385 89
imp 9386 89
imp 7181 9387
imp 9388 89
imp 9389 89
imp 252 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
+ 253 327
* 59 9399
= 9400 17
imp 9401 89
imp 403 9402
imp 9403 89
imp 9404 89
imp 9398 9405
imp 9406 89
imp 9407 89
imp 9374 9408
imp 9409 89
imp 9410 89
imp 9339 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9337 9425
imp 9426 89
imp 9333 9427
imp 9428 89
imp 9326 9429
imp 9325 9430
imp 2693 9431
imp 9301 9432
imp 9274 9433
all 9434
+ 1043 299
= 9436 1511
= 374 1660
imp 9438 89
all 9439
imp 9440 89
+ 1665 112
= 17 9442
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
imp 9441 9447
imp 9448 89
imp 9449 89
imp 1657 9450
imp 9451 89
imp 9452 89
imp 252 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
+ 1658 1
= 9462 1511
imp 9463 89
all 9464
imp 9465 89
= 5217 0
imp 9466 9467
= 4657 1476
imp 9469 89
all 9470
imp 9471 89
+ 1120 112
= 9473 3359
= 169 5006
imp 9475 89
all 9476
imp 9477 89
imp 9478 292
all 9479
all 9480
s 4790
* 9482 5
s 9483
= 297 9484
imp 9485 89
all 9486
imp 9487 89
* 1 9484
+ 9489 234
= 17 9490
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 9488 9495
imp 9496 89
imp 9497 89
imp 9481 9498
imp 9499 89
imp 9500 89
imp 252 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
= 336 9349
imp 9510 89
all 9511
imp 9512 89
+ 9354 127
= 17 9514
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 9513 9519
imp 9520 89
imp 9521 89
imp 9346 9522
imp 9523 89
imp 9524 89
imp 252 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
+ 1035 253
* 59 9534
= 9535 17
imp 9536 89
imp 403 9537
imp 9538 89
imp 9539 89
imp 9533 9540
imp 9541 89
imp 9542 89
imp 9509 9543
imp 9544 89
imp 9545 89
imp 9474 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9472 9560
imp 9561 89
imp 9468 9562
imp 9563 89
imp 8997 9564
imp 9461 9565
imp 3394 9566
imp 5579 9567
imp 9437 9568
all 9569
all 9570
+ 3367 1
= 9572 1476
imp 9573 89
all 9574
imp 9575 89
= 5259 0
imp 9576 9577
= 4768 1157
imp 9579 89
all 9580
imp 9581 89
+ 3359 112
= 9583 4543
= 169 8381
imp 9585 89
all 9586
imp 9587 89
imp 9588 292
all 9589
all 9590
s 4901
* 9592 5
s 9593
= 297 9594
imp 9595 89
all 9596
imp 9597 89
* 1 9594
+ 9599 234
= 17 9600
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
imp 9598 9605
imp 9606 89
imp 9607 89
imp 9591 9608
imp 9609 89
imp 9610 89
imp 252 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
= 336 9484
imp 9620 89
all 9621
imp 9622 89
+ 9489 127
= 17 9624
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
imp 9623 9629
imp 9630 89
imp 9631 89
imp 9481 9632
imp 9633 89
imp 9634 89
imp 252 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
+ 1156 1035
* 59 9644
= 9645 17
imp 9646 89
imp 403 9647
imp 9648 89
imp 9649 89
imp 9643 9650
imp 9651 89
imp 9652 89
imp 9619 9653
imp 9654 89
imp 9655 89
imp 9584 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
imp 9582 9670
imp 9671 89
imp 9578 9672
imp 9673 89
imp 9028 9674
imp 403 9675
imp 7037 9676
imp 5675 9677
imp 7071 9678
all 9679
all 9680
all 9681
+ 5552 1
= 9683 1157
imp 9684 89
all 9685
imp 9686 89
imp 9687 1102
= 4880 1120
imp 9689 89
all 9690
imp 9691 89
+ 4543 112
= 9693 4679
= 169 8484
imp 9695 89
all 9696
imp 9697 89
imp 9698 292
all 9699
all 9700
s 5006
* 9702 5
s 9703
= 297 9704
imp 9705 89
all 9706
imp 9707 89
* 1 9704
+ 9709 234
= 17 9710
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 9708 9715
imp 9716 89
imp 9717 89
imp 9701 9718
imp 9719 89
imp 9720 89
imp 252 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
= 336 9594
imp 9730 89
all 9731
imp 9732 89
+ 9599 127
= 17 9734
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 9733 9739
imp 9740 89
imp 9741 89
imp 9591 9742
imp 9743 89
imp 9744 89
imp 252 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 1190
imp 9754 89
imp 9755 89
imp 9729 9756
imp 9757 89
imp 9758 89
imp 9694 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9692 9773
imp 9774 89
imp 9688 9775
imp 9776 89
imp 1096 9777
imp 403 9778
imp 9236 9779
imp 7209 9780
imp 9212 9781
all 9782
all 9783
all 9784
all 9785
= 1033 1120
+ 5648 1
= 9788 375
imp 9789 89
all 9790
imp 9791 89
imp 9792 1102
= 1104 3359
imp 9794 89
all 9795
imp 9796 89
= 1109 4790
s 8373
= 169 9799
imp 9800 89
all 9801
imp 9802 89
imp 9803 292
all 9804
all 9805
s 8381
* 9807 5
s 9808
= 297 9809
imp 9810 89
all 9811
imp 9812 89
* 1 9809
+ 9814 234
= 17 9815
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
imp 9813 9820
imp 9821 89
imp 9822 89
imp 9806 9823
imp 9824 89
imp 9825 89
imp 252 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9834 1193
imp 9835 89
imp 9836 89
imp 9798 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9797 9851
imp 9852 89
imp 9793 9853
imp 9854 89
imp 1096 9855
imp 403 9856
imp 1094 9857
imp 9374 9858
imp 9787 9859
all 9860
all 9861
all 9862
all 9863
all 9864
spec 1225 338 2428
spec 9865 376 9866
spec 9786 233 9867
spec 9682 296 9868
spec 9571 9060 9869
spec 9435 377 9870
spec 9272 9057 9871
= 9145 1
+ 376 234
s 9874
+ 338 375
s 9876
= 9877 193
refl 9875
law 9879
subst 9878 9874 337 2428 9880
+ 51 4347
+ 51 9882
= 1 9877
= 9877 1
+ 9882 51
+ 51 4470
+ 9887 51
= 9888 1
+ 4347 51
+ 51 9890
+ 4470 51
+ 51 9892
= 9893 456
= 9892 1
+ 51 375
+ 234 9896
+ 375 456
+ 51 1104
= 9898 9899
+ 337 8
+ 5 4528
= 9901 9902
all 9903
spec 34 234 2428
spec 9904 51 9905
spec 9900 375 9906
+ 234 2215
+ 375 2512
= 9909 1104
+ 1 337
= 4528 9911
spec 15 375 2428
spec 9912 51 9913
refl 9908
law 9915
subst 9910 2215 9896 9914 9916
+ 4470 1
+ 375 4528
= 9918 9919
+ 337 5
+ 9921 1
= 9922 9901
all 9923
spec 23 234 2428
spec 9924 375 9925
spec 9920 51 9926
subst 9895 9908 9897 9917 9927
subst 9895 9897 9882 9907 9928
refl 9891
law 9930
subst 9894 9890 9882 9929 9931
+ 9887 1
+ 51 9918
= 9933 9934
spec 3863 4347 3864
spec 9935 51 9936
subst 9889 9891 9883 9932 9937
s 9882
= 1 9888
+ 9882 0
s 9941
+ 9887 0
s 9943
= 9944 193
add0 9882
law 9946
refl 9942
law 9948
subst 9945 9941 9882 9947 9949
addS 9882 0
law 9951
subst 9889 9942 9939 9950 9952
refl 9886
law 9954
subst 9940 9886 9939 9953 9955
= 9876 1
+ 9896 234
+ 51 337
+ 9959 375
= 9960 1
+ 51 5073
+ 51 5217
= 9963 456
spec 9912 234 9913
refl 9962
law 9966
subst 9964 5073 4347 9965 9967
+ 9959 1
+ 51 4528
= 9969 9970
spec 3863 375 3864
spec 9971 234 9972
subst 9961 9962 9882 9968 9973
= 9876 5075
= 338 1
= 1 2512
= 2512 1
+ 375 0
s 9979
+ 337 0
s 9981
= 9982 193
add0 375
law 9984
refl 9980
law 9986
subst 9983 9979 375 9985 9987
addS 375 0
law 9989
subst 9978 9980 376 9988 9990
refl 2215
law 9992
subst 9977 2215 376 9991 9993
subst 9976 2215 9896 9914 9994
refl 9874
law 9996
subst 9975 376 9896 9995 9997
subst 9957 9958 9882 9974 9998
subst 9878 9874 9882 9999 9880
subst 9885 9939 9886 9956 10000
subst 9885 9886 9883 9938 10001
subst 9884 9875 9883 10002 9880
+ 51 234
+ 9896 10004
+ 9959 9896
= 10006 1
+ 375 10004
+ 51 10008
+ 337 9896
+ 51 10010
= 10011 456
= 10010 1
+ 337 456
= 10014 9970
+ 298 8
+ 5 4664
= 10016 10017
all 10018
spec 34 375 2428
spec 10019 51 10020
spec 10015 234 10021
subst 10013 9962 9882 9968 10022
refl 10009
law 10024
subst 10012 10008 9882 10023 10025
spec 9971 10004 9972
subst 10007 10009 9883 10026 10027
+ 9896 296
+ 9959 376
= 10030 9969
= 376 1
spec 5076 51 5077
= 1 2215
= 2215 1
+ 234 0
s 10036
= 9980 193
add0 234
law 10039
refl 10037
law 10041
subst 10038 10036 234 10040 10042
addS 234 0
law 10044
subst 10035 10037 296 10043 10045
refl 2718
law 10047
subst 10034 2718 296 10046 10048
subst 10032 2718 10004 10033 10049
refl 10029
law 10051
subst 10031 296 10004 10050 10052
+ 1 376
= 9145 10054
refl 9143
law 10056
subst 10055 376 9896 9995 10057
subst 9873 10029 10005 10053 10058
subst 9873 10005 9883 10028 10059
subst 9873 9883 9875 10003 10060
subst 9873 9875 338 9881 10061
mp 9144 9872 10062
* 1476 112
s 10064
+ 10065 1
= 10066 1660
imp 10067 89
all 10068
imp 10069 89
+ 1665 10064
= 17 10071
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
imp 10070 10076
imp 10077 89
imp 10078 89
imp 1657 10079
imp 10080 89
imp 10081 89
imp 252 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 4656 10090
spec 1027 337 2428
spec 10091 17 10092
mp 1796 10093 2428
mp 9142 10063 10094
* 1511 112
s 10096
+ 10097 1
= 10098 1589
imp 10099 89
all 10100
imp 10101 89
+ 1594 10096
= 17 10103
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
imp 10102 10108
imp 10109 89
imp 10110 89
imp 1586 10111
imp 10112 89
imp 10113 89
imp 252 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 4519 10122
spec 1027 375 2428
spec 10123 5 10124
mp 1820 10125 2428
mp 9115 10095 10126
* 1043 112
s 10128
+ 10129 1
= 10130 1923
imp 10131 89
all 10132
imp 10133 89
+ 1928 10128
= 17 10135
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
imp 10134 10140
imp 10141 89
imp 10142 89
imp 1920 10143
imp 10144 89
imp 10145 89
imp 252 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 4396 10154
spec 1027 234 2428
spec 10155 1 10156
mp 5175 10157 2428
mp 9088 10127 10158
* 9060 377
* 10160 1686
= 10161 1
* 5 9057
* 10163 127
* 376 10164
* 377 1
* 10166 112
* 296 10167
+ 10165 10168
* 17 377
* 10170 234
* 338 10171
* 9060 5
* 10173 127
* 376 10174
+ 10172 10175
= 10176 1
* 376 17
* 296 17
+ 10178 10179
* 338 112
* 376 112
+ 10181 10182
* 193 112
= 10183 10184
= 1 298
= 1 9876
subst 10187 9874 337 2428 9997
refl 337
law 10189
subst 10186 337 9874 10188 10190
= 10183 1
+ 8072 8095
+ 17 10193
+ 17 10194
* 9875 17
* 9877 112
= 1 10197
= 10197 1
* 9883 17
+ 51 9887
* 10201 112
= 10202 1
* 9882 17
+ 2864 10204
* 9887 112
+ 3910 10206
= 10207 1
+ 17 10204
+ 112 10206
= 10210 113
= 10206 1
* 4347 17
+ 2864 10213
* 4470 112
+ 3910 10215
= 10216 1
+ 17 10213
+ 112 10215
= 10219 113
= 10215 1
+ 8081 8108
+ 8083 8737
= 10223 1
+ 8072 8108
* 112 375
+ 10226 8737
+ 10226 1
= 10227 10228
refl 10225
law 10230
subst 10229 8108 8095 8742 10231
+ 1 8737
= 10223 10233
refl 10222
law 10235
subst 10234 8081 8072 8089 10236
subst 10224 10225 10193 10232 10237
* 4470 1
+ 8060 8059
= 10239 10240
* 9921 1
+ 8059 59
= 10242 10243
all 10244
spec 80 234 2428
spec 10245 375 10246
spec 10241 17 10247
subst 10221 10222 10193 10238 10248
refl 10218
law 10250
subst 10220 10213 10193 10249 10251
+ 1 10215
= 10216 10253
refl 10214
law 10255
subst 10254 2864 17 3915 10256
subst 10217 10218 10194 10252 10257
* 9887 1
+ 55 10239
= 10259 10260
spec 2887 4347 2888
spec 10261 17 10262
subst 10212 10214 10194 10258 10263
refl 10209
law 10265
subst 10211 10204 10194 10264 10266
+ 1 10206
= 10207 10268
refl 10205
law 10270
subst 10269 2864 17 3915 10271
subst 10208 10209 10195 10267 10272
* 10201 1
+ 55 10259
= 10274 10275
spec 2887 9882 2888
spec 10276 17 10277
subst 10203 10205 10195 10273 10278
= 10197 3927
refl 10196
law 10281
subst 10280 9875 9883 10002 10282
subst 10199 10200 10195 10279 10283
subst 10198 10196 10195 10284 10282
+ 17 8095
+ 17 8072
+ 10286 10287
* 112 337
+ 112 10289
+ 112 10226
+ 10290 10291
= 10292 1
+ 8095 10287
+ 17 10294
+ 10289 10291
+ 112 10296
= 10297 113
= 10296 1
+ 8095 8072
+ 17 10300
+ 10289 10226
+ 112 10302
= 10303 113
+ 10289 1
+ 1 10289
= 10305 10306
spec 15 8095 2428
spec 10307 8072 10308
refl 10301
law 10310
subst 10304 10300 10193 10309 10311
+ 10289 113
+ 112 10305
= 10313 10314
* 127 298
+ 10316 8
+ 10316 1
+ 5 10318
= 10317 10319
all 10320
spec 34 8095 2428
spec 10321 17 10322
spec 10315 8072 10323
subst 10299 10301 10194 10312 10324
refl 10295
law 10326
subst 10298 10294 10194 10325 10327
+ 10290 1
= 10329 10314
spec 3848 8095 3849
spec 10330 10287 10331
subst 10293 10295 10195 10328 10332
+ 10286 10179
+ 10290 10182
= 10335 10329
= 10182 1
* 10004 17
* 9896 112
= 10339 1
+ 2864 8081
+ 3910 8083
= 10342 1
+ 17 8081
+ 112 8083
= 10345 113
refl 10344
law 10347
subst 10346 8081 8072 8089 10348
+ 1 8083
= 10342 10350
refl 10341
law 10352
subst 10351 2864 17 3915 10353
subst 10343 10344 10287 10349 10354
* 9896 1
+ 55 8060
= 10356 10357
spec 2887 234 2888
spec 10358 17 10359
subst 10340 10341 10287 10355 10360
= 10182 3927
refl 10179
law 10363
subst 10362 296 10004 10050 10364
subst 10337 10338 10287 10361 10365
refl 10334
law 10367
subst 10336 10179 10287 10366 10368
+ 1 10182
= 10183 10370
= 10181 1
* 9896 17
* 9959 112
= 10374 1
+ 2864 8108
+ 3910 8737
= 10377 1
+ 17 8108
+ 112 8737
= 10380 113
refl 10379
law 10382
subst 10381 8108 8095 8742 10383
= 10377 10233
refl 10376
law 10386
subst 10385 2864 17 3915 10387
subst 10378 10379 10286 10384 10388
* 9959 1
+ 55 8059
= 10390 10391
spec 2887 375 2888
spec 10392 17 10393
subst 10375 10376 10286 10389 10394
= 10181 3927
refl 10178
law 10397
subst 10396 376 9896 9995 10398
subst 10372 10373 10286 10395 10399
refl 10180
law 10401
subst 10371 10178 10286 10400 10402
subst 10192 10334 10288 10369 10403
subst 10192 10288 10195 10333 10404
subst 10192 10195 10196 10285 10405
subst 10185 9874 337 10191 10406
* 338 1
+ 10408 10175
= 10409 10183
= 1 10171
+ 375 296
= 10412 337
+ 337 376
= 10414 298
* 70 234
= 10416 112
imp 9197 10417
imp 1796 10418
imp 8176 10419
imp 10415 10420
imp 5216 10421
+ 298 338
= 10423 327
= 2045 127
imp 9325 10425
imp 3253 10426
imp 8203 10427
imp 10424 10428
imp 5258 10429
all 10430
+ 327 299
= 10432 253
imp 9461 4314
imp 1184 10434
imp 1147 10435
imp 10433 10436
imp 5301 10437
all 10438
all 10439
imp 403 1186
imp 4594 10441
imp 4443 10442
imp 5126 10443
imp 8275 10444
all 10445
all 10446
all 10447
imp 8288 1102
imp 8321 1190
imp 10450 89
imp 10451 89
imp 5033 10452
imp 10453 89
imp 10454 89
imp 8297 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 8295 10469
imp 10470 89
imp 10449 10471
imp 10472 89
imp 4730 1443
imp 4570 10474
imp 5192 10475
imp 10473 10476
all 10477
all 10478
all 10479
all 10480
= 8360 375
imp 10482 89
all 10483
imp 10484 89
imp 10485 1102
= 1104 1148
imp 10487 89
all 10488
imp 10489 89
= 1109 4535
imp 8408 1193
imp 10492 89
imp 10493 89
imp 10491 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10490 10508
imp 10509 89
imp 10486 10510
imp 10511 89
= 1033 1119
imp 4706 1444
imp 10513 10514
imp 10512 10515
all 10516
all 10517
all 10518
all 10519
all 10520
spec 1453 337 2428
spec 10521 375 10522
spec 10481 127 10523
spec 10448 296 10524
spec 10440 17 10525
spec 10431 5 10526
spec 10422 9057 10527
mp 5150 10528 2428
= 10414 1
subst 10187 9874 9882 9999 9997
= 10414 4528
refl 10412
law 10533
subst 10532 296 10004 10050 10534
subst 10530 10008 9882 10023 10535
subst 10530 9882 9874 10531 10536
subst 10530 9874 337 2428 10537
mp 10413 10529 10538
mp 1796 10539 2428
mp 1820 10540 2428
mp 9088 10541 10158
refl 10164
law 10543
subst 10411 10164 17 10542 10544
* 376 1
+ 10181 10546
= 10547 10183
= 1 10174
= 9874 337
imp 7006 4306
imp 7037 4318
imp 10552 89
imp 10553 89
imp 4443 10554
imp 10555 89
imp 10556 89
imp 7013 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 7011 10571
imp 10572 89
imp 10551 10573
imp 10574 89
= 4521 299
imp 10576 89
all 10577
imp 10578 89
imp 10579 1102
= 4398 327
imp 10581 89
all 10582
imp 10583 89
= 9211 1156
imp 9236 1190
imp 10586 89
imp 10587 89
imp 4570 10588
imp 10589 89
imp 10590 89
imp 10585 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
imp 10584 10605
imp 10606 89
imp 10580 10607
imp 10608 89
= 9876 298
* 9198 127
= 10611 112
imp 4396 10612
imp 9142 10613
imp 8176 10614
imp 10610 10615
imp 10609 10616
= 4657 1043
imp 10618 89
all 10619
imp 10620 89
imp 10621 4526
= 4521 253
imp 10623 89
all 10624
imp 10625 89
= 9338 1119
imp 9398 4600
imp 10628 89
imp 10629 89
imp 4706 10630
imp 10631 89
imp 10632 89
imp 10627 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10626 10647
imp 10648 89
imp 10622 10649
imp 10650 89
+ 299 337
= 10652 327
imp 4519 4520
imp 2693 10654
imp 8203 10655
imp 10653 10656
imp 10651 10657
all 10658
= 4768 1511
imp 10660 89
all 10661
imp 10662 89
imp 10663 4662
= 4657 1035
imp 10665 89
all 10666
imp 10667 89
= 9473 1148
imp 9533 4736
imp 10670 89
imp 10671 89
imp 4817 10672
imp 10673 89
imp 10674 89
imp 10669 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
imp 10668 10689
imp 10690 89
imp 10664 10691
imp 10692 89
+ 1043 298
= 10694 253
imp 4656 2046
imp 3394 10696
imp 1147 10697
imp 10695 10698
imp 10693 10699
all 10700
all 10701
= 4880 1476
imp 10703 89
all 10704
imp 10705 89
imp 10706 4773
= 4768 1156
imp 10708 89
all 10709
imp 10710 89
= 9583 1111
imp 9643 4847
imp 10713 89
imp 10714 89
imp 4928 10715
imp 10716 89
imp 10717 89
imp 10712 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10711 10732
imp 10733 89
imp 10707 10734
imp 10735 89
imp 7037 5302
imp 4443 10737
imp 7013 10738
imp 10736 10739
all 10740
all 10741
all 10742
= 4987 1157
imp 10744 89
all 10745
imp 10746 89
imp 10747 1102
= 4880 1119
imp 10749 89
all 10750
imp 10751 89
= 9693 4409
imp 5033 9756
imp 10754 89
imp 10755 89
imp 10753 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10752 10770
imp 10771 89
imp 10748 10772
imp 10773 89
imp 9236 1443
imp 4570 10775
imp 10585 10776
imp 10774 10777
all 10778
all 10779
all 10780
all 10781
spec 10521 376 10522
spec 10782 112 10783
spec 10743 234 10784
spec 10702 17 10785
spec 10659 377 10786
spec 10617 1 10787
mp 10575 10788 2428
mp 10550 10789 2428
mp 1796 10790 2428
mp 9115 10791 10126
mp 5175 10792 2428
refl 10167
law 10794
subst 10549 10167 17 10793 10795
subst 10548 17 10167 10796 10402
subst 10410 17 10164 10545 10797
subst 10177 10180 9060 10407 10798
* 112 234
* 5 10800
* 1 10801
* 234 375
* 112 10803
* 5 10804
* 1 10805
* 5 10226
* 1 10807
* 5 127
* 1 10809
* 127 234
* 5 10811
* 1 10812
* 127 10803
* 5 10814
* 1 10815
* 127 375
* 5 10817
* 1 10818
+ 10816 10819
+ 10813 10820
+ 10810 10821
+ 10808 10822
+ 10806 10823
+ 10802 10824
+ 5399 10825
= 1 10176
+ 10806 10808
+ 10802 10828
+ 5399 10829
+ 10822 10830
* 17 10803
* 5 10832
* 375 337
* 234 10834
* 17 10835
* 5 10836
* 234 337
* 17 10838
* 5 10839
+ 10837 10840
+ 10833 10841
+ 8073 10842
* 17 127
* 5 10844
* 17 10817
* 5 10846
* 127 10834
* 17 10848
* 5 10849
* 127 337
* 17 10851
* 5 10852
+ 10850 10853
+ 10847 10854
+ 10845 10855
+ 10843 10856
= 10857 1
+ 10808 10821
+ 10806 10859
+ 10802 10860
+ 5399 10861
+ 10810 10862
+ 10853 10842
+ 10850 10864
+ 10847 10865
+ 10845 10866
+ 8073 10867
= 10868 1
+ 10810 10861
+ 5399 10870
+ 8073 10866
+ 10845 10872
+ 10845 1
= 10873 10874
= 10872 1
+ 10810 10860
+ 10802 10877
+ 8073 10865
+ 10847 10879
+ 10847 1
= 10880 10881
= 10879 1
+ 10810 10859
+ 10806 10884
+ 8073 10864
+ 10850 10886
+ 10850 1
= 10887 10888
+ 10853 1
+ 8073 10890
+ 8073 1
+ 10853 10892
= 10891 10893
* 17 10226
+ 10895 8
+ 10895 1
+ 5 10897
= 10896 10898
all 10899
spec 34 10810 2428
spec 10900 10808 10901
spec 10894 10821 10902
refl 10885
law 10904
subst 10889 10884 10823 10903 10905
+ 8073 10888
+ 10850 10892
= 10907 10908
spec 10900 10806 10901
spec 10909 10859 10910
subst 10883 10885 10824 10906 10911
refl 10878
law 10913
subst 10882 10877 10824 10912 10914
+ 8073 10881
+ 10847 10892
= 10916 10917
spec 10900 10802 10901
spec 10918 10860 10919
subst 10876 10878 10825 10915 10920
refl 10871
law 10922
subst 10875 10870 10825 10921 10923
+ 8073 10874
+ 10845 10892
= 10925 10926
spec 10900 5399 10901
spec 10927 10861 10928
subst 10869 10871 10826 10924 10929
+ 10821 10830
+ 10810 10931
+ 10842 10856
+ 8073 10933
= 10934 10892
= 10933 1
+ 10808 10820
+ 10806 10937
+ 10802 10938
+ 5399 10939
+ 10813 10940
+ 10853 10841
+ 10850 10942
+ 10847 10943
+ 10845 10944
+ 10833 10945
= 10946 1
+ 10813 10939
+ 5399 10948
+ 10833 10944
+ 10845 10950
= 10951 10874
= 10950 1
+ 10813 10938
+ 10802 10954
+ 10833 10943
+ 10847 10956
= 10957 10881
= 10956 1
+ 10813 10937
+ 10806 10960
+ 10833 10942
+ 10850 10962
= 10963 10888
+ 10833 10890
+ 10833 1
+ 10853 10966
= 10965 10967
* 112 10834
* 17 10969
+ 10970 8
+ 10970 1
+ 5 10972
= 10971 10973
all 10974
spec 34 10813 2428
spec 10975 10808 10976
spec 10968 10820 10977
refl 10961
law 10979
subst 10964 10960 10859 10978 10980
+ 10833 10888
+ 10850 10966
= 10982 10983
spec 10975 10806 10976
spec 10984 10937 10985
subst 10959 10961 10860 10981 10986
refl 10955
law 10988
subst 10958 10954 10860 10987 10989
+ 10833 10881
+ 10847 10966
= 10991 10992
spec 10975 10802 10976
spec 10993 10938 10994
subst 10953 10955 10861 10990 10995
refl 10949
law 10997
subst 10952 10948 10861 10996 10998
+ 10833 10874
+ 10845 10966
= 11000 11001
spec 10975 5399 10976
spec 11002 10939 11003
subst 10947 10949 10862 10999 11004
+ 10820 10830
+ 10813 11006
+ 10841 10856
+ 10833 11008
= 11009 10966
= 11008 1
+ 10808 10819
+ 10806 11012
+ 10802 11013
+ 5399 11014
+ 10816 11015
+ 10853 10840
+ 10850 11017
+ 10847 11018
+ 10845 11019
+ 10837 11020
= 11021 1
+ 10816 11014
+ 5399 11023
+ 10837 11019
+ 10845 11025
= 11026 10874
= 11025 1
+ 10816 11013
+ 10802 11029
+ 10837 11018
+ 10847 11031
= 11032 10881
= 11031 1
+ 10816 11012
+ 10806 11035
+ 10837 11017
+ 10850 11037
= 11038 10888
+ 10837 10890
+ 10837 1
+ 10853 11041
= 11040 11042
* 337 298
* 375 11044
* 112 11045
* 17 11046
+ 11047 8
+ 11047 1
+ 5 11049
= 11048 11050
all 11051
spec 34 10816 2428
spec 11052 10808 11053
spec 11043 10819 11054
refl 11036
law 11056
subst 11039 11035 10937 11055 11057
+ 10837 10888
+ 10850 11041
= 11059 11060
spec 11052 10806 11053
spec 11061 11012 11062
subst 11034 11036 10938 11058 11063
refl 11030
law 11065
subst 11033 11029 10938 11064 11066
+ 10837 10881
+ 10847 11041
= 11068 11069
spec 11052 10802 11053
spec 11070 11013 11071
subst 11028 11030 10939 11067 11072
refl 11024
law 11074
subst 11027 11023 10939 11073 11075
+ 10837 10874
+ 10845 11041
= 11077 11078
spec 11052 5399 11053
spec 11079 11014 11080
subst 11022 11024 10940 11076 11081
+ 10819 10830
+ 10816 11083
+ 10840 10856
+ 10837 11085
= 11086 11041
= 11085 1
+ 10819 10829
+ 5399 11089
+ 10840 10855
+ 10845 11091
= 11092 10874
= 11091 1
+ 10819 10828
+ 10802 11095
+ 10840 10854
+ 10847 11097
= 11098 10881
= 11097 1
+ 10819 10808
+ 10806 11101
+ 10840 10853
+ 10850 11103
= 11104 10888
+ 10840 1
+ 1 10840
= 11106 11107
spec 15 10819 2428
spec 11108 10808 11109
refl 11102
law 11111
subst 11105 11101 11012 11110 11112
+ 10840 10888
+ 10850 11106
= 11114 11115
* 375 298
* 112 11117
* 17 11118
+ 11119 8
+ 11119 1
+ 5 11121
= 11120 11122
all 11123
spec 34 10819 2428
spec 11124 10806 11125
spec 11116 10808 11126
subst 11100 11102 11013 11113 11127
refl 11096
law 11129
subst 11099 11095 11013 11128 11130
+ 10840 10881
+ 10847 11106
= 11132 11133
spec 11124 10802 11125
spec 11134 10828 11135
subst 11094 11096 11014 11131 11136
refl 11090
law 11138
subst 11093 11089 11014 11137 11139
+ 10840 10874
+ 10845 11106
= 11141 11142
spec 11124 5399 11125
spec 11143 10829 11144
subst 11088 11090 11015 11140 11145
refl 11084
law 11147
subst 11087 11083 11015 11146 11148
+ 10841 1
+ 10837 11106
= 11150 11151
+ 11047 5
+ 11153 1
= 11154 11048
all 11155
spec 23 10816 2428
spec 11156 10819 11157
spec 11152 10830 11158
subst 11011 11084 11016 11149 11159
subst 11011 11016 10940 11082 11160
refl 11007
law 11162
subst 11010 11006 10940 11161 11163
+ 10842 1
+ 10833 11150
= 11165 11166
+ 10970 5
+ 11168 1
= 11169 10971
all 11170
spec 23 10813 2428
spec 11171 10820 11172
spec 11167 10830 11173
subst 10936 11007 10941 11164 11174
subst 10936 10941 10862 11005 11175
refl 10932
law 11177
subst 10935 10931 10862 11176 11178
+ 10843 1
+ 8073 11165
= 11180 11181
+ 10895 5
+ 11183 1
= 11184 10896
all 11185
spec 23 10810 2428
spec 11186 10821 11187
spec 11182 10830 11188
subst 10858 10932 10863 11179 11189
subst 10858 10863 10826 10930 11190
+ 10822 10168
+ 10843 10175
= 11193 11180
= 10175 1
+ 5399 10808
* 10004 11196
+ 10845 10853
* 9896 11198
= 11199 1
+ 10802 10806
+ 11196 11201
+ 10847 10850
+ 11198 11203
= 11204 1
+ 10808 11201
+ 5399 11206
+ 10853 11203
+ 10845 11208
= 11209 10874
= 11208 1
+ 10808 10806
+ 10802 11212
+ 10853 10850
+ 10847 11214
= 11215 10881
+ 1 10853
= 10890 11217
spec 15 10808 2428
spec 11218 10806 11219
refl 11213
law 11221
subst 11216 11212 10828 11220 11222
+ 10853 10881
+ 10847 10890
= 11224 11225
* 234 298
* 112 11227
* 17 11228
+ 11229 8
+ 11229 1
+ 5 11231
= 11230 11232
all 11233
spec 34 10808 2428
spec 11234 10802 11235
spec 11226 10806 11236
subst 11211 11213 10829 11223 11237
refl 11207
law 11239
subst 11210 11206 10829 11238 11240
+ 11198 1
+ 10845 10890
= 11242 11243
* 17 10800
+ 11245 5
+ 11246 1
+ 11245 8
= 11247 11248
all 11249
spec 23 5399 2428
spec 11250 10808 11251
spec 11244 11201 11252
subst 11205 11207 10830 11241 11253
* 51 11196
* 234 11196
+ 11255 11256
* 51 11198
* 375 11198
+ 11258 11259
= 11260 1
+ 11196 11256
+ 11198 11259
= 11263 11242
= 11259 1
* 234 5399
* 234 10808
+ 11266 11267
* 375 10845
* 375 10853
+ 11269 11270
= 11271 1
+ 10802 11267
+ 10847 11270
= 11274 10881
= 11270 1
* 234 10807
* 1 11277
* 375 10852
* 5 11279
= 11280 59
= 11279 1
* 234 10226
* 5 11283
* 375 10851
* 17 11285
= 11286 70
= 11285 1
* 10800 375
* 10817 1
* 127 8060
= 11290 11291
* 8106 1
* 234 59
= 11293 11294
all 11295
spec 86 112 2428
spec 11296 234 11297
spec 11292 375 11298
* 234 112
* 11300 375
* 375 127
* 11302 337
= 11303 8726
spec 8087 112 8088
refl 11301
law 11306
subst 11304 11300 10800 11305 11307
= 1 11303
* 11302 1
* 127 1
* 375 11311
= 11310 11312
spec 8123 112 8124
spec 11313 375 11314
subst 11309 11301 11283 11315 11307
subst 11288 11301 11289 11308 11316
subst 11288 11289 10804 11299 11317
refl 11284
law 11319
subst 11287 11283 10804 11318 11320
* 8093 10226
spec 8098 10226 8104
* 8106 10226
* 8108 10851
* 1 10851
= 11325 11326
refl 11324
law 11328
subst 11327 8106 8093 8111 11329
= 1 11325
spec 8118 10226 8125
subst 11331 11324 11277 11332 11329
subst 11282 11324 11322 11330 11333
subst 11282 11322 11284 11323 11334
subst 11282 11284 10805 11321 11335
refl 11278
law 11337
subst 11281 11277 10805 11336 11338
* 1 234
* 11340 10807
* 8746 1
* 5 8060
= 11342 11343
spec 85 234 5406
spec 11344 10807 11345
* 234 1
* 11347 10807
* 8754 10852
* 1 10852
= 11349 11350
spec 8087 1 8088
refl 11348
law 11353
subst 11351 11347 11340 11352 11354
= 1 11349
* 8754 1
* 375 59
= 11357 11358
spec 8123 1 8124
spec 11359 10807 11360
subst 11356 11348 11267 11361 11354
subst 11276 11348 11341 11355 11362
subst 11276 11341 11278 11346 11363
subst 11276 11278 10806 11339 11364
refl 11273
law 11366
subst 11275 11267 10806 11365 11367
+ 1 11270
= 11271 11369
= 11269 1
* 234 5398
* 1 11372
* 375 10844
* 5 11374
= 11375 59
= 11374 1
* 5 11300
* 17 11302
= 11379 70
refl 11378
law 11381
subst 11380 11300 10800 11305 11382
* 8093 112
spec 8098 112 8104
* 8106 112
* 8108 127
= 11387 5409
refl 11386
law 11389
subst 11388 8106 8093 8111 11390
= 1 11387
spec 8118 112 8125
subst 11392 11386 11372 11393 11390
subst 11377 11386 11384 11391 11394
subst 11377 11384 11378 11385 11395
subst 11377 11378 10801 11383 11396
refl 11373
law 11398
subst 11376 11372 10801 11397 11399
* 11340 5398
spec 11344 5398 11345
* 11347 5398
* 8754 10844
* 1 10844
= 11404 11405
refl 11403
law 11407
subst 11406 11347 11340 11352 11408
= 1 11404
spec 11359 5398 11360
subst 11410 11403 11266 11411 11408
subst 11371 11403 11401 11409 11412
subst 11371 11401 11373 11402 11413
subst 11371 11373 10802 11400 11414
refl 11268
law 11416
subst 11370 11266 10802 11415 11417
subst 11272 11273 11201 11368 11418
* 375 10874
+ 11269 8060
= 11420 11421
* 337 8
+ 8119 8059
= 11423 11424
all 11425
spec 74 234 2428
spec 11426 5399 11427
spec 11422 10808 11428
subst 11265 11268 11201 11419 11429
refl 11262
law 11431
subst 11264 11256 11201 11430 11432
+ 1 11259
= 11260 11434
= 11258 1
* 51 5399
* 51 10808
+ 11437 11438
* 51 10845
* 51 10853
+ 11440 11441
= 11442 1
+ 5399 11438
+ 10845 11441
= 11445 10874
spec 56 10808 2428
refl 11444
law 11448
subst 11446 11438 10808 11447 11449
+ 1 11441
= 11442 11451
spec 56 5399 2428
refl 11439
law 11454
subst 11452 11437 5399 11453 11455
subst 11443 11444 11196 11450 11456
* 51 10874
+ 11440 55
= 11458 11459
spec 3994 5399 3995
spec 11460 10808 11461
subst 11436 11439 11196 11457 11462
refl 11257
law 11464
subst 11435 11255 11196 11463 11465
subst 11261 11262 11202 11433 11466
spec 10358 11196 10359
subst 11200 11257 11202 11467 11468
subst 11200 11202 10830 11254 11469
* 10004 10167
* 9896 10174
= 11472 10356
= 10174 1
* 1 8746
+ 64 11475
* 11476 112
* 5 8748
+ 5087 11478
* 11479 127
= 11480 1
* 11475 112
+ 4343 11482
* 11478 127
+ 5088 11484
= 11485 1
+ 5399 11482
+ 10845 11484
= 11488 10874
= 11484 1
* 8746 112
* 1 11491
* 8748 127
* 5 11493
= 11494 59
= 11493 1
* 5 8083
* 337 127
* 17 11498
= 11499 70
spec 8740 112 8741
refl 11497
law 11502
subst 11500 8083 10226 11501 11503
spec 8751 112 8752
subst 11496 11497 10807 11504 11505
refl 11492
law 11507
subst 11495 11491 10807 11506 11508
* 11478 1
* 5 8749
= 11510 11511
spec 85 8746 5406
spec 11512 112 11513
subst 11490 11492 10808 11509 11514
refl 11487
law 11516
subst 11489 11482 10808 11515 11517
+ 1 11484
= 11485 11519
refl 11483
law 11521
subst 11520 4343 5399 5408 11522
subst 11486 11487 11196 11518 11523
* 11479 1
+ 5403 11510
= 11525 11526
+ 8078 5
* 11528 1
+ 8141 59
= 11529 11530
all 11531
spec 80 64 2428
spec 11532 11475 11533
spec 11527 112 11534
subst 11481 11483 11196 11524 11535
= 10174 5409
= 10173 1
+ 5 8746
* 11539 1
+ 17 8748
* 11541 5
= 11542 1
+ 59 11342
* 8748 5
+ 69 11545
= 11546 1
+ 64 11342
+ 5087 11545
+ 5087 1
= 11549 11550
= 11545 1
* 5 8086
* 5 337
* 17 11554
= 11555 1
* 64 375
spec 5405 375 5407
* 69 337
= 11559 8726
refl 2045
law 11561
subst 11560 59 64 5413 11562
= 1 11559
spec 8102 1 8103
spec 84 375 11565
subst 11564 2045 11553 11566 11562
subst 11556 2045 11557 11563 11567
subst 11556 11557 11475 11558 11568
* 17 8119
= 11570 70
spec 8740 1 8741
refl 11343
law 11573
subst 11571 8060 8086 11572 11574
spec 8751 1 8752
subst 11552 11343 11553 11575 11576
subst 11552 11553 11475 11569 11577
refl 11548
law 11579
subst 11551 11342 11475 11578 11580
+ 1 11545
= 11546 11582
refl 11544
law 11584
subst 11583 59 64 5413 11585
subst 11547 11548 11476 11581 11586
* 11541 1
+ 70 8749
= 11588 11589
* 135 1
+ 478 59
= 11591 11592
all 11593
spec 80 5 2428
spec 11594 8746 11595
spec 11590 1 11596
subst 11543 11544 11476 11587 11597
= 10173 64
= 9060 1
* 9896 5
* 9959 17
= 11602 1
+ 238 8754
+ 2864 8756
= 11605 1
+ 5 8754
+ 17 8756
= 11608 25
refl 11607
law 11610
subst 11609 8754 8746 8759 11611
+ 1 8756
= 11605 11613
refl 11604
law 11615
subst 11614 238 5 2870 11616
subst 11606 11607 11539 11612 11617
spec 10392 5 10393
subst 11603 11604 11539 11618 11619
= 9060 2892
refl 377
law 11622
subst 11621 376 9896 9995 11623
subst 11600 11601 11539 11620 11624
refl 10166
law 11626
subst 11599 377 11539 11625 11627
subst 11538 11540 11476 11598 11628
subst 11537 10166 11476 11629 10795
subst 11474 11477 11196 11536 11630
refl 11471
law 11632
subst 11473 10167 11196 11631 11633
* 1 10174
= 10175 11635
refl 10168
law 11637
subst 11636 296 10004 10050 11638
subst 11195 11471 11197 11634 11639
subst 11195 11197 10830 11470 11640
refl 11192
law 11642
subst 11194 10168 10830 11641 11643
+ 1 10175
= 10176 11645
= 10172 1
+ 10810 10813
* 9896 11648
+ 8073 10833
* 9959 11650
= 11651 1
+ 11648 10820
+ 11650 1
+ 8073 10966
= 11654 11655
spec 11186 10813 11187
spec 11656 10820 11657
* 51 11648
* 375 11648
+ 11659 11660
* 51 11650
* 337 11650
+ 11662 11663
= 11664 1
+ 11648 11660
+ 11650 11663
= 11667 11654
= 11663 1
+ 10819 10816
spec 11108 10816 11109
* 375 10810
* 375 10813
+ 11672 11673
* 337 8073
* 337 10833
+ 11675 11676
= 11677 1
+ 10819 11673
+ 10840 11676
= 11680 11106
= 11676 1
* 375 10812
* 1 11683
* 337 10832
* 5 11685
= 11686 59
= 11685 1
* 375 10811
* 5 11689
* 337 10803
* 17 11691
= 11692 70
= 11691 1
* 375 234
* 127 11695
* 337 375
* 234 11697
= 11698 11347
spec 8740 234 8741
refl 11696
law 11701
subst 11699 11695 10803 11700 11702
* 10817 234
* 10838 1
* 234 8059
= 11705 11706
all 11359
spec 86 127 2428
spec 11708 375 11709
spec 11707 234 11710
* 11302 234
* 337 234
* 11713 375
= 11714 8086
spec 8740 127 8741
refl 11712
law 11717
subst 11715 11302 10817 11716 11718
= 1 11714
* 11713 1
* 337 11347
= 11721 11722
spec 8771 127 8772
spec 11723 234 11724
subst 11720 11712 11689 11725 11718
subst 11694 11712 11704 11719 11726
subst 11694 11704 11696 11711 11727
subst 11694 11696 10814 11703 11728
refl 11690
law 11730
subst 11693 11689 10814 11729 11731
* 8746 10811
spec 8751 10811 8752
* 8754 10811
* 8756 10803
* 1 10803
= 11736 11737
refl 11735
law 11739
subst 11738 8754 8746 8759 11740
= 1 11736
spec 8766 10811 8773
subst 11742 11735 11683 11743 11740
subst 11688 11735 11733 11741 11744
subst 11688 11733 11690 11734 11745
subst 11688 11690 10815 11732 11746
refl 11684
law 11748
subst 11687 11683 10815 11747 11749
* 8086 10812
* 11554 1
* 5 8059
= 11752 11753
spec 85 375 5406
spec 11754 10812 11755
* 8060 10812
* 8119 10832
* 1 10832
= 11758 11759
refl 11757
law 11761
subst 11760 8060 8086 11572 11762
= 1 11758
spec 8771 1 8772
spec 8122 10812 11765
subst 11764 11757 11673 11766 11762
subst 11682 11757 11751 11763 11767
subst 11682 11751 11684 11756 11768
subst 11682 11684 10816 11750 11769
refl 11679
law 11771
subst 11681 11673 10816 11770 11772
+ 1 11676
= 11677 11774
= 11675 1
* 375 10809
* 1 11777
* 337 8072
* 5 11779
= 11780 59
= 11779 1
* 5 11302
* 17 11713
= 11784 70
refl 11783
law 11786
subst 11785 11302 10817 11716 11787
* 8746 127
spec 8751 127 8752
* 8754 127
* 8756 234
= 11792 11340
refl 11791
law 11794
subst 11793 8754 8746 8759 11795
= 1 11792
spec 8766 127 8773
subst 11797 11791 11777 11798 11795
subst 11782 11791 11789 11796 11799
subst 11782 11789 11783 11790 11800
subst 11782 11783 10818 11788 11801
refl 11778
law 11803
subst 11781 11777 10818 11802 11804
* 8086 10809
spec 11754 10809 11755
* 8060 10809
* 8119 8072
* 1 8072
= 11809 11810
refl 11808
law 11812
subst 11811 8060 8086 11572 11813
= 1 11809
spec 8122 10809 11765
subst 11815 11808 11672 11816 11813
subst 11776 11808 11806 11814 11817
subst 11776 11806 11778 11807 11818
subst 11776 11778 10819 11805 11819
refl 11674
law 11821
subst 11775 11672 10819 11820 11822
subst 11678 11679 11670 11773 11823
* 337 10892
+ 11675 8059
= 11825 11826
* 298 8
* 298 1
+ 8767 11829
= 11828 11830
all 11831
spec 74 375 2428
spec 11832 10810 11833
spec 11827 10813 11834
subst 11669 11674 11670 11824 11835
subst 11669 11670 10820 11671 11836
refl 11666
law 11838
subst 11668 11660 10820 11837 11839
+ 1 11663
= 11664 11841
= 11662 1
* 51 10810
* 51 10813
+ 11844 11845
* 51 8073
* 51 10833
+ 11847 11848
= 11849 1
+ 10810 11845
+ 8073 11848
= 11852 10892
spec 56 10813 2428
refl 11851
law 11855
subst 11853 11845 10813 11854 11856
+ 1 11848
= 11849 11858
spec 56 10810 2428
refl 11846
law 11861
subst 11859 11844 10810 11860 11862
subst 11850 11851 11648 11857 11863
* 51 10892
+ 11847 55
= 11865 11866
spec 3994 10810 3995
spec 11867 10813 11868
subst 11843 11846 11648 11864 11869
refl 11661
law 11871
subst 11842 11659 11648 11870 11872
subst 11665 11666 11653 11840 11873
spec 10392 11648 10393
subst 11652 11661 11653 11874 11875
subst 11652 11653 10822 11658 11876
* 9896 10164
* 9959 10171
= 11879 10390
= 10171 1
* 1 8093
+ 64 11882
* 11883 127
+ 5087 8722
* 11885 234
= 11886 1
* 64 127
* 11882 127
+ 11888 11889
* 8722 234
+ 8140 11891
= 11892 1
+ 10810 11889
+ 8073 11891
= 11895 10892
= 11891 1
* 8093 127
* 1 11898
* 8095 234
* 5 11900
= 11901 59
= 11900 1
* 234 127
* 5 11904
* 17 11695
= 11906 70
spec 8087 127 8088
refl 11905
law 11909
subst 11907 11904 10811 11908 11910
spec 8098 127 8104
subst 11903 11905 10812 11911 11912
refl 11899
law 11914
subst 11902 11898 10812 11913 11915
* 8722 1
* 5 8096
= 11917 11918
spec 85 8093 5406
spec 11919 127 11920
subst 11897 11899 10813 11916 11921
refl 11894
law 11923
subst 11896 11889 10813 11922 11924
+ 1 11891
= 11892 11926
spec 5405 127 5407
refl 11890
law 11929
subst 11927 11888 10810 11928 11930
subst 11893 11894 11648 11925 11931
* 11885 1
+ 5403 11917
= 11933 11934
spec 11532 11882 11533
spec 11935 127 11936
subst 11887 11890 11648 11932 11937
= 10171 11340
= 10170 1
+ 1 11340
* 5 11941
* 17 11539
= 11943 1
* 5 11340
+ 59 11945
* 17 8746
+ 69 11947
= 11948 1
+ 64 11945
+ 5087 11947
= 11951 11550
= 11947 1
* 64 234
spec 5405 234 5407
= 8064 8086
refl 1539
law 11957
subst 11956 59 64 5413 11958
= 1 8064
spec 84 234 11565
subst 11960 1539 11945 11961 11958
subst 11953 1539 11954 11959 11962
subst 11953 11954 11882 11955 11963
refl 11950
law 11965
subst 11952 11945 11882 11964 11966
+ 1 11947
= 11948 11968
refl 11946
law 11970
subst 11969 59 64 5413 11971
subst 11949 11950 11883 11967 11972
* 112 8
+ 148 478
= 11974 11975
all 11976
spec 74 5 2428
spec 11977 1 11978
spec 72 11340 11979
subst 11944 11946 11883 11973 11980
= 10170 70
= 377 1
* 10004 1
= 11601 1
+ 55 11347
= 11604 1
+ 1 11347
= 11607 8
refl 11988
law 11990
subst 11989 11347 11340 11352 11991
+ 1 8754
= 11604 11993
spec 56 1 2428
refl 11986
law 11996
subst 11994 55 1 11995 11997
subst 11987 11988 11941 11992 11998
spec 10358 1 10359
subst 11985 11986 11941 11999 12000
= 377 64
refl 9057
law 12003
subst 12002 296 10004 10050 12004
subst 11983 11984 11941 12001 12005
refl 10163
law 12007
subst 11982 9057 11941 12006 12008
subst 11940 11942 11883 11981 12009
subst 11939 10163 11883 12010 10544
subst 11881 11884 11648 11938 12011
refl 11878
law 12013
subst 11880 10164 11648 12012 12014
* 1 10171
= 10172 12016
refl 10165
law 12018
subst 12017 376 9896 9995 12019
subst 11647 11878 11649 12015 12020
subst 11647 11649 10822 11877 12021
refl 10169
law 12023
subst 11646 10165 10822 12022 12024
subst 10177 11192 10831 11644 12025
subst 10177 10831 10826 11191 12026
subst 10827 10169 10826 12027 12024
* 5 10803
* 1 12029
+ 12030 11475
+ 11882 12031
+ 64 12032
+ 112 127
* 12033 12034
* 17 10834
* 5 12036
+ 12037 11478
+ 8722 12038
+ 5087 12039
* 12040 4345
= 12041 1
+ 5399 10810
+ 12043 10861
+ 10845 8073
+ 12045 10866
= 12046 1
+ 12045 1
= 12048 10926
spec 11250 10810 11251
spec 12049 10861 12050
subst 12047 10871 10826 10924 12051
* 64 12034
* 12032 12034
+ 12053 12054
* 5087 4345
* 12039 4345
+ 12056 12057
= 12058 1
+ 12043 12054
+ 12045 12057
= 12061 12048
= 12057 1
+ 10802 10813
+ 12064 10938
+ 10847 10833
+ 12066 10943
= 12067 1
+ 12066 1
= 12069 10992
* 112 10838
* 17 12071
+ 12072 5
+ 12073 1
+ 12072 8
= 12074 12075
all 12076
spec 23 10802 2428
spec 12077 10813 12078
spec 12070 10938 12079
subst 12068 10955 10861 10990 12080
* 11882 12034
* 12031 12034
+ 12082 12083
* 8722 4345
* 12038 4345
+ 12085 12086
= 12087 1
+ 12064 12083
+ 12066 12086
= 12090 12069
= 12086 1
+ 10806 10816
+ 12093 11012
+ 10850 10837
+ 12095 11017
= 12096 1
+ 12095 1
= 12098 11060
* 234 11044
* 112 12100
* 17 12101
+ 12102 5
+ 12103 1
+ 12102 8
= 12104 12105
all 12106
spec 23 10806 2428
spec 12107 10816 12108
spec 12099 11012 12109
subst 12097 11036 10938 11058 12110
* 12030 12034
* 11475 12034
+ 12112 12113
* 12037 4345
* 11478 4345
+ 12115 12116
= 12117 1
+ 12093 12113
+ 12095 12116
= 12120 12098
= 12116 1
* 11475 127
+ 11482 12123
* 11478 234
+ 11484 12125
= 12126 1
+ 10808 12123
+ 10853 12125
= 12129 10890
= 12125 1
* 1 11789
* 8748 234
* 5 12133
= 12134 59
= 12133 1
subst 12136 11783 10818 11788 11790
refl 12132
law 12138
subst 12135 11789 10818 12137 12139
spec 11512 127 11513
subst 12131 12132 10819 12140 12141
refl 12128
law 12143
subst 12130 12123 10819 12142 12144
+ 1 12125
= 12126 12146
refl 12124
law 12148
subst 12147 11482 10808 11515 12149
subst 12127 12128 11012 12145 12150
* 11478 128
+ 11484 11510
= 12152 12153
* 112 298
* 17 12155
* 12156 8
* 12156 5
* 12156 1
+ 12158 12159
= 12157 12160
all 12161
spec 74 11475 2428
spec 12162 112 12163
spec 12154 127 12164
subst 12122 12124 11012 12151 12165
refl 12119
law 12167
subst 12121 12113 11012 12166 12168
+ 1 12116
= 12117 12170
= 12115 1
* 12030 112
* 12030 127
+ 12173 12174
* 12037 127
* 12037 234
+ 12176 12177
= 12178 1
+ 10806 12174
+ 10850 12177
= 12181 10888
= 12177 1
* 12029 127
* 1 12184
* 12036 234
* 5 12186
= 12187 59
= 12186 1
* 10803 127
* 5 12190
* 10834 234
* 17 12192
= 12193 70
= 12192 1
* 234 10817
* 375 10838
= 12197 1
* 10811 375
* 10803 1
* 234 8060
= 12200 12201
spec 11708 234 11709
spec 12202 375 12203
* 11904 375
* 11695 337
= 12206 8726
refl 12205
law 12208
subst 12207 11904 10811 11908 12209
= 1 12206
* 11695 1
* 375 11347
= 12212 12213
spec 8123 127 8124
spec 12214 375 12215
subst 12211 12205 12196 12216 12209
subst 12198 12205 12199 12210 12217
subst 12198 12199 10814 12204 12218
* 234 11302
* 375 11713
= 12221 8060
refl 12220
law 12223
subst 12222 11302 10817 11716 12224
* 10834 1
* 375 8059
= 12226 12227
spec 8123 375 8124
spec 12228 127 12229
subst 12195 12220 12196 12225 12230
subst 12195 12196 10814 12219 12231
refl 12191
law 12233
subst 12194 12190 10814 12232 12234
* 12036 1
* 17 12226
= 12236 12237
spec 8102 10803 8103
spec 12238 127 12239
subst 12189 12191 10815 12235 12240
refl 12185
law 12242
subst 12188 12184 10815 12241 12243
* 12037 1
* 5 12236
= 12245 12246
spec 85 12029 5406
spec 12247 127 12248
subst 12183 12185 10816 12244 12249
refl 12180
law 12251
subst 12182 12174 10816 12250 12252
+ 1 12177
= 12178 12254
= 12176 1
* 12029 112
* 1 12257
* 12036 127
* 5 12259
= 12260 59
= 12259 1
* 10803 112
* 5 12263
* 10834 127
* 17 12265
= 12266 70
= 12265 1
* 234 8083
* 375 11498
= 12270 8060
refl 12269
law 12272
subst 12271 8083 10226 11501 12273
spec 12228 112 12229
subst 12268 12269 11283 12274 12275
subst 12268 11283 10804 11318 12276
refl 12264
law 12278
subst 12267 12263 10804 12277 12279
spec 12238 112 12239
subst 12262 12264 10805 12280 12281
refl 12258
law 12283
subst 12261 12257 10805 12282 12284
spec 12247 112 12248
subst 12256 12258 10806 12285 12286
refl 12175
law 12288
subst 12255 12173 10806 12287 12289
subst 12179 12180 12093 12253 12290
* 12037 128
+ 12176 12245
= 12292 12293
* 112 11044
* 17 12295
* 12296 8
* 12296 5
* 12296 1
+ 12298 12299
= 12297 12300
all 12301
spec 74 12030 2428
spec 12302 112 12303
spec 12294 127 12304
subst 12172 12175 12093 12291 12305
refl 12114
law 12307
subst 12171 12112 12093 12306 12308
subst 12118 12119 12094 12169 12309
* 12038 1
+ 12245 11510
= 12311 12312
+ 12296 5
* 12314 1
+ 12299 59
= 12315 12316
all 12317
spec 80 12030 2428
spec 12318 11475 12319
spec 12313 12034 12320
subst 12092 12114 12094 12310 12321
subst 12092 12094 10938 12111 12322
refl 12089
law 12324
subst 12091 12083 10938 12323 12325
+ 1 12086
= 12087 12327
= 12085 1
* 11882 112
+ 12330 11889
* 8722 127
+ 12332 11891
= 12333 1
+ 10802 11889
+ 10847 11891
= 12336 10881
refl 12335
law 12338
subst 12337 11889 10813 11922 12339
= 12333 11926
= 12332 1
* 1 11384
* 8095 127
* 5 12344
= 12345 59
= 12344 1
subst 12347 11378 10801 11383 11385
refl 12343
law 12349
subst 12346 11384 10801 12348 12350
spec 11919 112 11920
subst 12342 12343 10802 12351 12352
refl 12331
law 12354
subst 12341 12330 10802 12353 12355
subst 12334 12335 12064 12340 12356
* 8722 128
+ 12332 11917
= 12358 12359
* 17 10289
* 12361 8
* 12361 5
* 12361 1
+ 12363 12364
= 12362 12365
all 12366
spec 74 11882 2428
spec 12367 112 12368
spec 12360 127 12369
subst 12329 12331 12064 12357 12370
refl 12084
law 12372
subst 12328 12082 12064 12371 12373
subst 12088 12089 12065 12326 12374
* 12039 1
+ 11917 12311
= 12376 12377
+ 12361 5
* 12379 1
+ 12364 59
= 12380 12381
all 12382
spec 80 11882 2428
spec 12383 12031 12384
spec 12378 12034 12385
subst 12063 12084 12065 12375 12386
subst 12063 12065 10861 12081 12387
refl 12060
law 12389
subst 12062 12054 10861 12388 12390
+ 1 12057
= 12058 12392
= 12056 1
+ 4343 11888
+ 5088 8140
= 12396 1
+ 5399 11888
+ 10845 8140
= 12399 10874
refl 12398
law 12401
subst 12400 11888 10810 11928 12402
+ 1 8140
= 12396 12404
refl 12395
law 12406
subst 12405 4343 5399 5408 12407
subst 12397 12398 12043 12403 12408
* 5087 128
+ 5088 5403
= 12410 12411
* 8078 8
* 8078 5
+ 12414 8141
= 12413 12415
all 12416
spec 74 64 2428
spec 12417 112 12418
spec 12412 127 12419
subst 12394 12395 12043 12409 12420
refl 12055
law 12422
subst 12393 12053 12043 12421 12423
subst 12059 12060 12044 12391 12424
* 12040 1
+ 5403 12376
= 12426 12427
spec 11532 12032 11533
spec 12428 12034 12429
subst 12042 12055 12044 12425 12430
subst 12042 12044 10826 12052 12431
* 12033 233
* 12040 1686
= 12434 12426
+ 1 234
= 3223 12436
spec 15 127 2428
spec 12437 112 12438
refl 12433
law 12440
subst 12435 233 12034 12439 12441
* 1 1686
= 10161 12443
= 10160 1
* 11539 11941
* 11541 11539
= 12447 1
+ 11883 12031
+ 11885 1
+ 8722 1
+ 5087 12451
= 12450 12452
+ 11528 1
+ 8078 8
= 12454 12455
all 12456
spec 23 64 2428
spec 12457 11882 12458
spec 12453 12031 12459
* 8746 11941
+ 11942 12461
* 8748 11539
+ 11943 12463
= 12464 1
+ 11883 12461
+ 11885 12463
= 12467 12450
= 12463 1
+ 11475 12030
+ 11478 1
+ 1 11478
= 12471 12472
spec 15 11475 2428
spec 12473 12030 12474
* 8746 11340
+ 11342 12476
* 8748 8746
+ 11545 12478
= 12479 1
+ 11475 12476
+ 11478 12478
= 12482 12471
= 12478 1
* 5 11737
* 5 10834
* 17 12486
= 12487 1
* 64 10803
spec 5405 10803 5407
* 59 10803
* 69 10834
* 1 10834
= 12492 12493
refl 12491
law 12495
subst 12494 59 64 5413 12496
= 1 12492
spec 84 10803 11565
subst 12498 12491 12485 12499 12496
subst 12488 12491 12489 12497 12500
subst 12488 12489 12030 12490 12501
* 375 11340
* 5 12503
* 337 8746
* 17 12505
= 12506 70
= 12505 1
* 1 11695
* 5 11697
= 12510 59
refl 12509
law 12512
subst 12511 11695 10803 11700 12513
* 8086 234
spec 11754 234 11755
* 8060 234
* 8119 375
= 12518 8086
refl 12517
law 12520
subst 12519 8060 8086 11572 12521
= 1 12518
spec 8122 234 11765
subst 12523 12517 12503 12524 12521
subst 12508 12517 12515 12522 12525
subst 12508 12515 12509 12516 12526
subst 12508 12509 11737 12514 12527
refl 12504
law 12529
subst 12507 12503 11737 12528 12530
spec 8751 11340 8752
subst 12484 12504 12485 12531 12532
subst 12484 12485 12030 12502 12533
refl 12481
law 12535
subst 12483 12476 12030 12534 12536
+ 1 12478
= 12479 12538
refl 12477
law 12540
subst 12539 11342 11475 11578 12541
subst 12480 12481 12470 12537 12542
* 8748 8
+ 11545 8749
= 12544 12545
* 12155 8
* 12155 5
* 12155 1
+ 12548 12549
= 12547 12550
all 12551
spec 74 8746 2428
spec 12552 1 12553
spec 12546 11340 12554
subst 12469 12477 12470 12543 12555
subst 12469 12470 12031 12475 12556
refl 12466
law 12558
subst 12468 12461 12031 12557 12559
+ 1 12463
= 12464 12561
refl 12462
law 12563
subst 12562 11942 11883 11981 12564
subst 12465 12466 12449 12560 12565
spec 11590 11941 11596
subst 12448 12462 12449 12566 12567
subst 12448 12449 12033 12460 12568
* 11539 9057
* 11541 377
= 12571 11588
refl 12570
law 12573
subst 12572 9057 11941 12006 12574
* 1 377
= 10160 12576
refl 9058
law 12578
subst 12577 377 11539 11625 12579
subst 12445 12570 12446 12575 12580
subst 12445 12446 12033 12569 12581
refl 9059
law 12583
subst 12444 9058 12033 12582 12584
subst 10162 12433 12035 12442 12585
subst 10162 12035 10826 12432 12586
subst 10162 10826 10169 12028 12587
subst 10162 10169 9060 10799 12588
mp 9061 10159 12589
mp 9056 2428 12590
intro 12591
gen 12592
mp 8000 8001 12593
intro 12594
dne 12595
mp 9025 2428 12596
intro 12597
gen 12598
mp 8000 8001 12599
intro 12600
dne 12601
mp 8992 2428 12602
intro 12603
gen 12604
mp 8000 8001 12605
intro 12606
dne 12607
intro 12608
intro 12609
intro 12610
gen 12611
gen 12612
gen 12613
gen 12614
gen 12615
mp 1724 8967 12616
intro 12617
mp 1211 2428 2428
intro 12619
intro 12620
mp 1213 2428 12621
intro 12622
dne 12623
spec 1106 112 2428
mp 1034 12625 2428
intro 12626
mp 1108 12624 12627
= 8069 112
= 8070 127
* 127 112
* 12631 337
= 12632 234
* 11904 298
= 12634 375
* 11695 327
= 12636 1
= 1 337
= 4521 1122
imp 12639 89
all 12640
imp 12641 89
+ 1127 327
= 17 12643
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
imp 12642 12648
imp 12649 89
imp 12650 89
imp 1118 12651
imp 12652 89
imp 12653 89
imp 252 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
= 4657 4418
imp 12663 89
all 12664
imp 12665 89
+ 4423 253
= 17 12667
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
imp 12666 12672
imp 12673 89
imp 12674 89
imp 4416 12675
imp 12676 89
imp 12677 89
imp 252 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
= 374 4418
imp 12687 89
all 12688
imp 12689 89
+ 4423 112
= 17 12691
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
imp 12690 12696
imp 12697 89
imp 12698 89
imp 4416 12699
imp 12700 89
imp 12701 89
imp 252 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
= 337 1
imp 12710 12711
imp 12686 12712
= 374 4545
imp 12714 89
all 12715
imp 12716 89
+ 4550 112
= 17 12718
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
imp 12717 12723
imp 12724 89
imp 12725 89
imp 4542 12726
imp 12727 89
imp 12728 89
imp 252 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12737 104
imp 4841 12738
all 12739
spec 1441 253 2428
spec 12740 375 12741
spec 12713 17 12742
mp 12662 12743 2428
mp 1147 12744 2428
refl 375
law 12746
subst 12638 375 17 12745 12747
* 11340 327
= 12749 112
= 1 375
= 4398 1159
imp 12752 89
all 12753
imp 12754 89
+ 1164 298
= 17 12756
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
imp 12755 12761
imp 12762 89
imp 12763 89
imp 1155 12764
imp 12765 89
imp 12766 89
imp 252 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
= 374 1122
imp 12776 89
all 12777
imp 12778 89
+ 1127 112
= 17 12780
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 12779 12785
imp 12786 89
imp 12787 89
imp 1118 12788
imp 12789 89
imp 12790 89
imp 252 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
= 375 1
imp 12799 12800
imp 12662 12801
imp 12710 104
imp 4730 12803
all 12804
spec 1441 327 2428
spec 12805 234 12806
spec 12802 5 12807
mp 12775 12808 2428
mp 1184 12809 2428
refl 234
law 12811
subst 12751 234 5 12810 12812
* 70 327
= 12814 112
= 1 234
= 1097 1513
imp 12817 89
all 12818
imp 12819 89
+ 1518 337
= 17 12821
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
imp 12820 12826
imp 12827 89
imp 12828 89
imp 1510 12829
imp 12830 89
imp 12831 89
imp 252 12832
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
= 4398 1478
imp 12841 89
all 12842
imp 12843 89
+ 1483 298
= 17 12845
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
imp 12844 12850
imp 12851 89
imp 12852 89
imp 1475 12853
imp 12854 89
imp 12855 89
imp 252 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 12861 89
all 12862
imp 12863 89
= 234 1
imp 4656 12865
imp 12864 12866
= 374 1159
imp 12868 89
all 12869
imp 12870 89
+ 1164 112
= 17 12872
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
imp 12871 12877
imp 12878 89
imp 12879 89
imp 1155 12880
imp 12881 89
imp 12882 89
imp 252 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12891 104
imp 1184 12892
all 12893
spec 1441 337 2428
spec 12894 127 12895
spec 12867 1 12896
mp 12840 12897 2428
imp 734 292
all 12899
all 12900
* 373 5
s 12902
= 336 12903
imp 12904 89
all 12905
imp 12906 89
* 1 12903
+ 12908 127
= 17 12909
imp 12910 89
all 12911
imp 12912 89
imp 12913 89
imp 12907 12914
imp 12915 89
imp 12916 89
imp 12901 12917
imp 12918 89
imp 12919 89
imp 252 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
+ 327 337
= 1109 12929
+ 1 127
+ 1 298
= 12931 12932
= 127 298
imp 12933 12934
= 12436 13
= 234 5
imp 12936 12937
all 12938
spec 46 112 2428
spec 12939 337 12940
spec 12935 327 12941
+ 253 127
= 12943 1
+ 253 298
= 1 12945
refl 12929
law 12947
subst 12946 12929 253 2428 12948
subst 12944 253 12929 12949 2428
mp 12930 12942 12950
subst 12928 112 337 12951 2428
mp 4519 12898 12952
refl 127
law 12954
subst 12816 127 1 12953 12955
subst 12815 1 127 12956 2428
subst 12750 5 234 12813 12957
subst 12637 17 375 12748 12958
intro 12959
mp 1186 2428 2428
intro 12961
intro 12962
mp 1188 2428 12963
intro 12964
dne 12965
mp 1186 12960 12966
intro 12967
mp 403 2428 2428
intro 12969
intro 12970
mp 1188 2428 12971
intro 12972
dne 12973
mp 403 12968 12974
intro 12975
mp 1189 2428 2428
intro 12977
intro 12978
mp 1191 2428 12979
intro 12980
dne 12981
mp 1189 12976 12982
intro 12983
mp 1184 2428 2428
intro 12985
intro 12986
mp 1191 2428 12987
intro 12988
dne 12989
mp 1184 12984 12990
intro 12991
mp 1192 2428 2428
intro 12993
intro 12994
mp 1194 2428 12995
intro 12996
dne 12997
mp 1192 12992 12998
intro 12999
mp 1147 2428 2428
intro 13001
intro 13002
mp 1194 2428 13003
intro 13004
dne 13005
mp 1147 13000 13006
intro 13007
mp 1195 2428 2428
intro 13009
intro 13010
mp 1197 2428 13011
intro 13012
dne 13013
mp 1195 13008 13014
intro 13015
mp 1110 2428 2428
intro 13017
intro 13018
mp 1197 2428 13019
intro 13020
dne 13021
mp 1110 13016 13022
intro 13023
mp 1198 13024 2428
mp 12635 2428 13025
intro 13026
gen 13027
mp 1200 2428 13028
intro 13029
dne 13030
mp 12633 2428 13031
intro 13032
gen 13033
mp 1203 2428 13034
intro 13035
dne 13036
mp 12630 2428 13037
intro 13038
gen 13039
mp 1206 2428 13040
intro 13041
dne 13042
mp 12629 2428 13043
intro 13044
gen 13045
mp 1209 12628 13046
intro 13047
dne 13048
intro 13049
intro 13050
intro 13051
intro 13052
intro 13053
gen 13054
gen 13055
gen 13056
gen 13057
gen 13058
gen 13059
gen 13060
mp 1454 12618 13061
intro 13062
= 336 8876
imp 13064 89
all 13065
imp 13066 89
+ 8881 127
= 17 13068
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
imp 13067 13073
imp 13074 89
imp 13075 89
imp 8874 13076
imp 13077 89
imp 13078 89
imp 252 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 8901 104
imp 13087 13088
all 13089
all 13090
imp 1441 13091
all 13092
imp 1341 104
imp 1282 13094
all 13095
all 13096
ind 1441
spec 1343 5 2428
mp 1282 13099 2428
subst 7386 51 1 8862 13100
intro 13101
intro 13102
gen 13103
gen 13104
mp 13097 13098 13105
= 17 527
imp 13107 89
imp 403 13108
imp 13109 89
imp 13110 89
all 13111
= 169 299
imp 13113 89
all 13114
imp 13115 89
imp 13116 292
all 13117
all 13118
* 5448 5
s 13120
= 374 13121
imp 13122 89
all 13123
imp 13124 89
* 1 13121
+ 13126 112
= 17 13127
imp 13128 89
all 13129
imp 13130 89
imp 13131 89
imp 13125 13132
imp 13133 89
imp 13134 89
imp 13119 13135
imp 13136 89
imp 13137 89
imp 252 13138
imp 13139 89
imp 13140 89
all 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
= 5 789
imp 13147 89
imp 4212 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
imp 13146 13153
spec 1412 17 2428
spec 13154 5 13155
mp 13087 13156 2428
= 17 789
imp 13158 89
imp 4212 13159
imp 13160 89
imp 13161 89
all 13162
= 336 13121
imp 13164 89
all 13165
imp 13166 89
+ 13126 127
= 17 13168
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
imp 13167 13173
imp 13174 89
imp 13175 89
imp 13119 13176
imp 13177 89
imp 13178 89
imp 252 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
= 169 1043
imp 13188 89
all 13189
imp 13190 89
imp 13191 292
all 13192
all 13193
* 5533 5
s 13195
= 374 13196
imp 13197 89
all 13198
imp 13199 89
* 1 13196
+ 13201 112
= 17 13202
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
imp 13200 13207
imp 13208 89
imp 13209 89
imp 13194 13210
imp 13211 89
imp 13212 89
imp 252 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
= 5 9057
imp 13222 89
imp 5175 13223
imp 13224 89
imp 13225 89
all 13226
imp 13227 89
imp 13221 13228
spec 1412 112 2428
spec 13229 5 13230
mp 13187 13231 2428
= 10179 1
mp 13158 2428 2428
intro 13234
intro 13235
mp 13160 2428 13236
intro 13237
dne 13238
subst 6837 17 789 13239 6839
= 10179 9057
imp 5175 7386
imp 326 13242
imp 4396 104
imp 1820 13244
all 13245
spec 13246 5 2428
spec 13243 1 13247
= 112 786
imp 13249 89
imp 365 13250
mp 365 2428 2428
intro 13252
intro 13253
mp 13251 2428 13254
intro 13255
dne 13256
mp 365 13248 13257
mp 4212 2428 2428
intro 13259
intro 13260
mp 13160 2428 13261
intro 13262
dne 13263
mp 4212 13258 13264
refl 786
law 13266
subst 13241 5 1 13265 13267
subst 13233 789 17 13240 13268
mp 13249 2428 2428
intro 13270
intro 13271
mp 13251 2428 13272
intro 13273
dne 13274
subst 8068 786 17 13269 13275
mp 6810 2428 13276
intro 13277
gen 13278
mp 13163 13232 13279
intro 13280
dne 13281
mp 37 2428 13282
intro 13283
gen 13284
mp 13112 13157 13285
intro 13286
dne 13287
intro 13288
intro 13289
gen 13290
gen 13291
intro 13292
gen 13293
mp 13093 13106 13294
mp 1442 13063 13295
intro 13296
imp 13112 89
= 112 789
imp 13299 89
imp 4212 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
s 10179
= 7 13306
imp 13307 89
all 13308
imp 13309 89
* 1 13306
+ 13311 5
= 112 13312
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
imp 13310 13317
imp 13318 89
imp 13319 89
all 13320
= 234 265
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
imp 263 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
all 13331
spec 559 5 2428
spec 13332 1 13333
spec 557 112 13334
= 127 9057
imp 13336 89
imp 5175 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
spec 13340 1 2428
= 127 245
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
imp 243 13348
imp 13349 89
= 375 265
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
imp 263 13355
imp 13356 89
= 375 284
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 282 13362
imp 13363 89
imp 13357 13364
imp 369 13365
all 13366
all 13367
= 169 378
imp 13369 89
all 13370
imp 13371 89
+ 383 17
= 127 13373
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
imp 13372 13378
imp 13379 89
imp 13380 89
imp 13368 13381
imp 13382 89
imp 13383 89
imp 13350 13384
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
spec 4210 17 2428
s 2864
= 237 13391
imp 13392 89
all 13393
imp 13394 89
* 1 13391
+ 13396 51
= 112 13397
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
imp 13395 13402
imp 13403 89
* 276 127
s 13405
= 275 13406
imp 13407 89
all 13408
imp 13409 89
* 1 13406
+ 13411 273
= 234 13412
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
imp 13410 13417
imp 13418 89
imp 962 13419
imp 1372 13420
all 13421
all 13422
imp 13423 13320
imp 13424 89
imp 13425 89
imp 13404 13426
imp 13427 89
spec 13387 5 2428
mp 13404 2428 2428
= 7 607
imp 13431 89
all 13432
imp 13433 89
* 1 607
+ 13435 5
= 375 13436
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
imp 13434 13441
imp 13442 89
+ 12903 1
* 6023 234
s 13445
= 13444 13446
imp 13447 89
all 13448
imp 13449 89
* 1 13446
+ 13451 12902
= 375 13452
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
imp 13450 13457
imp 13458 89
imp 13443 13459
imp 5979 13460
* 276 375
s 13462
= 275 13463
imp 13464 89
all 13465
imp 13466 89
* 1 13463
+ 13468 273
= 337 13469
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
imp 13467 13474
imp 13475 89
imp 749 13476
imp 13191 13477
all 13478
spec 13479 5 2428
spec 13461 1 13480
= 4528 338
imp 13482 89
all 13483
imp 13484 89
= 4664 5
imp 13486 89
all 13487
imp 13488 89
= 374 5
imp 13490 89
all 13491
imp 13492 89
imp 13489 13493
imp 5948 13494
imp 108 6818
imp 2088 13496
all 13497
spec 125 6 2428
spec 13498 375 13499
spec 13495 376 13500
mp 1372 13501 2428
spec 102 375 2428
mp 13485 13502 13503
mp 8871 13481 13504
mp 962 13505 2428
intro 13506
intro 13507
gen 13508
gen 13509
mp 13423 2428 13510
mp 13319 13511 2428
intro 13512
mp 13425 13430 13513
intro 13514
mp 13428 13429 13515
intro 13516
mp 13389 13390 13517
intro 13518
mp 4212 2428 13519
+ 1377 1
* 1643 17
s 13522
= 13521 13523
imp 13524 89
all 13525
imp 13526 89
* 1 13523
+ 13528 1376
= 112 13529
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
imp 13527 13534
imp 13535 89
= 336 13523
imp 13537 89
all 13538
imp 13539 89
+ 13528 127
= 112 13541
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
imp 13540 13546
imp 13547 89
* 5448 112
s 13549
= 297 13550
imp 13551 89
all 13552
imp 13553 89
* 1 13550
+ 13555 234
= 127 13556
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 13554 13561
imp 13562 89
= 7 13550
imp 13564 89
all 13565
imp 13566 89
+ 13555 5
= 127 13568
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 13567 13573
imp 13574 89
imp 13575 8068
imp 13563 13576
* 5533 127
s 13578
= 169 13579
imp 13580 89
all 13581
imp 13582 89
* 1 13579
+ 13584 17
= 234 13585
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
imp 13583 13590
imp 13591 89
= 7 13579
imp 13593 89
all 13594
imp 13595 89
+ 13584 5
= 234 13597
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
imp 13596 13602
imp 13603 89
imp 13604 104
imp 13592 13605
all 13606
= 169 607
imp 13608 89
all 13609
imp 13610 89
+ 13435 17
= 375 13612
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
imp 13611 13617
imp 13618 89
imp 13443 104
imp 13619 13620
all 13621
all 13622
= 337 685
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
imp 683 13628
imp 13629 89
= 337 835
imp 13631 89
all 13632
imp 13633 89
imp 13634 89
imp 834 13635
imp 13636 89
imp 13637 104
imp 13630 13638
all 13639
all 13640
all 13641
spec 848 17 2428
spec 13642 5 13643
spec 13623 335 13644
spec 13607 112 13645
spec 13577 789 13646
mp 13548 13647 2428
= 297 296
imp 13649 89
all 13650
imp 13651 89
= 3314 376
imp 13653 89
all 13654
imp 13655 89
s 10182
= 7 13657
imp 13658 89
all 13659
imp 13660 89
* 1 13657
+ 13662 5
= 127 13663
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
imp 13661 13668
imp 13669 89
+ 378 1
= 13671 13550
imp 13672 89
all 13673
imp 13674 89
+ 13555 377
= 127 13676
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
imp 13675 13681
imp 13682 89
imp 13670 13683
imp 13656 13684
imp 8871 13420
all 13686
spec 13687 127 2428
spec 13685 1 13688
spec 92 335 2428
mp 13652 13689 13690
mp 13319 13691 2428
mp 13536 13648 13692
mp 13299 13520 13693
intro 13694
mp 13302 13343 13695
intro 13696
mp 13342 2428 13697
intro 13698
gen 13699
mp 13321 13335 13700
intro 13701
dne 13702
intro 13703
mp 1356 2428 2428
intro 13705
intro 13706
mp 1358 2428 13707
intro 13708
dne 13709
mp 1356 13704 13710
intro 13711
mp 994 2428 2428
intro 13713
intro 13714
mp 1358 2428 13715
intro 13716
dne 13717
mp 994 13712 13718
intro 13719
mp 1359 2428 2428
intro 13721
intro 13722
mp 1361 2428 13723
intro 13724
dne 13725
mp 1359 13720 13726
intro 13727
mp 252 2428 2428
intro 13729
intro 13730
mp 1361 2428 13731
intro 13732
dne 13733
mp 252 13728 13734
intro 13735
mp 1362 13736 2428
mp 13305 2428 13737
intro 13738
gen 13739
mp 1364 2428 13740
intro 13741
dne 13742
mp 13298 2428 13743
intro 13744
gen 13745
mp 1367 2428 13746
intro 13747
dne 13748
intro 13749
gen 13750
gen 13751
mp 1413 13297 13752
intro 13753
= 5 51
= 17 51
= 336 13391
imp 13757 89
all 13758
imp 13759 89
+ 13396 127
= 112 13761
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
imp 13760 13766
imp 13767 89
= 7 13391
imp 13769 89
all 13770
imp 13771 89
+ 13396 5
= 112 13773
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
imp 13772 13778
imp 13779 89
imp 13780 5530
imp 13768 13781
s 3910
= 169 13783
imp 13784 89
all 13785
imp 13786 89
* 1 13783
+ 13788 17
= 127 13789
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
imp 13787 13794
imp 13795 89
= 7 13783
imp 13797 89
all 13798
imp 13799 89
+ 13788 5
= 127 13801
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
imp 13800 13806
imp 13807 89
imp 13808 104
imp 13796 13809
all 13810
= 375 685
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
imp 683 13816
imp 13817 89
= 375 835
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
imp 834 13823
imp 13824 89
imp 13825 104
imp 13818 13826
all 13827
all 13828
all 13829
spec 848 5 2428
spec 13830 1 13831
spec 846 0 13832
spec 13811 17 13833
spec 13782 51 13834
mp 1329 13835 2428
mp 252 13836 2428
intro 13837
mp 1329 2428 2428
intro 13839
intro 13840
mp 1331 2428 13841
intro 13842
dne 13843
mp 1329 13838 13844
intro 13845
mp 443 2428 2428
intro 13847
intro 13848
mp 1331 2428 13849
intro 13850
dne 13851
mp 443 13846 13852
intro 13853
mp 1332 2428 2428
intro 13855
intro 13856
mp 1334 2428 13857
intro 13858
dne 13859
mp 1332 13854 13860
intro 13861
mp 1334 2428 13731
intro 13863
dne 13864
mp 252 13862 13865
intro 13866
mp 1335 13867 2428
mp 13756 2428 13868
intro 13869
gen 13870
mp 1337 2428 13871
intro 13872
dne 13873
mp 13755 2428 13874
intro 13875
gen 13876
mp 1340 2428 13877
intro 13878
dne 13879
intro 13880
gen 13881
mp 1344 13754 13882
intro 13883
imp 204 89
spec 780 1 2428
spec 779 5 13886
mp 13885 13887 2428
mp 186 2428 13888
intro 13889
dne 13890
intro 13891
gen 13892
gen 13893
mp 1317 13884 13894
intro 13895
imp 440 1231
= 2 17
imp 13898 89
all 13899
imp 13900 89
= 1233 234
imp 326 1291
imp 13903 89
imp 13904 89
imp 13902 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
imp 13901 13919
imp 13920 89
imp 13897 13921
imp 13922 89
* 55 51
= 13924 1
+ 0 5
= 13926 5
+ 0 17
= 13928 17
= 13924 5
= 374 0
imp 13931 89
all 13932
imp 13933 89
imp 13934 1231
= 2 112
imp 13936 89
all 13937
imp 13938 89
= 1233 375
imp 1070 1291
imp 13941 89
imp 13942 89
imp 13940 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
all 13955
imp 13956 89
imp 13939 13957
imp 13958 89
imp 13935 13959
imp 13960 89
imp 13930 13961
imp 1402 13962
imp 455 13963
imp 1437 13964
imp 13929 13965
= 1233 112
= 336 0
imp 13968 89
all 13969
imp 13970 89
imp 13971 1231
= 2 127
imp 13973 89
all 13974
imp 13975 89
= 1233 337
imp 1796 1291
imp 13978 89
imp 13979 89
imp 13977 13980
imp 13981 89
imp 13982 89
all 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 13976 13994
imp 13995 89
imp 13972 13996
imp 13997 89
imp 1284 13998
imp 403 13999
imp 1282 14000
imp 7785 14001
imp 13967 14002
all 14003
+ 0 127
= 14005 127
= 297 0
imp 14007 89
all 14008
imp 14009 89
imp 14010 1231
= 2 234
imp 14012 89
all 14013
imp 14014 89
= 1233 298
imp 1503 1291
imp 14017 89
imp 14018 89
imp 14016 14019
imp 14020 89
imp 14021 89
all 14022
imp 14023 89
imp 14024 89
all 14025
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
all 14031
imp 14032 89
imp 14015 14033
imp 14034 89
imp 14011 14035
imp 14036 89
imp 1284 14037
imp 4212 14038
imp 1282 14039
imp 1258 14040
imp 14006 14041
all 14042
all 14043
= 3314 0
imp 14045 89
all 14046
imp 14047 89
imp 14048 1231
= 2 375
imp 14050 89
all 14051
imp 14052 89
= 1233 327
imp 4280 1291
imp 14055 89
imp 14056 89
imp 14054 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
imp 14068 89
all 14069
imp 14070 89
imp 14053 14071
imp 14072 89
imp 14049 14073
imp 14074 89
imp 1284 14075
imp 403 14076
imp 1282 14077
imp 326 14078
imp 13902 14079
all 14080
all 14081
all 14082
= 1097 0
imp 14084 89
all 14085
imp 14086 89
imp 14087 1102
= 2 337
imp 14089 89
all 14090
imp 14091 89
= 1233 253
imp 1282 1190
imp 14094 89
imp 14095 89
imp 1147 14096
imp 14097 89
imp 14098 89
imp 14093 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 14092 14113
imp 14114 89
imp 14088 14115
imp 14116 89
imp 1096 14117
imp 403 14118
imp 1282 14119
imp 1070 14120
imp 13940 14121
all 14122
all 14123
all 14124
all 14125
spec 7966 0 7967
spec 14126 51 14127
spec 14083 5 14128
spec 14044 1 14129
spec 14004 51 14130
spec 13966 1 14131
spec 3 5 2428
mp 13927 14132 14133
mp 987 14134 2428
mp 455 14135 2428
mp 987 14136 2428
* 238 51
= 14138 1
= 14138 52
refl 13924
law 14141
subst 14140 55 1 11995 14142
subst 14139 52 1 7983 14143
mp 13925 14137 14144
mp 13923 2428 14145
intro 14146
gen 14147
mp 1030 7715 14148
intro 14149
dne 14150
gen 14151
mp 1313 13896 14152
intro 14153
spec 181 375 2428
= 4528 5
imp 14156 89
all 14157
imp 14158 89
= 4398 5
imp 14160 89
all 14161
imp 14162 89
imp 14159 14163
imp 5120 14164
= 4521 17
imp 14166 89
all 14167
imp 14168 89
= 4521 5
imp 14170 89
all 14171
imp 14172 89
imp 108 14173
imp 14169 14174
all 14175
spec 125 376 2428
spec 14176 234 14177
spec 14165 375 14178
mp 1101 14179 2428
mp 1108 14180 12627
mp 7920 14155 14181
intro 14182
dne 14183
intro 14184
mp 1103 2428 14185
+ 298 375
= 14187 327
imp 4396 4315
imp 14189 89
imp 14190 89
imp 3253 14191
imp 14192 89
imp 14193 89
imp 4280 14194
imp 14195 89
imp 14196 89
imp 14188 14197
imp 14198 89
imp 14199 89
all 14200
imp 14201 89
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
spec 1208 112 2428
+ 337 234
= 14210 298
imp 10425 89
imp 5175 14212
imp 14213 89
imp 14214 89
imp 1538 14215
imp 14216 89
imp 14217 89
imp 4495 14218
imp 14219 89
imp 14220 89
imp 14211 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
spec 14206 17 2428
= 5795 337
imp 10417 89
imp 4212 14232
imp 14233 89
imp 14234 89
imp 1070 14235
imp 14236 89
imp 14237 89
imp 4372 14238
imp 14239 89
imp 14240 89
imp 14231 14241
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
spec 14227 5 2428
spec 14244 1 2428
mp 1034 2428 2428
mp 1070 2428 2428
mp 1094 2428 2428
mp 1096 12969 2428
intro 14252
mp 1617 14251 14253
intro 14254
mp 1734 14250 14255
intro 14256
mp 1737 14249 14257
intro 14258
mp 1740 14248 14259
intro 14260
mp 14246 14247 14261
intro 14262
mp 14229 14230 14263
intro 14264
mp 14208 14209 14265
intro 14266
intro 14267
mp 1211 14186 14268
intro 14269
intro 14270
intro 14271
intro 14272
intro 14273
intro 14274
gen 14275
gen 14276
gen 14277
gen 14278
gen 14279
gen 14280
gen 14281
mp 1226 14154 14282
intro 14283
imp 1368 89
all 14285
imp 14286 89
imp 1031 14287
all 14288
imp 1341 89
all 14290
imp 14291 89
ind 1031
spec 14290 51 2428
mp 455 14294 2428
intro 14295
mp 14292 14293 14296
imp 8901 89
all 14298
imp 14299 89
spec 14298 58 2428
* 296 112
s 14302
+ 14303 1
= 14304 8876
imp 14305 89
all 14306
imp 14307 89
+ 8881 14302
= 17 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 14308 14314
imp 14315 89
imp 14316 89
imp 8874 14317
imp 14318 89
imp 14319 89
imp 252 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 1402 14328
spec 1027 5 2428
spec 14329 1 14330
mp 987 14331 2428
mp 1025 14301 14332
intro 14333
mp 14300 2428 14334
intro 14335
gen 14336
mp 1030 2428 14337
intro 14338
dne 14339
intro 14340
gen 14341
mp 14289 14297 14342
mp 1032 14284 14343
intro 14344
* 296 127
s 14346
+ 14347 1
= 14348 8876
imp 14349 89
all 14350
imp 14351 89
+ 8881 14346
= 17 14353
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
imp 14352 14358
imp 14359 89
imp 14360 89
imp 8874 14361
imp 14362 89
imp 14363 89
imp 252 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
all 14370
imp 14371 89
* 376 234
s 14373
+ 14374 1
= 14375 13121
imp 14376 89
all 14377
imp 14378 89
+ 13126 14373
= 17 14380
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
imp 14379 14385
imp 14386 89
imp 14387 89
imp 13119 14388
imp 14389 89
imp 14390 89
imp 252 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
= 7 604
imp 14400 89
all 14401
imp 14402 89
* 1 604
+ 14404 5
= 375 14405
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
imp 14403 14410
imp 14411 89
imp 14412 272
imp 13116 14413
all 14414
all 14415
imp 14416 89
imp 14387 14417
imp 14418 89
imp 14419 89
all 14420
imp 14421 89
imp 14422 89
all 14423
imp 749 272
imp 13191 14425
all 14426
all 14427
imp 14428 89
imp 13209 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
all 14435
imp 14436 89
* 373 17
= 327 908
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
imp 906 14443
imp 14444 89
imp 14445 272
imp 900 14446
all 14447
all 14448
imp 14449 89
imp 896 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
imp 14455 89
all 14456
imp 14457 89
all 14458
all 14459
spec 931 5 2428
spec 14460 1 14461
spec 929 373 14462
spec 14437 14438 14463
* 338 375
s 14465
+ 14466 1
= 14467 13196
imp 14468 89
all 14469
imp 14470 89
+ 13201 14465
= 17 14472
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
imp 14471 14477
imp 14478 89
imp 14479 89
imp 13194 14480
imp 14481 89
imp 14482 89
imp 252 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
* 299 337
s 14492
+ 14493 1
= 14494 6715
imp 14495 89
all 14496
imp 14497 89
+ 6720 14492
= 17 14499
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
imp 14498 14504
imp 14505 89
imp 14506 89
imp 6713 14507
imp 14508 89
imp 14509 89
imp 252 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
= 112 245
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
imp 243 14523
imp 14524 89
= 234 284
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
imp 282 14530
imp 14531 89
imp 13328 14532
imp 13191 14533
all 14534
all 14535
= 112 14472
imp 14537 89
all 14538
imp 14539 89
imp 14540 89
imp 14471 14541
imp 14542 89
imp 14543 89
imp 14536 14544
imp 14545 89
imp 14546 89
imp 14525 14547
imp 14548 89
imp 14549 89
all 14550
imp 14551 89
spec 14516 5 2428
spec 14550 1 2428
= 237 13783
imp 14555 89
all 14556
imp 14557 89
+ 13788 51
= 127 14559
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
imp 14558 14564
imp 14565 89
= 456 376
imp 14567 89
all 14568
imp 14569 89
= 456 338
imp 14571 89
all 14572
imp 14573 89
* 51 127
s 14575
= 7 14576
imp 14577 89
all 14578
imp 14579 89
* 1 14576
+ 14581 5
= 234 14582
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
imp 14580 14587
imp 14588 89
imp 14589 13780
imp 14574 14590
spec 14415 0 2428
spec 14591 51 14592
spec 460 234 2428
mp 14570 14593 14594
mp 14566 14595 2428
mp 252 2428 14596
= 5 337
imp 14598 89
* 276 234
s 14600
= 275 14601
imp 14602 89
all 14603
imp 14604 89
* 1 14601
+ 14606 273
= 375 14607
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
imp 14605 14612
imp 14613 89
= 6696 299
imp 14615 89
all 14616
imp 14617 89
= 6024 1043
imp 14619 89
all 14620
imp 14621 89
* 6023 375
s 14623
= 7 14624
imp 14625 89
all 14626
imp 14627 89
* 1 14624
+ 14629 5
= 337 14630
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
imp 14628 14635
imp 14636 89
* 6023 127
s 14638
= 7 14639
imp 14640 89
all 14641
imp 14642 89
* 1 14639
+ 14644 5
= 234 14645
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
imp 14643 14650
imp 14651 89
imp 14637 14652
imp 14622 14653
imp 915 14412
imp 6710 14655
all 14656
spec 14657 6 2428
spec 14654 58 14658
= 6024 6
imp 14660 89
all 14661
imp 14662 89
imp 13493 14663
spec 175 6 2428
spec 14664 337 14665
mp 369 14666 2428
mp 14618 14659 14667
= 374 327
imp 14669 89
all 14670
imp 14671 89
* 373 375
s 14673
= 7 14674
imp 14675 89
all 14676
imp 14677 89
* 1 14674
+ 14679 5
= 337 14680
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 14678 14685
imp 14686 89
= 13444 14624
imp 14688 89
all 14689
imp 14690 89
+ 14629 12902
= 337 14692
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
imp 14691 14697
imp 14698 89
imp 14687 14699
imp 14672 14700
* 276 337
s 14702
= 275 14703
imp 14704 89
all 14705
imp 14706 89
* 1 14703
+ 14708 273
= 298 14709
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
imp 14707 14714
imp 14715 89
imp 915 14716
imp 257 14717
all 14718
spec 14719 5 2428
spec 14701 1 14720
mp 369 14721 2428
all 14657
imp 1917 948
all 14724
all 14725
= 374 1043
imp 14727 89
all 14728
imp 14729 89
imp 842 14687
imp 14730 14731
imp 14726 14732
* 168 327
s 14734
= 7 14735
imp 14736 89
all 14737
imp 14738 89
* 1 14735
+ 14740 5
= 253 14741
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
imp 14739 14746
imp 14747 89
imp 14748 915
imp 1583 14749
all 14750
all 14751
imp 14412 915
imp 6710 14753
imp 14752 14754
all 14755
* 168 253
s 14757
= 7 14758
imp 14759 89
all 14760
imp 14761 89
* 1 14758
+ 14763 5
= 1035 14764
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
imp 14762 14769
imp 14770 89
imp 14771 947
imp 734 14772
all 14773
all 14774
imp 749 947
imp 955 14776
imp 14775 14777
all 14778
all 14779
* 168 1035
s 14781
= 7 14782
imp 14783 89
all 14784
imp 14785 89
* 1 14782
+ 14787 5
= 1156 14788
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
imp 14786 14793
imp 14794 89
= 253 742
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
imp 740 14800
imp 14801 89
imp 14795 14802
imp 734 14803
all 14804
all 14805
= 298 861
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
imp 859 14811
imp 14812 89
imp 14813 14748
imp 955 14814
imp 14806 14815
all 14816
all 14817
all 14818
* 168 1156
s 14820
= 7 14821
imp 14822 89
all 14823
imp 14824 89
* 1 14821
+ 14826 5
= 1119 14827
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
imp 14825 14832
imp 14833 89
imp 14834 749
imp 734 14835
all 14836
all 14837
imp 962 14771
imp 955 14839
imp 14838 14840
all 14841
all 14842
all 14843
all 14844
= 1148 940
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
imp 938 14850
imp 14851 89
imp 14852 749
imp 734 14853
all 14854
all 14855
= 1156 742
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
imp 740 14861
imp 14862 89
imp 962 14863
imp 955 14864
imp 14856 14865
all 14866
all 14867
all 14868
all 14869
all 14870
spec 971 234 2428
spec 14871 127 14872
spec 14845 112 14873
spec 14819 17 14874
spec 14780 338 14875
spec 14756 5 14876
spec 14733 1 14877
mp 14723 14878 2428
mp 13116 14879 2428
mp 272 14880 2428
mp 14412 14722 14881
mp 14614 14668 14882
intro 14883
= 25 298
imp 14885 89
all 14886
imp 14887 89
imp 7386 89
imp 14889 13493
imp 121 14890
spec 210 5 2428
spec 14891 337 14892
= 374 6
imp 14894 89
all 14895
imp 14896 89
imp 14897 121
spec 492 5 2428
spec 14898 337 14899
mp 13116 14900 2428
mp 14888 14893 14901
mp 14599 14902 2428
mp 369 14884 14903
mp 291 2428 14904
intro 14905
* 6 17
s 14907
+ 14908 1
s 6
* 14910 127
s 14911
= 14909 14912
imp 14913 89
all 14914
imp 14915 89
* 1 14912
+ 14917 14907
= 234 14918
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 14916 14923
imp 14924 89
subst 2438 5 337 2428 2841
+ 1045 1
* 1921 127
s 14928
= 14927 14929
imp 14930 89
all 14931
imp 14932 89
* 1 14929
+ 14934 1044
= 234 14935
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
imp 14933 14940
imp 14941 89
= 7 9063
imp 14943 89
all 14944
imp 14945 89
* 1 9063
+ 14947 5
= 127 14948
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
imp 14946 14953
imp 14954 89
= 1097 9063
imp 14956 89
all 14957
imp 14958 89
+ 14947 337
= 127 14960
imp 14961 89
all 14962
imp 14963 89
imp 14964 89
imp 14959 14965
imp 14966 89
= 4398 9090
imp 14968 89
all 14969
imp 14970 89
* 1 9090
+ 14972 298
= 234 14973
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
imp 14971 14978
imp 14979 89
= 7 9090
imp 14981 89
all 14982
imp 14983 89
+ 14972 5
= 234 14985
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
imp 14984 14990
imp 14991 89
imp 14992 12711
imp 14980 14993
= 169 9117
imp 14995 89
all 14996
imp 14997 89
* 1 9117
+ 14999 17
= 375 15000
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
imp 14998 15005
imp 15006 89
= 7 9117
imp 15008 89
all 15009
imp 15010 89
+ 14999 5
= 375 15012
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
imp 15011 15017
imp 15018 89
imp 15019 104
imp 15007 15020
all 15021
= 169 14674
imp 15023 89
all 15024
imp 15025 89
+ 14679 17
= 337 15027
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
imp 15026 15032
imp 15033 89
imp 14687 104
imp 15034 15035
all 15036
all 15037
= 298 685
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
imp 683 15043
imp 15044 89
= 298 835
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
imp 834 15050
imp 15051 89
imp 15052 104
imp 15045 15053
all 15054
all 15055
all 15056
spec 848 112 2428
spec 15057 17 15058
spec 15038 337 15059
spec 15022 375 15060
spec 14994 1 15061
* 299 234
s 15063
= 1097 15064
imp 15065 89
all 15066
imp 15067 89
* 1 15064
+ 15069 337
= 375 15070
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
imp 15068 15075
imp 15076 89
= 4398 299
imp 15078 89
all 15079
imp 15080 89
= 4521 1043
imp 15082 89
all 15083
imp 15084 89
* 1043 375
s 15086
= 7 15087
imp 15088 89
all 15089
imp 15090 89
* 1 15087
+ 15092 5
= 337 15093
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
imp 15091 15098
imp 15099 89
imp 15100 14992
imp 15085 15101
spec 14657 337 2428
spec 15102 375 15103
spec 92 338 2428
mp 15081 15104 15105
mp 15077 15106 2428
mp 14967 15062 15107
= 169 648
imp 15109 89
all 15110
imp 15111 89
* 1 648
+ 15113 17
= 234 15114
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
imp 15112 15119
imp 15120 89
subst 15121 5 337 2428 2428
mp 14955 15108 15122
subst 14942 375 1 15123 2428
subst 14925 337 5 14926 15124
mp 291 2428 15125
intro 15126
mp 14599 14906 15127
intro 15128
dne 15129
intro 15130
intro 15131
gen 15132
gen 15133
mp 13119 2428 15134
mp 14387 15135 2428
intro 15136
mp 14390 14597 15137
intro 15138
mp 14393 14554 15139
intro 15140
mp 14552 14553 15141
intro 15142
intro 15143
mp 14416 2428 2428
intro 15145
intro 15146
mp 14418 2428 15147
intro 15148
dne 15149
mp 14416 15144 15150
intro 15151
mp 14387 2428 2428
intro 15153
intro 15154
mp 14418 2428 15155
intro 15156
dne 15157
mp 14387 15152 15158
intro 15159
mp 14419 15160 2428
mp 14518 2428 15161
intro 15162
gen 15163
mp 14421 2428 15164
intro 15165
dne 15166
mp 14491 2428 15167
intro 15168
gen 15169
mp 14424 14464 15170
intro 15171
dne 15172
intro 15173
mp 896 2428 2428
intro 15175
intro 15176
mp 977 2428 15177
intro 15178
dne 15179
mp 896 15174 15180
intro 15181
mp 975 2428 2428
intro 15183
intro 15184
mp 977 2428 15185
intro 15186
dne 15187
mp 975 15182 15188
intro 15189
mp 978 2428 2428
intro 15191
intro 15192
mp 980 2428 15193
intro 15194
dne 15195
mp 978 15190 15196
intro 15197
mp 980 2428 13731
intro 15199
dne 15200
mp 252 15198 15201
intro 15202
mp 981 15203 2428
mp 14399 2428 15204
intro 15205
gen 15206
mp 983 2428 15207
intro 15208
dne 15209
mp 14372 2428 15210
intro 15211
gen 15212
mp 986 2428 15213
intro 15214
dne 15215
intro 15216
gen 15217
gen 15218
mp 1028 14345 15219
intro 15220
* 373 337
s 15222
= 7 15223
imp 15224 89
all 15225
imp 15226 89
* 1 15223
+ 15228 5
= 298 15229
imp 15230 89
all 15231
imp 15232 89
imp 15233 89
imp 15227 15234
imp 15235 89
imp 15236 89
all 15237
imp 947 89
all 15239
imp 15240 89
= 253 265
imp 15242 89
all 15243
imp 15244 89
imp 15245 89
imp 263 15246
imp 15247 89
imp 15248 89
all 15249
imp 15250 89
all 15251
spec 559 375 2428
spec 15252 234 15253
spec 15241 5 15254
= 169 15223
imp 15256 89
all 15257
imp 15258 89
+ 15228 17
= 298 15260
imp 15261 89
all 15262
imp 15263 89
imp 15264 89
imp 15259 15265
imp 15266 89
* 335 298
s 15268
= 7 15269
imp 15270 89
all 15271
imp 15272 89
* 1 15269
+ 15274 5
= 327 15275
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
imp 15273 15280
imp 15281 89
* 335 375
s 15283
= 169 15284
imp 15285 89
all 15286
imp 15287 89
* 1 15284
+ 15289 17
= 337 15290
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
imp 15288 15295
imp 15296 89
= 7 15284
imp 15298 89
all 15299
imp 15300 89
+ 15289 5
= 337 15302
imp 15303 89
all 15304
imp 15305 89
imp 15306 89
imp 15301 15307
imp 15308 89
imp 15309 104
imp 15297 15310
* 296 337
s 15312
= 169 15313
imp 15314 89
all 15315
imp 15316 89
* 1 15313
+ 15318 17
= 298 15319
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
imp 15317 15324
imp 15325 89
= 7 15313
imp 15327 89
all 15328
imp 15329 89
+ 15318 5
= 298 15331
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
imp 15330 15336
imp 15337 89
imp 15338 104
imp 15326 15339
all 15340
* 373 298
s 15342
= 169 15343
imp 15344 89
all 15345
imp 15346 89
* 1 15343
+ 15348 17
= 327 15349
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
imp 15347 15354
imp 15355 89
= 7 15343
imp 15357 89
all 15358
imp 15359 89
+ 15348 5
= 327 15361
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
imp 15360 15366
imp 15367 89
imp 15368 104
imp 15356 15369
all 15370
all 15371
= 253 685
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
imp 683 15377
imp 15378 89
= 253 835
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
imp 834 15384
imp 15385 89
imp 15386 104
imp 15379 15387
all 15388
all 15389
all 15390
spec 848 234 2428
spec 15391 127 15392
spec 15372 17 15393
spec 15341 1 15394
spec 15311 5 15395
imp 15282 15309
imp 1577 15397
imp 900 14749
all 15399
spec 15400 17 2428
spec 15398 1 15401
mp 1911 15402 2428
mp 15236 15403 2428
mp 13443 15396 15404
mp 13619 15405 2428
subst 15282 1 5 15406 2428
mp 15267 2428 15407
intro 15408
gen 15409
mp 15238 15255 15410
intro 15411
dne 15412
intro 15413
intro 15414
intro 15415
gen 15416
gen 15417
gen 15418
gen 15419
gen 15420
gen 15421
gen 15422
mp 972 15221 15423
intro 15424
imp 587 508
imp 469 15426
all 15427
+ 234 17
+ 15429 1
= 15430 5
imp 15431 89
all 15432
imp 15433 89
imp 15434 89
imp 15428 15435
imp 15436 89
imp 15437 89
imp 469 15438
imp 15439 89
imp 15440 89
all 15441
+ 1771 1
= 15443 5
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
imp 511 15448
imp 15449 89
imp 15450 89
imp 469 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
spec 521 113 2428
spec 15456 5 15457
imp 947 272
imp 1372 15459
all 15460
all 15461
imp 15462 89
imp 1425 15463
imp 15464 89
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 915 868
imp 900 15472
all 15473
all 15474
imp 15475 89
all 15476
= 3223 5
imp 15478 89
all 15479
imp 15480 89
imp 6831 508
imp 469 15482
all 15483
= 1104 5
imp 15485 89
all 15486
imp 15487 89
imp 947 868
imp 1372 15489
all 15490
all 15491
imp 15492 89
all 15493
imp 15494 89
imp 15488 15495
imp 15484 15496
imp 469 15497
imp 14748 868
imp 734 15499
all 15500
all 15501
imp 15502 89
all 15503
imp 15504 89
imp 14159 15505
imp 511 15506
imp 469 15507
all 15508
= 1035 742
imp 15510 89
all 15511
imp 15512 89
imp 15513 89
imp 740 15514
imp 15515 89
imp 15516 868
imp 734 15517
all 15518
all 15519
imp 15520 89
all 15521
imp 15522 89
imp 13489 15523
imp 511 15524
imp 469 15525
all 15526
all 15527
spec 881 127 2428
spec 15528 112 15529
spec 15509 17 15530
spec 15498 1 15531
mp 469 15532 2428
mp 15428 15533 2428
= 3223 15429
imp 15535 89
all 15536
imp 15537 89
= 1104 1771
imp 15539 89
all 15540
imp 15541 89
imp 15447 15488
imp 15542 15543
= 4528 17
imp 15545 89
all 15546
imp 15547 89
imp 108 14159
imp 15548 15549
all 15550
spec 125 127 2428
spec 15551 3845 15552
spec 15544 1 15553
= 3845 3845
spec 15536 5 2428
refl 3845
law 15557
mp 15555 15556 15558
intro 15559
mp 15538 15554 15560
mp 15434 15561 2428
mp 15481 15534 15562
imp 14748 272
imp 369 15564
all 15565
all 15566
imp 15567 89
imp 7773 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
= 336 14303
imp 15577 89
all 15578
imp 15579 89
* 1 14303
+ 15581 127
= 5 15582
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
imp 15580 15587
imp 15588 89
= 127 14405
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
imp 14403 15594
imp 15595 89
= 112 14405
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
imp 14403 15601
imp 15602 89
imp 15596 15603
imp 1372 15604
all 15605
all 15606
imp 15607 89
imp 15589 15608
imp 15609 89
imp 15610 89
all 15611
imp 6831 639
imp 469 15613
all 15614
= 8 375
imp 15616 89
all 15617
imp 15618 89
imp 15619 720
imp 469 15620
all 15621
* 376 127
s 15623
= 169 15624
imp 15625 89
all 15626
imp 15627 89
* 1 15624
+ 15629 17
= 5 15630
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 15628 15635
imp 15636 89
= 234 742
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
imp 740 15642
imp 15643 89
imp 15644 756
imp 369 15645
all 15646
all 15647
imp 15648 89
imp 15637 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
imp 504 15654
imp 15622 15655
imp 716 15656
imp 504 591
imp 469 15658
all 15659
= 5 13612
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
imp 13611 15665
imp 15666 89
= 375 908
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
imp 906 15672
imp 15673 89
= 112 908
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
imp 906 15679
imp 15680 89
imp 15674 15681
imp 734 15682
all 15683
all 15684
imp 15685 89
imp 15667 15686
imp 15687 89
imp 15688 89
all 15689
imp 15690 89
imp 587 15691
imp 15660 15692
imp 583 15693
all 15694
spec 772 1 2428
spec 771 5 15696
spec 15695 112 15697
spec 15657 17 15698
mp 465 15699 2428
mp 15615 15700 2428
= 15443 17
imp 15702 89
all 15703
imp 15704 89
= 113 1771
imp 15706 89
all 15707
imp 15708 89
= 128 6938
imp 15710 89
all 15711
imp 15712 89
+ 6938 1
= 15714 5
imp 15715 89
all 15716
imp 15717 89
imp 15718 853
imp 15713 15719
= 3223 17
imp 15721 89
all 15722
imp 15723 89
imp 108 15481
imp 15724 15725
all 15726
spec 125 17 2428
spec 15727 15429 15728
spec 15720 5 15729
+ 17 234
= 15731 15429
spec 15707 234 2428
spec 3747 234 3748
mp 15732 15733 15734
intro 15735
mp 15709 15730 15736
mp 15705 15737 2428
mp 117 15701 15738
= 3314 340
imp 15740 89
all 15741
imp 15742 89
+ 345 375
= 17 15744
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
imp 15743 15749
imp 15750 89
imp 14771 272
imp 331 15752
all 15753
all 15754
imp 15755 89
imp 15751 15756
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
all 15762
imp 15763 89
spec 15762 1 2428
imp 947 15603
imp 1372 15766
all 15767
all 15768
imp 15769 89
imp 15589 15770
imp 15771 89
spec 15571 17 2428
mp 15589 2428 2428
= 234 14680
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 14678 15779
imp 15780 89
= 127 14680
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
imp 14678 15786
imp 15787 89
imp 15781 15788
imp 5948 15789
= 234 908
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
imp 906 15795
imp 15796 89
imp 15674 15797
imp 331 15798
all 15799
spec 15800 5 2428
spec 15790 1 15801
mp 1372 15802 2428
* 373 327
s 15804
= 7 15805
imp 15806 89
all 15807
imp 15808 89
* 1 15805
+ 15810 5
= 253 15811
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
imp 15809 15816
imp 15817 89
imp 15818 15781
imp 5948 15819
imp 14771 15674
imp 331 15821
all 15822
spec 15823 5 2428
spec 15820 1 15824
mp 1372 15825 2428
mp 947 15826 2428
mp 15596 15803 15827
intro 15828
intro 15829
gen 15830
gen 15831
mp 15769 15774 15832
intro 15833
mp 15772 15773 15834
intro 15835
mp 15573 15765 15836
intro 15837
intro 15838
mp 15607 2428 2428
intro 15840
intro 15841
mp 15609 2428 15842
intro 15843
dne 15844
mp 15607 15839 15845
intro 15846
intro 15774
intro 15848
mp 15609 2428 15849
intro 15850
dne 15851
mp 15589 15847 15852
intro 15853
mp 15610 15854 2428
mp 15764 2428 15855
intro 15856
gen 15857
mp 15612 15739 15858
intro 15859
dne 15860
mp 15576 2428 15861
intro 15862
gen 15863
mp 15477 15563 15864
intro 15865
dne 15866
intro 15867
mp 15434 2428 2428
intro 15869
intro 15870
mp 15436 2428 15871
intro 15872
dne 15873
mp 15434 15868 15874
intro 15875
mp 15428 2428 2428
intro 15877
intro 15878
mp 15436 2428 15879
intro 15880
dne 15881
mp 15428 15876 15882
intro 15883
mp 15437 2428 2428
intro 15885
intro 15886
mp 15439 2428 15887
intro 15888
dne 15889
mp 15437 15884 15890
intro 15891
mp 469 2428 2428
intro 15893
intro 15894
mp 15439 2428 15895
intro 15896
dne 15897
mp 469 15892 15898
intro 15899
mp 15440 15900 2428
mp 15471 2428 15901
intro 15902
gen 15903
mp 15442 15458 15904
intro 15905
dne 15906
gen 15907
gen 15908
gen 15909
gen 15910
mp 932 15425 15911
intro 15912
= 169 127
imp 15914 89
all 15915
imp 15916 89
imp 915 15603
imp 15917 15918
all 15919
all 15920
imp 15921 89
all 15922
imp 15923 89
imp 504 15924
all 15925
spec 15925 5 2428
spec 92 5 2428
mp 7724 15927 15928
intro 15929
= 169 335
imp 15931 89
all 15932
imp 15933 89
imp 15934 15918
all 15935
all 15936
imp 15937 89
all 15938
imp 15939 89
imp 646 15940
imp 15925 15941
all 15942
imp 440 869
all 15944
all 15945
imp 15946 89
all 15947
imp 15948 89
imp 13901 15949
ind 15925
= 0 265
imp 15952 89
all 15953
imp 15954 89
imp 15955 89
imp 263 15956
imp 15957 89
imp 14412 15958
imp 440 15959
all 15960
all 15961
spec 15947 0 2428
spec 181 5 2428
imp 97 13493
imp 13934 15965
spec 13498 0 13499
spec 15966 5 15967
mp 440 15968 2428
spec 97 5 2428
mp 13901 15969 15970
mp 7719 15964 15971
intro 15972
dne 15973
intro 15974
intro 15975
gen 15976
gen 15977
mp 15962 15963 15978
intro 15979
intro 15980
mp 15950 15951 15981
mp 504 2428 2428
= 169 296
imp 15984 89
all 15985
imp 15986 89
imp 947 756
imp 15987 15988
all 15989
all 15990
imp 15991 89
all 15992
imp 15993 89
imp 14687 89
all 15995
imp 915 89
all 15997
imp 15998 89
= 327 265
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
imp 263 16004
imp 16005 89
imp 16006 89
all 16007
imp 16008 89
all 16009
spec 559 234 2428
spec 16010 127 16011
spec 15999 5 16012
imp 14748 15681
imp 991 16014
all 16015
all 16016
imp 16017 89
all 16018
imp 16019 89
* 335 234
s 16021
= 169 16022
imp 16023 89
all 16024
imp 16025 89
* 1 16022
+ 16027 17
= 5 16028
imp 16029 89
all 16030
imp 16031 89
imp 16032 89
imp 16026 16033
imp 16034 89
imp 15797 15681
imp 900 16036
all 16037
all 16038
imp 16039 89
imp 16035 16040
imp 16041 89
imp 16042 89
all 16043
= 456 234
imp 16045 89
all 16046
imp 16047 89
= 59 375
imp 16049 89
all 16050
imp 16051 89
imp 6831 16052
imp 469 16053
all 16054
* 296 375
s 16056
= 169 16057
imp 16058 89
all 16059
imp 16060 89
* 1 16057
+ 16062 17
= 5 16063
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
imp 16061 16068
imp 16069 89
= 375 940
imp 16071 89
all 16072
imp 16073 89
imp 16074 89
imp 938 16075
imp 16076 89
= 112 940
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 938 16082
imp 16083 89
imp 16077 16084
imp 1372 16085
all 16086
all 16087
imp 16088 89
imp 16070 16089
imp 16090 89
imp 16091 89
all 16092
imp 16093 89
imp 6831 16094
imp 16055 16095
imp 16048 16096
= 456 375
imp 16098 89
all 16099
imp 16100 89
= 59 337
imp 16102 89
all 16103
imp 16104 89
imp 504 16105
imp 469 16106
all 16107
= 5 15260
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
imp 15259 16113
imp 16114 89
= 337 14741
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
imp 14739 16120
imp 16121 89
= 112 14741
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 14739 16127
imp 16128 89
imp 16122 16129
imp 734 16130
all 16131
all 16132
imp 16133 89
imp 16115 16134
imp 16135 89
imp 16136 89
all 16137
imp 16138 89
imp 15619 16139
imp 16108 16140
imp 16101 16141
all 16142
= 298 742
imp 16144 89
all 16145
imp 16146 89
imp 16147 89
imp 740 16148
imp 16149 89
imp 16150 756
imp 734 16151
all 16152
all 16153
imp 16154 89
imp 730 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 504 16160
imp 723 16161
imp 716 16162
all 16163
all 16164
spec 772 5 2428
spec 16165 112 16166
spec 16143 17 16167
spec 16097 1 16168
mp 583 16169 2428
= 8 337
imp 16171 89
all 16172
imp 16173 89
imp 16174 16052
imp 469 16175
spec 16176 1 2428
mp 469 16177 2428
imp 15481 108
imp 6274 16179
spec 125 1 2428
spec 124 112 16181
spec 16180 234 16182
mp 587 16183 2428
mp 4255 16184 2428
mp 15619 16178 16185
intro 16186
intro 16187
gen 16188
mp 594 16170 16189
= 4528 127
imp 16191 89
all 16192
imp 16193 89
imp 13489 108
imp 14888 16195
spec 124 375 16181
spec 16196 112 16197
* 335 337
s 16199
= 7 16200
imp 16201 89
all 16202
imp 16203 89
* 1 16200
+ 16205 5
= 298 16206
imp 16207 89
all 16208
imp 16209 89
imp 16210 89
imp 16204 16211
imp 16212 89
= 8 298
imp 16214 89
all 16215
imp 16216 89
imp 16213 16217
= 8 327
imp 16219 89
all 16220
imp 16221 89
imp 947 16222
all 16223
= 8 253
imp 16225 89
all 16226
imp 16227 89
imp 15248 16228
all 16229
all 16230
spec 777 375 2428
spec 16231 234 16232
spec 16224 17 16233
spec 16218 1 16234
mp 14687 16235 2428
mp 16174 16198 16236
mp 16194 16237 2428
mp 587 16190 16238
imp 14771 16084
imp 8871 16240
all 16241
all 16242
imp 16243 89
all 16244
imp 16245 89
spec 16244 1 2428
= 5 234
imp 16248 89
= 374 337
imp 16250 89
all 16251
imp 16252 89
= 375 15361
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
imp 15360 16258
imp 16259 89
= 127 15361
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
imp 15360 16265
imp 16266 89
imp 16260 16267
imp 16253 16268
= 234 14741
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
imp 14739 16274
imp 16275 89
imp 16122 16276
imp 369 16277
all 16278
spec 16279 5 2428
spec 16269 1 16280
mp 900 16281 2428
* 373 253
s 16283
= 7 16284
imp 16285 89
all 16286
imp 16287 89
* 1 16284
+ 16289 5
= 1035 16290
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
imp 16288 16295
imp 16296 89
imp 16297 16260
imp 16253 16298
imp 14795 16122
imp 369 16300
all 16301
spec 16302 5 2428
spec 16299 1 16303
mp 900 16304 2428
mp 14748 16305 2428
mp 15797 16282 16306
intro 16307
spec 14891 234 14892
spec 14898 234 14899
mp 991 16310 2428
mp 6376 16309 16311
mp 16249 16312 2428
mp 900 16308 16313
mp 15681 2428 16314
intro 16315
* 6 298
s 16317
= 169 16318
imp 16319 89
all 16320
imp 16321 89
* 1 16318
+ 16323 17
= 127 16324
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
imp 16322 16329
imp 16330 89
subst 2438 5 234 2428 2841
* 376 327
s 16333
= 7 16334
imp 16335 89
all 16336
imp 16337 89
* 1 16334
+ 16339 5
= 253 16340
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
imp 16338 16345
imp 16346 89
* 338 298
s 16348
= 7 16349
imp 16350 89
all 16351
imp 16352 89
* 1 16349
+ 16354 5
= 127 16355
imp 16356 89
all 16357
imp 16358 89
imp 16359 89
imp 16353 16360
imp 16361 89
= 336 16334
imp 16363 89
all 16364
imp 16365 89
+ 16339 127
= 253 16367
imp 16368 89
all 16369
imp 16370 89
imp 16371 89
imp 16366 16372
imp 16373 89
* 338 253
s 16375
= 297 16376
imp 16377 89
all 16378
imp 16379 89
* 1 16376
+ 16381 234
= 1035 16382
imp 16383 89
all 16384
imp 16385 89
imp 16386 89
imp 16380 16387
imp 16388 89
= 7 16376
imp 16390 89
all 16391
imp 16392 89
+ 16381 5
= 1035 16394
imp 16395 89
all 16396
imp 16397 89
imp 16398 89
imp 16393 16399
imp 16400 89
imp 16401 8068
imp 16389 16402
* 299 1035
s 16404
= 169 16405
imp 16406 89
all 16407
imp 16408 89
* 1 16405
+ 16410 17
= 1156 16411
imp 16412 89
all 16413
imp 16414 89
imp 16415 89
imp 16409 16416
imp 16417 89
= 7 16405
imp 16419 89
all 16420
imp 16421 89
+ 16410 5
= 1156 16423
imp 16424 89
all 16425
imp 16426 89
imp 16427 89
imp 16422 16428
imp 16429 89
imp 16430 104
imp 16418 16431
all 16432
* 373 1156
s 16434
= 169 16435
imp 16436 89
all 16437
imp 16438 89
* 1 16435
+ 16440 17
= 1119 16441
imp 16442 89
all 16443
imp 16444 89
imp 16445 89
imp 16439 16446
imp 16447 89
= 7 16435
imp 16449 89
all 16450
imp 16451 89
+ 16440 5
= 1119 16453
imp 16454 89
all 16455
imp 16456 89
imp 16457 89
imp 16452 16458
imp 16459 89
imp 16460 104
imp 16448 16461
all 16462
all 16463
= 1148 685
imp 16465 89
all 16466
imp 16467 89
imp 16468 89
imp 683 16469
imp 16470 89
= 1148 835
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
imp 834 16476
imp 16477 89
imp 16478 104
imp 16471 16479
all 16480
all 16481
all 16482
spec 848 327 2428
spec 16483 298 16484
spec 16464 234 16485
spec 16433 112 16486
spec 16403 1 16487
mp 16374 16488 2428
mp 16347 16489 2428
subst 16362 112 1 16490 2428
intro 16491
* 6 253
s 16493
= 169 16494
imp 16495 89
all 16496
imp 16497 89
* 1 16494
+ 16499 17
= 1035 16500
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
imp 16498 16505
imp 16506 89
subst 12751 234 5 16332 12812
subst 16507 5 234 16508 2428
mp 16347 16492 16509
subst 16331 234 5 16332 16510
mp 15681 2428 16511
intro 16512
mp 16249 16316 16513
intro 16514
dne 16515
intro 16516
intro 16517
gen 16518
gen 16519
mp 16017 16247 16520
intro 16521
intro 16522
mp 16039 2428 2428
intro 16524
intro 16525
mp 16041 2428 16526
intro 16527
dne 16528
mp 16039 16523 16529
intro 16530
mp 16035 2428 2428
intro 16532
intro 16533
mp 16041 2428 16534
intro 16535
dne 16536
mp 16035 16531 16537
intro 16538
mp 16042 16539 2428
mp 16246 2428 16540
intro 16541
gen 16542
mp 16044 16239 16543
intro 16544
dne 16545
mp 16020 2428 16546
intro 16547
gen 16548
mp 15996 16013 16549
intro 16550
dne 16551
mp 15994 2428 16552
intro 16553
gen 16554
mp 15923 15983 16555
intro 16556
dne 16557
intro 16558
= 25 168
imp 16560 89
all 16561
imp 16562 89
imp 186 108
imp 16563 16564
spec 124 193 16181
spec 16565 17 16566
spec 102 1 2428
mp 102 16567 16568
mp 646 16569 2428
mp 504 16559 16570
intro 16571
intro 16572
gen 16573
mp 15943 15982 16574
mp 15926 15930 16575
intro 16576
intro 16577
intro 16578
gen 16579
gen 16580
gen 16581
gen 16582
mp 882 15913 16583
intro 16584
+ 693 5
= 16586 234
imp 16587 89
all 16588
imp 16589 89
imp 16590 89
imp 834 16591
imp 16592 89
+ 693 17
= 16594 234
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
imp 683 16599
imp 16600 89
= 374 16022
imp 16602 89
all 16603
imp 16604 89
* 16022 1
+ 16606 112
= 16607 375
imp 16608 89
all 16609
imp 16610 89
imp 16611 89
imp 16605 16612
imp 16613 89
= 7 16022
imp 16615 89
all 16616
imp 16617 89
+ 16606 5
= 16619 375
imp 16620 89
all 16621
imp 16622 89
imp 16623 89
imp 16618 16624
imp 16625 89
imp 16626 7386
imp 16614 16627
* 16057 1
+ 16629 17
= 16630 337
imp 16631 89
all 16632
imp 16633 89
imp 16634 89
imp 16061 16635
imp 16636 89
= 7 16057
imp 16638 89
all 16639
imp 16640 89
+ 16629 5
= 16642 337
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
imp 16641 16647
imp 16648 89
imp 16649 104
imp 16637 16650
all 16651
= 805 298
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
imp 804 16657
imp 16658 89
= 528 298
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
imp 526 16664
imp 16665 89
imp 16666 104
imp 16659 16667
all 16668
all 16669
spec 824 127 2428
spec 16670 258 16671
spec 16652 5 16672
spec 16628 1 16673
+ 16027 5
= 375 16675
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
imp 16618 16680
imp 16681 89
imp 16682 16626
* 736 1
+ 16684 5
= 16685 337
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
imp 740 16690
imp 16691 89
imp 749 16692
all 16693
= 298 265
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
imp 263 16699
imp 16700 89
= 542 298
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
imp 263 16706
imp 16707 89
imp 16701 16708
all 16709
all 16710
spec 829 127 2428
spec 16711 112 16712
spec 16694 17 16713
spec 16683 5 16714
mp 692 16715 2428
mp 16601 16674 16716
spec 16683 1 16714
mp 842 16718 2428
mp 16593 16717 16719
intro 16720
intro 16721
gen 16722
gen 16723
gen 16724
gen 16725
gen 16726
mp 849 16585 16727
intro 16728
mp 263 2428 2428
intro 16730
intro 16731
mp 271 2428 16732
intro 16733
dne 16734
mp 263 2428 16735
mp 269 2428 2428
intro 16737
intro 16738
mp 271 2428 16739
intro 16740
dne 16741
spec 16596 1 2428
* 651 5
+ 16744 17
= 16745 1
subst 12816 127 265 2428 12955
= 16745 42
= 693 684
spec 66 259 2428
spec 16749 1 16750
refl 542
law 16752
subst 16748 541 264 16751 16753
subst 16746 265 127 16747 16754
mp 543 16743 16755
intro 16756
mp 16598 2428 16757
intro 16758
gen 16759
mp 268 16742 16760
intro 16761
dne 16762
mp 546 16736 16763
intro 16764
intro 16765
gen 16766
gen 16767
gen 16768
gen 16769
mp 830 16729 16770
intro 16771
imp 791 89
all 16773
+ 786 17
= 787 16775
= 12931 3746
imp 16777 8002
spec 12939 17 12940
spec 16778 786 16779
+ 10179 127
= 16781 1
+ 9057 112
+ 10179 112
= 16783 16784
imp 504 7386
imp 121 16786
spec 214 5 2428
spec 16787 1 16788
= 374 296
imp 16790 89
all 16791
imp 16792 89
+ 1376 112
= 16794 375
+ 9057 127
= 16796 375
imp 16797 204
imp 16795 16798
imp 6550 16799
+ 377 127
= 16801 337
+ 10546 234
= 16803 337
imp 16804 204
imp 16802 16805
imp 6639 16806
all 16807
= 3314 299
imp 16809 89
all 16810
imp 16811 89
+ 339 234
= 16813 298
+ 10408 17
= 16815 298
imp 16816 204
imp 16814 16817
imp 16812 16818
all 16819
all 16820
+ 300 112
= 16822 327
* 299 1
+ 16824 17
= 16825 327
imp 16826 204
imp 16823 16827
imp 7173 16828
all 16829
all 16830
all 16831
= 787 253
= 790 253
imp 16834 204
imp 16833 16835
imp 785 16836
all 16837
all 16838
all 16839
all 16840
spec 799 234 2428
spec 16841 127 16842
spec 16832 17 16843
spec 16821 112 16844
spec 16808 1 16845
spec 16800 5 16846
mp 16793 16847 2428
mp 791 16848 2428
mp 788 16849 2428
mp 108 16789 16850
= 16781 375
= 16783 375
imp 16853 504
imp 16852 16854
imp 5458 16855
+ 377 234
= 16857 337
+ 10546 127
= 16859 337
imp 16860 204
imp 16858 16861
imp 5543 16862
all 16863
+ 339 375
= 16865 298
imp 16866 16817
imp 7070 16867
all 16868
all 16869
spec 16832 112 16843
spec 16870 17 16871
spec 16864 5 16872
spec 16856 1 16873
mp 785 16874 2428
mp 788 16875 2428
mp 791 16876 2428
mp 204 16851 16877
subst 2438 5 1 16878 2841
subst 6213 1 5 16879 6215
refl 16775
law 16881
subst 16785 5 1 16880 16882
= 1 16794
refl 790
law 16885
subst 16884 790 234 2428 16886
subst 12800 790 16775 16883 16887
subst 16782 234 16775 16888 2428
mp 16776 16780 16889
mp 6810 2428 16890
intro 16891
gen 16892
mp 16774 2428 16893
intro 16894
dne 16895
mp 37 2428 16896
intro 16897
gen 16898
mp 808 2428 16899
intro 16900
dne 16901
intro 16902
mp 816 2428 2428
intro 16904
intro 16905
mp 818 2428 16906
intro 16907
dne 16908
mp 816 16903 16909
intro 16910
mp 526 2428 2428
intro 16912
intro 16913
mp 818 2428 16914
intro 16915
dne 16916
mp 526 16911 16917
intro 16918
mp 819 16919 2428
intro 16920
mp 809 2428 2428
intro 16922
intro 16923
mp 811 2428 16924
intro 16925
dne 16926
mp 809 16921 16927
intro 16928
mp 804 2428 2428
intro 16930
intro 16931
mp 811 2428 16932
intro 16933
dne 16934
mp 804 16929 16935
intro 16936
mp 812 16937 2428
intro 16938
intro 16939
gen 16940
gen 16941
gen 16942
gen 16943
mp 825 16772 16944
intro 16945
s 16781
+ 16947 1
= 16948 16781
imp 16949 89
all 16950
imp 16951 89
spec 181 787 2428
+ 16794 1
= 16954 16781
imp 16955 89
all 16956
imp 16957 89
= 16948 16794
imp 16959 89
all 16960
imp 16961 89
+ 10182 234
s 16963
+ 16964 1
+ 10178 127
= 16965 16966
imp 16967 89
all 16968
imp 16969 89
+ 16966 1
= 16971 5
imp 16972 89
all 16973
imp 16974 89
= 16965 5
imp 16976 89
all 16977
imp 16978 89
imp 16975 16979
imp 16970 16980
* 338 127
+ 16982 375
s 16983
+ 16984 1
= 16985 17
imp 16986 89
all 16987
imp 16988 89
= 16985 5
imp 16990 89
all 16991
imp 16992 89
imp 108 16993
imp 16989 16994
all 16995
s 787
spec 125 16997 2428
spec 16996 790 16998
spec 16981 787 16999
+ 10179 296
+ 17001 1
= 17002 16794
imp 17003 89
all 17004
imp 17005 89
= 16948 17001
imp 17007 89
all 17008
imp 17009 89
+ 10182 376
= 16965 17011
imp 17012 89
all 17013
imp 17014 89
+ 17011 1
= 17016 5
imp 17017 89
all 17018
imp 17019 89
imp 17020 16979
imp 17015 17021
+ 786 335
spec 16996 17023 16998
spec 17022 790 17024
+ 10179 335
+ 17026 1
= 17027 17001
imp 17028 89
all 17029
imp 17030 89
= 16948 17026
imp 17032 89
all 17033
imp 17034 89
+ 10182 296
= 16965 17036
imp 17037 89
all 17038
imp 17039 89
+ 17036 1
= 17041 5
imp 17042 89
all 17043
imp 17044 89
imp 17045 16979
imp 17040 17046
+ 786 373
spec 16996 17048 16998
spec 17047 17023 17049
= 16997 17048
= 16947 1
imp 17052 16979
spec 110 16997 2428
spec 17053 17048 17054
= 1 17026
addS 786 112
law 17057
refl 17048
law 17059
subst 17056 17048 16997 17058 17060
mp 17051 17055 17061
mp 17035 17050 17062
+ 10179 1
= 17064 10179
imp 17065 89
all 17066
imp 17067 89
+ 10182 1
= 17069 10182
imp 17070 89
all 17071
imp 17072 89
+ 10182 5
= 17041 17074
imp 17075 89
all 17076
imp 17077 89
imp 6826 17078
imp 17073 17079
+ 16982 1
= 17081 16982
imp 17082 89
all 17083
imp 17084 89
+ 16982 17
+ 17086 1
+ 16982 5
= 17087 17088
imp 17089 89
all 17090
imp 17091 89
imp 108 17092
imp 17085 17093
all 17094
+ 15063 1
= 17096 112
imp 17097 89
all 17098
imp 17099 89
+ 15063 17
+ 17101 1
= 17102 135
imp 17103 89
all 17104
imp 17105 89
imp 108 17106
imp 17100 17107
all 17108
all 17109
spec 144 786 2428
spec 17110 786 17111
spec 17095 373 17112
spec 17080 335 17113
spec 92 786 2428
mp 17068 17114 17115
mp 785 17116 2428
mp 17031 17063 17117
mp 17010 17025 17118
+ 1376 1
= 17120 16794
imp 17121 89
all 17122
imp 17123 89
= 17002 1376
imp 17125 89
all 17126
imp 17127 89
= 17016 10178
imp 17129 89
all 17130
imp 17131 89
+ 10178 1
= 17133 5
imp 17134 89
all 17135
imp 17136 89
imp 17137 17020
imp 17132 17138
+ 16982 338
+ 17140 1
= 17141 17
imp 17142 89
all 17143
imp 17144 89
= 17141 5
imp 17146 89
all 17147
imp 17148 89
imp 108 17149
imp 17145 17150
all 17151
spec 125 17023 2428
spec 17152 789 17153
spec 17139 790 17154
* 296 168
+ 17156 1
= 17157 1376
imp 17158 89
all 17159
imp 17160 89
= 17002 17156
imp 17162 89
all 17163
imp 17164 89
* 376 373
= 17016 17166
imp 17167 89
all 17168
imp 17169 89
+ 17166 1
= 17171 5
imp 17172 89
all 17173
imp 17174 89
imp 17175 17020
imp 17170 17176
* 335 6
spec 17152 17178 17153
spec 17177 789 17179
= 17023 17178
= 17001 1
imp 17182 17020
spec 110 17023 2428
spec 17183 17178 17184
= 1 17156
mulS 335 5
law 17187
refl 17178
law 17189
subst 17186 17178 17023 17188 17190
mp 17181 17185 17191
mp 17165 17180 17192
= 17171 377
imp 17194 89
all 17195
imp 17196 89
imp 13493 17197
imp 13656 17198
= 1097 338
imp 17200 89
all 17201
imp 17202 89
+ 9060 1
= 17204 339
imp 17205 89
all 17206
imp 17207 89
imp 108 17208
imp 17203 17209
all 17210
* 299 17
+ 17212 1
= 17213 148
imp 17214 89
all 17215
imp 17216 89
imp 108 17217
imp 5912 17218
all 17219
all 17220
spec 157 335 2428
spec 17221 335 17222
spec 17211 6 17223
spec 17199 1 17224
mp 13652 17225 13690
mp 186 17226 2428
mp 17161 17193 17227
mp 17128 17155 17228
= 790 790
spec 17122 17 2428
mp 17230 17231 16886
intro 17232
mp 17124 17229 17233
mp 17006 17119 17234
mp 16962 17000 17235
= 790 787
= 16794 1
imp 17238 16975
spec 110 790 2428
spec 17239 787 17240
= 1 16781
refl 787
law 17243
subst 17242 787 234 2428 17244
subst 17238 234 787 17245 2428
mp 17237 17241 17246
mp 16958 17236 17247
mp 16952 16953 17248
intro 17249
mp 186 17250 13888
intro 17251
dne 17252
intro 17253
intro 17254
intro 17255
gen 17256
gen 17257
gen 17258
gen 17259
gen 17260
gen 17261
mp 800 16946 17262
intro 17263
imp 6213 89
spec 210 1 2428
spec 209 5 17266
imp 512 504
spec 206 5 2428
spec 17268 1 17269
mp 200 17270 2428
mp 204 17267 17271
imp 7386 121
spec 110 5 2428
spec 17273 1 17274
subst 6213 1 5 2428 6215
mp 104 17275 17276
mp 108 2428 17277
intro 17278
mp 17265 17272 17279
intro 17280
gen 17281
gen 17282
mp 781 17264 17283
intro 17284
+ 5 264
= 17286 127
spec 6272 264 2428
* 5 651
+ 17 17289
= 17290 1
= 25 42
spec 15 5 2428
spec 17292 264 17293
subst 17291 265 127 16747 17294
mp 17287 17288 17295
intro 17296
mp 6274 2428 17297
intro 17298
gen 17299
mp 268 16742 17300
intro 17301
dne 17302
intro 17303
gen 17304
gen 17305
gen 17306
gen 17307
mp 778 17285 17308
intro 17309
* 6 234
s 17311
* 17312 1
* 16022 17
s 17314
= 17313 17315
imp 17316 89
all 17317
imp 17318 89
imp 7509 17319
all 17320
imp 17321 89
all 17322
imp 204 591
imp 469 17324
all 17325
* 6 375
s 17327
* 17328 1
* 14674 17
s 17330
= 17329 17331
imp 17332 89
all 17333
imp 17334 89
imp 646 17335
all 17336
imp 17337 89
all 17338
imp 17339 89
imp 17326 17340
imp 583 17341
spec 665 17 2428
spec 17342 5 17343
mp 716 17344 2428
mp 723 17345 2428
+ 16027 112
= 5 17347
imp 17348 89
all 17349
imp 17350 89
imp 17351 89
imp 16605 17352
imp 17353 89
imp 915 15681
imp 900 17355
all 17356
all 17357
imp 17358 89
imp 17354 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
s 16744
* 650 234
+ 17366 17
* 17365 17367
+ 234 17368
= 17369 685
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
imp 683 17374
imp 17375 89
* 16057 112
s 17377
* 16056 337
+ 17379 127
* 17378 17380
+ 337 17381
= 17382 742
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
imp 740 17387
imp 17388 89
imp 749 17389
imp 734 17390
all 17391
all 17392
imp 17393 89
imp 17376 17394
imp 17395 89
s 541
* 258 127
+ 17398 5
* 17397 17399
+ 127 17400
spec 17362 17401 2428
= 25 650
imp 17403 89
all 17404
imp 17405 89
imp 121 14897
spec 175 5 2428
spec 17407 258 17408
= 128 650
imp 17410 89
all 17411
imp 17412 89
imp 15481 121
imp 4224 17414
= 128 17
imp 17416 89
all 17417
imp 17418 89
imp 108 853
imp 17419 17420
all 17421
spec 125 5 2428
spec 17422 112 17423
spec 17415 258 17424
mp 2093 17425 2428
+ 14575 1
= 17427 650
imp 17428 89
all 17429
imp 17430 89
= 128 14575
imp 17432 89
all 17433
imp 17434 89
* 51 234
= 3223 17436
imp 17437 89
all 17438
imp 17439 89
+ 17436 1
= 17441 5
imp 17442 89
all 17443
imp 17444 89
imp 17445 15481
imp 17440 17446
= 1104 17
imp 17448 89
all 17449
imp 17450 89
imp 108 15488
imp 17451 17452
all 17453
spec 125 112 2428
spec 17454 3910 17455
spec 17447 258 17456
= 112 3910
imp 8068 15481
spec 110 112 2428
spec 17459 3910 17460
= 1 14575
spec 56 112 2428
refl 3910
law 17464
subst 17462 3910 112 17463 17465
mp 17458 17461 17466
mp 17435 17457 17467
= 17441 786
imp 17469 89
all 17470
imp 17471 89
imp 15481 17472
imp 8921 17473
= 456 296
imp 17475 89
all 17476
imp 17477 89
+ 2864 1
= 17479 1376
imp 17480 89
all 17481
imp 17482 89
imp 108 17483
imp 17478 17484
all 17485
= 17479 148
imp 17487 89
all 17488
imp 17489 89
imp 108 17490
imp 716 17491
all 17492
all 17493
spec 157 51 2428
spec 17494 168 17495
spec 17486 112 17496
spec 17474 112 17497
mp 8917 17498 8930
spec 92 112 2428
mp 7341 17499 17500
mp 17431 17468 17501
mp 17413 17426 17502
mp 17406 17409 17503
mp 683 2428 17504
* 1 17399
+ 17506 127
* 17507 259
+ 17508 5
= 17401 17509
spec 17371 17507 2428
s 693
* 17512 17367
+ 234 17513
* 1 17367
+ 17515 234
* 17516 651
+ 17517 17
= 17514 17518
s 16606
* 16021 375
+ 17521 5
* 17520 17522
+ 375 17523
* 1 17522
+ 17525 375
* 17526 16022
+ 17527 5
= 17524 17528
all 17529
s 16629
* 16056 17
+ 17532 5
* 17531 17533
+ 17 17534
* 1 17533
+ 17536 17
* 17537 16057
+ 17538 5
= 17535 17539
all 17540
all 17541
spec 678 258 2428
spec 17542 127 17543
spec 17530 5 17544
spec 17519 1 17545
mp 17510 17511 17546
intro 17547
mp 17373 17505 17548
intro 17549
mp 17376 2428 17550
= 16684 17381
imp 17552 89
all 17553
imp 17554 89
* 15223 1
= 17556 5
imp 17557 89
all 17558
imp 17559 89
+ 298 5
= 17561 15260
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
imp 15259 17566
imp 17567 89
imp 17560 17568
imp 15267 17569
+ 17521 112
* 17315 17571
= 169 15269
imp 17573 89
all 17574
imp 17575 89
+ 15274 17
= 327 17577
imp 17578 89
all 17579
imp 17580 89
imp 17581 89
imp 17576 17582
imp 17583 89
* 15269 1
= 17585 5
imp 17586 89
all 17587
imp 17588 89
+ 327 5
= 17590 17577
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
imp 17576 17595
imp 17596 89
imp 17589 17597
imp 17584 17598
all 17599
= 169 15805
imp 17601 89
all 17602
imp 17603 89
+ 15810 17
= 253 17605
imp 17606 89
all 17607
imp 17608 89
imp 17609 89
imp 17604 17610
imp 17611 89
* 15805 1
= 17613 5
imp 17614 89
all 17615
imp 17616 89
+ 253 5
= 17618 17605
imp 17619 89
all 17620
imp 17621 89
imp 17622 89
imp 17604 17623
imp 17624 89
imp 17617 17625
imp 17612 17626
all 17627
all 17628
= 1035 685
imp 17630 89
all 17631
imp 17632 89
imp 17633 89
imp 683 17634
imp 17635 89
+ 1035 5
= 17637 685
imp 17638 89
all 17639
imp 17640 89
imp 17641 89
imp 683 17642
imp 17643 89
imp 697 17644
imp 17636 17645
all 17646
all 17647
all 17648
spec 711 375 2428
spec 17649 234 17650
spec 17629 5 17651
spec 17600 1 17652
spec 17570 17572 17653
mp 749 17654 2428
= 16684 17378
imp 17656 89
all 17657
imp 17658 89
* 376 337
s 17660
* 17661 127
s 17662
= 17556 17663
imp 17664 89
all 17665
imp 17666 89
* 17663 5
= 17556 17668
imp 17669 89
all 17670
imp 17671 89
imp 17667 17672
= 17585 17
imp 17674 89
all 17675
imp 17676 89
= 17585 69
imp 17678 89
all 17679
imp 17680 89
imp 17677 17681
all 17682
spec 489 17312 2428
spec 17683 17315 17684
spec 17673 17571 17685
= 7 375
imp 17687 89
all 17688
imp 17689 89
* 6 337
s 17691
* 17692 1
= 17693 17663
imp 17694 89
all 17695
imp 17696 89
imp 17690 17697
spec 17698 5 2428
mp 734 17699 2428
mp 17659 17686 17700
mp 17555 17655 17701
intro 17702
intro 17703
gen 17704
gen 17705
mp 17393 17551 17706
intro 17707
mp 17396 17402 17708
intro 17709
mp 17364 2428 17710
intro 17711
gen 17712
mp 17323 17346 17713
intro 17714
dne 17715
intro 17716
intro 17717
intro 17718
gen 17719
gen 17720
gen 17721
gen 17722
mp 773 17310 17723
intro 17724
mp 683 2428 2428
intro 17726
intro 17727
mp 691 2428 17728
intro 17729
dne 17730
mp 683 2428 17731
mp 689 2428 2428
intro 17733
intro 17734
mp 691 2428 17735
intro 17736
dne 17737
+ 375 17
= 17739 17347
imp 17740 89
all 17741
imp 17742 89
= 16606 17
imp 17744 89
all 17745
+ 16062 127
= 1467 17747
imp 17748 89
all 17749
imp 17750 89
* 8 16022
+ 17752 112
= 17739 17753
spec 17749 8 2428
* 18 16057
+ 17756 127
= 3746 17757
* 5 16022
+ 17759 112
subst 12638 375 17760 2428 12747
* 17 16057
+ 17762 127
+ 17763 1
= 17764 17757
* 16057 5
= 1 17766
refl 16606
law 17768
subst 17767 16606 17 2428 17769
subst 6837 17 16606 17770 6839
+ 17763 17766
= 17772 1
* 1 10811
+ 8093 112
+ 10812 17775
+ 5 17776
+ 11340 17777
+ 17774 17778
+ 1 17779
= 1 17757
= 17757 1
+ 10812 8093
+ 5 17783
+ 11340 17784
+ 17774 17785
+ 1 17786
+ 17787 112
+ 10832 8095
+ 17 17789
+ 8746 17790
+ 12029 17791
+ 5 17792
+ 17793 127
= 17794 1
+ 17786 112
+ 1 17796
+ 17792 127
+ 5 17798
= 17799 8
= 17798 1
+ 17785 112
+ 17774 17802
+ 17791 127
+ 12029 17804
+ 12029 1
= 17805 17806
= 17804 1
+ 17784 112
+ 11340 17809
+ 17790 127
+ 8746 17811
+ 8746 1
= 17812 17813
= 17811 1
+ 17783 112
+ 5 17816
+ 17789 127
+ 17 17818
= 17819 25
+ 17789 1
+ 8095 1
+ 10832 17822
= 17821 17823
+ 10969 5
+ 17825 1
+ 10969 8
= 17826 17827
all 17828
spec 23 10812 2428
spec 17829 8093 17830
spec 17824 112 17831
refl 17817
law 17833
subst 17820 17816 17776 17832 17834
+ 17790 1
+ 17 17821
= 17836 17837
+ 112 8
= 159 17839
all 17840
spec 23 5 2428
spec 17841 17783 17842
spec 17838 112 17843
subst 17815 17817 17777 17835 17844
refl 17810
law 17846
subst 17814 17809 17777 17845 17847
+ 17791 1
+ 8746 17836
= 17849 17850
+ 8748 5
+ 17852 1
+ 8748 8
= 17853 17854
all 17855
spec 23 11340 2428
spec 17856 17784 17857
spec 17851 112 17858
subst 17808 17810 17778 17848 17859
refl 17803
law 17861
subst 17807 17802 17778 17860 17862
+ 17792 1
+ 12029 17849
= 17864 17865
+ 12036 5
+ 17867 1
+ 12036 8
= 17868 17869
all 17870
spec 23 17774 2428
spec 17871 17785 17872
spec 17866 112 17873
subst 17801 17803 17779 17863 17874
refl 17797
law 17876
subst 17800 17796 17779 17875 17877
+ 17793 1
+ 5 17864
= 17879 17880
spec 23 1 2428
spec 22 17786 17882
spec 17881 112 17883
subst 17795 17797 17780 17878 17884
= 17757 12931
= 17756 1
+ 10811 234
+ 51 17888
* 13 17889
+ 5 17
+ 10803 375
+ 51 17892
* 17891 17893
= 17894 1
+ 17774 11340
+ 1 17896
+ 17897 17784
+ 12029 8746
+ 5 17899
+ 17900 17790
= 17901 1
+ 17896 17784
+ 1 17903
+ 17899 17790
+ 5 17905
= 17906 8
+ 17899 1
+ 12029 17813
= 17908 17909
spec 17871 11340 17872
spec 17910 17784 17911
refl 17904
law 17913
subst 17907 17903 17786 17912 17914
+ 17900 1
+ 5 17908
= 17916 17917
spec 22 17896 17882
spec 17918 17784 17919
subst 17902 17904 17787 17915 17920
* 1 17889
* 5 17889
+ 17922 17923
* 5 17893
* 17 17893
+ 17925 17926
= 17927 1
+ 17897 17923
+ 17900 17926
= 17930 17916
= 17926 1
* 5 17888
+ 7980 17933
* 17 51
* 17 17892
+ 17935 17936
= 17937 1
+ 5 17933
+ 17 17936
= 17940 25
+ 10803 1
* 17 17942
+ 10832 70
= 17943 17944
spec 11977 10811 11978
spec 17945 234 17946
refl 17939
law 17948
subst 17941 17933 17783 17947 17949
+ 1 17936
= 17937 17951
spec 53 5 2428
refl 17934
law 17954
subst 17952 7980 5 17953 17955
subst 17938 17939 17784 17950 17956
* 17 456
+ 17935 70
= 17958 17959
spec 11977 51 11978
spec 17960 17888 17961
subst 17932 17934 17784 17957 17962
refl 17929
law 17964
subst 17931 17923 17784 17963 17965
+ 1 17926
= 17927 17967
= 17925 1
* 1 17888
+ 52 17970
* 5 17892
+ 7980 17972
= 17973 1
+ 1 17970
+ 5 17972
= 17976 8
* 5 17942
+ 12029 59
= 17978 17979
spec 74 1 2428
spec 73 10811 17981
spec 17980 234 17982
refl 17975
law 17984
subst 17977 17970 17896 17983 17985
+ 1 17972
= 17973 17987
refl 17971
law 17989
subst 17988 52 1 7983 17990
subst 17974 17975 17897 17986 17991
* 5 456
+ 7980 59
= 17993 17994
spec 73 51 17981
spec 17995 17888 17996
subst 17969 17971 17897 17992 17997
refl 17924
law 17999
subst 17968 17922 17897 17998 18000
subst 17928 17929 17898 17966 18001
* 17891 1
+ 59 70
= 18003 18004
spec 80 1 2428
spec 79 5 18006
spec 18005 17889 18007
subst 17895 17924 17898 18002 18008
subst 17895 17898 17787 17921 18009
* 13 16022
* 17891 16057
= 18012 18003
= 16057 1
+ 17888 51
+ 17892 51
= 18016 1
+ 10811 10004
+ 10803 456
+ 51 17942
= 18019 18020
+ 10834 8
+ 10834 1
+ 5 18023
= 18022 18024
all 18025
spec 34 10811 2428
spec 18026 51 18027
spec 18021 234 18028
+ 10811 2718
+ 10803 2215
= 18031 17942
refl 18030
law 18033
subst 18032 2718 10004 10033 18034
+ 17892 1
+ 10803 1104
= 18036 18037
+ 10834 5
+ 18039 1
= 18040 18022
all 18041
spec 23 10811 2428
spec 18042 234 18043
spec 18038 51 18044
subst 18017 18030 18018 18035 18045
subst 18017 18018 17889 18029 18046
s 17888
= 1 18016
+ 17888 0
s 18050
+ 17892 0
s 18052
= 18053 193
add0 17888
law 18055
refl 18051
law 18057
subst 18054 18050 17888 18056 18058
addS 17888 0
law 18060
subst 18017 18051 18048 18059 18061
refl 18015
law 18063
subst 18049 18015 18048 18062 18064
= 16057 193
= 16056 1
+ 51 127
* 18068 234
* 10004 375
= 18070 1
+ 234 10811
spec 5076 10811 5077
+ 17436 10811
* 51 375
+ 18075 10803
+ 1 10803
= 18076 18077
spec 56 234 2428
refl 18074
law 18080
subst 18078 17436 234 18079 18081
= 11984 11986
spec 2887 127 2888
spec 18083 234 18084
subst 18071 18074 18072 18082 18085
subst 18071 18072 17888 18073 18086
= 16056 8086
= 296 1
spec 12437 51 12438
= 1 2718
= 2718 1
s 7841
= 10037 193
add0 127
law 18095
refl 18093
law 18097
subst 18094 7841 127 18096 18098
addS 127 0
law 18100
subst 18092 18093 335 18099 18101
refl 2498
law 18103
subst 18091 2498 335 18102 18104
subst 18089 2498 18068 18090 18105
refl 16021
law 18107
subst 18088 335 18068 18106 18108
subst 18067 18069 17888 18087 18109
refl 16022
law 18111
subst 18066 16021 17888 18110 18112
subst 18014 18048 18015 18065 18113
subst 18014 18015 17889 18047 18114
refl 18011
law 18116
subst 18013 16022 17889 18115 18117
= 17756 16062
spec 17292 1 17293
refl 17752
law 18121
subst 18119 8 13 18120 18122
subst 17887 18011 17890 18118 18123
subst 17887 17890 17787 18010 18124
refl 17753
law 18126
subst 17886 17752 17787 18125 18127
subst 17782 17788 17780 17885 18128
subst 17781 17753 17780 18129 18127
+ 17777 17897
+ 8095 127
+ 10832 18132
+ 17 18133
+ 18134 17900
= 18135 1
+ 11340 17776
+ 17774 18137
+ 1 18138
+ 5 18139
+ 8746 18133
+ 12029 18141
+ 5 18142
+ 17 18143
= 18144 1
+ 5 18138
+ 1 18146
+ 17 18142
+ 5 18148
= 18149 8
= 18148 1
+ 5 18137
+ 17774 18152
+ 17 18141
+ 12029 18154
= 18155 17806
+ 17 17813
+ 8746 25
= 18157 18158
+ 5 113
= 17839 18160
all 18161
spec 34 5 2428
spec 18162 11340 18163
spec 18159 17776 18164
refl 18153
law 18166
subst 18156 18152 17778 18165 18167
+ 17 17806
+ 12029 25
= 18169 18170
spec 18162 17774 18163
spec 18171 18137 18172
subst 18151 18153 17779 18168 18173
refl 18147
law 18175
subst 18150 18146 17779 18174 18176
spec 18162 1 18163
spec 32 18138 18178
subst 18145 18147 17780 18177 18179
+ 17776 17897
+ 5 18181
+ 18133 17900
+ 17 18183
= 18184 25
= 18183 1
+ 11340 17775
+ 17774 18187
+ 1 18188
+ 10812 18189
+ 8746 18132
+ 12029 18191
+ 5 18192
+ 10832 18193
= 18194 1
+ 10812 18188
+ 1 18196
+ 10832 18192
+ 5 18198
= 18199 8
= 18198 1
+ 10812 18187
+ 17774 18202
+ 10832 18191
+ 12029 18204
= 18205 17806
+ 10832 17813
+ 10832 1
+ 8746 18208
= 18207 18209
+ 10969 1
+ 5 18211
= 17827 18212
all 18213
spec 34 10812 2428
spec 18214 11340 18215
spec 18210 17775 18216
refl 18203
law 18218
subst 18206 18202 18137 18217 18219
+ 10832 17806
+ 12029 18208
= 18221 18222
spec 18214 17774 18215
spec 18223 18187 18224
subst 18201 18203 18138 18220 18225
refl 18197
law 18227
subst 18200 18196 18138 18226 18228
+ 10832 8
+ 5 18208
= 18230 18231
spec 18214 1 18215
spec 18232 18188 18233
subst 18195 18197 18139 18229 18234
+ 17775 17897
+ 10812 18236
+ 18132 17900
+ 10832 18238
= 18239 18208
= 18238 1
+ 11340 112
+ 17774 18242
+ 1 18243
+ 8093 18244
+ 8746 127
+ 12029 18246
+ 5 18247
+ 8095 18248
= 18249 1
+ 8093 18243
+ 1 18251
+ 8095 18247
+ 5 18253
= 18254 8
= 18253 1
+ 8093 18242
+ 17774 18257
+ 8095 18246
+ 12029 18259
= 18260 17806
+ 8095 17813
+ 8746 17822
= 18262 18263
+ 10289 8
+ 5 10305
= 18265 18266
all 18267
spec 34 8093 2428
spec 18268 11340 18269
spec 18264 112 18270
refl 18258
law 18272
subst 18261 18257 18187 18271 18273
+ 8095 17806
+ 12029 17822
= 18275 18276
spec 18268 17774 18269
spec 18277 18242 18278
subst 18256 18258 18188 18274 18279
refl 18252
law 18281
subst 18255 18251 18188 18280 18282
+ 8095 8
+ 5 17822
= 18284 18285
spec 18268 1 18269
spec 18286 18243 18287
subst 18250 18252 18189 18283 18288
+ 112 17897
+ 8093 18290
+ 127 17900
+ 8095 18292
= 18293 17822
= 18292 1
+ 112 17896
+ 1 18296
+ 127 17899
+ 5 18298
= 18299 8
= 18298 1
+ 112 11340
+ 17774 18302
+ 127 8746
+ 12029 18304
= 18305 17806
= 128 12931
spec 15 112 2428
spec 18307 11340 18308
refl 18303
law 18310
subst 18306 18302 18242 18309 18311
+ 127 17806
+ 12029 128
= 18313 18314
+ 234 8
+ 5 3223
= 18316 18317
all 18318
spec 34 112 2428
spec 18319 17774 18320
spec 18315 11340 18321
subst 18301 18303 18243 18312 18322
refl 18297
law 18324
subst 18300 18296 18243 18323 18325
spec 18319 1 18320
spec 3831 17896 18327
subst 18295 18297 18244 18326 18328
refl 18291
law 18330
subst 18294 18290 18244 18329 18331
+ 18132 1
+ 8095 128
= 18333 18334
+ 10289 5
+ 18336 1
= 18337 18265
all 18338
spec 23 8093 2428
spec 18339 112 18340
spec 18335 17897 18341
subst 18241 18291 18245 18332 18342
subst 18241 18245 18189 18289 18343
refl 18237
law 18345
subst 18240 18236 18189 18344 18346
+ 18133 1
+ 10832 18333
= 18348 18349
spec 17829 17775 17830
spec 18350 17897 18351
subst 18186 18237 18190 18347 18352
subst 18186 18190 18139 18235 18353
refl 18182
law 18355
subst 18185 18181 18139 18354 18356
+ 18134 1
+ 17 18348
= 18358 18359
spec 17841 17776 17842
spec 18360 17897 18361
subst 18136 18182 18140 18357 18362
subst 18136 18140 17780 18180 18363
+ 17777 16606
+ 18134 17766
= 18366 18358
= 17766 1
* 17889 1
* 17893 5
= 18370 1
* 17888 1
+ 55 18372
* 17892 5
+ 238 18374
= 18375 1
+ 1 18372
+ 5 18374
= 18378 8
= 18374 1
* 10811 1
+ 18381 11347
* 10803 5
+ 18383 8754
= 18384 1
+ 17774 11347
+ 12029 8754
= 18387 17806
refl 18386
law 18389
subst 18388 11347 11340 11352 18390
= 18384 11993
= 18383 1
* 127 11340
* 234 8746
= 18395 1
* 5409 234
* 8093 1
* 5 11347
= 18398 18399
spec 85 127 5406
spec 18400 234 18401
* 11311 234
* 8106 375
= 18404 8086
= 11347 11340
spec 66 127 2428
spec 18406 1 18407
refl 18403
law 18409
subst 18405 11311 5409 18408 18410
= 1 18404
spec 11708 1 11709
spec 11295 234 18413
subst 18412 18403 18394 18414 18410
subst 18396 18403 18397 18411 18415
subst 18396 18397 17774 18402 18416
* 127 11347
* 234 8754
= 18419 11347
refl 18418
law 18421
subst 18420 11347 11340 11352 18422
spec 12202 1 12203
subst 18393 18418 18394 18423 18424
subst 18393 18394 17774 18417 18425
refl 18382
law 18427
subst 18392 18381 17774 18426 18428
subst 18385 18386 17896 18391 18429
* 17892 1
+ 12200 8060
= 18431 18432
* 18039 1
+ 12226 59
= 18434 18435
all 18436
spec 80 10811 2428
spec 18437 234 18438
spec 18433 1 18439
subst 18380 18382 17896 18430 18440
refl 18377
law 18442
subst 18379 18372 17896 18441 18443
+ 1 18374
= 18375 18445
refl 18373
law 18447
subst 18446 55 1 11995 18448
subst 18376 18377 17897 18444 18449
* 17893 1
+ 55 18431
= 18451 18452
spec 2887 17888 2888
spec 18453 1 18454
subst 18371 18373 17897 18450 18455
= 17766 64
subst 18457 16022 17889 18115 17769
subst 18368 18369 17897 18456 18458
refl 18365
law 18460
subst 18367 16606 17897 18459 18461
+ 1 17766
= 17772 18463
= 17763 1
= 17763 12931
= 17762 1
= 17762 70
refl 17759
law 18469
subst 18468 16022 17889 18115 18470
subst 18467 17923 17784 17963 18471
refl 17760
law 18473
subst 18466 17759 17784 18472 18474
subst 18465 17809 17777 17845 18475
+ 17760 16606
refl 18477
law 18478
subst 18464 17760 17777 18476 18479
subst 17773 18365 18131 18462 18480
subst 17773 18131 17780 18364 18481
subst 17773 17780 17753 18130 18482
subst 17765 16606 17 17771 18483
subst 17758 17760 375 17761 18484
mp 17754 17755 18485
intro 18486
mp 17751 2428 18487
intro 18488
gen 18489
mp 17746 2428 18490
intro 18491
dne 18492
mp 17743 2428 18493
intro 18494
gen 18495
mp 688 17738 18496
intro 18497
dne 18498
mp 702 17732 18499
intro 18500
intro 18501
intro 18502
gen 18503
gen 18504
gen 18505
gen 18506
gen 18507
mp 712 17725 18508
intro 18509
+ 12631 17
* 883 18511
+ 112 18512
= 18513 1
* 1 8078
* 112 112
* 17 18516
* 1 18517
+ 17 8078
+ 5 18519
+ 18518 18520
+ 18515 18521
+ 5399 18522
+ 64 18523
* 5 18511
+ 18525 112
* 18526 335
+ 18527 17
= 1 18528
= 18528 1
+ 18518 18519
+ 18515 18531
+ 5399 18532
+ 64 18533
+ 18534 5
* 112 127
* 5 18536
* 127 127
* 112 18538
* 5 18539
+ 112 18536
+ 18540 18541
+ 18537 18542
+ 10845 18543
+ 5087 18544
+ 18545 17
= 18546 1
+ 18533 5
+ 64 18548
+ 18544 17
+ 5087 18550
= 18551 11550
= 18550 1
+ 18532 5
+ 5399 18554
+ 18543 17
+ 10845 18556
= 18557 10874
= 18556 1
+ 18531 5
+ 18515 18560
+ 18542 17
+ 18537 18562
+ 18537 1
= 18563 18564
= 18562 1
+ 18519 5
+ 18518 18567
+ 18541 17
+ 18540 18569
+ 18540 1
= 18570 18571
= 18569 1
+ 5 8078
+ 17 18574
+ 112 25
+ 17 113
= 18576 18577
spec 3832 5 3833
spec 18578 8078 18579
+ 17 11528
+ 18536 17
+ 112 18582
= 18583 113
+ 18536 1
+ 1 18536
= 18585 18586
spec 15 8078 2428
spec 18587 5 18588
refl 18581
law 18590
subst 18584 11528 18574 18589 18591
+ 18541 1
+ 112 18585
= 18593 18594
spec 3848 8078 3849
spec 18595 5 18596
subst 18573 18581 18575 18592 18597
subst 18573 18575 18520 18580 18598
refl 18568
law 18600
subst 18572 18567 18520 18599 18601
+ 18542 1
+ 18540 18593
= 18603 18604
* 234 234
* 127 18606
* 17 18607
+ 18608 5
+ 18609 1
+ 18608 8
= 18610 18611
all 18612
spec 23 18518 2428
spec 18613 18519 18614
spec 18605 5 18615
subst 18566 18568 18521 18602 18616
refl 18561
law 18618
subst 18565 18560 18521 18617 18619
+ 18543 1
+ 18537 18603
= 18621 18622
* 17 10811
+ 18624 5
+ 18625 1
+ 18624 8
= 18626 18627
all 18628
spec 23 18515 2428
spec 18629 18531 18630
spec 18623 5 18631
subst 18559 18561 18522 18620 18632
refl 18555
law 18634
subst 18558 18554 18522 18633 18635
+ 18544 1
+ 10845 18621
= 18637 18638
spec 11250 18532 11251
spec 18639 5 18640
subst 18553 18555 18523 18636 18641
refl 18549
law 18643
subst 18552 18548 18523 18642 18644
+ 18545 1
+ 5087 18637
= 18646 18647
spec 12457 18533 12458
spec 18648 5 18649
subst 18547 18549 18524 18645 18650
= 18528 42
= 18527 1
+ 18515 17
+ 64 18654
* 18655 3945
+ 18537 112
+ 5087 18657
* 18658 18068
= 18659 1
+ 64 5399
+ 18661 18532
+ 5087 10845
+ 18663 1
+ 5087 10874
= 18664 18665
spec 12457 5399 12458
spec 18666 18532 18667
* 64 3945
* 18654 3945
+ 18669 18670
* 5087 18068
* 18657 18068
+ 18672 18673
= 18674 1
+ 18661 18670
+ 18663 18673
= 18677 18664
= 18673 1
+ 18515 18518
+ 18680 18519
+ 18537 18540
+ 18682 1
+ 18537 18571
= 18683 18684
spec 18629 18518 18630
spec 18685 18519 18686
* 18515 3945
* 17 3945
+ 18688 18689
* 18537 18068
* 112 18068
+ 18691 18692
= 18693 1
+ 18680 18689
+ 18682 18692
= 18696 18683
= 18692 1
+ 17935 8078
* 112 51
+ 18700 18536
= 18701 18586
spec 53 17 2428
refl 18699
law 18704
subst 18702 17935 17 18703 18705
* 112 456
+ 18700 478
= 18707 18708
* 127 8
* 127 5
+ 18711 11311
= 18710 18712
all 18713
spec 74 17 2428
spec 18714 51 18715
spec 18709 112 18716
subst 18698 18699 18519 18706 18717
refl 18695
law 18719
subst 18697 18689 18519 18718 18720
+ 1 18692
= 18693 18722
= 18691 1
* 18515 51
* 18515 112
+ 18725 18726
* 18537 51
* 18537 127
+ 18728 18729
= 18730 1
+ 18515 18726
+ 18537 18729
= 18733 18564
= 18729 1
* 8078 112
* 1 18736
* 18536 127
* 5 18738
= 18739 59
* 18536 1
* 112 11311
= 18741 18742
* 18711 1
* 127 59
= 18744 18745
all 18746
spec 86 17 2428
spec 18747 112 18748
spec 18743 112 18749
refl 18737
law 18751
subst 18740 18736 18517 18750 18752
* 18537 1
* 5 18741
= 18754 18755
spec 85 8078 5406
spec 18756 112 18757
subst 18735 18737 18518 18753 18758
refl 18732
law 18760
subst 18734 18726 18518 18759 18761
+ 1 18729
= 18730 18763
spec 53 18515 2428
refl 18727
law 18766
subst 18764 18725 18515 18765 18767
subst 18731 18732 18680 18762 18768
* 18537 456
+ 18728 18754
= 18770 18771
* 18624 8
* 18624 5
* 18624 1
+ 18774 18775
= 18773 18776
all 18777
spec 74 18515 2428
spec 18778 51 18779
spec 18772 112 18780
subst 18724 18727 18680 18769 18781
refl 18690
law 18783
subst 18723 18688 18680 18782 18784
subst 18694 18695 18681 18721 18785
* 18657 1
+ 18754 478
= 18787 18788
* 18625 1
+ 18775 59
= 18790 18791
all 18792
spec 80 18515 2428
spec 18793 17 18794
spec 18789 3945 18795
subst 18679 18690 18681 18786 18796
subst 18679 18681 18532 18687 18797
refl 18676
law 18799
subst 18678 18670 18532 18798 18800
+ 1 18673
= 18674 18802
= 18672 1
* 64 51
+ 18805 4343
* 5087 51
+ 18807 5088
= 18808 1
+ 64 4343
+ 5087 5088
= 18811 11550
refl 18810
law 18813
subst 18812 4343 5399 5408 18814
+ 1 5088
= 18808 18816
spec 53 64 2428
refl 18806
law 18819
subst 18817 18805 64 18818 18820
subst 18809 18810 18661 18815 18821
* 5087 456
+ 18807 5403
= 18823 18824
spec 12417 51 12418
spec 18825 112 18826
subst 18804 18806 18661 18822 18827
refl 18671
law 18829
subst 18803 18669 18661 18828 18830
subst 18675 18676 18662 18801 18831
* 18658 1
+ 5403 18787
= 18833 18834
spec 11532 18654 11533
spec 18835 3945 18836
subst 18660 18671 18662 18832 18837
subst 18660 18662 18534 18668 18838
* 18655 373
* 18658 335
= 18841 18833
= 335 1
spec 18307 51 18308
= 1 2498
= 2498 1
= 18093 193
add0 112
law 18848
refl 3754
law 18850
subst 18847 3753 112 18849 18851
addS 112 0
law 18853
subst 18846 3754 373 18852 18854
refl 2201
law 18856
subst 18845 2201 373 18855 18857
subst 18843 2201 3945 18844 18858
refl 18840
law 18860
subst 18842 373 3945 18859 18861
* 1 335
= 18527 18863
= 18526 1
+ 64 18515
+ 18866 17
+ 5087 18537
+ 18868 1
+ 5087 18564
= 18869 18870
spec 12457 18515 12458
spec 18871 17 18872
= 18526 3746
= 18525 1
* 1 18574
* 5 25
+ 5087 59
= 18877 18878
spec 73 5 17981
spec 18879 8078 18880
= 18525 59
= 18511 1
= 18511 42
= 11311 5409
spec 66 112 2428
spec 18885 17 18886
refl 668
law 18888
subst 18884 572 8078 18887 18889
subst 18883 11528 18574 18589 18890
refl 671
law 18892
subst 18882 668 18574 18891 18893
subst 18875 18876 18866 18881 18894
refl 672
law 18896
subst 18874 671 18866 18895 18897
subst 18865 18867 18655 18873 18898
refl 673
law 18900
subst 18864 672 18655 18899 18901
subst 18653 18840 18656 18862 18902
subst 18653 18656 18534 18839 18903
refl 674
law 18905
subst 18652 673 18534 18904 18906
subst 18530 18535 18524 18651 18907
subst 18529 674 18524 18908 18906
+ 18518 18574
+ 18515 18910
+ 5399 18911
+ 64 18912
+ 17 18913
+ 17 18536
+ 18540 18915
+ 18537 18916
+ 10845 18917
+ 5087 18918
+ 112 18919
= 18920 1
+ 17 18912
+ 64 18922
+ 112 18918
+ 5087 18924
= 18925 11550
= 18924 1
+ 17 18911
+ 5399 18928
+ 112 18917
+ 10845 18930
= 18931 10874
= 18930 1
+ 17 18910
+ 18515 18934
+ 112 18916
+ 18537 18936
= 18937 18564
= 18936 1
+ 18518 18575
+ 112 18915
+ 18540 18941
= 18942 18571
refl 18940
law 18944
subst 18943 18575 18520 18580 18945
+ 112 18571
+ 18540 113
= 18947 18948
spec 3832 18518 3833
spec 18949 18574 18950
subst 18939 18940 18521 18946 18951
refl 18935
law 18953
subst 18938 18934 18521 18952 18954
+ 112 18564
+ 18537 113
= 18956 18957
spec 3832 18515 3833
spec 18958 18910 18959
subst 18933 18935 18522 18955 18960
refl 18929
law 18962
subst 18932 18928 18522 18961 18963
+ 112 10874
+ 10845 113
= 18965 18966
spec 3832 5399 3833
spec 18967 18911 18968
subst 18927 18929 18523 18964 18969
refl 18923
law 18971
subst 18926 18922 18523 18970 18972
+ 112 11550
+ 5087 113
= 18974 18975
spec 3832 64 3833
spec 18976 18912 18977
subst 18921 18923 18524 18973 18978
= 18513 113
= 18512 1
+ 1 3927
+ 51 18982
* 18983 18574
+ 5 10809
+ 51 18985
* 18986 18915
= 18987 1
+ 5399 18680
+ 64 18989
+ 18574 18990
+ 10845 18682
+ 5087 18992
+ 18915 18993
= 18994 1
+ 18518 8078
+ 18515 18996
+ 5399 18997
+ 64 18998
+ 5 18999
+ 18540 18536
+ 18537 19001
+ 10845 19002
+ 5087 19003
+ 17 19004
= 19005 1
+ 5 18998
+ 64 19007
+ 17 19003
+ 5087 19009
= 19010 11550
= 19009 1
+ 5 18997
+ 5399 19013
+ 17 19002
+ 10845 19015
= 19016 10874
= 19015 1
+ 5 18996
+ 18515 19019
+ 17 19001
+ 18537 19021
= 19022 18564
+ 17 18571
+ 18540 25
= 19024 19025
spec 18162 18518 18163
spec 19026 8078 19027
refl 19020
law 19029
subst 19023 19019 18910 19028 19030
+ 17 18564
+ 18537 25
= 19032 19033
spec 18162 18515 18163
spec 19034 18996 19035
subst 19018 19020 18911 19031 19036
refl 19014
law 19038
subst 19017 19013 18911 19037 19039
+ 17 10874
+ 10845 25
= 19041 19042
spec 18162 5399 18163
spec 19043 18997 19044
subst 19012 19014 18912 19040 19045
refl 19008
law 19047
subst 19011 19007 18912 19046 19048
+ 17 11550
+ 5087 25
= 19050 19051
spec 18162 64 18163
spec 19052 18998 19053
subst 19006 19008 18913 19049 19054
+ 8078 18990
+ 5 19056
+ 18536 18993
+ 17 19058
= 19059 25
= 19058 1
+ 8078 18989
+ 64 19062
+ 18536 18992
+ 5087 19064
= 19065 11550
= 19064 1
+ 8078 18680
+ 5399 19068
+ 18536 18682
+ 10845 19070
= 19071 10874
= 19070 1
+ 8078 18518
+ 18515 19074
+ 18536 18540
+ 18537 19076
= 19077 18564
spec 18587 18518 18588
refl 19075
law 19080
subst 19078 19074 18996 19079 19081
+ 18536 18564
+ 18537 18585
= 19083 19084
+ 10811 8
+ 10811 1
+ 5 19087
= 19086 19088
all 19089
spec 34 8078 2428
spec 19090 18515 19091
spec 19085 18518 19092
subst 19073 19075 18997 19082 19093
refl 19069
law 19095
subst 19072 19068 18997 19094 19096
+ 18536 10874
+ 10845 18585
= 19098 19099
spec 19090 5399 19091
spec 19100 18680 19101
subst 19067 19069 18998 19097 19102
refl 19063
law 19104
subst 19066 19062 18998 19103 19105
+ 18536 11550
+ 5087 18585
= 19107 19108
spec 19090 64 19091
spec 19109 18989 19110
subst 19061 19063 18999 19106 19111
refl 19057
law 19113
subst 19060 19056 18999 19112 19114
+ 18915 1
+ 17 18585
= 19116 19117
spec 17841 8078 17842
spec 19118 18990 19119
subst 18995 19057 19000 19115 19120
subst 18995 19000 18913 19055 19121
* 51 18574
* 18982 18574
+ 19123 19124
* 51 18915
* 18985 18915
+ 19126 19127
= 19128 1
+ 18574 19124
+ 18915 19127
= 19131 19116
= 19127 1
+ 5399 18518
+ 18866 19134
+ 10845 18540
+ 18868 19136
= 19137 1
+ 18515 19134
+ 64 19139
+ 18537 19136
+ 5087 19141
= 19142 11550
+ 18537 10874
+ 10845 18564
= 19144 19145
+ 18624 1
+ 5 19147
= 18627 19148
all 19149
spec 34 18515 2428
spec 19150 5399 19151
spec 19146 18518 19152
refl 19140
law 19154
subst 19143 19139 18989 19153 19155
spec 18871 19134 18872
subst 19138 19140 18990 19156 19157
* 3927 18574
+ 18876 19159
* 5 18915
* 10809 18915
+ 19161 19162
= 19163 1
+ 18866 19159
+ 18868 19162
= 19166 18869
= 19162 1
* 3927 5
* 3927 8078
+ 19169 19170
* 10809 17
* 10809 18536
+ 19172 19173
= 19174 1
+ 5399 19170
+ 10845 19173
= 19177 10874
= 19173 1
* 112 8078
* 1 19180
* 127 18536
* 5 19182
= 19183 59
= 19182 1
* 572 112
* 12631 127
= 19187 5409
refl 19186
law 19189
subst 19188 572 8078 18887 19190
= 1 19187
* 12631 1
* 127 478
= 19193 19194
spec 11296 17 11297
spec 19195 112 19196
subst 19192 19186 19180 19197 19190
subst 19185 19186 18736 19191 19198
subst 19185 18736 18517 18750 19199
refl 19181
law 19201
subst 19184 19180 18517 19200 19202
* 10809 1
* 5 11311
= 19204 19205
spec 85 112 5406
spec 19206 8078 19207
subst 19179 19181 18518 19203 19208
refl 19176
law 19210
subst 19178 19170 18518 19209 19211
+ 1 19173
= 19174 19213
= 19172 1
* 1 148
* 5 146
= 19217 59
spec 18885 5 18886
refl 19216
law 19220
subst 19218 148 5398 19219 19221
spec 19206 5 19207
subst 19215 19216 5399 19222 19223
refl 19171
law 19225
subst 19214 19169 5399 19224 19226
subst 19175 19176 19134 19212 19227
* 10809 25
+ 19172 19204
= 19229 19230
* 8072 8
* 8072 5
* 8072 1
+ 19233 19234
= 19232 19235
all 19236
spec 74 3927 2428
spec 19237 5 19238
spec 19231 8078 19239
subst 19168 19171 19134 19228 19240
refl 19165
law 19242
subst 19167 19159 19134 19241 19243
+ 1 19162
= 19163 19245
refl 19160
law 19247
subst 19246 18876 18866 18881 19248
subst 19164 19165 19135 19244 19249
* 18985 1
+ 59 19204
= 19251 19252
spec 79 3927 18006
spec 19253 18574 19254
subst 19133 19160 19135 19250 19255
subst 19133 19135 18990 19158 19256
refl 19130
law 19258
subst 19132 19124 18990 19257 19259
+ 1 19127
= 19128 19261
= 19126 1
* 51 8078
+ 238 19264
* 51 18536
+ 2864 19266
= 19267 1
+ 5 19264
+ 17 19266
= 19270 25
spec 56 8078 2428
refl 19269
law 19273
subst 19271 19264 8078 19272 19274
+ 1 19266
= 19267 19276
refl 19265
law 19278
subst 19277 238 5 2870 19279
subst 19268 19269 18574 19275 19280
* 51 25
+ 2864 55
= 19282 19283
spec 3994 5 3995
spec 19284 8078 19285
subst 19263 19265 18574 19281 19286
refl 19125
law 19288
subst 19262 19123 18574 19287 19289
subst 19129 19130 18991 19260 19290
* 18986 1
+ 55 19251
= 19292 19293
spec 2887 18982 2888
spec 19294 18574 19295
subst 18988 19125 18991 19291 19296
subst 18988 18991 18913 19122 19297
* 18983 668
* 18986 18511
= 19300 19292
refl 19299
law 19302
subst 19301 668 18574 18891 19303
* 1 18511
= 18512 19305
= 883 1
+ 18982 51
+ 18985 51
= 19309 1
+ 51 3927
+ 1 19311
+ 5 456
= 19313 3861
spec 34 1 2428
spec 33 51 19315
spec 19314 3927 19316
+ 3927 51
+ 1 19318
+ 10809 51
+ 5 19320
= 19321 8
+ 10809 1
+ 1 10809
= 19323 19324
spec 15 3927 2428
spec 19325 51 19326
refl 19319
law 19328
subst 19322 19318 19311 19327 19329
+ 18985 1
+ 5 19323
= 19331 19332
spec 22 3927 17882
spec 19333 51 19334
subst 19310 19319 19312 19330 19335
subst 19310 19312 18983 19317 19336
s 18982
= 1 19309
+ 18982 0
s 19340
+ 18985 0
s 19342
= 19343 193
add0 18982
law 19345
refl 19341
law 19347
subst 19344 19340 18982 19346 19348
addS 18982 0
law 19350
subst 19310 19341 19338 19349 19351
refl 19308
law 19353
subst 19339 19308 19338 19352 19354
= 883 193
= 786 1
* 3945 1
* 18068 5
= 19359 1
+ 55 478
+ 238 18711
= 19362 1
+ 1 478
+ 5 18711
= 19365 8
spec 18885 1 18886
refl 19364
law 19368
subst 19366 478 3927 19367 19369
+ 1 18711
= 19362 19371
refl 19361
law 19373
subst 19372 55 1 11995 19374
subst 19363 19364 18982 19370 19375
* 18068 1
+ 55 11311
= 19377 19378
spec 2887 112 2888
spec 19379 1 19380
subst 19360 19361 18982 19376 19381
= 786 64
refl 527
law 19384
subst 19383 373 3945 18859 19385
subst 19357 19358 18982 19382 19386
refl 667
law 19388
subst 19356 527 18982 19387 19389
subst 19307 19338 19308 19355 19390
subst 19307 19308 18983 19337 19391
refl 669
law 19393
subst 19306 667 18983 19392 19394
subst 18981 19299 18984 19304 19395
subst 18981 18984 18913 19298 19396
refl 670
law 19398
subst 18980 669 18913 19397 19399
subst 18514 18914 18524 18979 19400
subst 18514 18524 674 18909 19401
gen 19402
gen 19403
gen 19404
gen 19405
mp 679 18510 19406
intro 19407
imp 646 17319
all 19409
imp 19410 89
all 19411
imp 19412 89
imp 204 19413
all 19414
spec 19414 1 2428
spec 92 1 2428
mp 92 19416 19417
intro 19418
imp 526 17319
all 19420
imp 19421 89
all 19422
imp 19423 89
imp 602 19424
imp 19414 19425
all 19426
imp 1230 657
all 19428
imp 19429 89
all 19430
imp 19431 89
imp 97 19432
ind 19414
* 6 112
s 19435
* 19436 1
* 259 0
s 19438
= 19437 19439
imp 19440 89
all 19441
imp 19442 89
imp 1230 19443
all 19444
spec 19430 0 2428
spec 181 1 2428
imp 97 186
imp 440 19448
imp 108 13493
imp 1731 19450
all 19451
spec 125 193 2428
spec 19452 0 19453
spec 19449 1 19454
mp 1230 19455 2428
mp 97 19456 6177
mp 180 19447 19457
intro 19458
dne 19459
intro 19460
gen 19461
mp 19445 19446 19462
intro 19463
intro 19464
mp 19433 19434 19465
spec 16565 5 16566
mp 102 19467 16568
mp 602 19468 2428
mp 204 2428 19469
* 16057 17
s 19471
= 17329 19472
imp 19473 89
all 19474
imp 19475 89
imp 7550 19476
all 19477
imp 19478 89
all 19479
imp 19480 89
* 607 5
= 19482 17520
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
all 19487
* 736 5
= 19489 17531
imp 19490 89
all 19491
imp 19492 89
imp 19493 89
all 19494
imp 19495 89
imp 7509 19496
imp 7341 19497
imp 16055 19498
imp 16048 19499
imp 15619 16105
imp 469 19501
all 19502
* 902 5
s 17556
= 19504 19505
imp 19506 89
all 19507
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
imp 602 19512
imp 6274 19513
imp 19503 19514
imp 16101 19515
all 19516
= 456 337
imp 19518 89
all 19519
imp 19520 89
= 59 298
imp 19522 89
all 19523
imp 19524 89
imp 587 19525
imp 469 19526
all 19527
* 934 5
* 15343 1
s 19530
= 19529 19531
imp 19532 89
all 19533
imp 19534 89
imp 19535 89
all 19536
imp 19537 89
imp 602 19538
imp 598 19539
imp 19528 19540
imp 19521 19541
all 19542
all 19543
spec 623 112 2428
spec 19544 17 19545
spec 19517 17 19546
spec 19500 5 19547
mp 583 19548 2428
mp 594 19549 2428
spec 92 17 2428
mp 7285 19550 19551
mp 955 19552 2428
= 7 296
imp 19554 89
all 19555
imp 19556 89
* 17661 17
s 19558
= 17693 19559
imp 19560 89
all 19561
imp 19562 89
imp 19557 19563
all 19564
imp 19565 89
all 19566
imp 19567 89
= 7 376
imp 19569 89
all 19570
imp 19571 89
* 16318 1
* 16349 17
s 19574
= 19573 19575
imp 19576 89
all 19577
imp 19578 89
imp 19572 19579
all 19580
imp 19581 89
all 19582
imp 19583 89
* 127 19559
+ 19585 17
* 17661 19586
s 19587
= 17693 19588
imp 19589 89
all 19590
imp 19591 89
imp 19557 19592
all 19593
* 17 17520
+ 19595 1
spec 19582 19596 2428
* 934 1
= 19598 5
imp 19599 89
all 19600
imp 19601 89
s 17766
* 17378 19603
* 112 19603
+ 19605 5
* 16057 19606
s 19607
= 1 19588
* 17661 1
s 19610
* 127 19611
+ 19612 1
* 17661 19613
s 19614
* 17663 19611
= 19615 19616
* 16349 1
s 19618
* 5 19619
+ 19620 1
* 16349 19621
s 19622
* 16349 5
s 19624
* 19625 19619
= 19623 19626
all 19627
spec 634 16057 2428
spec 19628 112 19629
spec 19617 5 19630
refl 19608
law 19632
subst 19609 19608 19604 19631 19633
imp 6507 89
* 17663 19559
= 17693 19636
imp 19637 89
all 19638
imp 19639 89
* 16349 234
s 19641
= 19598 19642
imp 19643 89
all 19644
imp 19645 89
* 19642 5
= 19598 19647
imp 19648 89
all 19649
imp 19650 89
imp 19646 19651
= 17613 17
imp 19653 89
all 19654
imp 19655 89
= 17613 69
imp 19657 89
all 19658
imp 19659 89
imp 19656 19660
all 19661
* 193 375
s 19663
spec 489 19664 2428
spec 19662 17378 19665
spec 19652 19603 19666
= 7 234
imp 19668 89
all 19669
imp 19670 89
= 19573 19642
imp 19672 89
all 19673
imp 19674 89
imp 17690 19675
spec 19676 1 2428
spec 209 127 17266
spec 492 1 2428
spec 491 127 19679
mp 19557 19680 2428
mp 6831 19678 19681
mp 19635 19682 2428
mp 19671 19677 19683
mp 17697 19667 19684
mp 19640 2428 19685
intro 19686
* 16349 112
s 19688
* 19642 19689
= 19573 19690
imp 19691 89
all 19692
imp 19693 89
subst 6213 1 127 2428 6215
* 376 298
s 19696
* 19697 1
= 19698 5
imp 19699 89
all 19700
imp 19701 89
* 19603 17378
= 1 19636
* 17663 1
* 1 17663
= 19705 19706
spec 66 17378 2428
spec 19707 19603 19708
refl 19604
law 19710
subst 19704 19604 19703 19709 19711
* 15313 1
= 19713 19559
imp 19714 89
all 19715
imp 19716 89
= 19698 19689
imp 19718 89
all 19719
imp 19720 89
* 19689 5
= 19698 19722
imp 19723 89
all 19724
imp 19725 89
imp 19721 19726
* 338 327
s 19728
* 19729 1
= 19730 17
imp 19731 89
all 19732
imp 19733 89
= 19730 69
imp 19735 89
all 19736
imp 19737 89
imp 19734 19738
all 19739
spec 489 15284 2428
spec 19740 19603 19741
spec 19727 17378 19742
* 15284 17
= 19744 19603
spec 19715 17 2428
mp 19745 19746 2428
intro 19747
mp 19717 19743 19748
subst 19702 19703 19604 19712 19749
subst 19694 127 1 19695 19750
mp 19640 2428 19751
intro 19752
mp 19635 19687 19753
intro 19754
dne 19755
subst 19602 19604 19608 19634 19756
intro 19757
gen 19758
mp 19594 19597 19759
intro 19760
mp 19584 2428 19761
intro 19762
gen 19763
mp 19485 2428 19764
intro 19765
dne 19766
mp 19568 2428 19767
intro 19768
gen 19769
mp 19488 19553 19770
intro 19771
dne 19772
mp 19481 2428 19773
intro 19774
gen 19775
mp 19412 19470 19776
intro 19777
dne 19778
intro 19779
intro 19780
gen 19781
mp 19427 19466 19782
mp 19415 19419 19783
intro 19784
intro 19785
gen 19786
gen 19787
mp 666 19408 19788
intro 19789
s 148
* 17 19791
+ 19792 5
* 112 19793
s 19794
= 19795 1
* 17 17
* 5 19797
* 1 19798
+ 2892 5087
+ 19799 19800
+ 51 19801
s 572
* 19803 19791
= 1 19804
= 19804 1
+ 51 5087
+ 51 2892
* 19807 19808
+ 51 8078
+ 51 5398
* 19810 19811
= 19812 1
+ 19799 5087
+ 19808 19814
* 5 18517
+ 19816 8078
+ 19811 19817
= 19818 1
+ 2892 19814
+ 51 19820
+ 5398 19817
+ 51 19822
= 19823 456
+ 19816 1
+ 5398 19825
+ 5398 1
+ 19816 19827
= 19826 19828
+ 10844 8
+ 10844 1
+ 5 19831
= 19830 19832
all 19833
spec 34 2892 2428
spec 19834 19799 19835
spec 19829 5087 19836
refl 19821
law 19838
subst 19824 19820 19801 19837 19839
+ 19811 1
+ 51 19827
= 19841 19842
spec 3863 2892 3864
spec 19843 19814 19844
subst 19819 19821 19802 19840 19845
* 51 19808
* 5087 19808
+ 19847 19848
* 51 19811
* 8078 19811
+ 19850 19851
= 19852 1
+ 19808 19848
+ 19811 19851
= 19855 19841
= 19851 1
+ 5087 19799
+ 8078 1
+ 1 8078
= 19859 19860
spec 15 5087 2428
spec 19861 19799 19862
* 5087 2892
+ 18807 19864
* 8078 51
* 8078 5398
+ 19866 19867
= 19868 1
+ 5087 19864
+ 8078 19867
= 19871 19859
= 19867 1
* 1 19797
* 5 19874
* 5 18516
* 17 19876
= 19877 1
* 64 19797
spec 5405 19797 5407
* 59 19797
* 69 18516
* 1 18516
= 19882 19883
refl 19881
law 19885
subst 19884 59 64 5413 19886
= 1 19882
spec 84 19797 11565
subst 19888 19881 19875 19889 19886
subst 19878 19881 19879 19887 19890
subst 19878 19879 19799 19880 19891
* 17 2892
* 5 19893
* 112 5398
* 17 19895
= 19896 70
= 19895 1
* 2892 17
* 5398 1
* 5 478
= 19900 19901
spec 85 17 5406
spec 19902 17 19903
* 70 17
* 148 112
= 19906 3927
spec 8132 1 8133
refl 19905
law 19909
subst 19907 70 2892 19908 19910
= 1 19906
spec 18747 1 18748
spec 8101 17 19913
subst 19912 19905 19893 19914 19910
subst 19898 19905 19899 19911 19915
subst 19898 19899 19874 19904 19916
refl 19894
law 19918
subst 19897 19893 19874 19917 19919
spec 8143 2892 8144
subst 19873 19894 19875 19920 19921
subst 19873 19875 19799 19892 19922
refl 19870
law 19924
subst 19872 19864 19799 19923 19925
+ 1 19867
= 19868 19927
spec 53 5087 2428
refl 19865
law 19930
subst 19928 18807 5087 19929 19931
subst 19869 19870 19858 19926 19932
* 8078 456
+ 19866 8141
= 19934 19935
* 18536 8
* 18536 5
+ 19938 18741
= 19937 19939
all 19940
spec 74 5087 2428
spec 19941 51 19942
spec 19936 2892 19943
subst 19857 19865 19858 19933 19944
subst 19857 19858 19814 19863 19945
refl 19854
law 19947
subst 19856 19848 19814 19946 19948
+ 1 19851
= 19852 19950
= 19850 1
* 51 2892
+ 3972 19953
* 51 5398
+ 3972 19955
= 19956 1
+ 51 19953
+ 51 19955
= 19959 456
spec 56 2892 2428
refl 19958
law 19962
subst 19960 19953 2892 19961 19963
+ 1 19955
= 19956 19965
refl 19954
law 19967
subst 19966 3972 51 3983 19968
subst 19957 19958 19808 19964 19969
spec 3990 2892 3996
subst 19952 19954 19808 19970 19971
refl 19849
law 19973
subst 19951 19847 19808 19972 19974
subst 19853 19854 19815 19949 19975
* 19810 1
+ 55 8141
= 19977 19978
spec 2887 5087 2888
spec 19979 19808 19980
subst 19813 19849 19815 19976 19981
subst 19813 19815 19802 19846 19982
* 19807 625
* 19810 19791
= 19985 19977
= 19791 1
+ 2892 51
+ 1 5398
= 19827 19989
spec 15 2892 2428
spec 19990 51 19991
s 2892
+ 5398 51
= 1 19994
= 19994 1
+ 2892 0
s 19997
+ 5398 0
s 19999
= 20000 193
add0 2892
law 20002
refl 19998
law 20004
subst 20001 19997 2892 20003 20005
addS 2892 0
law 20007
subst 19996 19998 19993 20006 20008
refl 19988
law 20010
subst 19995 19988 19993 20009 20011
= 19791 193
refl 625
law 20014
subst 20013 70 2892 19908 20015
subst 19987 19993 19988 20012 20016
subst 19987 19988 19808 19992 20017
refl 19984
law 20019
subst 19986 625 19808 20018 20020
* 1 19791
= 19804 20022
= 19803 1
+ 5087 51
spec 19861 51 19862
s 5087
+ 8078 51
= 1 20028
= 20028 1
+ 5087 0
s 20031
+ 8078 0
s 20033
= 20034 193
add0 5087
law 20036
refl 20032
law 20038
subst 20035 20031 5087 20037 20039
addS 5087 0
law 20041
subst 20030 20032 20027 20040 20042
refl 20025
law 20044
subst 20029 20025 20027 20043 20045
= 19803 193
refl 630
law 20048
subst 20047 69 5087 8134 20049
subst 20024 20027 20025 20046 20050
subst 20024 20025 19807 20026 20051
refl 631
law 20053
subst 20023 630 19807 20052 20054
subst 19806 19984 19809 20021 20055
subst 19806 19809 19802 19983 20056
subst 19805 631 19802 20057 20054
+ 19801 51
+ 5398 8078
+ 19816 20060
+ 20061 51
= 20062 1
+ 51 19800
+ 19799 20064
+ 19816 456
+ 51 19825
= 20066 20067
* 17 18539
+ 20069 8
+ 20069 1
+ 5 20071
= 20070 20072
all 20073
spec 34 19799 2428
spec 20074 51 20075
spec 20068 19800 20076
+ 19800 51
+ 19799 20078
+ 20060 51
+ 19816 20080
= 20081 19825
= 20080 1
+ 2892 19807
+ 5398 456
= 20085 19842
spec 19834 51 19835
spec 20086 5087 20087
+ 2892 20025
+ 5398 20028
= 20090 19827
refl 20089
law 20092
subst 20091 20025 19807 20026 20093
+ 20060 1
+ 5398 19859
= 20095 20096
+ 10844 5
+ 20098 1
= 20099 19830
all 20100
spec 23 2892 2428
spec 20101 5087 20102
spec 20097 51 20103
subst 20083 20089 20084 20094 20104
subst 20083 20084 20064 20088 20105
refl 20079
law 20107
subst 20082 20078 20064 20106 20108
+ 20061 1
+ 19816 20095
= 20110 20111
+ 20069 5
+ 20113 1
= 20114 20070
all 20115
spec 23 19799 2428
spec 20116 19800 20117
spec 20112 51 20118
subst 20063 20079 20065 20109 20119
subst 20063 20065 19802 20077 20120
s 19801
= 1 20062
+ 19801 0
s 20124
+ 20061 0
s 20126
= 20127 193
add0 19801
law 20129
refl 20125
law 20131
subst 20128 20124 19801 20130 20132
addS 19801 0
law 20134
subst 20063 20125 20122 20133 20135
refl 20059
law 20137
subst 20123 20059 20122 20136 20138
= 19795 193
= 19794 1
* 1 5087
+ 20142 5
+ 1 20143
* 17 20144
* 5 8078
+ 20146 17
+ 5 20147
* 112 20148
= 20149 1
* 17 20143
+ 70 20151
* 112 20147
+ 148 20153
= 20154 1
+ 2892 20151
+ 5398 20153
= 20157 19827
= 20153 1
* 17 20142
+ 20160 69
* 112 20146
+ 20162 572
= 20163 1
+ 19799 69
+ 19816 572
= 20166 19825
refl 20165
law 20168
subst 20167 69 5087 8134 20169
+ 1 572
= 20163 20171
= 20162 1
* 17 5087
* 1 20174
* 5 19180
= 20176 59
= 19180 1
* 5087 17
spec 8143 17 8144
* 69 17
= 19186 3927
refl 20181
law 20183
subst 20182 69 5087 8134 20184
= 1 19186
* 572 1
* 112 70
= 20187 20188
spec 18747 5 18748
spec 20189 17 20190
subst 20186 20181 20174 20191 20184
subst 20178 20181 20179 20185 20192
subst 20178 20179 19798 20180 20193
refl 20175
law 20195
subst 20177 20174 19798 20194 20196
* 2892 5087
spec 19902 5087 19903
* 70 5087
* 148 8078
= 20201 18515
refl 20200
law 20203
subst 20202 70 2892 19908 20204
= 1 20201
spec 8101 5087 19913
subst 20206 20200 20160 20207 20204
subst 20173 20200 20198 20205 20208
subst 20173 20198 20175 20199 20209
subst 20173 20175 19799 20197 20210
refl 20161
law 20212
subst 20172 20160 19799 20211 20213
subst 20164 20165 19814 20170 20214
+ 20146 1
* 112 20216
+ 20162 478
= 20217 20218
spec 18714 20142 18715
spec 20219 5 20220
subst 20159 20161 19814 20215 20221
refl 20156
law 20223
subst 20158 20151 19814 20222 20224
+ 1 20153
= 20154 20226
refl 20152
law 20228
subst 20227 70 2892 19908 20229
subst 20155 20156 19820 20225 20230
spec 18714 1 18715
spec 11976 20143 20232
subst 20150 20152 19820 20231 20233
subst 20150 19820 19801 19837 20234
= 19794 478
= 19793 1
+ 20143 1
+ 20147 5
= 20239 1
+ 20142 13
+ 20146 8
+ 5 20216
= 20242 20243
* 17 18536
+ 20245 8
+ 20245 1
+ 5 20247
= 20246 20248
all 20249
spec 34 20142 2428
spec 20250 1 20251
spec 20244 5 20252
+ 20142 8
+ 20146 18
= 20255 20216
refl 20254
law 20257
subst 20256 8 13 18120 20258
+ 20147 1
+ 20146 25
= 20260 20261
+ 20245 5
+ 20263 1
= 20264 20246
all 20265
spec 23 20142 2428
spec 20266 5 20267
spec 20262 1 20268
subst 20240 20254 20241 20259 20269
subst 20240 20241 20144 20253 20270
= 19793 13
= 19792 1
* 5 19808
* 17 19811
= 20275 1
+ 5 20142
spec 17292 20142 17293
* 5 2892
+ 7980 20279
* 17 5398
+ 17935 20281
= 20282 1
+ 5 20279
+ 17 20281
= 20285 25
= 20281 1
* 64 17
spec 5405 17 5407
* 59 17
* 69 112
= 20291 3927
refl 20290
law 20293
subst 20292 59 64 5413 20294
= 1 20291
spec 84 17 11565
subst 20296 20290 20279 20297 20294
subst 20287 20290 20288 20295 20298
subst 20287 20288 20142 20289 20299
refl 20284
law 20301
subst 20286 20279 20142 20300 20302
+ 1 20281
= 20282 20304
refl 20280
law 20306
subst 20305 7980 5 17953 20307
subst 20283 20284 20277 20303 20308
spec 17960 2892 17961
subst 20276 20280 20277 20309 20310
subst 20276 20277 20143 20278 20311
= 19792 70
refl 626
law 20314
subst 20313 625 19808 20018 20315
subst 20273 20274 20143 20312 20316
refl 627
law 20318
subst 20272 626 20143 20317 20319
subst 20237 20238 20144 20271 20320
refl 628
law 20322
subst 20236 627 20144 20321 20323
subst 20141 20145 19801 20235 20324
refl 629
law 20326
subst 20140 628 19801 20325 20327
subst 19796 20122 20059 20139 20328
subst 19796 20059 19802 20121 20329
subst 19796 19802 631 20058 20330
gen 20331
gen 20332
gen 20333
mp 635 19790 20334
intro 20335
* 14674 5
* 15284 1
s 20338
= 20337 20339
imp 20340 89
all 20341
imp 20342 89
imp 20343 89
all 20344
imp 20345 89
= 58 234
imp 20347 89
all 20348
spec 16054 193 2428
spec 460 1 2428
mp 460 20350 20351
imp 853 186
imp 15917 20353
spec 19452 17 19453
spec 20354 112 20355
+ 193 5
= 20357 17
spec 644 5 2428
+ 6 17
= 20360 1
+ 51 13
+ 168 5
= 1 20363
= 20363 1
+ 3743 5
= 20366 1
+ 51 18
= 20368 456
refl 3861
law 20370
subst 20369 8 13 18120 20371
+ 3743 1
+ 51 25
= 20373 20374
spec 3863 5 3864
spec 20375 1 20376
subst 20367 3861 20362 20372 20377
= 20363 13
= 168 1
+ 5 51
spec 17292 51 17293
= 1 3741
= 3741 1
s 7752
= 3752 193
refl 20385
law 20387
subst 20386 7752 5 7975 20388
addS 5 0
law 20390
subst 20384 20385 6 20389 20391
refl 20381
law 20393
subst 20383 20381 6 20392 20394
subst 20380 20381 2883 20382 20395
refl 7
law 20397
subst 20379 6 2883 20396 20398
subst 20365 3860 20362 20378 20399
subst 20364 7 20362 20400 20398
+ 456 5
spec 3863 1 3864
spec 3862 5 20403
= 20360 42
= 6 1
+ 1 51
spec 15 1 2428
spec 14 51 20408
= 1 20381
= 20381 1
+ 1 0
s 20412
= 20385 193
add0 1
law 20415
refl 20413
law 20417
subst 20414 20412 1 20416 20418
addS 1 0
law 20420
subst 20411 20413 193 20419 20421
refl 20407
law 20423
subst 20410 20407 193 20422 20424
subst 20406 20407 456 20409 20425
refl 20357
law 20427
subst 20405 193 456 20426 20428
subst 20361 20402 20362 20404 20429
subst 20361 20362 7 20401 20430
subst 20361 7 17 2428 20431
mp 20358 20359 20432
intro 20433
mp 646 20356 20434
mp 1770 20435 2428
mp 7509 20352 20436
* 16200 5
s 19713
= 20438 20439
imp 20440 89
all 20441
imp 20442 89
imp 20443 89
all 20444
imp 20445 89
* 14674 1
* 14673 14673
* 14673 20448
s 20449
= 20447 20450
imp 20451 89
all 20452
= 456 14673
imp 20454 89
all 20455
imp 20456 89
spec 570 603 2428
spec 8927 234 8928
mp 8917 20459 8930
mp 16101 20460 2428
mp 20457 20458 20461
* 296 298
s 20463
* 20464 5
s 19698
= 20465 20466
imp 20467 89
all 20468
imp 20469 89
imp 20470 89
all 20471
imp 20472 89
* 335 17
* 335 16199
* 20474 20475
+ 20476 5
* 16200 20477
= 20478 20439
imp 20479 89
all 20480
imp 20481 89
* 373 14673
* 12902 20483
+ 20484 1
spec 20471 20485 2428
* 14674 20485
* 15284 20484
s 20488
= 20487 20489
spec 20480 20484 2428
= 20478 1
* 14674 20484
+ 20493 20447
* 16200 20476
+ 20495 20438
= 20496 1
+ 20493 20450
* 16199 16199
* 16199 20499
s 20500
+ 20495 20501
= 20502 1
* 735 20484
s 20504
+ 20493 20505
* 15222 20476
s 20507
+ 20495 20508
= 20509 1
+ 14674 735
* 20511 20484
s 20512
+ 16200 15222
* 20514 20476
s 20515
* 1 20476
s 20517
= 20516 20518
= 1 15313
= 15313 1
+ 373 168
* 20522 375
s 20523
+ 335 373
* 20525 337
s 20526
= 20527 1
+ 14673 735
s 20529
= 1 20514
+ 16200 1
+ 16199 1
s 20533
= 20532 20534
spec 11 14673 2428
spec 20535 735 20536
refl 20511
law 20538
subst 20531 20511 20530 20537 20539
= 20527 193
* 20525 1
+ 789 527
= 20542 20543
+ 296 5
* 20545 1
+ 9057 59
= 20546 20547
all 20548
spec 80 373 2428
spec 20549 168 20550
spec 20544 375 20551
refl 20524
law 20553
subst 20541 20523 20529 20552 20554
subst 20528 20530 20511 20540 20555
s 8726
= 15313 20557
s 1455
= 1 20525
addS 373 17
law 20561
refl 20522
law 20563
subst 20560 20522 20559 20562 20564
= 296 193
+ 335 112
= 1 20567
refl 1455
law 20569
subst 20568 1455 127 2428 20570
refl 335
law 20572
subst 20566 127 1455 20571 20573
subst 18089 20559 20522 20565 20574
refl 15284
law 20576
subst 20558 335 20522 20575 20577
subst 20521 20524 20511 20556 20578
subst 20520 15284 20511 20579 20577
refl 20513
law 20581
subst 20519 20511 15284 20580 20582
+ 20493 20504
s 20584
+ 20495 20507
s 20586
= 20587 193
= 1 20515
* 20514 1
* 16200 1
* 15222 1
+ 20591 20592
= 20590 20593
+ 20464 5
* 20595 1
* 20464 1
+ 20597 59
= 20596 20598
all 20599
spec 80 14674 2428
spec 20600 735 20601
spec 20594 20484 20602
refl 20512
law 20604
subst 20589 20512 20584 20603 20605
refl 20585
law 20607
subst 20588 20584 20512 20606 20608
addS 20493 20504
law 20610
subst 20510 20585 20513 20609 20611
subst 20510 20513 20489 20583 20612
+ 20495 193
= 20502 20614
= 1 20507
= 20507 1
* 168 12902
* 375 20483
* 20618 20619
* 337 20475
* 1 20621
= 20622 20500
* 373 20474
= 1 20624
= 20624 1
* 373 273
* 335 14438
= 20628 789
refl 20627
law 20630
subst 20629 273 375 2428 20631
+ 20146 5398
+ 5087 20633
+ 5 20634
= 1 20628
= 20628 1
+ 5 5087
* 3945 20638
* 18068 18519
= 20640 1
+ 20638 20633
+ 18519 1
+ 17 19859
= 20643 20644
spec 17841 5087 17842
spec 20645 20633 20646
* 51 20638
* 112 20638
+ 20648 20649
* 51 18519
* 127 18519
+ 20651 20652
= 20653 1
+ 20638 20649
+ 18519 20652
= 20656 20643
= 20652 1
+ 5398 20146
+ 1 10844
= 19831 20660
spec 15 5398 2428
spec 20661 20146 20662
* 112 5087
+ 148 20664
* 127 8078
+ 146 20666
= 20667 1
+ 5398 20664
+ 10844 20666
= 20670 19831
= 20666 1
* 5 572
* 17 12631
= 20674 70
refl 20673
law 20676
subst 20675 572 8078 18887 20677
* 5398 17
* 10844 1
* 17 11311
= 20680 20681
spec 8102 112 8103
spec 20682 17 20683
* 148 17
* 146 112
= 20686 3927
refl 20685
law 20688
subst 20687 148 5398 19219 20689
= 1 20686
* 146 1
* 127 70
= 20692 20693
spec 11296 5 11297
spec 20694 17 20695
subst 20691 20685 20664 20696 20689
subst 20672 20685 20679 20690 20697
subst 20672 20679 20673 20684 20698
subst 20672 20673 20146 20678 20699
refl 20669
law 20701
subst 20671 20664 20146 20700 20702
+ 1 20666
= 20667 20704
refl 20665
law 20706
subst 20705 148 5398 19219 20707
subst 20668 20669 20659 20703 20708
* 127 25
+ 146 11311
= 20710 20711
* 234 8
+ 8106 11347
= 20713 20714
all 20715
spec 74 112 2428
spec 20716 5 20717
spec 20712 5087 20718
subst 20658 20665 20659 20709 20719
subst 20658 20659 20633 20663 20720
refl 20655
law 20722
subst 20657 20649 20633 20721 20723
+ 1 20652
= 20653 20725
= 20651 1
* 51 5087
+ 238 20728
+ 2864 19264
= 20730 1
+ 5 20728
+ 17 19264
= 20733 25
spec 56 5087 2428
refl 20732
law 20736
subst 20734 20728 5087 20735 20737
+ 1 19264
= 20730 20739
refl 20729
law 20741
subst 20740 238 5 2870 20742
subst 20731 20732 20638 20738 20743
spec 19284 5087 19285
subst 20727 20729 20638 20744 20745
refl 20650
law 20747
subst 20726 20648 20638 20746 20748
subst 20654 20655 20642 20724 20749
spec 19379 20638 19380
subst 20641 20650 20642 20750 20751
subst 20641 20642 20635 20647 20752
* 3945 273
* 18068 14438
= 20755 19377
= 14438 1
* 3743 5
* 3945 17
= 20759 1
+ 238 69
+ 2864 572
= 20762 1
+ 5 69
+ 17 572
= 20765 25
refl 20764
law 20767
subst 20766 69 5087 8134 20768
= 20762 20171
refl 20761
law 20771
subst 20770 238 5 2870 20772
subst 20763 20764 20638 20769 20773
= 19358 19361
spec 2887 17 2888
spec 20775 5 20776
subst 20760 20761 20638 20774 20777
= 14438 2892
refl 273
law 20780
subst 20779 168 3743 3767 20781
subst 20757 20758 20638 20778 20782
refl 20754
law 20784
subst 20756 273 20638 20783 20785
* 1 14438
= 20628 20787
subst 20788 373 3945 18859 20631
subst 20637 20754 20639 20786 20789
subst 20637 20639 20635 20753 20790
subst 20636 20627 20635 20791 20631
+ 5 5398
* 3743 20793
+ 17 10844
* 3945 20795
= 20796 1
+ 5087 20146
+ 20793 20798
+ 8078 20245
+ 20795 20800
= 20801 1
+ 5398 20798
+ 5 20803
+ 10844 20800
+ 17 20805
= 20806 25
= 20805 1
+ 5087 20659
+ 10844 20245
+ 8078 20810
= 20811 19859
refl 20809
law 20813
subst 20812 20659 20633 20663 20814
+ 10844 19859
+ 8078 19831
= 20816 20817
+ 10800 8
+ 10800 1
+ 5 20820
= 20819 20821
all 20822
spec 34 5398 2428
spec 20823 5087 20824
spec 20818 20146 20825
subst 20808 20809 20634 20815 20826
refl 20804
law 20828
subst 20807 20803 20634 20827 20829
+ 20795 1
+ 17 19831
= 20831 20832
spec 17841 5398 17842
spec 20833 20798 20834
subst 20802 20804 20635 20830 20835
* 51 20793
* 17 20793
+ 20837 20838
* 51 20795
* 112 20795
+ 20840 20841
= 20842 1
+ 20793 20838
+ 20795 20841
= 20845 20831
= 20841 1
+ 69 20281
* 112 10844
+ 572 20849
= 20850 1
+ 5087 20281
+ 8078 20849
= 20853 19859
= 20849 1
* 5087 112
spec 8143 112 8144
* 572 127
= 20858 5409
refl 20291
law 20860
subst 20859 69 5087 8134 20861
= 1 20858
spec 20189 112 20190
subst 20863 20291 20281 20864 20861
subst 20855 20291 20856 20862 20865
subst 20855 20856 20146 20857 20866
refl 20852
law 20868
subst 20854 20281 20146 20867 20869
+ 1 20849
= 20850 20871
refl 20848
law 20873
subst 20872 69 5087 8134 20874
subst 20851 20852 20798 20870 20875
* 112 25
+ 572 478
= 20877 20878
spec 18714 5 18715
spec 20879 5398 20880
subst 20847 20848 20798 20876 20881
refl 20844
law 20883
subst 20846 20838 20798 20882 20884
+ 1 20841
= 20842 20886
= 20840 1
+ 238 19955
* 51 10844
+ 2864 20890
= 20891 1
+ 5 19955
+ 17 20890
= 20894 25
spec 56 5398 2428
refl 20893
law 20897
subst 20895 19955 5398 20896 20898
+ 1 20890
= 20891 20900
refl 20889
law 20902
subst 20901 238 5 2870 20903
subst 20892 20893 20793 20899 20904
spec 19284 5398 19285
subst 20888 20889 20793 20905 20906
refl 20839
law 20908
subst 20887 20837 20793 20907 20909
subst 20843 20844 20799 20885 20910
spec 20775 20793 20776
subst 20797 20839 20799 20911 20912
subst 20797 20799 20635 20836 20913
* 3743 12902
* 3945 20474
= 20916 19358
= 20474 1
* 3945 5
* 18068 17
= 20920 1
+ 238 148
+ 2864 146
= 20923 1
+ 5 148
+ 17 146
= 20926 25
refl 20925
law 20928
subst 20927 148 5398 19219 20929
+ 1 146
= 20923 20931
refl 20922
law 20933
subst 20932 238 5 2870 20934
subst 20924 20925 20793 20930 20935
spec 19379 5 19380
subst 20921 20922 20793 20936 20937
= 20474 2892
refl 12902
law 20940
subst 20939 373 3945 18859 20941
subst 20918 20919 20793 20938 20942
refl 20915
law 20944
subst 20917 12902 20793 20943 20945
* 1 20474
= 20624 20947
refl 20618
law 20949
subst 20948 168 3743 3767 20950
subst 20626 20915 20794 20946 20951
subst 20626 20794 20635 20914 20952
subst 20626 20635 20627 20792 20953
subst 20626 20627 14673 20632 20954
subst 20625 20618 14673 20955 20950
* 16199 1
= 20957 20500
= 1 20621
= 20621 1
* 375 373
* 20961 14673
* 337 335
* 20963 16199
* 1 16199
= 20964 20965
spec 8740 373 8741
refl 20962
law 20968
subst 20966 20961 14673 20967 20969
= 1 20964
* 20963 1
* 337 789
= 20972 20973
spec 8771 373 8772
spec 20974 14673 20975
subst 20971 20962 20619 20976 20969
subst 20960 20962 20448 20970 20977
refl 20619
law 20979
subst 20959 20619 20448 20978 20980
refl 20449
law 20982
subst 20958 20448 20619 20981 20983
subst 20623 14673 20618 20956 20984
* 20474 1
* 15222 20986
* 20624 8059
= 20987 20988
* 15268 59
* 786 11829
= 20990 20991
all 20992
* 10179 59
* 1376 70
= 20994 20995
all 20996
all 20997
spec 578 168 2428
spec 20998 375 20999
spec 20993 12902 21000
spec 20989 20483 21001
subst 20617 20620 20449 20985 21002
refl 20504
law 21004
subst 20616 20504 20449 21003 21005
refl 20498
law 21007
subst 20615 20449 20504 21006 21008
subst 20503 20506 20489 20613 21009
+ 20495 1
= 20496 21011
refl 20494
law 21013
subst 21012 20447 20450 2428 21014
subst 20497 20498 20489 21010 21015
+ 20476 1
* 16200 21017
+ 20495 20591
= 21018 21019
* 20464 8
+ 20465 20597
= 21021 21022
all 21023
spec 74 14674 2428
spec 21024 20484 21025
spec 21020 1 21026
subst 20492 20494 20489 21016 21027
mp 20490 20491 21028
intro 21029
mp 20482 20486 21030
intro 21031
mp 20473 2428 21032
intro 21033
gen 21034
mp 20453 20462 21035
intro 21036
dne 21037
mp 20446 2428 21038
intro 21039
gen 21040
mp 20349 20437 21041
intro 21042
dne 21043
mp 20346 2428 21044
intro 21045
gen 21046
mp 601 2428 21047
intro 21048
dne 21049
intro 21050
intro 21051
intro 21052
intro 21053
gen 21054
gen 21055
gen 21056
gen 21057
mp 624 20336 21058
intro 21059
* 12631 69
= 21061 1
* 112 83
* 112 69
* 127 21064
= 21065 1
* 112 5404
* 146 148
= 1 21068
spec 20694 70 20695
refl 574
law 21071
subst 21069 574 21067 21070 21072
= 21065 11311
= 21064 1
* 17 148
= 1 21076
= 21076 1
= 21076 70
refl 5404
law 21080
subst 21079 70 2892 19908 21081
subst 21078 20279 20142 20300 21082
subst 21077 5404 20142 21083 21081
* 17 64
= 20664 1
* 1 69
= 20673 59
refl 21087
law 21089
subst 21088 69 5087 8134 21090
* 2892 5
spec 19902 5 19903
* 70 5
= 20685 2892
refl 21094
law 21096
subst 21095 70 2892 19908 21097
= 1 20685
spec 8101 5 19913
subst 21099 21094 21085 21100 21097
subst 21086 21094 21092 21098 21101
subst 21086 21092 21087 21093 21102
subst 21086 21087 20142 21091 21103
= 21064 478
refl 83
law 21106
subst 21105 59 64 5413 21107
subst 21075 21085 20142 21104 21108
subst 21075 20142 5404 21084 21109
refl 21063
law 21111
subst 21074 83 5404 21110 21112
subst 21066 21067 574 21073 21113
spec 19195 59 19196
subst 21062 21063 574 21114 21115
gen 21116
gen 21117
gen 21118
gen 21119
mp 579 21060 21120
intro 21121
spec 561 1 2428
mp 469 21123 2428
* 17 19797
s 21125
= 1403 21126
imp 21127 89
all 21128
imp 21129 89
s 59
* 6 21131
= 21132 565
spec 21128 21131 2428
s 64
* 193 21135
* 1 1
* 1 21137
s 21138
= 21136 21139
subst 2438 5 193 2428 2841
* 6 5
s 21142
* 14910 21143
= 21144 1
+ 21137 21138
+ 21137 21146
+ 21137 21147
+ 1 21148
+ 1 21149
+ 1 21150
+ 51 21151
+ 51 21152
* 193 193
* 193 21154
s 21155
* 6 6
* 6 21157
s 21158
= 1 21159
= 21159 1
+ 21152 51
+ 563 564
+ 563 21163
+ 563 21164
+ 5 21165
+ 5 21166
+ 5 21167
+ 51 21168
+ 21169 51
= 21170 1
+ 21151 51
+ 51 21172
+ 21168 51
+ 51 21174
= 21175 456
= 21174 1
+ 51 21150
+ 1 21178
spec 19314 21150 19316
+ 21150 51
+ 1 21181
+ 21167 51
+ 5 21183
= 21184 8
= 21183 1
+ 51 21149
+ 1 21187
spec 19314 21149 19316
+ 21149 51
+ 1 21190
+ 21166 51
+ 5 21192
= 21193 8
= 21192 1
+ 51 21148
+ 1 21196
spec 19314 21148 19316
+ 21148 51
+ 1 21199
+ 21165 51
+ 5 21201
= 21202 8
= 21201 1
+ 51 21147
+ 21137 21205
+ 563 456
+ 563 1
+ 51 21208
= 21207 21209
+ 19797 8
+ 19797 1
+ 5 21212
= 21211 21213
all 21214
spec 34 21137 2428
spec 21215 51 21216
spec 21210 21147 21217
+ 21147 51
+ 21137 21219
+ 21164 51
+ 563 21221
= 21222 21208
= 21221 1
+ 51 21146
+ 21137 21225
spec 21210 21146 21217
+ 21146 51
+ 21137 21228
+ 21163 51
+ 563 21230
= 21231 21208
= 21230 1
+ 51 21138
+ 21137 21234
spec 21210 21138 21217
+ 21138 51
+ 21137 21237
+ 564 51
+ 563 21239
= 21240 21208
+ 564 1
+ 1 564
= 21242 21243
spec 15 21138 2428
spec 21244 51 21245
refl 21238
law 21247
subst 21241 21237 21234 21246 21248
+ 21163 1
+ 563 21242
= 21250 21251
+ 19797 5
+ 21253 1
= 21254 21211
all 21255
spec 23 21137 2428
spec 21256 21138 21257
spec 21252 51 21258
subst 21233 21238 21235 21249 21259
subst 21233 21235 21225 21236 21260
refl 21229
law 21262
subst 21232 21228 21225 21261 21263
+ 21164 1
+ 563 21250
= 21265 21266
spec 21256 21146 21257
spec 21267 51 21268
subst 21224 21229 21226 21264 21269
subst 21224 21226 21205 21227 21270
refl 21220
law 21272
subst 21223 21219 21205 21271 21273
+ 21165 1
+ 563 21265
= 21275 21276
spec 21256 21147 21257
spec 21277 51 21278
subst 21204 21220 21206 21274 21279
subst 21204 21206 21196 21218 21280
refl 21200
law 21282
subst 21203 21199 21196 21281 21283
+ 21166 1
+ 5 21275
= 21285 21286
spec 22 21148 17882
spec 21287 51 21288
subst 21195 21200 21197 21284 21289
subst 21195 21197 21187 21198 21290
refl 21191
law 21292
subst 21194 21190 21187 21291 21293
+ 21167 1
+ 5 21285
= 21295 21296
spec 22 21149 17882
spec 21297 51 21298
subst 21186 21191 21188 21294 21299
subst 21186 21188 21178 21189 21300
refl 21182
law 21302
subst 21185 21181 21178 21301 21303
+ 21168 1
+ 5 21295
= 21305 21306
spec 22 21150 17882
spec 21307 51 21308
subst 21177 21182 21179 21304 21309
subst 21177 21179 21152 21180 21310
refl 21173
law 21312
subst 21176 21172 21152 21311 21313
+ 21169 1
+ 51 21305
= 21315 21316
spec 3863 21151 3864
spec 21317 51 21318
subst 21171 21173 21153 21314 21319
s 21152
= 1 21170
+ 21152 0
s 21323
+ 21169 0
s 21325
= 21326 193
add0 21152
law 21328
refl 21324
law 21330
subst 21327 21323 21152 21329 21331
addS 21152 0
law 21333
subst 21171 21324 21321 21332 21334
refl 21162
law 21336
subst 21322 21162 21321 21335 21337
= 21159 193
= 21158 1
+ 1 21137
+ 1 21341
+ 51 21342
* 456 21343
+ 5 563
+ 5 21345
+ 51 21346
* 2883 21347
= 21348 1
+ 1 21147
+ 21343 21350
+ 5 21164
+ 21347 21352
= 21353 1
+ 21342 21350
+ 51 21355
+ 21346 21352
+ 51 21357
= 21358 456
= 21357 1
+ 21341 21350
+ 1 21361
+ 21345 21352
+ 5 21363
= 21364 8
= 21363 1
+ 21137 21350
+ 1 21367
+ 563 21352
+ 5 21369
= 21370 8
+ 563 8
+ 5 21208
= 21372 21373
spec 21215 1 21216
spec 21374 21147 21375
refl 21368
law 21377
subst 21371 21367 21149 21376 21378
+ 21345 1
= 21380 21373
spec 22 21137 17882
spec 21381 21350 21382
subst 21366 21368 21150 21379 21383
refl 21362
law 21385
subst 21365 21361 21150 21384 21386
+ 21346 1
+ 5 21380
= 21388 21389
spec 22 21341 17882
spec 21390 21350 21391
subst 21360 21362 21151 21387 21392
refl 21356
law 21394
subst 21359 21355 21151 21393 21395
+ 21347 1
+ 51 21388
= 21397 21398
spec 3863 21342 3864
spec 21399 21350 21400
subst 21354 21356 21152 21396 21401
* 51 21343
* 1 21343
+ 21403 21404
* 51 21347
* 5 21347
+ 21406 21407
= 21408 1
+ 21343 21404
+ 21347 21407
= 21411 21397
= 21407 1
* 1 21342
+ 52 21414
* 5 21346
+ 7980 21416
= 21417 1
+ 1 21414
+ 5 21416
= 21420 8
= 21416 1
* 1 21341
+ 21137 21423
* 5 21345
+ 563 21425
= 21426 21208
* 5 8
+ 563 59
= 21428 21429
spec 73 1 17981
spec 21430 21137 21431
refl 21424
law 21433
subst 21427 21423 21146 21432 21434
spec 21430 21341 21431
subst 21422 21424 21147 21435 21436
refl 21419
law 21438
subst 21421 21414 21147 21437 21439
+ 1 21416
= 21417 21441
refl 21415
law 21443
subst 21442 52 1 7983 21444
subst 21418 21419 21350 21440 21445
spec 17995 21342 17996
subst 21413 21415 21350 21446 21447
refl 21410
law 21449
subst 21412 21404 21350 21448 21450
+ 1 21407
= 21408 21452
= 21406 1
* 51 21342
+ 3972 21455
* 51 21346
+ 3972 21457
= 21458 1
+ 51 21455
+ 51 21457
= 21461 456
= 21457 1
* 51 21341
+ 55 21464
* 51 21345
+ 238 21466
= 21467 1
+ 1 21464
+ 5 21466
= 21470 8
= 21466 1
* 51 21137
+ 55 21473
* 51 563
+ 238 21475
= 21476 1
+ 1 21473
+ 5 21475
= 21479 8
spec 56 21137 2428
refl 21478
law 21482
subst 21480 21473 21137 21481 21483
+ 1 21475
= 21476 21485
refl 21474
law 21487
subst 21486 55 1 11995 21488
subst 21477 21478 21341 21484 21489
spec 3994 1 3995
spec 3993 21137 21491
subst 21472 21474 21341 21490 21492
refl 21469
law 21494
subst 21471 21464 21341 21493 21495
+ 1 21466
= 21467 21497
refl 21465
law 21499
subst 21498 55 1 11995 21500
subst 21468 21469 21342 21496 21501
spec 3993 21341 21491
subst 21463 21465 21342 21502 21503
refl 21460
law 21505
subst 21462 21455 21342 21504 21506
+ 1 21457
= 21458 21508
refl 21456
law 21510
subst 21509 3972 51 3983 21511
subst 21459 21460 21343 21507 21512
spec 3990 21342 3996
subst 21454 21456 21343 21513 21514
refl 21405
law 21516
subst 21453 21403 21343 21515 21517
subst 21409 21410 21351 21451 21518
spec 2887 1 2888
spec 2886 21343 21520
subst 21349 21405 21351 21519 21521
subst 21349 21351 21152 21402 21522
* 456 21154
* 2883 21157
= 21525 2884
= 21157 1
* 456 456
* 2883 2883
= 21529 1
+ 456 21341
spec 3862 21341 20403
* 1 456
+ 3988 21533
* 51 2883
* 5 2883
+ 21535 21536
= 21537 1
+ 456 21533
+ 2883 21536
= 21540 3860
= 21536 1
+ 52 21137
+ 7980 563
+ 1 563
= 21544 21545
refl 21543
law 21547
subst 21546 52 1 7983 21548
spec 17995 1 17996
subst 21542 21543 21341 21549 21550
refl 21539
law 21552
subst 21541 21533 21341 21551 21553
+ 1 21536
= 21537 21555
= 21535 1
+ 3972 238
= 21558 1
+ 51 55
+ 51 238
= 21561 456
refl 21560
law 21563
subst 21562 55 1 11995 21564
+ 1 238
= 21558 21566
refl 3989
law 21568
subst 21567 3972 51 3983 21569
subst 21559 21560 456 21565 21570
spec 3990 1 3996
subst 21557 3989 456 21571 21572
refl 21534
law 21574
subst 21556 3988 456 21573 21575
subst 21538 21539 21531 21554 21576
spec 2886 456 21520
subst 21530 21534 21531 21577 21578
subst 21530 21531 21343 21532 21579
* 456 193
* 2883 6
= 21582 2884
refl 21581
law 21584
subst 21583 193 456 20426 21585
* 1 6
= 21157 21587
refl 21154
law 21589
subst 21588 193 456 20426 21590
subst 21527 21581 21528 21586 21591
subst 21527 21528 21343 21580 21592
refl 21524
law 21594
subst 21526 21154 21343 21593 21595
* 1 21157
= 21158 21597
refl 21155
law 21599
subst 21598 193 456 20426 21600
subst 21340 21524 21344 21596 21601
subst 21340 21344 21152 21523 21602
refl 21156
law 21604
subst 21339 21155 21152 21603 21605
subst 21161 21321 21162 21338 21606
subst 21161 21162 21153 21320 21607
subst 21160 21156 21153 21608 21605
+ 51 456
+ 51 21341
* 21610 21611
+ 51 2883
+ 51 21345
* 21613 21614
= 21615 1
+ 1 21350
+ 51 21617
+ 21611 21618
+ 5 21352
+ 51 21620
+ 21614 21621
= 21622 1
+ 21341 21618
+ 51 21624
+ 21345 21621
+ 51 21626
= 21627 456
= 21626 1
+ 21137 21618
+ 1 21630
+ 563 21621
+ 5 21632
= 21633 8
= 21632 1
+ 21137 21617
+ 51 21636
+ 563 21620
+ 51 21638
= 21639 456
= 21638 1
spec 21374 21350 21375
subst 21641 21368 21150 21379 21642
refl 21637
law 21644
subst 21640 21636 21150 21643 21645
spec 21210 21617 21217
subst 21635 21637 21178 21646 21647
refl 21631
law 21649
subst 21634 21630 21178 21648 21650
spec 21381 21618 21382
subst 21629 21631 21179 21651 21652
subst 21629 21179 21152 21180 21653
refl 21625
law 21655
subst 21628 21624 21152 21654 21656
+ 21614 1
+ 51 21380
= 21658 21659
spec 3863 21341 3864
spec 21660 21618 21661
subst 21623 21625 21153 21657 21662
* 51 21611
* 456 21611
+ 21664 21665
* 51 21614
* 2883 21614
+ 21667 21668
= 21669 1
+ 21611 21665
+ 21614 21668
= 21672 21658
= 21668 1
+ 1 21146
+ 21611 21675
+ 5 21163
+ 21614 21677
= 21678 1
+ 21341 21675
+ 51 21680
+ 21345 21677
+ 51 21682
= 21683 456
= 21682 1
+ 21137 21675
+ 1 21686
+ 563 21677
+ 5 21688
= 21689 8
spec 21374 21146 21375
refl 21687
law 21692
subst 21690 21686 21350 21691 21693
spec 21381 21675 21382
subst 21685 21687 21617 21694 21695
refl 21681
law 21697
subst 21684 21680 21617 21696 21698
spec 21660 21675 21661
subst 21679 21681 21618 21699 21700
* 1 21611
+ 21664 21702
* 5 21614
+ 21667 21704
= 21705 1
+ 21611 21702
+ 21614 21704
= 21708 21658
= 21704 1
+ 52 21423
+ 7980 21425
= 21712 1
+ 1 21423
+ 5 21425
= 21715 8
refl 21714
law 21717
subst 21716 21423 21146 21432 21718
+ 1 21425
= 21712 21720
refl 21711
law 21722
subst 21721 52 1 7983 21723
subst 21713 21714 21675 21719 21724
spec 17995 21341 17996
subst 21710 21711 21675 21725 21726
refl 21707
law 21728
subst 21709 21702 21675 21727 21729
+ 1 21704
= 21705 21731
= 21667 1
+ 3972 21464
+ 3972 21466
= 21735 1
+ 51 21464
+ 51 21466
= 21738 456
refl 21737
law 21740
subst 21739 21464 21341 21493 21741
= 21735 21497
refl 21734
law 21744
subst 21743 3972 51 3983 21745
subst 21736 21737 21611 21742 21746
spec 3990 21341 3996
subst 21733 21734 21611 21747 21748
refl 21703
law 21750
subst 21732 21664 21611 21749 21751
subst 21706 21707 21676 21730 21752
spec 2886 21611 21520
subst 21674 21703 21676 21753 21754
subst 21674 21676 21618 21701 21755
refl 21671
law 21757
subst 21673 21665 21618 21756 21758
+ 1 21668
= 21669 21760
refl 21666
law 21762
subst 21761 21664 21611 21749 21763
subst 21670 21671 21619 21759 21764
* 21613 1
+ 55 2884
= 21766 21767
spec 2887 456 2888
spec 21768 21611 21769
subst 21616 21666 21619 21765 21770
subst 21616 21619 21153 21663 21771
* 193 1
s 21773
* 21610 21774
* 21613 21143
= 21776 21766
= 21143 1
+ 21341 51
+ 21345 51
= 21780 1
+ 51 21137
+ 1 21782
spec 19314 21137 19316
+ 21137 51
+ 1 21785
+ 563 51
+ 5 21787
= 21788 8
= 21208 21545
spec 15 21137 2428
spec 21790 51 21791
refl 21786
law 21793
subst 21789 21785 21782 21792 21794
spec 21381 51 21382
subst 21781 21786 21783 21795 21796
subst 21781 21783 21611 21784 21797
s 21341
= 1 21780
+ 21341 0
s 21801
+ 21345 0
s 21803
= 21804 193
add0 21341
law 21806
refl 21802
law 21808
subst 21805 21801 21341 21807 21809
addS 21341 0
law 21811
subst 21781 21802 21799 21810 21812
refl 21779
law 21814
subst 21800 21779 21799 21813 21815
= 21143 193
= 21142 1
* 456 1
* 2883 5
= 21820 1
+ 55 21137
+ 238 563
= 21823 21545
refl 21822
law 21825
subst 21824 55 1 11995 21826
spec 2886 1 21520
subst 21821 21822 21341 21827 21828
= 21142 64
refl 21773
law 21831
subst 21830 193 456 20426 21832
subst 21818 21819 21341 21829 21833
refl 21774
law 21835
subst 21817 21773 21341 21834 21836
subst 21778 21799 21779 21816 21837
subst 21778 21779 21611 21798 21838
refl 21775
law 21840
subst 21777 21774 21611 21839 21841
* 1 21143
= 21144 21843
s 193
= 14910 1
+ 456 51
+ 2883 51
= 21848 1
+ 51 20407
+ 51 20381
= 21851 456
refl 21850
law 21853
subst 21852 20407 456 20409 21854
spec 3862 51 20403
subst 21849 21850 21610 21855 21856
s 456
= 1 21848
+ 456 0
s 21860
+ 2883 0
s 21862
= 21863 193
add0 456
law 21865
refl 21861
law 21867
subst 21864 21860 456 21866 21868
addS 456 0
law 21870
subst 21849 21861 21858 21869 21871
refl 21847
law 21873
subst 21859 21847 21858 21872 21874
= 14910 193
refl 21845
law 21877
subst 21876 193 456 20426 21878
subst 21846 21858 21847 21875 21879
subst 21846 21847 21610 21857 21880
* 21845 21774
refl 21882
law 21883
subst 21844 21845 21610 21881 21884
subst 21145 21775 21612 21842 21885
subst 21145 21612 21153 21772 21886
subst 21145 21153 21156 21609 21887
subst 21140 193 5 21141 21888
mp 21133 21134 21889
intro 21890
mp 21130 2428 21891
intro 21892
gen 21893
mp 196 21124 21894
intro 21895
dne 21896
intro 21897
gen 21898
mp 571 21122 21899
intro 21900
spec 8014 1 8015
mp 469 21902 2428
mp 6171 21903 6216
intro 21904
mp 192 6228 21905
intro 21906
gen 21907
mp 562 21901 21908
intro 21909
imp 549 89
all 21911
= 16586 17
imp 21913 89
all 21914
imp 21915 89
imp 21916 89
imp 834 21917
imp 21918 89
imp 21919 89
all 21920
imp 21921 89
* 193 5
spec 539 21923 2428
spec 21922 17 21924
imp 842 89
all 21926
imp 21927 89
spec 21926 1 2428
imp 16593 842
* 604 1
+ 21931 5
= 21932 375
imp 21933 89
all 21934
imp 21935 89
imp 21936 89
imp 14403 21937
imp 21938 89
imp 21939 14412
all 21940
= 542 337
imp 21942 89
all 21943
imp 21944 89
imp 21945 89
imp 263 21946
imp 21947 89
= 337 265
imp 21949 89
all 21950
imp 21951 89
imp 21952 89
imp 263 21953
imp 21954 89
imp 21948 21955
all 21956
all 21957
spec 553 112 2428
spec 21958 17 21959
spec 21941 5 21960
spec 21930 1 21961
mp 549 21962 2428
mp 272 21929 21963
intro 21964
mp 21928 2428 21965
intro 21966
gen 21967
mp 21912 21925 21968
intro 21969
dne 21970
gen 21971
gen 21972
gen 21973
mp 560 21910 21974
intro 21975
mp 548 2428 16732
intro 21977
dne 21978
mp 263 2428 21979
mp 546 2428 2428
intro 21981
intro 21982
mp 548 2428 21983
intro 21984
dne 21985
spec 687 1 2428
= 1 16745
subst 21988 542 127 2428 16753
subst 12865 542 265 16754 21989
mp 266 21987 21990
intro 21991
mp 689 2428 21992
intro 21993
gen 21994
mp 545 21986 21995
intro 21996
dne 21997
mp 269 21980 21998
intro 21999
intro 22000
gen 22001
gen 22002
gen 22003
gen 22004
mp 554 21976 22005
intro 22006
= 528 168
imp 22008 89
all 22009
imp 22010 89
imp 22011 89
imp 526 22012
imp 22013 89
imp 22014 89
all 22015
imp 22016 89
imp 538 22017
all 22018
= 7 168
imp 22020 89
all 22021
imp 22022 89
+ 1403 5
= 22024 0
imp 22025 89
all 22026
imp 22027 89
imp 22028 89
imp 22023 22029
imp 22030 89
imp 22031 89
all 22032
imp 22033 89
ind 538
+ 58 0
= 22036 0
imp 22037 89
all 22038
imp 22039 89
imp 22040 89
imp 460 22041
imp 22042 89
spec 22032 0 2428
mp 460 2428 20351
* 193 0
+ 22046 0
= 22047 0
spec 22038 0 2428
* 6 0
+ 22050 0
= 22051 1
mul0 193
law 22053
add0 22046
law 22055
subst 22052 22046 0 22054 22056
mp 22048 22049 22057
intro 22058
mp 22040 22045 22059
intro 22060
mp 22043 22044 22061
intro 22062
mp 22034 22035 22063
+ 789 5
= 22065 373
imp 22066 89
all 22067
imp 22068 89
imp 22069 89
imp 7550 22070
imp 22071 89
imp 22072 89
all 22073
imp 22074 89
mp 532 2428 2428
intro 22076
intro 22077
mp 534 2428 22078
intro 22079
dne 22080
+ 9057 5
= 22082 335
imp 22083 89
all 22084
imp 22085 89
imp 22086 89
imp 19557 22087
imp 22088 89
imp 22089 89
all 22090
imp 22091 89
= 6 373
imp 22093 89
= 6696 335
imp 22095 89
all 22096
imp 22097 89
+ 789 168
= 22099 373
imp 22100 89
all 22101
imp 22102 89
imp 22103 89
imp 22098 22104
imp 22105 89
spec 22090 6 2428
imp 20380 89
imp 22108 6766
imp 13493 22109
spec 210 6 2428
spec 22110 373 22111
mp 15934 22112 2428
mp 22094 22113 2428
mp 22098 2428 22114
+ 527 6
= 22116 168
spec 22101 1 2428
+ 786 168
= 22119 1
s 528
s 16775
= 22122 193
refl 22121
law 22124
subst 22123 528 17 2428 22125
addS 527 5
law 22127
subst 22120 22121 168 22126 22128
mp 22117 22118 22129
intro 22130
mp 22103 22115 22131
intro 22132
mp 22106 22107 22133
intro 22134
mp 22092 2428 22135
intro 22136
+ 789 0
= 22138 373
imp 22139 89
all 22140
imp 22141 89
imp 22142 89
imp 8921 22143
imp 22144 89
spec 22090 0 2428
spec 460 112 2428
mp 8921 2428 22147
* 373 193
+ 22149 0
= 22150 168
spec 22140 193 2428
+ 17178 0
= 22153 1
+ 527 373
= 17023 1
+ 64 1
+ 64 168
= 22157 22158
= 1 335
= 1 168
refl 6
law 22162
subst 22161 6 373 2428 22163
refl 373
law 22165
subst 22160 373 6 22164 22166
+ 58 6
refl 22168
law 22169
subst 22159 6 373 22167 22170
subst 22156 22116 168 22129 22171
mulS 373 1
law 22173
add0 22149
law 22175
subst 22154 22149 22155 22174 22176
subst 22154 22155 168 22172 22177
mp 22151 22152 22178
intro 22179
mp 22142 22148 22180
intro 22181
mp 22145 22146 22182
intro 22183
mp 22092 2428 22184
intro 22185
mp 22094 22137 22186
intro 22187
dne 22188
mp 22092 2428 22189
intro 22190
gen 22191
mp 531 22081 22192
intro 22193
dne 22194
intro 22195
mp 534 2428 16914
intro 22197
dne 22198
mp 526 22196 22199
mp 22075 2428 22200
intro 22201
gen 22202
mp 537 2428 22203
intro 22204
dne 22205
intro 22206
gen 22207
mp 22019 22064 22208
gen 22209
mp 540 22007 22210
intro 22211
imp 6771 508
imp 469 22213
all 22214
imp 22215 512
imp 22216 89
imp 22217 89
imp 469 22218
imp 22219 89
imp 22220 89
all 22221
imp 22222 89
imp 520 22223
all 22224
imp 6144 508
imp 469 22226
all 22227
imp 22228 200
imp 22229 89
imp 22230 89
imp 469 22231
imp 22232 89
imp 22233 89
all 22234
imp 22235 89
ind 520
= 59 168
imp 22238 89
all 22239
imp 22240 89
imp 6144 22241
imp 469 22242
all 22243
imp 102 89
imp 22244 22245
imp 22246 89
imp 22247 89
imp 460 22248
imp 22249 89
spec 22234 193 2428
= 456 0
imp 22252 89
all 22253
imp 22254 89
spec 181 0 2428
imp 108 469
imp 465 22257
all 22258
spec 125 51 2428
spec 22259 1 22260
spec 22258 0 22261
mp 469 22262 2428
mp 6144 22263 2428
mp 22255 22256 22264
intro 22265
dne 22266
intro 22267
intro 22268
gen 22269
mp 22244 2428 22270
mp 102 22271 16568
intro 22272
mp 22247 22045 22273
intro 22274
mp 22250 22251 22275
intro 22276
mp 22236 22237 22277
= 8 335
imp 22279 89
all 22280
imp 22281 89
imp 22282 508
imp 469 22283
all 22284
imp 853 89
imp 22285 22286
imp 22287 89
imp 22288 89
imp 469 22289
imp 22290 89
imp 22291 89
all 22292
imp 22293 89
* 5 168
= 456 22295
imp 22296 89
all 22297
imp 22298 89
* 17 373
= 59 22300
imp 22301 89
all 22302
imp 22303 89
imp 6771 22304
imp 469 22305
all 22306
= 113 22295
imp 22308 89
all 22309
imp 22310 89
imp 22311 89
imp 22307 22312
imp 22313 89
imp 22314 89
imp 22299 22315
imp 22316 89
spec 22292 21587 2428
= 456 168
imp 22319 89
all 22320
imp 22321 89
spec 476 1 2428
spec 475 6 22323
mp 469 22324 2428
spec 460 5 2428
mp 22322 22325 22326
mp 22299 2428 22327
imp 22161 89
= 70 112
imp 22330 89
all 22331
imp 22332 89
= 70 148
imp 22334 89
all 22335
imp 22336 89
imp 22333 22337
spec 489 1 2428
spec 488 5 22339
spec 22338 168 22340
imp 587 639
imp 469 22342
spec 22343 1 2428
mp 469 22344 2428
spec 491 17 19679
spec 209 168 17266
mp 6771 22347 2428
mp 22329 22348 2428
mp 526 22346 22349
mp 504 22345 22350
mp 508 22341 22351
mp 22304 2428 22352
intro 22353
= 64 22295
spec 22302 5 2428
= 2892 22300
subst 6213 1 168 2428 6215
* 1 373
= 527 22359
spec 66 168 2428
spec 22360 5 22361
subst 22357 168 1 22358 22362
mp 22355 22356 22363
intro 22364
mp 22304 2428 22365
intro 22366
mp 22329 22354 22367
intro 22368
dne 22369
intro 22370
intro 22371
gen 22372
mp 22307 2428 22373
= 8 22295
imp 22375 89
all 22376
imp 22377 89
spec 15727 1 15728
spec 17421 21587 22379
mp 121 22380 2428
spec 499 1 2428
spec 498 6 22382
mp 22322 22383 22326
mp 22378 22381 22384
mp 22311 22374 22385
intro 22386
mp 22314 22328 22387
intro 22388
mp 22317 22318 22389
intro 22390
intro 22391
mp 121 2428 2428
intro 22393
intro 22394
mp 513 2428 22395
intro 22396
dne 22397
mp 121 22392 22398
intro 22399
mp 511 2428 2428
intro 22401
intro 22402
mp 513 2428 22403
intro 22404
dne 22405
mp 511 22400 22406
intro 22407
mp 514 2428 2428
intro 22409
intro 22410
mp 516 2428 22411
intro 22412
dne 22413
mp 514 22408 22414
intro 22415
mp 516 2428 15895
intro 22417
dne 22418
mp 469 22416 22419
intro 22420
mp 517 22421 2428
mp 22294 2428 22422
intro 22423
gen 22424
mp 519 2428 22425
intro 22426
dne 22427
intro 22428
gen 22429
mp 22225 22278 22430
gen 22431
mp 522 22212 22432
intro 22433
+ 17935 1
= 22435 69
imp 22436 89
all 22437
imp 22438 89
= 25 17935
imp 22440 89
all 22441
imp 22442 89
= 113 18700
imp 22444 89
all 22445
imp 22446 89
+ 18700 1
= 22448 5
imp 22449 89
all 22450
imp 22451 89
imp 22452 121
imp 22447 22453
spec 17422 7980 17423
spec 22454 59 22455
= 5 7980
spec 17273 7980 17274
= 1 17935
refl 7980
law 22460
subst 22459 7980 5 17953 22461
mp 22457 22458 22462
mp 22443 22456 22463
= 22448 148
imp 22465 89
all 22466
imp 22467 89
imp 469 22468
imp 7285 22469
= 147 18711
imp 22471 89
all 22472
imp 22473 89
imp 108 22474
imp 7341 22475
all 22476
= 3223 112
imp 22478 89
all 22479
imp 22480 89
+ 8081 1
= 22482 148
imp 22483 89
all 22484
imp 22485 89
imp 108 22486
imp 22481 22487
all 22488
all 22489
spec 157 5 2428
spec 22490 5 22491
spec 22477 51 22492
spec 22470 1 22493
mp 7724 22494 15928
mp 469 22495 2428
mp 22439 22464 22496
intro 22497
gen 22498
gen 22499
mp 500 22434 22500
intro 22501
+ 3741 1
= 22503 20381
imp 22504 89
all 22505
imp 22506 89
= 3846 18
imp 22508 89
all 22509
imp 22510 89
imp 22511 17419
all 22512
spec 166 5 2428
spec 22513 1 22514
spec 164 51 22515
= 169 20381
imp 22517 89
all 22518
imp 22519 89
= 22503 168
imp 22521 89
all 22522
imp 22523 89
= 2210 373
imp 22525 89
all 22526
imp 22527 89
= 2210 5
imp 22529 89
all 22530
imp 22531 89
imp 13493 22532
imp 22528 22533
= 2507 17
imp 22535 89
all 22536
imp 22537 89
imp 108 3780
imp 22538 22539
all 22540
spec 125 20381 2428
spec 22541 6 22542
spec 22534 20407 22543
= 20381 6
imp 20384 22532
spec 110 20381 2428
spec 22546 6 22547
subst 22161 6 2883 20396 22163
subst 20384 2883 6 22549 20382
mp 22545 22548 22550
mp 22524 22544 22551
= 7 20381
imp 22553 89
all 22554
imp 22555 89
= 374 168
imp 22557 89
all 22558
imp 22559 89
imp 186 13493
imp 22560 22561
spec 13498 193 13499
spec 22562 20407 22563
mp 173 22564 2428
= 193 20407
imp 20406 186
spec 110 193 2428
spec 22567 20407 22568
subst 20410 20407 456 20409 20424
subst 20406 456 20407 22570 20426
mp 22566 22569 22571
mp 22556 22565 22572
mp 22520 22552 22573
mp 22507 22516 22574
intro 22575
gen 22576
gen 22577
mp 493 22502 22578
intro 22579
= 11311 572
imp 22581 89
all 22582
imp 22583 89
* 112 64
= 22585 69
spec 22582 64 2428
* 127 5087
= 22588 1
* 478 5
* 18711 17
= 22591 2892
refl 22590
law 22593
subst 22592 478 17 2428 22594
= 1 22591
spec 11296 1 11297
spec 18746 5 22597
subst 22596 22590 22585 22598 22594
subst 22589 22590 69 22595 22599
mp 22586 22587 22600
intro 22601
mp 22584 2428 22602
intro 22603
gen 22604
mp 481 2428 22605
intro 22606
dne 22607
intro 22608
gen 22609
gen 22610
gen 22611
mp 490 22580 22612
intro 22613
+ 3972 1
= 22615 69
imp 22616 89
all 22617
imp 22618 89
= 456 3972
imp 22620 89
all 22621
imp 22622 89
= 22615 5
imp 22624 89
all 22625
imp 22626 89
imp 22627 469
imp 22623 22628
spec 22259 3972 22260
spec 22629 59 22630
= 51 3972
= 51 1
imp 22633 469
spec 110 51 2428
spec 22634 3972 22635
= 1 3972
refl 3972
law 22638
subst 22637 3972 51 3983 22639
mp 22632 22636 22640
mp 22623 22631 22641
= 22615 148
imp 22643 89
all 22644
imp 22645 89
imp 469 22646
imp 716 22647
= 17479 18711
imp 22649 89
all 22650
imp 22651 89
imp 108 22652
imp 583 22653
all 22654
spec 17494 5 17495
spec 22655 51 22656
spec 22648 1 22657
mp 465 22658 2428
mp 469 22659 2428
mp 22619 22642 22660
intro 22661
intro 22662
gen 22663
gen 22664
mp 477 22614 22665
intro 22666
imp 97 460
spec 175 0 2428
spec 22668 1 22669
mp 97 22670 6177
gen 22671
mp 461 22667 22672
intro 22673
= 51 245
imp 22675 89
all 22676
imp 22677 89
imp 22678 89
imp 243 22679
imp 22680 89
= 51 265
imp 22682 89
all 22683
imp 22684 89
imp 22685 89
imp 263 22686
imp 22687 89
= 51 284
imp 22689 89
all 22690
imp 22691 89
imp 22692 89
imp 282 22693
imp 22694 89
imp 22688 22695
imp 440 22696
all 22697
all 22698
imp 22681 89
imp 22699 22700
imp 22701 89
imp 22702 89
imp 22681 22703
imp 22704 89
imp 22705 89
all 22706
imp 22707 89
spec 453 51 2428
s 3972
= 237 22710
imp 22711 89
all 22712
imp 22713 89
* 1 22710
+ 22715 51
= 51 22716
imp 22717 89
all 22718
imp 22719 89
imp 22720 89
imp 22714 22721
imp 22722 89
* 168 51
s 22724
= 7 22725
imp 22726 89
all 22727
imp 22728 89
* 1 22725
+ 22730 5
= 51 22731
imp 22732 89
all 22733
imp 22734 89
imp 22735 89
imp 22729 22736
imp 22737 89
* 276 51
s 22739
= 275 22740
imp 22741 89
all 22742
imp 22743 89
* 1 22740
+ 22745 273
= 51 22746
imp 22747 89
all 22748
imp 22749 89
imp 22750 89
imp 22744 22751
imp 22752 89
imp 22738 22753
imp 440 22754
all 22755
all 22756
imp 22723 89
imp 22757 22758
imp 22759 89
imp 22760 89
imp 22723 22761
imp 22762 89
spec 22706 51 2428
+ 236 0
= 22765 22710
spec 22712 0 2428
= 22765 1
= 1 22710
= 22710 1
= 22710 193
refl 22710
law 22772
subst 22771 3972 51 3983 22773
subst 22770 236 2859 2909 22774
subst 22769 22710 2859 22775 22773
+ 2859 0
add0 2859
law 22778
= 22765 20412
refl 22765
law 22781
subst 22780 236 2859 2909 22782
subst 22768 22777 2859 22779 22783
subst 22768 2859 22710 22776 22784
mp 22766 22767 22785
intro 22786
mp 22714 2428 22787
* 0 22710
+ 22789 51
= 51 22790
spec 22718 0 2428
= 1 22790
= 22790 1
+ 0 51
spec 3 51 2428
= 22790 20407
= 22789 1
* 0 2859
spec 49 2859 2428
= 22789 48
refl 22789
law 22802
subst 22801 22710 2859 22775 22803
subst 22798 22799 0 22800 22804
refl 22790
law 22806
subst 22797 22789 0 22805 22807
subst 22794 22795 51 22796 22808
subst 22793 22790 51 22809 22807
mp 22791 22792 22810
intro 22811
mp 22720 22788 22812
intro 22813
mp 22723 2428 22814
mp 22757 2428 15978
mp 22723 22816 22814
intro 22817
mp 22760 22815 22818
intro 22819
mp 22763 22764 22820
intro 22821
mp 22708 22709 22822
intro 22823
mp 455 22674 22824
intro 22825
intro 6180
mp 232 2428 22827
spec 13498 1 13499
spec 19451 5 22829
mp 186 22830 2428
mp 204 22831 2428
mp 7719 15964 22832
intro 22833
dne 22834
intro 22835
mp 430 22828 22836
intro 22837
intro 22838
gen 22839
gen 22840
mp 436 22826 22841
intro 22842
imp 117 89
= 221 220
* 112 193
= 220 22846
imp 22847 6812
imp 1770 22848
= 22846 221
= 112 5
imp 22850 22851
imp 17419 22852
all 22853
spec 226 5 2428
spec 22854 17 22855
spec 22849 1 22856
imp 22286 587
spec 206 17 2428
spec 22858 5 22859
mp 22844 22860 2428
mp 598 22857 22861
* 112 6
= 1 22863
refl 220
law 22865
subst 22864 220 221 2428 22866
mp 22845 22862 22867
subst 2438 5 17 22868 2841
mp 37 2428 22869
intro 22870
= 22846 220
imp 22872 6810
imp 132 22873
* 127 193
= 22875 221
= 127 5
imp 22876 22877
imp 15724 22878
all 22879
spec 226 17 2428
spec 22880 5 22881
spec 22874 1 22882
mp 117 22883 2428
mp 222 22884 2428
mp 37 2428 22885
intro 22886
mp 22844 22871 22887
intro 22888
dne 22889
intro 22890
gen 22891
gen 22892
gen 22893
mp 230 22843 22894
intro 22895
= 21587 0
= 127 128
= 1 7841
refl 3753
law 22900
subst 22899 3753 112 18849 22901
subst 22898 0 1 6216 22902
subst 8068 113 17 2428 22903
intro 22904
= 22157 0
= 11550 0
imp 22907 191
spec 218 64 2428
spec 22908 1 22909
+ 5087 5
= 22911 1
= 1 22295
mulS 1 5
law 22914
refl 21587
law 22916
subst 22913 21587 22157 22915 22917
subst 22912 21587 0 2428 22918
mp 22906 22910 22919
mp 191 22905 22920
intro 22921
+ 22863 21587
+ 22863 0
= 22923 22924
+ 1 22295
= 22926 20412
= 22295 0
imp 22927 22928
+ 1 22300
= 22930 13
= 22300 5
imp 22931 22932
all 22933
spec 46 21587 2428
spec 22934 0 22935
spec 22929 22863 22936
* 127 168
+ 22938 22295
= 22939 1
* 113 6
* 3845 168
= 22942 1
* 17 6
* 112 168
= 22945 1
+ 22938 0
= 1 22947
add0 22863
law 22949
refl 22924
law 22951
subst 22948 22924 22863 22950 22952
= 1 22938
refl 22863
law 22955
subst 22954 22863 22944 2428 22956
subst 22946 22863 22924 22953 22957
* 1 168
= 22942 22959
refl 22941
law 22961
subst 22960 113 17 2428 22962
subst 22943 22944 22924 22958 22963
+ 5398 112
+ 64 22965
+ 1 22966
= 1 22942
* 3746 2883
+ 5 127
* 22970 3743
= 22971 1
+ 1 64
+ 22973 22965
+ 20638 1
+ 5 11550
= 22975 22976
spec 22 64 17882
spec 22977 22965 22978
* 1 2883
* 112 2883
+ 22980 22981
* 5 3743
* 127 3743
+ 22983 22984
= 22985 1
+ 22973 22981
+ 20638 22984
= 22988 22975
= 22984 1
+ 112 5398
spec 18307 5398 18308
+ 18700 148
* 127 51
+ 22994 146
= 22995 1
+ 112 148
+ 127 146
= 22998 128
refl 22997
law 23000
subst 22999 148 5398 19219 23001
= 22995 20931
spec 53 112 2428
refl 22993
law 23005
subst 23003 18700 112 23004 23006
subst 22996 22997 22991 23002 23007
* 127 456
+ 22994 11311
= 23009 23010
spec 20716 51 20717
spec 23011 5 23012
subst 22990 22993 22991 23008 23013
subst 22990 22991 22965 22992 23014
refl 22987
law 23016
subst 22989 22981 22965 23015 23017
+ 1 22984
= 22985 23019
= 22983 1
+ 52 64
+ 7980 5087
+ 1 5087
= 23023 23024
refl 23022
law 23026
subst 23025 52 1 7983 23027
spec 17995 5 17996
subst 23021 23022 22973 23028 23029
refl 22982
law 23031
subst 23020 22980 22973 23030 23032
subst 22986 22987 22974 23018 23033
* 22970 1
+ 59 11311
= 23035 23036
spec 79 112 18006
spec 23037 2883 23038
subst 22972 22982 22974 23034 23039
subst 22972 22974 22967 22979 23040
* 3746 6
* 22970 168
= 23043 23035
refl 23042
law 23045
subst 23044 6 2883 20396 23046
spec 18307 1 18308
subst 22960 113 3746 23048 22962
subst 22943 23042 22969 23047 23049
subst 22943 22969 22967 23041 23050
subst 22968 22941 22967 23051 22962
+ 22965 22973
+ 10844 127
+ 23054 20638
= 23055 1
+ 64 112
+ 1 23057
+ 5398 23058
+ 5087 127
+ 5 23060
+ 10844 23061
= 23062 1
+ 5398 23057
+ 1 23064
+ 10844 23060
+ 5 23066
= 23067 8
+ 10844 11550
+ 5087 19831
= 23069 23070
spec 20823 64 20824
spec 23071 112 23072
refl 23065
law 23074
subst 23068 23064 22966 23073 23075
spec 20823 1 20824
spec 19833 23057 23077
subst 23063 23065 22967 23076 23078
+ 112 22973
+ 5398 23080
+ 127 20638
+ 10844 23082
= 23083 19831
= 23082 1
+ 112 64
+ 1 23086
+ 127 5087
+ 5 23088
= 23089 8
spec 18307 64 18308
refl 23087
law 23092
subst 23090 23086 23057 23091 23093
spec 3831 64 18327
subst 23085 23087 23058 23094 23095
refl 23081
law 23097
subst 23084 23080 23058 23096 23098
+ 23054 1
+ 10844 128
= 23100 23101
+ 10800 5
+ 23103 1
= 23104 20819
all 23105
spec 23 5398 2428
spec 23106 112 23107
spec 23102 22973 23108
subst 23056 23081 23059 23099 23109
subst 23056 23059 22967 23079 23110
+ 22965 21587
+ 23054 22295
= 23113 23100
= 22295 1
= 22295 59
subst 23116 6 2883 20396 22917
subst 23115 22980 22973 23030 23117
refl 23112
law 23119
subst 23114 21587 22973 23118 23120
= 22939 22926
= 22938 1
= 22938 11311
subst 23124 6 2883 20396 22956
subst 23123 22981 22965 23015 23125
refl 22923
law 23127
subst 23122 22863 22965 23126 23128
subst 22940 23112 23053 23121 23129
subst 22940 23053 22967 23111 23130
subst 22940 22967 22941 23052 23131
subst 22940 22941 22924 22964 23132
mp 22925 22937 23133
mp 22897 22922 23134
mp 6810 2428 23135
intro 23136
gen 23137
mp 116 2428 23138
intro 23139
dne 23140
intro 23141
intro 23142
gen 23143
gen 23144
gen 23145
mp 227 22896 23146
intro 23147
+ 5 193
= 23149 0
= 193 0
imp 23150 23151
imp 217 23152
all 23153
= 20412 0
imp 23155 231
ind 217
mp 23156 23157 22827
= 9 0
nz 8
law 23160
s 18
= 23162 1
+ 17 6
= 1 23164
addS 5 1
law 23166
refl 23149
law 23168
subst 23165 23149 9 23167 23169
subst 23163 23149 0 2428 23170
mp 23159 23161 23171
intro 23172
dne 23173
intro 23174
intro 23175
gen 23176
mp 23154 23158 23177
gen 23178
mp 219 23148 23179
intro 23180
spec 14891 1 14892
mp 108 23182 2428
mp 187 23183 2428
mp 186 22830 23184
mp 204 23185 2428
mp 7719 15964 23186
intro 23187
dne 23188
intro 23189
intro 23190
gen 23191
gen 23192
mp 215 23181 23193
intro 23194
spec 1763 1 2428
= 4059 1
= 1 133
refl 135
law 23199
subst 23198 135 17 2428 23200
subst 6837 17 135 23201 6839
= 4059 128
+ 51 3746
+ 112 193
+ 127 6
= 1 23206
= 23206 1
+ 127 2883
= 23209 1
+ 51 3845
= 23211 456
refl 3827
law 23213
subst 23212 113 3746 23048 23214
+ 127 456
+ 51 128
= 23216 23217
spec 18319 51 18320
spec 23218 1 23219
subst 23210 3827 23204 23215 23220
= 23206 128
refl 23205
law 23223
subst 23222 193 456 20426 23224
subst 23208 3826 23204 23221 23225
subst 23207 23205 23204 23226 23224
+ 18068 5
= 23228 1
+ 18068 1
= 23230 23217
spec 3863 112 3864
spec 23231 1 23232
subst 23229 3827 23204 23215 23233
= 4059 13
refl 374
law 23236
subst 23235 373 3945 18859 23237
subst 23197 3958 23204 23234 23238
subst 23197 23204 23205 23227 23239
subst 23203 193 5 21141 23240
subst 23197 135 17 23202 23241
mp 1728 23196 23242
intro 23243
mp 1765 2428 23244
intro 23245
gen 23246
mp 196 6229 23247
intro 23248
dne 23249
mp 1731 2428 23250
intro 23251
= 112 113
= 1 3753
refl 3751
law 23255
subst 23254 3751 17 3757 23256
subst 23253 0 1 6216 23257
subst 5530 25 5 2428 23258
mp 37 2428 23259
intro 23260
dne 23261
mp 1731 2428 23262
intro 23263
mp 192 23252 23264
intro 23265
dne 23266
mp 1731 2428 23267
intro 23268
gen 23269
mp 107 2428 23270
intro 23271
dne 23272
intro 23273
intro 23274
gen 23275
gen 23276
mp 211 23195 23277
intro 23278
imp 1314 6705
all 23280
imp 206 23281
all 23282
imp 97 89
imp 23284 6144
all 23285
ind 206
mp 97 2428 6177
intro 23288
dne 23289
intro 23290
gen 23291
mp 23286 23287 23292
spec 175 1 2428
spec 174 17 23294
spec 22858 1 2428
= 336 6
imp 23297 89
all 23298
imp 23299 89
imp 853 23300
spec 175 17 2428
spec 23301 1 23302
mp 121 23303 2428
subst 6818 193 5 21141 23304
mp 1731 2428 23305
intro 23306
mp 512 23296 23307
mp 504 23295 23308
subst 22282 193 5 21141 23309
mp 6033 2428 23310
intro 23311
gen 23312
mp 196 6229 23313
intro 23314
dne 23315
mp 6705 2428 23316
intro 23317
spec 97 6 2428
subst 6771 0 1 6216 23319
mp 6705 2428 23320
intro 23321
mp 192 23318 23322
intro 23323
dne 23324
intro 23325
gen 23326
intro 23327
gen 23328
mp 23283 23293 23329
mp 207 23279 23330
intro 23331
imp 23151 89
= 6 193
imp 23334 89
all 23335
imp 23336 89
imp 23333 23337
imp 198 23338
all 23339
imp 231 89
= 0 193
imp 23342 89
all 23343
imp 23344 89
imp 23341 23345
ind 198
mp 231 2428 6180
intro 23348
dne 23349
intro 23350
mp 23346 23347 23351
= 193 193
spec 23335 1 2428
refl 193
law 23355
mp 23353 23354 23356
intro 23357
intro 23358
intro 23359
gen 23360
mp 23340 23352 23361
mp 199 23332 23362
intro 23363
spec 110 1 2428
spec 109 5 23365
subst 2438 5 1 2428 2841
mp 6213 23366 23367
mp 204 22831 23368
mp 7719 15964 23369
intro 23370
intro 23371
gen 23372
gen 23373
mp 190 23364 23374
intro 23375
nz 1
law 23377
= 23149 7752
+ 1 6
= 23380 20412
= 6 0
imp 23381 23382
+ 1 168
= 23384 13
= 168 5
imp 23385 23386
all 23387
spec 46 193 2428
spec 23388 0 23389
spec 23383 5 23390
= 23164 1
= 1 3751
refl 7752
law 23394
subst 23393 7752 5 7975 23395
subst 20365 5 7752 23396 2428
+ 17 2883
= 23398 1
+ 17 456
= 23400 20374
spec 18162 51 18163
spec 23401 1 23402
subst 23399 3861 20362 20372 23403
= 23164 25
subst 23405 193 456 20426 23169
subst 23392 19313 20362 23404 23406
subst 23392 20362 7 20401 23407
subst 23392 7 7752 23397 23408
mp 23379 23391 23409
mp 23151 23378 23410
mp 89 2428 23411
intro 23412
gen 23413
mp 179 2428 23414
intro 23415
dne 23416
intro 23417
gen 23418
mp 182 23376 23419
intro 23420
spec 22558 1 2428
+ 373 5
= 23423 193
= 1 135
refl 25
law 23426
subst 23425 25 5 2428 23427
subst 2438 5 25 23428 2841
= 23423 1
+ 51 42
s 25
s 135
= 1 23433
= 23433 1
+ 42 51
+ 5 112
+ 23437 51
= 23438 1
+ 1 3743
spec 19314 17 19316
+ 1 3741
+ 5 2201
= 23443 8
refl 23442
law 23445
subst 23444 3741 3743 3749 23446
+ 23437 1
= 23448 18160
spec 22 17 17882
spec 23449 51 23450
subst 23439 23442 23440 23447 23451
subst 23439 23440 23431 23441 23452
s 42
= 1 23438
+ 42 0
s 23456
+ 23437 0
s 23458
= 23459 193
add0 42
law 23461
refl 23457
law 23463
subst 23460 23456 42 23462 23464
addS 42 0
law 23466
subst 23439 23457 23454 23465 23467
refl 23436
law 23469
subst 23455 23436 23454 23468 23470
= 23433 193
spec 3747 1 3748
refl 23432
law 23474
subst 23472 25 42 23473 23475
subst 23435 23454 23436 23471 23476
subst 23435 23436 23431 23453 23477
subst 23434 23432 23431 23478 23475
+ 3945 5
= 23480 1
+ 51 135
= 23482 456
refl 20374
law 23484
subst 23483 25 42 23473 23485
spec 3959 1 3960
subst 23481 20374 23431 23486 23487
= 23423 13
refl 169
law 23490
subst 23489 168 3743 3767 23491
subst 23430 20373 23431 23488 23492
subst 23430 23431 23432 23479 23493
subst 23424 25 5 23429 23494
mp 170 23422 23495
intro 23496
mp 22560 2428 23497
intro 23498
gen 23499
mp 107 2428 23500
intro 23501
dne 23502
intro 23503
gen 23504
gen 23505
mp 176 23421 23506
intro 23507
spec 130 1 2428
+ 113 5
= 23510 18
= 3846 113
= 3845 112
imp 23512 23513
= 15430 8
= 15429 5
imp 23515 23516
all 23517
spec 40 113 2428
spec 23518 17 23519
spec 23514 5 23520
+ 3845 17
= 23522 1
+ 1 23437
+ 133 5
= 1 23525
= 23525 1
+ 17 127
+ 23528 5
= 23529 1
+ 5 3746
spec 32 112 18178
+ 17 3845
= 23533 25
refl 18160
law 23535
subst 23534 113 3746 23048 23536
+ 23528 1
+ 17 128
= 23538 23539
spec 17841 112 17842
spec 23540 1 23541
subst 23530 18160 23531 23537 23542
subst 23530 23531 23524 23532 23543
= 23525 13
spec 18307 5 18308
refl 159
law 23547
subst 23545 135 23437 23546 23548
subst 23527 23448 23524 23544 23549
subst 23526 159 23524 23550 23548
+ 3746 5
+ 22970 17
= 23553 1
+ 1 135
+ 5 133
= 23556 8
refl 23555
law 23558
subst 23557 135 23437 23546 23559
+ 22970 1
= 23561 3830
spec 22 112 17882
spec 23562 5 23563
subst 23554 23555 23524 23560 23564
= 23522 42
refl 23510
law 23567
subst 23566 113 3746 23048 23568
subst 23523 23552 23524 23565 23569
subst 23523 23524 159 23551 23570
subst 23523 159 18 2428 23571
mp 23511 23521 23572
mp 114 23509 23573
intro 23574
mp 132 2428 23575
intro 23576
gen 23577
mp 162 2428 23578
intro 23579
dne 23580
intro 23581
gen 23582
gen 23583
gen 23584
mp 167 23508 23585
intro 23586
+ 11300 1
= 23588 146
imp 23589 89
all 23590
imp 23591 89
+ 11302 1
= 23593 11300
imp 23594 89
all 23595
imp 23596 89
+ 5398 11311
+ 11300 23598
= 23599 146
spec 23595 23598 2428
+ 10844 64
+ 11302 23602
= 23603 3927
= 1 17739
refl 698
law 23606
subst 23605 698 127 2428 23607
subst 12816 127 698 23608 12955
* 17739 5
+ 10844 23610
+ 11302 23611
* 17739 1
= 23612 23613
= 1 3845
refl 113
law 23616
subst 23615 113 17 2428 23617
subst 6837 17 113 23618 6839
= 23612 1
+ 5398 10800
+ 11340 23621
+ 64 23622
* 698 113
* 17739 3845
= 1 23625
= 23625 1
+ 5 234
* 23628 3746
+ 17 375
* 23630 22970
= 23631 1
+ 64 5398
+ 11340 10800
+ 23633 23634
+ 5087 10844
+ 8746 10817
+ 23636 23637
= 23638 1
+ 5398 23634
+ 64 23640
+ 10844 23637
+ 5087 23642
= 23643 11550
+ 10844 17813
+ 8746 19831
= 23645 23646
spec 20823 11340 20824
spec 23647 10800 23648
refl 23641
law 23650
subst 23644 23640 23622 23649 23651
+ 23636 1
= 23653 23070
spec 12457 5398 12458
spec 23654 23634 23655
subst 23639 23641 23623 23652 23656
* 5 3746
* 234 3746
+ 23658 23659
* 17 22970
* 375 22970
+ 23661 23662
= 23663 1
+ 23633 23659
+ 23636 23662
= 23666 23653
= 23662 1
+ 11347 11300
+ 8754 11302
= 23670 1
+ 11340 11300
+ 8746 11302
= 23673 17813
refl 23672
law 23675
subst 23674 11300 10800 11305 23676
+ 1 11302
= 23670 23678
refl 23669
law 23680
subst 23679 11347 11340 11352 23681
subst 23671 23672 23634 23677 23682
* 375 8
+ 8754 8060
= 23684 23685
spec 11426 1 11427
spec 23686 112 23687
subst 23668 23669 23634 23683 23688
refl 23665
law 23690
subst 23667 23659 23634 23689 23691
+ 1 23662
= 23663 23693
= 23661 1
+ 59 5398
+ 69 10844
= 23697 20660
refl 23696
law 23699
subst 23698 59 64 5413 23700
spec 72 112 11979
subst 23695 23696 23633 23701 23702
refl 23660
law 23704
subst 23694 23658 23633 23703 23705
subst 23664 23665 23635 23692 23706
* 23630 1
+ 70 8060
= 23708 23709
spec 11594 234 11595
spec 23710 3746 23711
subst 23632 23660 23635 23707 23712
subst 23632 23635 23623 23657 23713
* 23628 113
* 23630 3845
= 23716 23708
refl 23715
law 23718
subst 23717 113 3746 23048 23719
* 1 3845
= 23625 23721
spec 5076 5 5077
refl 23624
law 23724
subst 23722 698 23628 23723 23725
subst 23627 23715 23629 23720 23726
subst 23627 23629 23623 23714 23727
subst 23626 23624 23623 23728 23725
+ 11340 5398
+ 64 23730
+ 10800 23731
+ 8746 10844
+ 5087 23733
+ 10817 23734
= 23735 1
+ 10800 23730
+ 64 23737
+ 10817 23733
+ 5087 23739
= 23740 11550
= 23739 1
+ 10800 5398
+ 11340 23743
+ 10817 10844
+ 8746 23745
= 23746 17813
+ 10817 1
+ 1 10817
= 23748 23749
spec 15 10800 2428
spec 23750 5398 23751
refl 23744
law 23753
subst 23747 23743 23621 23752 23754
+ 10817 17813
+ 8746 23748
= 23756 23757
+ 10838 8
+ 10838 1
+ 5 23760
= 23759 23761
all 23762
spec 34 10800 2428
spec 23763 11340 23764
spec 23758 5398 23765
subst 23742 23744 23622 23755 23766
refl 23738
law 23768
subst 23741 23737 23622 23767 23769
+ 10817 11550
+ 5087 23748
= 23771 23772
spec 23763 64 23764
spec 23773 23730 23774
subst 23736 23738 23623 23770 23775
* 698 1
+ 5398 23777
+ 10800 23778
+ 10817 23611
= 23780 23748
= 23611 1
+ 64 11340
+ 5398 23783
+ 5087 8746
+ 10844 23785
= 23786 1
+ 5398 11340
+ 64 23788
+ 10844 8746
+ 5087 23790
= 23791 11550
spec 20661 11340 20662
refl 23789
law 23794
subst 23792 23788 23730 23793 23795
spec 23071 11340 23072
subst 23787 23789 23731 23796 23797
= 23611 19831
= 23610 1
* 23628 1
* 23630 5
= 23802 1
+ 59 11347
+ 69 8754
= 23805 1
+ 64 11347
+ 5087 8754
= 23808 11550
refl 23807
law 23810
subst 23809 11347 11340 11352 23811
= 23805 11993
refl 23804
law 23814
subst 23813 59 64 5413 23815
subst 23806 23807 23783 23812 23816
spec 23710 1 23711
subst 23803 23804 23783 23817 23818
= 23610 64
refl 23777
law 23821
subst 23820 698 23628 23723 23822
subst 23800 23801 23783 23819 23823
refl 23778
law 23825
subst 23799 23777 23783 23824 23826
subst 23782 23784 23731 23798 23827
refl 23779
law 23829
subst 23781 23778 23731 23828 23830
+ 1 23611
= 23612 23832
+ 11300 23778
refl 23834
law 23835
subst 23833 11300 10800 11305 23836
subst 23620 23779 23732 23831 23837
subst 23620 23732 23623 23776 23838
subst 23620 23623 23624 23729 23839
subst 23614 113 17 23619 23840
subst 23604 698 127 23609 23841
mp 23600 23601 23842
intro 23843
mp 23597 2428 23844
intro 23845
gen 23846
mp 116 2428 23847
intro 23848
dne 23849
mp 23592 2428 23850
intro 23851
gen 23852
mp 131 2428 23853
intro 23854
dne 23855
intro 23856
intro 23857
gen 23858
gen 23859
gen 23860
gen 23861
mp 158 23587 23862
intro 23863
+ 1033 1
= 23865 133
imp 23866 89
all 23867
imp 23868 89
+ 5795 1
= 23870 1033
imp 23871 89
all 23872
imp 23873 89
+ 1033 8
= 23875 133
spec 23872 8 2428
+ 5795 18
= 23878 3746
+ 17739 1
= 23878 23880
= 23878 1
+ 112 234
+ 5 23883
+ 1 23884
+ 698 113
+ 17739 3845
= 1 23887
= 23887 1
+ 23628 3746
+ 23630 22970
= 23891 1
+ 1 23883
+ 5 23893
spec 32 23883 18178
+ 234 3746
+ 5 23896
+ 375 22970
+ 17 23898
= 23899 25
= 23898 1
+ 1 1033
+ 5 5795
= 23903 8
spec 5076 112 5077
refl 23902
law 23906
subst 23904 1033 23883 23905 23907
+ 375 8
+ 5 1104
= 23909 23910
spec 9904 1 9905
spec 23911 112 23912
subst 23901 23902 23893 23908 23913
refl 23897
law 23915
subst 23900 23896 23893 23914 23916
+ 23630 1
+ 17 1104
= 23918 23919
spec 17841 234 17842
spec 23920 3746 23921
subst 23892 23897 23894 23917 23922
subst 23892 23894 23885 23895 23923
+ 23628 113
+ 23630 3845
= 23926 23918
refl 23925
law 23928
subst 23927 113 3746 23048 23929
+ 1 3845
= 23887 23931
refl 23886
law 23933
subst 23932 698 23628 23723 23934
subst 23889 23925 23890 23930 23935
subst 23889 23890 23885 23924 23936
subst 23888 23886 23885 23937 23934
+ 23883 13
+ 127 375
+ 23940 17891
= 23941 1
+ 1 23628
+ 112 23943
+ 5 23630
+ 127 23945
= 23946 1
+ 112 23628
+ 1 23948
+ 127 23630
+ 5 23950
= 23951 8
+ 127 25
= 23953 23539
spec 18319 5 18320
spec 23954 234 23955
refl 23949
law 23957
subst 23952 23948 23884 23956 23958
spec 3831 23628 18327
subst 23947 23949 23885 23959 23960
+ 234 13
+ 112 23962
+ 375 17891
+ 127 23964
= 23965 128
= 23964 1
+ 1 698
+ 5 17739
= 23969 8
refl 23968
law 23971
subst 23970 698 23628 23723 23972
spec 23911 5 23912
subst 23967 23968 23943 23973 23974
refl 23963
law 23976
subst 23966 23962 23943 23975 23977
+ 23940 1
+ 127 1104
= 23979 23980
+ 698 1
= 23982 18316
all 23983
spec 23 112 2428
spec 23984 234 23985
spec 23981 13 23986
subst 23942 23963 23944 23978 23987
subst 23942 23944 23885 23961 23988
+ 23883 8
+ 23940 18
= 23991 23979
refl 23990
law 23993
subst 23992 8 13 18120 23994
+ 1 18
= 23878 23996
refl 23875
law 23998
subst 23997 1033 23883 23905 23999
subst 23882 23990 23939 23995 24000
subst 23882 23939 23885 23989 24001
subst 23882 23885 23886 23938 24002
subst 23881 113 17 23619 24003
subst 23879 698 127 23609 24004
mp 23876 23877 24005
intro 24006
mp 23874 2428 24007
intro 24008
gen 24009
mp 116 2428 24010
intro 24011
dne 24012
mp 23869 2428 24013
intro 24014
gen 24015
mp 131 2428 24016
intro 24017
dne 24018
intro 24019
intro 24020
gen 24021
gen 24022
gen 24023
gen 24024
mp 145 23864 24025
intro 24026
= 3829 17
spec 22479 8 2428
+ 234 18
= 24030 1
= 24030 13
= 1 15429
subst 24033 3845 112 2428 15558
subst 6507 112 3845 24034 6509
+ 1 22970
+ 15429 5
= 1 24037
= 24037 1
+ 15731 5
= 24040 1
+ 5 12931
spec 32 127 18178
+ 17 698
= 24044 25
spec 12437 1 12438
refl 3830
law 24047
subst 24045 128 12931 24046 24048
+ 15731 1
+ 17 3223
= 24050 24051
spec 17841 127 17842
spec 24052 1 24053
subst 24041 3830 24042 24049 24054
subst 24041 24042 24036 24043 24055
= 24037 13
spec 12437 5 12438
refl 3846
law 24059
subst 24057 3845 22970 24058 24060
subst 24039 23561 24036 24056 24061
subst 24038 3846 24036 24062 24060
+ 127 13
+ 234 17891
= 24065 1
+ 5 15429
= 24067 8
refl 23931
law 24069
subst 24068 3845 22970 24058 24070
all 23911
spec 34 127 2428
spec 24072 1 24073
spec 18318 5 24074
subst 24066 23931 24036 24071 24075
= 24030 3223
refl 3829
law 24078
subst 24077 8 13 18120 24079
subst 24031 24064 24036 24076 24080
subst 24031 24036 3846 24063 24081
subst 24032 3845 112 24035 24082
subst 24031 113 17 23619 24083
mp 24028 24029 24084
intro 24085
mp 22481 2428 24086
intro 24087
gen 24088
mp 116 2428 24089
intro 24090
dne 24091
mp 17419 2428 24092
intro 24093
gen 24094
mp 116 2428 24095
intro 24096
dne 24097
intro 24098
intro 24099
gen 24100
gen 24101
gen 24102
mp 126 24027 24103
intro 24104
= 7752 1
spec 106 0 2428
= 3751 1
subst 24108 5 1 2428 7975
mp 24106 24107 24109
intro 24110
intro 24111
gen 24112
gen 24113
mp 111 24105 24114
intro 24115
= 20407 193
spec 100 51 2428
= 1 6
subst 24119 193 456 20426 23356
subst 20411 456 193 24120 20409
mp 24117 24118 24121
intro 24122
gen 24123
mp 103 24116 24124
intro 24125
spec 95 1 2428
spec 3 1 2428
mp 3 24127 24128
intro 24129
gen 24130
mp 98 24126 24131
intro 24132
= 20412 1
spec 90 0 2428
mp 24134 24135 20416
intro 24136
gen 24137
mp 93 24133 24138
intro 24139
* 69 193
* 17 221
= 24141 24142
imp 84 24143
all 24144
* 1 0
* 5 24146
= 404 24147
ind 84
* 69 0
= 24150 1
* 5 0
* 17 0
= 24153 70
= 1 24152
mul0 1
law 24156
refl 24146
law 24158
subst 24155 24146 0 24157 24159
refl 24152
law 24161
subst 24154 0 24146 24160 24162
= 1 24153
mul0 5
law 24165
subst 24164 24152 0 24166 24162
subst 6171 24152 24147 24163 24167
mul0 59
law 24169
subst 24151 0 24147 24168 24170
mp 24148 24149 24171
* 572 6
= 24173 1
+ 82 69
* 572 5
+ 24176 572
= 24177 1
+ 83 69
+ 21064 572
= 24180 1
+ 59 5
* 17 24182
+ 69 17
* 112 24184
= 24185 478
= 1 22944
mulS 5 1
law 24188
refl 221
law 24190
subst 24187 221 24182 24189 24191
refl 24183
law 24193
subst 24186 24182 221 24192 24194
= 1 24185
+ 69 1
* 112 24197
+ 21064 478
= 24198 24199
spec 18714 59 18715
spec 24200 5 24201
subst 24196 24183 24179 24202 24194
subst 24181 24183 24142 24195 24203
= 24177 20171
refl 24175
law 24206
subst 24205 82 83 2428 24207
subst 24178 24179 24142 24204 24208
mulS 69 1
law 24210
subst 24174 24175 24142 24209 24211
intro 24212
gen 24213
mp 24145 24172 24214
gen 24215
gen 24216
mp 87 24140 24217
intro 24218
* 8993 5
= 24220 1
* 1 18
* 5 8993
= 24223 1
+ 2892 64
+ 5398 5087
= 24226 1
+ 70 64
+ 148 5087
+ 148 1
= 24229 24230
spec 66 1 2428
spec 65 5 24232
refl 24228
law 24234
subst 24231 64 59 24233 24235
= 24226 23024
spec 65 17 24232
refl 24225
law 24239
subst 24237 2892 70 24238 24240
subst 24227 24228 77 24236 24241
* 5 113
+ 5398 59
= 24243 24244
spec 73 17 17981
spec 24245 5 24246
subst 24224 24225 77 24242 24247
* 8993 1
* 1 8993
= 24249 24250
spec 66 18 2428
spec 24251 1 24252
subst 24221 24222 77 24248 24253
gen 24254
gen 24255
gen 24256
mp 81 24219 24257
intro 24258
* 17 23149
+ 69 220
= 24260 24261
imp 72 24262
all 24263
* 5 20412
+ 59 24152
= 24265 24266
ind 72
* 17 7752
= 24269 1
= 69 1
+ 59 0
+ 69 0
= 24273 24197
refl 24272
law 24275
subst 24274 0 24152 24167 24276
= 1 24273
add0 59
law 24279
subst 24278 24272 59 24280 24276
subst 24271 24272 24266 24277 24281
= 24269 70
refl 24265
law 24284
subst 24283 20412 1 20416 24285
subst 24270 59 24266 24282 24286
mp 24267 24268 24287
* 112 23164
= 24289 1
* 17 9
* 112 23162
= 24292 1
+ 68 17
* 112 18
+ 24295 112
= 24296 1
+ 71 17
+ 572 148
+ 24299 112
= 24300 1
+ 70 17
+ 69 24302
+ 148 112
+ 572 24304
+ 572 1
= 24305 24306
mulS 17 1
law 24308
subst 22864 220 24302 24309 22866
refl 24303
law 24311
subst 24307 24302 220 24310 24312
+ 24299 1
+ 572 24230
= 24314 24315
+ 12631 5
+ 24317 1
+ 12631 8
= 24318 24319
all 24320
spec 23 69 2428
spec 24321 70 24322
spec 24316 17 24323
subst 24301 24303 24261 24313 24324
= 24296 3746
refl 24294
law 24327
subst 24326 68 71 2428 24328
subst 24297 24298 24261 24325 24329
mulS 17 8
law 24331
subst 24293 24294 24261 24330 24332
= 24289 478
refl 24260
law 24335
subst 24334 23149 9 23167 24336
subst 24290 24291 24261 24333 24337
intro 24338
gen 24339
mp 24264 24288 24340
gen 24341
gen 24342
mp 75 24259 24343
intro 24344
= 221 21923
imp 65 24346
all 24347
= 24146 48
ind 65
= 24152 1
* 0 5
= 1 24352
spec 49 1 2428
refl 48
law 24355
subst 24353 48 0 24354 24356
subst 24351 0 48 24357 24157
mp 24349 24350 24358
= 22944 1
= 24184 1
+ 64 5
= 1 14907
spec 62 1 2428
spec 61 5 24364
refl 21923
law 24366
subst 24363 21923 24362 24365 24367
= 24184 42
refl 24182
law 24370
subst 24369 59 64 2428 24371
subst 24361 24362 21923 24368 24372
subst 24360 24182 21923 24373 24189
intro 24374
gen 24375
mp 24348 24359 24376
gen 24377
mp 67 24345 24378
intro 24379
* 6 193
+ 221 193
= 24381 24382
imp 61 24383
all 24384
+ 24146 0
= 22046 24386
ind 61
= 22050 1
+ 24152 0
= 1 24390
add0 24146
law 24392
refl 24386
law 24394
subst 24391 24386 24146 24393 24395
subst 6171 24146 24386 24396 24160
subst 24389 0 24386 24397 22054
mp 24387 24388 24398
* 168 6
= 24400 1
+ 273 168
= 24402 1
+ 60 6
+ 69 5
+ 24405 168
= 24406 1
+ 60 5
s 24408
+ 24405 17
s 24410
= 24411 1
+ 24182 1
s 24413
+ 24184 5
s 24415
= 24416 1
+ 24182 193
+ 24184 6
= 24419 23380
refl 24418
law 24421
subst 24420 24182 221 24192 24422
= 1 24419
addS 24182 1
law 24425
subst 24424 24418 24414 24426 24422
subst 24417 24418 24382 24423 24427
= 24411 193
+ 24405 1
+ 24197 5
= 24430 24431
+ 668 1
+ 24306 5
= 24433 24434
all 24435
spec 29 59 2428
spec 24436 1 24437
spec 24432 5 24438
refl 24409
law 24440
subst 24429 24408 24413 24439 24441
subst 24412 24414 24382 24428 24442
addS 60 5
law 24444
subst 24407 24409 24382 24443 24445
= 24402 23384
subst 24447 58 60 2428 22170
subst 24403 24404 24382 24446 24448
mulS 6 1
law 24450
subst 24401 22168 24382 24449 24451
intro 24452
gen 24453
mp 24385 24399 24454
gen 24455
mp 63 24380 24456
intro 24457
* 51 193
= 24459 193
imp 56 24460
all 24461
* 51 0
= 24463 0
ind 56
mul0 51
law 24466
mp 24464 24465 24467
* 51 6
= 24469 1
+ 55 51
+ 238 51
= 24472 1
+ 55 0
s 24474
+ 238 0
s 24476
= 24477 1
s 55
= 239 193
refl 24479
law 24481
subst 24480 55 1 2428 24482
= 24477 193
add0 55
law 24485
refl 24475
law 24487
subst 24484 24474 55 24486 24488
subst 24478 24479 193 24483 24489
addS 55 0
law 24491
subst 24473 24475 193 24490 24492
mulS 51 1
law 24494
subst 24470 24471 193 24493 24495
intro 24496
gen 24497
mp 24462 24468 24498
mp 57 24458 24499
intro 24500
= 7980 1
+ 24146 1
+ 24152 5
= 24504 1
= 24504 13
refl 24503
law 24507
subst 24506 24146 0 24157 24508
subst 24505 2 1 24128 24509
mulS 1 0
law 24511
subst 24502 24503 1 24510 24512
gen 24513
mp 54 24501 24514
intro 24515
* 0 193
= 24517 0
imp 49 24518
all 24519
* 0 0
= 24521 0
ind 49
mul0 0
law 24524
mp 24522 24523 24525
* 0 6
= 24527 1
+ 48 0
+ 24352 0
= 24530 1
add0 48
law 24532
subst 24531 48 0 2428 24533
mulS 0 1
law 24535
subst 24528 24529 0 24534 24536
intro 24537
gen 24538
mp 24520 24526 24539
mp 50 24516 24540
intro 24541
= 113 25
imp 24543 6810
= 128 8
imp 24545 22877
all 24546
spec 40 17 2428
spec 24547 5 24548
spec 24544 1 24549
= 135 1
= 23437 1
spec 14 5 20408
subst 24552 13 8 24553 2428
subst 24551 42 8 24554 23473
mp 36 24550 24555
intro 24556
gen 24557
gen 24558
gen 24559
mp 47 24542 24560
intro 24561
+ 17 193
= 24563 23149
imp 24564 37
imp 38 24565
all 24566
= 7752 20412
imp 24568 104
ind 38
subst 24108 20412 1 20416 2428
subst 7386 7752 1 24571 23396
intro 24572
mp 24569 24570 24573
= 23432 9
inj 25 8
law 24576
+ 112 6
= 24578 1
subst 24579 23149 9 23167 2428
= 1 24578
addS 17 1
law 24582
refl 24563
law 24584
subst 24581 24563 23432 24583 24585
subst 23435 24563 9 24580 24586
mp 24575 24577 24587
mp 36 2428 24588
intro 24589
intro 24590
gen 24591
mp 24567 24574 24592
gen 24593
gen 24594
mp 41 24562 24595
intro 24596
+ 112 18
= 24598 1
+ 8993 5
= 24600 1
+ 17891 1
+ 17 112
+ 24603 1
= 24604 18577
spec 17841 17 17842
spec 24605 1 24606
= 24600 13
spec 3747 5 3748
refl 19
law 24610
subst 24608 18 17891 24609 24611
subst 24601 24602 31 24607 24612
= 1 24600
+ 8993 1
= 24615 18576
spec 3848 5 3849
spec 24616 1 24617
subst 24614 19 20 24618 24611
subst 24599 19 31 24613 24619
gen 24620
gen 24621
gen 24622
mp 35 24597 24623
intro 24624
+ 17 13
+ 135 17
= 1 24627
spec 3848 1 3849
spec 17840 5 24629
refl 26
law 24631
subst 24628 26 24626 24630 24632
= 24598 113
refl 20
law 24635
subst 24634 8 13 18120 24636
subst 24599 24626 26 24633 24637
subst 24601 20 26 24638 24618
gen 24639
gen 24640
gen 24641
mp 30 24625 24642
intro 24643
+ 18 193
+ 17 23149
= 24645 24646
imp 21 24647
all 24648
+ 8 0
+ 5 20412
= 24650 24651
ind 21
+ 18 0
= 24654 1
= 18 25
= 1 7752
refl 20412
law 24658
subst 24657 20412 1 20416 24659
subst 24656 1 20412 24660 7560
add0 8
law 24662
subst 24655 8 24651 24661 24663
mp 24652 24653 24664
+ 8993 6
= 24666 1
s 19
s 24600
= 24669 1
s 20
s 24598
= 24672 1
+ 17 9
+ 112 23162
= 24675 113
refl 24674
law 24677
subst 24676 9 23149 23170 24678
= 1 24675
addS 17 8
law 24681
subst 24680 24674 24671 24682 24678
subst 24673 24674 24646 24679 24683
= 24669 193
refl 24668
law 24686
subst 24685 19 20 2428 24687
subst 24670 24671 24646 24684 24688
addS 18 1
law 24690
subst 24667 24668 24646 24689 24691
intro 24692
gen 24693
mp 24649 24665 24694
gen 24695
gen 24696
mp 24 24644 24697
intro 24698
= 23149 20357
imp 14 24700
all 24701
= 20412 2
ind 14
= 1 13926
refl 2
law 24706
subst 24705 2 1 24128 24707
subst 24106 1 2 24708 20416
mp 24703 24704 24709
s 13
= 1 20360
spec 11 1 2428
spec 10 5 24713
subst 24712 20357 24711 24714 20428
= 23162 193
refl 9
law 24717
subst 24716 8 13 2428 24718
subst 23163 24711 20357 24715 24719
subst 23392 9 20357 24720 23167
intro 24721
gen 24722
mp 24702 24710 24723
gen 24724
mp 16 24699 24725
intro 24726
+ 6 193
s 23149
= 24728 24729
imp 10 24730
all 24731
+ 193 0
= 24733 20413
ind 10
+ 6 0
= 24736 1
subst 23334 1 20412 24660 23356
add0 193
law 24739
subst 24737 193 20413 24738 24740
mp 24734 24735 24741
+ 168 6
= 24743 1
s 7
s 20363
= 24746 1
s 9
s 23162
= 24749 193
refl 24748
law 24751
subst 24750 9 23149 23170 24752
= 24746 193
refl 24745
law 24755
subst 24754 7 9 2428 24756
subst 24747 24748 24729 24753 24757
addS 6 1
law 24759
subst 24744 24745 24729 24758 24760
intro 24761
gen 24762
mp 24732 24742 24763
gen 24764
mp 12 24727 24765
intro 24766
+ 0 193
= 24768 193
imp 3 24769
all 24770
+ 0 0
= 24772 0
ind 3
mp 24773 24774 7654
+ 0 6
= 24776 1
s 2
s 13926
= 24779 193
refl 24778
law 24781
subst 24780 2 1 2428 24782
addS 0 1
law 24784
subst 24777 24778 193 24783 24785
intro 24786
gen 24787
mp 24771 24775 24788
mp 4 24767 24789"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → (n1 = 0)) → ((((∀ n2 : Nat, ((((n0 + (Nat.succ 0)) + n2) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((((n0 + (Nat.succ 0)) + n2) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 * n5) * n1) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n1) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) + n2) = (n0 + (Nat.succ 0)))) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((n0 + (Nat.succ 0)) + n2) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((((n0 + (Nat.succ 0)) + n2) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0))))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) * n7))) + n3)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n0 + (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (((n4 * n5) * n1) = n3))))))))))) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n1))))) :=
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
