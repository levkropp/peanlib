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
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
v n2
* 10 11
s 12
+ 13 2
= 14 11
imp 15 6
all 16
imp 17 6
= 2 0
imp 18 19
+ 11 2
= 21 12
imp 22 6
all 23
imp 24 6
v n5
v n3
+ 26 27
* 10 26
= 28 29
+ 10 2
* 1 4
s 32
= 31 33
imp 34 6
all 35
imp 36 6
* 2 33
+ 38 1
= 11 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 37 44
imp 45 6
s 11
+ 47 2
v n10
* 10 49
= 48 50
imp 51 6
all 52
imp 53 6
s 4
+ 55 2
* 47 27
s 57
= 56 58
imp 59 6
all 60
imp 61 6
v n4
* 2 58
+ 64 4
= 63 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 62 70
imp 71 6
* 47 4
s 73
+ 74 2
s 47
* 76 27
s 77
= 75 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 73
= 63 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
imp 72 91
imp 54 92
all 93
all 94
s 26
+ 96 2
v n8
* 10 98
s 99
* 100 4
s 101
= 97 102
imp 103 6
all 104
imp 105 6
* 2 102
+ 107 26
= 11 108
imp 109 6
all 110
imp 111 6
imp 112 6
imp 106 113
imp 114 6
imp 115 6
imp 95 116
imp 117 6
imp 118 6
imp 46 119
imp 120 6
imp 121 6
all 122
imp 123 6
imp 124 6
all 125
imp 126 6
= 48 49
imp 128 6
all 129
imp 130 6
imp 131 92
all 132
all 133
s 63
+ 135 2
s 98
* 137 4
s 138
= 136 139
imp 140 6
all 141
imp 142 6
* 2 139
+ 144 63
= 11 145
imp 146 6
all 147
imp 148 6
imp 149 6
imp 143 150
imp 151 6
imp 152 6
imp 134 153
imp 154 6
imp 155 6
imp 46 156
imp 157 6
imp 158 6
all 159
imp 160 6
imp 161 6
all 162
imp 163 6
= 48 98
imp 165 6
all 166
imp 167 6
imp 168 92
all 169
all 170
s 27
+ 172 2
v n6
s 174
* 175 4
s 176
= 173 177
imp 178 6
all 179
imp 180 6
* 2 177
+ 182 27
= 11 183
imp 184 6
all 185
imp 186 6
imp 187 6
imp 181 188
imp 189 6
imp 190 6
imp 171 191
imp 192 6
imp 193 6
imp 46 194
imp 195 6
imp 196 6
all 197
imp 198 6
imp 199 6
all 200
imp 201 6
* 4 2
* 203 63
= 204 11
imp 205 6
imp 202 206
imp 207 6
imp 208 6
imp 164 209
imp 210 6
imp 211 6
imp 127 212
imp 213 6
imp 214 6
imp 30 215
imp 216 6
imp 217 6
all 218
imp 219 6
imp 220 6
all 221
imp 222 6
imp 223 6
all 224
imp 225 6
imp 226 6
all 227
imp 228 6
imp 25 229
imp 230 6
imp 20 231
imp 232 6
= 31 4
imp 234 6
all 235
imp 236 6
imp 233 237
all 238
imp 9 239
all 240"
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
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
= 0 0
imp 186 238
+ 127 112
v n5
= 240 241
s 51
+ 243 1
* 51 5
s 245
= 244 246
imp 247 89
all 248
imp 249 89
* 1 246
+ 251 51
= 17 252
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
v n10
= 169 260
imp 261 89
all 262
imp 263 89
* 168 112
s 265
= 7 266
imp 267 89
all 268
imp 269 89
* 1 266
+ 271 5
= 127 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
* 168 5
s 280
+ 281 1
s 168
* 283 112
s 284
= 282 285
imp 286 89
all 287
imp 288 89
* 1 285
+ 290 280
= 127 291
imp 292 89
all 293
imp 294 89
imp 295 89
imp 289 296
imp 297 89
imp 279 298
imp 264 299
all 300
all 301
s 241
+ 303 1
v n8
s 305
* 306 5
s 307
= 304 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 241
= 17 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
imp 321 89
imp 302 322
imp 323 89
imp 324 89
imp 259 325
imp 326 89
imp 327 89
all 328
imp 329 89
imp 330 89
all 331
imp 332 89
v n9
= 169 334
imp 335 89
all 336
imp 337 89
imp 338 299
all 339
all 340
s 127
+ 342 1
v n7
s 344
* 345 5
s 346
= 343 347
imp 348 89
all 349
imp 350 89
* 1 347
+ 352 127
= 17 353
imp 354 89
all 355
imp 356 89
imp 357 89
imp 351 358
imp 359 89
imp 360 89
imp 341 361
imp 362 89
imp 363 89
imp 259 364
imp 365 89
imp 366 89
all 367
imp 368 89
imp 369 89
all 370
imp 371 89
= 169 305
imp 373 89
all 374
imp 375 89
imp 376 299
all 377
all 378
s 112
+ 380 1
v n6
s 382
* 383 5
s 384
= 381 385
imp 386 89
all 387
imp 388 89
* 1 385
+ 390 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 389 396
imp 397 89
imp 398 89
imp 379 399
imp 400 89
imp 401 89
imp 259 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
* 59 0
= 411 17
imp 412 89
imp 410 413
imp 414 89
imp 415 89
imp 372 416
imp 417 89
imp 418 89
imp 333 419
imp 420 89
imp 421 89
imp 242 422
imp 423 89
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
imp 430 89
all 431
imp 432 89
imp 433 89
all 434
imp 435 89
imp 204 436
imp 437 89
imp 239 438
imp 439 89
imp 186 440
all 441
all 442
= 169 0
imp 444 89
all 445
imp 446 89
imp 447 299
all 448
all 449
imp 259 89
imp 450 451
imp 452 89
imp 453 89
imp 259 454
imp 455 89
imp 456 89
all 457
imp 458 89
imp 459 89
all 460
imp 461 89
= 231 6
imp 463 89
all 464
imp 465 89
all 466
= 231 17
imp 468 89
all 469
imp 470 89
= 231 69
imp 472 89
all 473
imp 474 89
imp 235 475
imp 471 476
all 477
all 478
* 112 1
= 480 17
imp 481 89
all 482
imp 483 89
= 480 69
imp 485 89
all 486
imp 487 89
imp 484 488
all 489
all 490
all 491
imp 173 108
all 493
all 494
= 25 69
imp 496 89
all 497
imp 498 89
imp 235 499
all 500
all 501
= 8 112
imp 503 89
all 504
imp 505 89
= 59 17
imp 507 89
all 508
imp 509 89
imp 506 510
imp 235 511
all 512
imp 121 89
imp 513 514
imp 515 89
imp 516 89
imp 235 517
imp 518 89
imp 519 89
all 520
imp 521 89
all 522
all 523
= 7 380
imp 525 89
all 526
imp 527 89
* 380 1
+ 529 5
= 530 17
imp 531 89
all 532
imp 533 89
imp 534 89
imp 528 535
imp 536 89
imp 537 89
all 538
imp 539 89
all 540
all 541
* 266 1
+ 543 5
= 544 127
imp 545 89
all 546
imp 547 89
imp 548 89
imp 270 549
imp 550 89
imp 551 279
all 552
all 553
all 554
all 555
imp 279 89
all 557
imp 558 89
all 559
all 560
all 561
* 5 5
* 5 563
s 564
= 58 565
imp 566 89
all 567
imp 568 89
imp 235 569
all 570
* 112 17
* 572 59
* 148 70
= 573 574
all 575
all 576
all 577
all 578
= 231 127
imp 580 89
all 581
imp 582 89
= 8 127
imp 584 89
all 585
imp 586 89
= 59 241
imp 588 89
all 589
imp 590 89
imp 587 591
imp 235 592
all 593
= 25 112
imp 595 89
all 596
imp 597 89
= 7 17
imp 599 89
all 600
imp 601 89
* 168 241
s 603
* 604 5
* 380 241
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
imp 235 640
all 641
= 7 112
imp 643 89
all 644
imp 645 89
* 6 127
s 647
* 648 1
* 380 127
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
imp 471 663
all 664
all 665
s 529
+ 572 5
* 667 668
+ 17 669
* 1 668
+ 671 17
* 672 380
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
= 241 685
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
+ 241 5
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
= 231 112
imp 713 89
all 714
imp 715 89
= 59 127
imp 717 89
all 718
imp 719 89
imp 506 720
imp 235 721
all 722
= 5 685
imp 724 89
all 725
imp 726 89
imp 727 89
imp 683 728
imp 729 89
= 169 241
imp 731 89
all 732
imp 733 89
* 168 382
s 735
= 7 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 5
= 344 742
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
imp 506 766
imp 723 767
imp 716 768
all 769
all 770
all 771
all 772
imp 279 587
all 774
all 775
all 776
all 777
imp 200 602
all 779
all 780
= 343 303
imp 782 89
all 783
imp 784 89
* 342 5
+ 786 112
= 787 241
* 342 1
+ 789 17
= 790 241
imp 791 204
imp 788 792
imp 785 793
all 794
all 795
all 796
all 797
all 798
all 799
= 169 380
imp 801 89
all 802
imp 803 89
+ 529 17
= 805 127
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
= 530 127
imp 813 89
all 814
imp 815 89
imp 816 89
imp 528 817
imp 818 89
imp 819 104
imp 812 820
all 821
all 822
all 823
all 824
imp 279 551
all 826
all 827
all 828
all 829
= 7 651
imp 831 89
all 832
imp 833 89
+ 684 5
= 241 835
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
imp 513 876
imp 235 877
all 878
all 879
all 880
all 881
s 786
= 381 883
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
= 169 382
imp 897 89
all 898
imp 899 89
* 168 344
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 305 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 279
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
* 168 305
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 334 940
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
= 241 861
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
imp 900 299
all 973
all 974
imp 896 89
imp 975 976
imp 977 89
imp 978 89
imp 259 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 383
imp 988 89
all 989
imp 990 89
imp 991 299
all 992
all 993
* 342 112
s 995
+ 996 1
s 342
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
imp 259 1017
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
+ 241 112
= 1033 382
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 299
all 1040
all 1041
s 334
* 1043 5
s 1044
= 304 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 241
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
imp 259 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 343 308
imp 1071 89
all 1072
imp 1073 89
+ 313 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 302 1083
imp 1084 89
imp 1085 89
imp 259 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 345 1
= 1097 382
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 382 1
= 1104 344
imp 1105 89
all 1106
imp 1107 89
+ 334 112
= 1109 260
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 299
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 304 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 241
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
imp 259 1139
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
imp 1152 299
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 343 1159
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
imp 259 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 305
= 1185 17
imp 1186 89
imp 410 1187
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
imp 410 1215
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
= 304 347
imp 1235 89
all 1236
imp 1237 89
+ 352 241
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 341 1247
imp 1248 89
imp 1249 89
imp 259 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 343 246
imp 1259 89
all 1260
imp 1261 89
+ 251 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 450 1271
imp 1272 89
imp 1273 89
imp 259 1274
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
imp 410 1285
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
= 381 246
imp 1318 89
all 1319
imp 1320 89
+ 251 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 450 1330
imp 1331 89
imp 1332 89
imp 259 1333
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
= 381 1000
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
imp 259 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 344
imp 1369 89
all 1370
imp 1371 89
imp 1372 299
all 1373
all 1374
* 303 5
s 1376
= 381 1377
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
imp 259 1394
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
= 343 1377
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
imp 259 1429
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
imp 410 1096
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
+ 380 17
= 1455 127
= 304 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 241
imp 1463 89
all 1464
imp 1465 89
+ 344 112
= 1467 305
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 299
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 304 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 241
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
imp 259 1495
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
imp 1507 299
all 1508
all 1509
s 260
* 1511 5
s 1512
= 343 1513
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
imp 259 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 241
= 1539 17
imp 1540 89
imp 410 1541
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
= 304 342
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 343 241
imp 1574 89
all 1575
imp 1576 89
+ 345 112
= 1578 305
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 299
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 343 1589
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
imp 259 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 410 1615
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
s 303
+ 1643 1
= 1644 342
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 306
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 299
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 304 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 241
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
imp 259 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 241 127
* 59 1686
= 1687 17
imp 1688 89
imp 410 1689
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
imp 987 235
all 1725
all 1726
= 381 17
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
= 343 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 382 112
= 1771 344
= 304 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 241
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
imp 259 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 343 1045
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
imp 259 1812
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
= 240 127
imp 372 1288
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
= 343 380
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 381 127
imp 1908 89
all 1909
imp 1910 89
+ 383 112
= 1912 344
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 299
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 343 1923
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
imp 259 1940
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
= 1973 380
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 381 342
imp 1979 89
all 1980
imp 1981 89
= 1912 345
= 304 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 241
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
imp 259 1999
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
imp 1756 235
imp 598 2043
all 2044
all 2045
all 2046
s 133
+ 2048 1
= 2049 135
imp 2050 89
all 2051
imp 2052 89
imp 108 2053
imp 1765 2054
all 2055
all 2056
all 2057
all 2058
= 17 0
imp 1648 2060
* 59 382
= 2062 17
imp 2063 89
imp 410 2064
imp 2065 89
imp 2066 89
imp 1614 2067
imp 2068 89
imp 2069 89
imp 1685 2070
imp 2071 89
imp 2072 89
imp 1650 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 785 2087
imp 2088 89
imp 2061 2089
imp 2090 89
= 17 8
imp 1642 2092
imp 1568 2093
imp 2091 2094
all 2095
all 2096
all 2097
all 2098
all 2099
= 113 342
imp 2101 89
all 2102
imp 2103 89
= 1973 112
imp 2105 89
all 2106
imp 2107 89
imp 2108 191
= 1771 345
imp 2007 1848
imp 2111 89
imp 2112 89
imp 2110 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2104 2127
imp 2128 89
imp 2109 2129
imp 2130 89
imp 2131 186
imp 1844 2132
imp 2104 2133
imp 716 2134
all 2135
all 2136
all 2137
all 2138
= 244 5
imp 2140 89
all 2141
imp 2142 89
imp 1756 2143
imp 955 2144
imp 471 2145
all 2146
all 2147
all 2148
* 243 17
s 2150
+ 2151 1
= 2152 17
imp 2153 89
all 2154
imp 2155 89
imp 2156 191
= 25 2150
imp 2158 89
all 2159
imp 2160 89
* 243 241
= 1033 2162
* 243 260
= 169 2164
imp 2165 89
all 2166
imp 2167 89
imp 2168 299
all 2169
all 2170
* 243 305
s 2172
* 2173 5
s 2174
= 304 2175
imp 2176 89
all 2177
imp 2178 89
* 1 2175
+ 2180 241
= 17 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2179 2186
imp 2187 89
imp 2188 89
imp 2171 2189
imp 2190 89
imp 2191 89
imp 259 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 1735
imp 2201 89
imp 2202 89
imp 2163 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2161 2217
imp 2218 89
imp 2157 2219
imp 2220 89
= 169 2150
imp 2222 89
all 2223
imp 2224 89
* 243 112
= 381 2226
imp 2227 89
all 2228
imp 2229 89
s 2226
+ 2231 1
= 2232 112
imp 2233 89
all 2234
imp 2235 89
imp 2236 191
= 113 2226
imp 2238 89
all 2239
imp 2240 89
* 243 382
= 1771 2242
* 243 1035
= 169 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 299
all 2249
all 2250
* 243 334
s 2252
* 2253 5
s 2254
= 304 2255
imp 2256 89
all 2257
imp 2258 89
* 1 2255
+ 2260 241
= 17 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2259 2266
imp 2267 89
imp 2268 89
imp 2251 2269
imp 2270 89
imp 2271 89
imp 259 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 1848
imp 2281 89
imp 2282 89
imp 2243 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2241 2297
imp 2298 89
imp 2237 2299
imp 2300 89
imp 2301 2143
imp 2230 2302
imp 716 2303
* 243 127
= 169 2305
imp 2306 89
all 2307
imp 2308 89
s 2305
+ 2310 1
= 2311 17
imp 2312 89
all 2313
imp 2314 89
imp 2315 191
= 25 2305
imp 2317 89
all 2318
imp 2319 89
* 243 344
= 1033 2321
* 243 1156
= 169 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 299
all 2328
all 2329
s 2164
* 2331 5
s 2332
= 304 2333
imp 2334 89
all 2335
imp 2336 89
* 1 2333
+ 2338 241
= 17 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2337 2344
imp 2345 89
imp 2346 89
imp 2330 2347
imp 2348 89
imp 2349 89
imp 259 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 1735
imp 2359 89
imp 2360 89
imp 2322 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2320 2375
imp 2376 89
imp 2316 2377
imp 2378 89
imp 2379 2143
imp 2309 2380
imp 471 2381
all 2382
* 243 5
hyp
spec 2148 2384 2385
spec 2383 5 2386
spec 2304 1 2387
mp 471 2388 2385
+ 0 17
s 2390
+ 2391 1
= 2392 2150
imp 2393 89
all 2394
imp 2395 89
= 169 2391
imp 2397 89
all 2398
imp 2399 89
s 1233
= 381 2401
imp 2402 89
all 2403
imp 2404 89
+ 2401 1
= 2406 5
imp 2407 89
all 2408
imp 2409 89
= 381 5
imp 2411 89
all 2412
imp 2413 89
imp 2410 2414
imp 2405 2415
= 343 17
imp 2417 89
all 2418
imp 2419 89
= 343 5
imp 2421 89
all 2422
imp 2423 89
imp 108 2424
imp 2420 2425
all 2426
+ 0 5
s 2428
spec 125 6 2385
spec 2427 2429 2430
spec 2416 2384 2431
= 6 2429
= 168 1
imp 2434 2414
spec 110 6 2385
spec 2435 2429 2436
+ 51 5
= 1 2391
= 2391 1
+ 5 51
= 25 42
spec 15 5 2385
spec 2442 51 2443
+ 17 51
= 1 2445
= 2445 1
+ 5 0
s 2448
+ 17 0
s 2450
= 2451 193
add0 5
law 2453
refl 2449
law 2455
subst 2452 2448 5 2454 2456
addS 5 0
law 2458
subst 2447 2449 6 2457 2459
refl 2441
law 2461
subst 2446 2441 6 2460 2462
= 2391 193
spec 3 5 2385
refl 2429
law 2466
subst 2464 2428 5 2465 2467
subst 2440 6 2441 2463 2468
subst 2440 2441 2438 2444 2469
subst 2439 2429 2438 2470 2467
subst 2434 2441 2438 2444 2463
subst 2434 2438 2429 2471 2472
mp 2433 2437 2473
mp 2400 2432 2474
+ 17 17
+ 2476 1
= 2477 2150
imp 2478 89
all 2479
imp 2480 89
= 2392 2476
imp 2482 89
all 2483
imp 2484 89
+ 112 112
= 2406 2486
imp 2487 89
all 2488
imp 2489 89
+ 2486 1
= 2491 5
imp 2492 89
all 2493
imp 2494 89
imp 2495 2410
imp 2490 2496
+ 0 127
s 2498
+ 2499 1
= 2500 17
imp 2501 89
all 2502
imp 2503 89
= 2500 5
imp 2505 89
all 2506
imp 2507 89
imp 108 2508
imp 2504 2509
all 2510
+ 5 5
spec 125 2429 2385
spec 2511 2512 2513
spec 2497 2384 2514
= 25 17
imp 2516 89
all 2517
imp 2518 89
= 2406 135
imp 2520 89
all 2521
imp 2522 89
imp 121 2523
imp 716 2524
+ 127 5
= 2392 2526
imp 2527 89
all 2528
imp 2529 89
imp 108 2530
imp 583 2531
all 2532
= 2392 135
imp 2534 89
all 2535
imp 2536 89
imp 108 2537
imp 716 2538
all 2539
all 2540
spec 2058 0 2385
spec 2541 5 2542
spec 2533 5 2543
spec 2525 5 2544
mp 471 2545 2385
spec 92 5 2385
mp 2519 2546 2547
mp 2485 2515 2548
= 2512 2384
= 2476 1
imp 2551 2495
spec 110 2512 2385
spec 2552 2384 2553
= 1 2150
= 2150 1
+ 51 51
* 2557 5
* 2557 17
= 2559 1
+ 245 245
* 51 17
+ 2562 2562
= 2563 1
+ 5 245
+ 17 2562
= 2566 25
spec 56 5 2385
refl 2565
law 2569
subst 2567 245 5 2568 2570
+ 1 2562
= 2563 2572
refl 2561
law 2574
subst 2573 245 5 2568 2575
subst 2564 2565 2512 2571 2576
* 2557 1
+ 55 55
= 2578 2579
* 2438 1
+ 55 59
= 2581 2582
all 2583
spec 80 51 2385
spec 2584 51 2585
spec 2580 5 2586
subst 2560 2561 2512 2577 2587
* 1 17
= 2150 2589
= 1 2557
= 2557 1
+ 51 0
s 2593
= 2594 193
add0 51
law 2596
refl 2594
law 2598
subst 2595 2593 51 2597 2599
addS 51 0
law 2601
subst 2592 2594 243 2600 2602
refl 2557
law 2604
subst 2591 2557 243 2603 2605
refl 2384
law 2607
subst 2590 243 2557 2606 2608
subst 2556 2558 2512 2588 2609
subst 2555 2384 2512 2610 2608
mp 2550 2554 2611
mp 2481 2549 2612
mp 2396 2475 2613
mp 2225 2389 2614
mp 2221 2615 2385
intro 2616
gen 2617
intro 2618
gen 2619
intro 2620
= 112 193
imp 2622 89
all 2623
spec 236 17 2385
imp 121 235
imp 716 2626
imp 108 235
imp 471 2628
all 2629
spec 125 51 2385
spec 2630 5 2631
spec 2627 17 2632
mp 471 2633 2385
= 25 168
imp 2635 89
all 2636
imp 2637 89
= 113 380
imp 2639 89
all 2640
imp 2641 89
imp 2414 121
imp 2642 2643
= 128 17
imp 2645 89
all 2646
imp 2647 89
imp 108 853
imp 2648 2649
all 2650
spec 125 5 2385
spec 2651 6 2652
spec 2644 17 2653
spec 102 5 2385
mp 2638 2654 2655
mp 955 2656 2385
mp 598 2634 2657
mp 716 2625 2658
= 244 17
imp 2660 89
all 2661
imp 2662 89
= 169 127
imp 2664 89
all 2665
imp 2666 89
imp 2667 191
= 1467 241
imp 1538 1618
imp 2670 89
imp 2671 89
imp 333 2672
imp 2673 89
imp 2674 89
imp 2669 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2648 2689
imp 2690 89
imp 2668 2691
imp 2692 89
imp 2693 89
all 2694
spec 2041 1 2385
spec 2040 17 2696
= 244 112
imp 2698 89
all 2699
imp 2700 89
= 244 6
imp 2702 89
all 2703
imp 2704 89
= 244 168
imp 2706 89
all 2707
imp 2708 89
imp 186 2143
imp 2709 2710
imp 108 2143
imp 2663 2712
all 2713
spec 125 243 2385
spec 2714 193 2715
spec 2711 17 2716
imp 235 2705
spec 175 51 2385
spec 2718 1 2719
+ 241 1
= 2721 112
imp 2722 89
all 2723
imp 2724 89
= 381 241
imp 2726 89
all 2727
imp 2728 89
imp 2729 191
+ 305 112
= 2731 382
= 343 1478
imp 2733 89
all 2734
imp 2735 89
+ 1483 127
= 17 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2736 2742
imp 2743 89
imp 2744 89
imp 1475 2745
imp 2746 89
imp 2747 89
imp 259 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 1618
imp 2757 89
imp 2758 89
imp 1070 2759
imp 2760 89
imp 2761 89
imp 2732 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2725 2776
imp 2777 89
imp 2730 2778
imp 2779 89
imp 2780 235
imp 2725 2781
= 25 127
imp 2783 89
all 2784
imp 2785 89
imp 2420 191
= 1033 344
imp 1796 1735
imp 2789 89
imp 2790 89
imp 2788 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2786 2805
imp 2806 89
imp 2787 2807
imp 2808 89
imp 2809 235
imp 2786 2810
all 2811
spec 2046 5 2385
spec 2812 112 2813
spec 2782 1 2814
= 343 168
imp 2816 89
all 2817
imp 2818 89
= 304 6
imp 2820 89
all 2821
imp 2822 89
= 2721 5
imp 2824 89
all 2825
imp 2826 89
imp 2823 2827
spec 494 112 2385
spec 2828 5 2829
= 304 5
imp 2831 89
all 2832
imp 2833 89
subst 2834 127 6 2385 2385
mp 2819 2830 2835
mp 2648 2815 2836
mp 2693 2837 2385
mp 235 2720 2838
mp 2705 2717 2839
+ 283 1
= 2841 127
imp 2842 89
all 2843
imp 2844 89
imp 2845 2060
= 128 168
imp 2847 89
all 2848
imp 2849 89
= 1467 303
= 169 1511
imp 2852 89
all 2853
imp 2854 89
imp 2855 299
all 2856
all 2857
s 306
* 2859 5
s 2860
= 304 2861
imp 2862 89
all 2863
imp 2864 89
* 1 2861
+ 2866 241
= 17 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2865 2872
imp 2873 89
imp 2874 89
imp 2858 2875
imp 2876 89
imp 2877 89
imp 259 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 1538 2067
imp 2887 89
imp 2888 89
imp 2886 2889
imp 2890 89
imp 2891 89
imp 2851 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2850 2906
imp 2907 89
imp 2846 2908
imp 2909 89
= 231 241
imp 2911 89
all 2912
imp 2913 89
= 2721 380
imp 2915 89
all 2916
imp 2917 89
imp 2729 1461
imp 2756 1544
imp 2920 89
imp 2921 89
imp 1070 2922
imp 2923 89
imp 2924 89
imp 2732 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2725 2939
imp 2940 89
imp 2919 2941
imp 2942 89
s 380
+ 2944 1
= 2945 241
imp 2946 89
all 2947
imp 2948 89
imp 2949 191
= 2731 383
= 304 1923
imp 2952 89
all 2953
imp 2954 89
+ 1928 241
= 17 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2955 2961
imp 2962 89
imp 2963 89
imp 1920 2964
imp 2965 89
imp 2966 89
imp 259 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 2759
imp 2976 89
imp 2977 89
imp 2951 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2918 2992
imp 2993 89
imp 2950 2994
imp 2995 89
imp 2996 186
imp 2943 2997
imp 2918 2998
imp 2914 2999
= 231 382
imp 3001 89
all 3002
imp 3003 89
= 1104 342
imp 3005 89
all 3006
imp 3007 89
= 343 382
imp 3009 89
all 3010
imp 3011 89
imp 3012 1461
= 1104 127
imp 3014 89
all 3015
imp 3016 89
= 1109 344
imp 1184 1544
imp 3019 89
imp 3020 89
imp 1796 3021
imp 3022 89
imp 3023 89
imp 3018 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3017 3038
imp 3039 89
imp 3013 3040
imp 3041 89
= 1973 382
imp 3043 89
all 3044
imp 3045 89
imp 3046 191
= 1109 345
imp 1184 1618
imp 3049 89
imp 3050 89
imp 2007 3051
imp 3052 89
imp 3053 89
imp 3048 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3008 3068
imp 3069 89
imp 3047 3070
imp 3071 89
imp 3072 186
imp 3042 3073
imp 3008 3074
imp 3004 3075
all 3076
= 113 303
imp 3078 89
all 3079
imp 3080 89
= 304 112
imp 3082 89
all 3083
imp 3084 89
imp 3085 1461
= 113 241
imp 3087 89
all 3088
imp 3089 89
= 1771 305
imp 1503 1823
imp 3092 89
imp 3093 89
imp 3091 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3090 3108
imp 3109 89
imp 3086 3110
imp 3111 89
= 1644 112
imp 3113 89
all 3114
imp 3115 89
imp 3116 191
= 1771 306
imp 1685 1848
imp 3119 89
imp 3120 89
imp 3118 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3081 3135
imp 3136 89
imp 3117 3137
imp 3138 89
imp 3139 186
imp 3112 3140
imp 3081 3141
imp 716 3142
all 3143
all 3144
spec 2138 5 2385
spec 3145 112 3146
spec 3077 1 3147
spec 3000 17 3148
mp 583 3149 2385
= 128 342
imp 3151 89
all 3152
imp 3153 89
= 2721 303
imp 3155 89
all 3156
imp 3157 89
imp 2834 2827
imp 3158 3159
= 1104 17
imp 3161 89
all 3162
imp 3163 89
= 1104 5
imp 3165 89
all 3166
imp 3167 89
imp 108 3168
imp 3164 3169
all 3170
spec 125 112 2385
spec 3171 380 3172
spec 3160 6 3173
spec 102 112 2385
mp 3154 3174 3175
mp 2819 3176 2835
mp 2850 3150 3177
mp 2693 3178 2385
= 7 241
imp 3180 89
all 3181
imp 3182 89
= 112 0
imp 3183 3184
= 2731 127
* 59 344
= 3187 17
imp 3188 89
imp 410 3189
imp 3190 89
imp 3191 89
imp 2756 3192
imp 3193 89
imp 3194 89
imp 1258 3195
imp 3196 89
imp 3197 89
imp 3186 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 2827 3212
imp 3213 89
imp 3185 3214
imp 3215 89
subst 3216 127 6 2385 2385
mp 2910 3179 3217
mp 646 2840 3218
mp 2701 2385 3219
intro 3220
gen 3221
mp 2695 2697 3222
intro 3223
dne 3224
mp 2663 2385 3225
intro 3226
gen 3227
mp 2624 2659 3228
intro 3229
dne 3230
intro 3231
intro 3232
intro 3233
gen 3234
gen 3235
gen 3236
mp 2149 2621 3237
intro 3238
mp 716 2625 2385
+ 383 1
= 3241 17
imp 3242 89
all 3243
imp 3244 89
imp 3245 191
= 25 382
imp 3247 89
all 3248
imp 3249 89
= 1033 334
= 304 1159
imp 3252 89
all 3253
imp 3254 89
+ 1164 241
= 17 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3255 3261
imp 3262 89
imp 3263 89
imp 1155 3264
imp 3265 89
imp 3266 89
imp 259 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 1735
imp 3276 89
imp 3277 89
imp 3251 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3250 3292
imp 3293 89
imp 3246 3294
imp 3295 89
imp 3296 89
all 3297
= 1097 17
imp 3299 89
all 3300
imp 3301 89
imp 3302 191
= 25 344
imp 3304 89
all 3305
imp 3306 89
= 1033 260
imp 1147 1735
imp 3309 89
imp 3310 89
imp 3308 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3307 3325
imp 3326 89
imp 3303 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
spec 2041 127 2385
spec 3332 1 3333
= 2500 112
imp 3335 89
all 3336
imp 3337 89
= 343 2499
imp 3339 89
all 3340
imp 3341 89
+ 0 241
s 3343
= 304 3344
imp 3345 89
all 3346
imp 3347 89
+ 3344 1
= 3349 5
imp 3350 89
all 3351
imp 3352 89
imp 3353 2834
imp 3348 3354
= 3241 5
imp 3356 89
all 3357
imp 3358 89
imp 108 3359
imp 3245 3360
all 3361
spec 125 380 2385
spec 3362 2401 3363
spec 3355 17 3364
= 380 2401
= 342 1
imp 3367 2834
spec 110 380 2385
spec 3368 2401 3369
+ 51 112
= 1 2499
= 2499 1
+ 112 51
+ 1 127
= 128 3375
spec 15 112 2385
spec 3376 51 3377
+ 127 51
= 1 3379
= 3379 1
+ 112 0
s 3382
+ 127 0
s 3384
= 3385 193
add0 112
law 3387
refl 3383
law 3389
subst 3386 3382 112 3388 3390
addS 112 0
law 3392
subst 3381 3383 380 3391 3393
refl 3374
law 3395
subst 3380 3374 380 3394 3396
= 2499 193
spec 3 112 2385
refl 2401
law 3400
subst 3398 1233 112 3399 3401
subst 3373 380 3374 3397 3402
subst 3373 3374 3371 3378 3403
subst 3372 2401 3371 3404 3401
subst 3367 3374 3371 3378 3397
subst 3367 3371 2401 3405 3406
mp 3366 3370 3407
mp 3342 3365 3408
+ 5 127
+ 3410 1
= 3411 112
imp 3412 89
all 3413
imp 3414 89
= 2500 3410
imp 3416 89
all 3417
imp 3418 89
+ 17 241
= 3349 3420
imp 3421 89
all 3422
imp 3423 89
+ 3420 1
= 3425 5
imp 3426 89
all 3427
imp 3428 89
imp 3429 3353
imp 3424 3430
+ 0 382
s 3432
+ 3433 1
= 3434 17
imp 3435 89
all 3436
imp 3437 89
= 3434 5
imp 3439 89
all 3440
imp 3441 89
imp 108 3442
imp 3438 3443
all 3444
+ 1 112
spec 125 2401 2385
spec 3445 3446 3447
spec 3431 17 3448
= 128 127
imp 3450 89
all 3451
imp 3452 89
= 3349 18
imp 3454 89
all 3455
imp 3456 89
imp 2827 3457
imp 471 3458
spec 2541 1 2542
spec 2540 112 3460
spec 3459 112 3461
= 113 344
imp 3463 89
all 3464
imp 3465 89
= 1097 112
imp 3467 89
all 3468
imp 3469 89
imp 3470 191
= 1771 260
imp 1147 1848
imp 3473 89
imp 3474 89
imp 3472 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3466 3489
imp 3490 89
imp 3471 3491
imp 3492 89
imp 3493 235
imp 3466 3494
= 25 305
imp 3496 89
all 3497
imp 3498 89
+ 306 1
= 3500 17
imp 3501 89
all 3502
imp 3503 89
imp 3504 191
= 1033 1035
v n16
= 169 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 299
all 3512
all 3513
s 1148
* 3515 5
s 3516
= 304 3517
imp 3518 89
all 3519
imp 3520 89
* 1 3517
+ 3522 241
= 17 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 3521 3528
imp 3529 89
imp 3530 89
imp 3514 3531
imp 3532 89
imp 3533 89
imp 259 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 1735
imp 3543 89
imp 3544 89
imp 3506 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3499 3559
imp 3560 89
imp 3505 3561
imp 3562 89
imp 3563 235
imp 3499 3564
all 3565
spec 2046 241 2385
spec 3566 5 3567
spec 3495 1 3568
= 381 6
imp 3570 89
all 3571
imp 3572 89
imp 3573 121
spec 494 5 2385
spec 3574 241 3575
= 8 345
imp 3577 89
all 3578
imp 3579 89
subst 3580 127 6 2385 2385
mp 991 3576 3581
mp 3250 3569 3582
mp 3296 3583 2385
mp 235 3462 3584
spec 92 112 2385
mp 3453 3585 3586
mp 3419 3449 3587
= 3446 17
= 3410 1
imp 3590 3429
spec 110 3446 2385
spec 3591 17 3592
= 1 112
= 3241 168
imp 3595 89
all 3596
imp 3597 89
imp 3598 3184
+ 303 112
= 3600 334
= 343 2861
imp 3602 89
all 3603
imp 3604 89
+ 2866 127
= 17 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 3605 3611
imp 3612 89
imp 3613 89
imp 2858 3614
imp 3615 89
imp 3616 89
imp 259 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 3192
imp 3626 89
imp 3627 89
imp 3275 3628
imp 3629 89
imp 3630 89
imp 3601 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 900 3645
imp 3646 89
imp 3599 3647
imp 3648 89
s 383
+ 3650 1
= 3651 168
imp 3652 89
all 3653
imp 3654 89
imp 3655 2060
= 3600 1043
= 169 3515
imp 3658 89
all 3659
imp 3660 89
imp 3661 299
all 3662
all 3663
s 1157
* 3665 5
s 3666
= 304 3667
imp 3668 89
all 3669
imp 3670 89
* 1 3667
+ 3672 241
= 17 3673
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3671 3678
imp 3679 89
imp 3680 89
imp 3664 3681
imp 3682 89
imp 3683 89
imp 259 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3625 2067
imp 3693 89
imp 3694 89
imp 3692 3695
imp 3696 89
imp 3697 89
imp 3657 3698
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
imp 991 3712
imp 3713 89
imp 3656 3714
imp 3715 89
s 345
+ 3717 1
= 3718 380
imp 3719 89
all 3720
imp 3721 89
imp 3722 3184
= 381 345
imp 3724 89
all 3725
imp 3726 89
= 1912 1511
s 1111
= 169 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 299
all 3734
all 3735
s 1120
* 3737 5
s 3738
= 304 3739
imp 3740 89
all 3741
imp 3742 89
* 1 3739
+ 3744 241
= 17 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 3743 3750
imp 3751 89
imp 3752 89
imp 3736 3753
imp 3754 89
imp 3755 89
imp 259 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 1948 3192
imp 3765 89
imp 3766 89
imp 3764 3767
imp 3768 89
imp 3769 89
imp 3728 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3727 3784
imp 3785 89
imp 3723 3786
imp 3787 89
imp 3470 1461
imp 1147 1823
imp 3790 89
imp 3791 89
imp 3472 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3466 3806
imp 3807 89
imp 3789 3808
imp 3809 89
= 1097 380
imp 3811 89
all 3812
imp 3813 89
imp 3814 191
= 381 344
imp 3816 89
all 3817
imp 3818 89
= 1912 260
imp 1147 1951
imp 3821 89
imp 3822 89
imp 3820 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3819 3837
imp 3838 89
imp 3815 3839
imp 3840 89
= 112 8
imp 3841 3842
imp 3810 3843
imp 3788 3844
+ 2859 1
= 3846 342
imp 3847 89
all 3848
imp 3849 89
imp 3850 1102
= 343 306
imp 3852 89
all 3853
imp 3854 89
= 1578 1476
s 3507
= 169 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 299
all 3862
all 3863
s 3515
* 3865 5
s 3866
= 304 3867
imp 3868 89
all 3869
imp 3870 89
* 1 3867
+ 3872 241
= 17 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 3871 3878
imp 3879 89
imp 3880 89
imp 3864 3881
imp 3882 89
imp 3883 89
imp 259 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 1614 1190
imp 3893 89
imp 3894 89
imp 3892 3895
imp 3896 89
imp 3897 89
imp 3856 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3855 3912
imp 3913 89
imp 3851 3914
imp 3915 89
= 3500 127
imp 3917 89
all 3918
imp 3919 89
imp 3920 1461
= 128 305
imp 3922 89
all 3923
imp 3924 89
= 1467 1035
imp 3542 1547
imp 3927 89
imp 3928 89
imp 3926 3929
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
imp 3925 3943
imp 3944 89
imp 3921 3945
imp 3946 89
= 3500 342
imp 3948 89
all 3949
imp 3950 89
imp 3951 191
= 343 305
imp 3953 89
all 3954
imp 3955 89
= 1578 1035
imp 3542 1621
imp 3958 89
imp 3959 89
imp 3957 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3956 3974
imp 3975 89
imp 3952 3976
imp 3977 89
= 127 8
imp 3978 3979
imp 3947 3980
imp 3916 3981
all 3982
+ 1921 1
= 3984 303
imp 3985 89
all 3986
imp 3987 89
imp 3988 2060
= 304 1043
imp 3990 89
all 3991
imp 3992 89
+ 306 112
= 3994 1157
v n17
s 3996
= 169 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 299
all 4002
all 4003
s 3729
* 4005 5
s 4006
= 304 4007
imp 4008 89
all 4009
imp 4010 89
* 1 4007
+ 4012 241
= 17 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4011 4018
imp 4019 89
imp 4020 89
imp 4004 4021
imp 4022 89
imp 4023 89
imp 259 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
= 343 1660
imp 4033 89
all 4034
imp 4035 89
+ 1665 127
= 17 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 4036 4042
imp 4043 89
imp 4044 89
imp 1657 4045
imp 4046 89
imp 4047 89
imp 259 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 2067
imp 4057 89
imp 4058 89
imp 4032 4059
imp 4060 89
imp 4061 89
imp 3995 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 3993 4076
imp 4077 89
imp 3989 4078
imp 4079 89
+ 1043 1
= 4081 241
imp 4082 89
all 4083
imp 4084 89
imp 4085 1461
= 2721 334
imp 4087 89
all 4088
imp 4089 89
= 2731 1156
= 169 3996
imp 4092 89
all 4093
imp 4094 89
imp 4095 299
all 4096
all 4097
* 3729 5
s 4099
= 304 4100
imp 4101 89
all 4102
imp 4103 89
* 1 4100
+ 4105 241
= 17 4106
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4104 4111
imp 4112 89
imp 4113 89
imp 4098 4114
imp 4115 89
imp 4116 89
imp 259 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 2922
imp 4126 89
imp 4127 89
imp 4091 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4090 4142
imp 4143 89
imp 4086 4144
imp 4145 89
= 4081 303
imp 4147 89
all 4148
imp 4149 89
imp 4150 191
= 304 334
imp 4152 89
all 4153
imp 4154 89
= 3994 1156
imp 4056 1618
imp 4157 89
imp 4158 89
imp 4125 4159
imp 4160 89
imp 4161 89
imp 4156 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4155 4176
imp 4177 89
imp 4151 4178
imp 4179 89
imp 4180 2092
imp 4146 4181
imp 4080 4182
all 4183
all 4184
+ 1587 1
= 4186 342
imp 4187 89
all 4188
imp 4189 89
imp 4190 2060
= 343 1511
imp 4192 89
all 4193
imp 4194 89
= 1578 1120
v n18
s 4197
= 169 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 299
all 4203
all 4204
s 3857
* 4206 5
s 4207
= 304 4208
imp 4209 89
all 4210
imp 4211 89
* 1 4208
+ 4213 241
= 17 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4212 4219
imp 4220 89
imp 4221 89
imp 4205 4222
imp 4223 89
imp 4224 89
imp 259 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 2070
imp 4234 89
imp 4235 89
imp 4196 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4195 4250
imp 4251 89
imp 4191 4252
imp 4253 89
+ 1511 1
= 4255 127
imp 4256 89
all 4257
imp 4258 89
imp 4259 1461
= 128 260
imp 4261 89
all 4262
imp 4263 89
= 1467 1119
= 169 4197
imp 4266 89
all 4267
imp 4268 89
imp 4269 299
all 4270
all 4271
* 3857 5
s 4273
= 304 4274
imp 4275 89
all 4276
imp 4277 89
* 1 4274
+ 4279 241
= 17 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4278 4285
imp 4286 89
imp 4287 89
imp 4272 4288
imp 4289 89
imp 4290 89
imp 259 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 1547
imp 4300 89
imp 4301 89
imp 4265 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4264 4316
imp 4317 89
imp 4260 4318
imp 4319 89
= 4255 342
imp 4321 89
all 4322
imp 4323 89
imp 4324 191
= 343 260
imp 4326 89
all 4327
imp 4328 89
= 1578 1119
imp 4299 1621
imp 4331 89
imp 4332 89
imp 4330 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4329 4347
imp 4348 89
imp 4325 4349
imp 4350 89
imp 4351 2092
imp 4320 4352
imp 4254 4353
all 4354
all 4355
all 4356
spec 2099 241 2385
spec 4357 5 4358
spec 4185 17 4359
spec 3983 1 4360
spec 3845 112 4361
= 3718 5
imp 4363 89
all 4364
imp 4365 89
imp 4366 3184
= 240 1511
imp 372 3192
imp 4369 89
imp 4370 89
imp 3764 4371
imp 4372 89
imp 4373 89
imp 4368 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 3580 4388
imp 4389 89
imp 4367 4390
imp 4391 89
subst 4392 127 6 2385 2385
mp 3716 4362 4393
mp 3296 4394 2385
= 1097 5
imp 4396 89
all 4397
imp 4398 89
imp 4399 1102
= 8 344
imp 4401 89
all 4402
imp 4403 89
= 240 260
imp 372 1190
imp 4406 89
imp 4407 89
imp 1147 4408
imp 4409 89
imp 4410 89
imp 4405 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4404 4425
imp 4426 89
imp 4400 4427
imp 4428 89
subst 4429 127 6 2385 2385
mp 3649 4395 4430
refl 17
law 4432
subst 3594 17 3446 4431 4433
mp 3589 3593 4434
mp 3415 3588 4435
mp 3338 3409 4436
mp 1765 2385 4437
intro 4438
gen 4439
mp 3298 3334 4440
intro 4441
dne 4442
mp 1731 2385 4443
intro 4444
gen 4445
mp 2624 3240 4446
intro 4447
dne 4448
intro 4449
intro 4450
intro 4451
intro 4452
gen 4453
gen 4454
gen 4455
gen 4456
mp 2139 3239 4457
intro 4458
= 3651 303
imp 4460 89
all 4461
imp 4462 89
imp 4463 3184
= 304 383
imp 4465 89
all 4466
imp 4467 89
= 3994 1043
imp 4056 3192
imp 4470 89
imp 4471 89
imp 3692 4472
imp 4473 89
imp 4474 89
imp 4469 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4468 4489
imp 4490 89
imp 4464 4491
imp 4492 89
imp 4463 191
imp 3692 4159
imp 4495 89
imp 4496 89
imp 4469 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4468 4511
imp 4512 89
imp 4494 4513
imp 4514 89
= 112 1
imp 4515 4516
imp 4493 4517
= 3718 383
imp 4519 89
all 4520
imp 4521 89
imp 4522 1461
= 3241 345
imp 4524 89
all 4525
imp 4526 89
+ 1043 112
= 4528 1511
= 343 3667
imp 4530 89
all 4531
imp 4532 89
+ 3672 127
= 17 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4533 4539
imp 4540 89
imp 4541 89
imp 3664 4542
imp 4543 89
imp 4544 89
imp 259 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4553 1544
imp 4554 89
imp 4555 89
imp 3764 4556
imp 4557 89
imp 4558 89
imp 4529 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4527 4573
imp 4574 89
imp 4523 4575
imp 4576 89
imp 4522 191
imp 4553 1618
imp 4579 89
imp 4580 89
imp 3764 4581
imp 4582 89
imp 4583 89
imp 4529 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4527 4598
imp 4599 89
imp 4578 4600
imp 4601 89
imp 4602 104
imp 4577 4603
all 4604
= 3846 112
imp 4606 89
all 4607
imp 4608 89
imp 4609 1461
= 113 306
imp 4611 89
all 4612
imp 4613 89
= 1771 1476
imp 3892 1823
imp 4616 89
imp 4617 89
imp 4615 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4614 4632
imp 4633 89
imp 4610 4634
imp 4635 89
imp 4609 191
imp 3892 1848
imp 4638 89
imp 4639 89
imp 4615 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4614 4654
imp 4655 89
imp 4637 4656
imp 4657 89
imp 4658 104
imp 4636 4659
all 4660
all 4661
spec 1874 342 2385
spec 4662 380 4663
spec 4605 17 4664
spec 4518 8 4665
mp 2091 4666 2385
= 3241 241
imp 4668 89
all 4669
imp 4670 89
imp 4671 2060
= 2721 382
imp 4673 89
all 4674
imp 4675 89
= 2731 334
imp 2756 2067
imp 4678 89
imp 4679 89
imp 3275 4680
imp 4681 89
imp 4682 89
imp 4677 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4676 4697
imp 4698 89
imp 4672 4699
imp 4700 89
= 3241 303
imp 4702 89
all 4703
imp 4704 89
imp 4705 191
= 304 382
imp 4707 89
all 4708
imp 4709 89
= 3994 334
imp 3275 4159
imp 4712 89
imp 4713 89
imp 4711 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4710 4728
imp 4729 89
imp 4706 4730
imp 4731 89
= 25 0
imp 4463 4733
+ 382 127
* 59 4735
= 4736 17
imp 4737 89
imp 410 4738
imp 4739 89
imp 4740 89
imp 4056 4741
imp 4742 89
imp 4743 89
imp 3692 4744
imp 4745 89
imp 4746 89
imp 4469 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4468 4761
imp 4762 89
imp 4734 4763
imp 4764 89
imp 4732 4765
imp 4701 4766
imp 1101 1461
imp 1147 3021
imp 4769 89
imp 4770 89
imp 1110 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 1108 4785
imp 4786 89
imp 4768 4787
imp 4788 89
= 1097 383
imp 4790 89
all 4791
imp 4792 89
imp 4793 191
= 3241 344
imp 4795 89
all 4796
imp 4797 89
= 4528 260
imp 1147 4581
imp 4800 89
imp 4801 89
imp 4799 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4798 4816
imp 4817 89
imp 4794 4818
imp 4819 89
imp 4522 216
imp 4553 1692
imp 4822 89
imp 4823 89
imp 3764 4824
imp 4825 89
imp 4826 89
imp 4529 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4527 4841
imp 4842 89
imp 4821 4843
imp 4844 89
imp 4820 4845
imp 4789 4846
all 4847
= 3500 112
imp 4849 89
all 4850
imp 4851 89
imp 4852 1461
= 113 305
imp 4854 89
all 4855
imp 4856 89
= 1771 1035
imp 3542 1823
imp 4859 89
imp 4860 89
imp 4858 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4857 4875
imp 4876 89
imp 4853 4877
imp 4878 89
= 3500 380
imp 4880 89
all 4881
imp 4882 89
imp 4883 191
= 381 305
imp 4885 89
all 4886
imp 4887 89
= 1912 1035
imp 3542 1951
imp 4890 89
imp 4891 89
imp 4889 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4888 4906
imp 4907 89
imp 4884 4908
imp 4909 89
= 3846 380
imp 4911 89
all 4912
imp 4913 89
imp 4914 216
= 381 306
imp 4916 89
all 4917
imp 4918 89
= 1912 1476
imp 3892 2010
imp 4921 89
imp 4922 89
imp 4920 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4919 4937
imp 4938 89
imp 4915 4939
imp 4940 89
imp 4910 4941
imp 4879 4942
all 4943
all 4944
spec 2036 127 2385
spec 4945 112 4946
spec 4848 5 4947
spec 4767 1 4948
mp 1568 4949 2385
mp 1642 4950 2385
mp 1716 4667 4951
intro 4952
intro 4953
intro 4954
gen 4955
gen 4956
gen 4957
gen 4958
gen 4959
mp 2100 4459 4960
intro 4961
+ 342 17
+ 4963 1
= 4964 135
imp 4965 89
all 4966
imp 4967 89
= 2049 4963
imp 4969 89
all 4970
imp 4971 89
s 1033
+ 4973 1
= 4974 3600
imp 4975 89
all 4976
imp 4977 89
+ 3600 1
= 4979 5
imp 4980 89
all 4981
imp 4982 89
= 4974 5
imp 4984 89
all 4985
imp 4986 89
imp 4983 4987
imp 4978 4988
s 4735
+ 4990 1
= 4991 17
imp 4992 89
all 4993
imp 4994 89
= 4991 5
imp 4996 89
all 4997
imp 4998 89
imp 108 4999
imp 4995 5000
all 5001
+ 380 5
s 135
spec 125 5004 2385
spec 5002 5003 5005
spec 4989 25 5006
= 5004 5003
= 2048 1
imp 5009 4987
spec 110 5004 2385
spec 5010 5003 5011
= 1 4963
s 128
= 343 5014
spec 11 112 2385
spec 5015 5 5016
refl 5003
law 5018
subst 5013 5003 5004 5017 5019
mp 5008 5012 5020
mp 4972 5007 5021
= 4979 2526
imp 5023 89
all 5024
imp 5025 89
imp 121 5026
imp 1460 5027
+ 383 17
+ 5029 1
= 5030 698
imp 5031 89
all 5032
imp 5033 89
imp 108 5034
imp 4671 5035
all 5036
+ 345 17
+ 5038 1
= 5039 135
imp 5040 89
all 5041
imp 5042 89
imp 108 5043
imp 3470 5044
all 5045
all 5046
spec 144 380 2385
spec 5047 17 5048
spec 5037 5 5049
spec 5028 1 5050
mp 1765 5051 2385
mp 108 5052 2385
mp 4968 5022 5053
intro 5054
intro 5055
gen 5056
gen 5057
gen 5058
gen 5059
mp 2059 4962 5060
intro 5061
= 381 347
imp 5063 89
all 5064
imp 5065 89
+ 352 112
= 17 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 5066 5072
imp 5073 89
imp 5074 89
imp 341 5075
imp 5076 89
imp 5077 89
imp 259 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
spec 1031 112 2385
imp 410 89
all 5090
spec 1031 17 2385
= 0 127
imp 5093 89
= 2 241
imp 5095 89
all 5096
imp 5097 89
= 0 1
imp 5099 89
imp 5100 235
imp 97 5101
spec 210 0 2385
spec 5102 127 5103
spec 97 127 2385
mp 5098 5104 5105
= 0 17
imp 235 5100
spec 189 0 2385
spec 5108 17 5109
= 381 1513
imp 5111 89
all 5112
imp 5113 89
+ 1518 112
= 17 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5114 5120
imp 5121 89
imp 5122 89
imp 1510 5123
imp 5124 89
imp 5125 89
imp 259 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 235
spec 1726 382 2385
spec 5135 17 5136
mp 1070 5137 2385
mp 716 5110 5138
subst 3594 17 0 2385 4433
mp 5107 5139 5140
intro 5141
= 82 0
= 1 241
refl 127
law 5145
subst 5144 127 0 2385 5146
* 69 0
= 5148 1
* 64 0
mul0 64
law 5151
* 1 0
= 5148 5153
= 70 2589
spec 66 5 2385
spec 5155 1 5156
refl 411
law 5158
subst 5154 59 64 5157 5159
subst 5149 5150 0 5152 5160
subst 5143 0 127 5147 5161
* 69 241
= 1 5163
= 3500 344
imp 5165 89
all 5166
imp 5167 89
= 241 0
imp 5168 5169
+ 344 1
= 5171 305
imp 5172 89
all 5173
imp 5174 89
+ 260 112
= 5176 1035
= 343 1122
imp 5178 89
all 5179
imp 5180 89
+ 1127 127
= 17 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5181 5187
imp 5188 89
imp 5189 89
imp 1118 5190
imp 5191 89
imp 5192 89
imp 259 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
* 59 334
= 5202 17
imp 5203 89
imp 410 5204
imp 5205 89
imp 5206 89
imp 5201 5207
imp 5208 89
imp 5209 89
imp 3542 5210
imp 5211 89
imp 5212 89
imp 5177 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5175 5227
imp 5228 89
imp 5170 5229
imp 5230 89
= 4735 344
= 3241 1513
imp 5233 89
all 5234
imp 5235 89
+ 1518 382
= 17 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5236 5242
imp 5243 89
imp 5244 89
imp 1510 5245
imp 5246 89
imp 5247 89
imp 259 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
* 70 241
= 5257 112
imp 5086 5258
imp 1070 5259
imp 5256 5260
imp 5232 5261
imp 5231 5262
= 4081 305
imp 5264 89
all 5265
imp 5266 89
= 382 0
imp 5267 5268
+ 305 1
= 5270 334
imp 5271 89
all 5272
imp 5273 89
+ 1035 112
= 5275 1156
= 343 3517
imp 5277 89
all 5278
imp 5279 89
+ 3522 127
= 17 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5280 5286
imp 5287 89
imp 5288 89
imp 3514 5289
imp 5290 89
imp 5291 89
imp 259 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
* 59 260
= 5301 17
imp 5302 89
imp 410 5303
imp 5304 89
imp 5305 89
imp 5300 5306
imp 5307 89
imp 5308 89
imp 4125 5309
imp 5310 89
imp 5311 89
imp 5276 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5274 5326
imp 5327 89
imp 5269 5328
imp 5329 89
+ 344 241
= 5331 305
= 1097 1478
imp 5333 89
all 5334
imp 5335 89
+ 1483 344
= 17 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5336 5342
imp 5343 89
imp 5344 89
imp 1475 5345
imp 5346 89
imp 5347 89
imp 259 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
= 381 308
imp 5357 89
all 5358
imp 5359 89
+ 313 112
= 17 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 5360 5366
imp 5367 89
imp 5368 89
imp 302 5369
imp 5370 89
imp 5371 89
imp 259 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
= 2062 127
imp 5380 5381
imp 1538 5382
imp 5356 5383
imp 5332 5384
imp 5330 5385
all 5386
= 4255 334
imp 5388 89
all 5389
imp 5390 89
= 344 0
imp 5391 5392
+ 334 1
= 5394 260
imp 5395 89
all 5396
imp 5397 89
+ 1156 112
= 5399 1119
= 343 4100
imp 5401 89
all 5402
imp 5403 89
+ 4105 127
= 17 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 5404 5410
imp 5411 89
imp 5412 89
imp 4098 5413
imp 5414 89
imp 5415 89
imp 259 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
* 59 1035
= 5425 17
imp 5426 89
imp 410 5427
imp 5428 89
imp 5429 89
imp 5424 5430
imp 5431 89
imp 5432 89
imp 4299 5433
imp 5434 89
imp 5435 89
imp 5400 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5398 5450
imp 5451 89
imp 5393 5452
imp 5453 89
+ 305 382
= 5455 334
= 381 1045
imp 5457 89
all 5458
imp 5459 89
+ 1050 112
= 17 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 5460 5466
imp 5467 89
imp 5468 89
imp 1042 5469
imp 5470 89
imp 5471 89
imp 259 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 3188
imp 2756 5481
imp 3275 5482
imp 5456 5483
imp 5454 5484
all 5485
all 5486
+ 1476 1
= 5488 260
imp 5489 89
all 5490
imp 5491 89
= 305 0
imp 5492 5493
+ 260 1
= 5495 1035
imp 5496 89
all 5497
imp 5498 89
+ 1119 112
= 5500 1148
v n19
= 169 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 299
all 5507
all 5508
* 3997 5
s 5510
= 304 5511
imp 5512 89
all 5513
imp 5514 89
* 1 5511
+ 5516 241
= 17 5517
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
imp 5515 5522
imp 5523 89
imp 5524 89
imp 5509 5525
imp 5526 89
imp 5527 89
imp 259 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
= 343 4274
imp 5537 89
all 5538
imp 5539 89
+ 4279 127
= 17 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5540 5546
imp 5547 89
imp 5548 89
imp 4272 5549
imp 5550 89
imp 5551 89
imp 259 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
* 59 1156
= 5561 17
imp 5562 89
imp 410 5563
imp 5564 89
imp 5565 89
imp 5560 5566
imp 5567 89
imp 5568 89
imp 5536 5569
imp 5570 89
imp 5571 89
imp 5501 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5499 5586
imp 5587 89
imp 5494 5588
imp 5589 89
imp 410 1186
imp 1184 5591
imp 1147 5592
imp 1110 5593
imp 5590 5594
all 5595
all 5596
all 5597
+ 1157 1
= 5599 1035
imp 5600 89
all 5601
imp 5602 89
imp 5603 1102
+ 1035 1
= 5605 1156
imp 5606 89
all 5607
imp 5608 89
+ 1148 112
= 5610 1111
v n20
= 169 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 299
all 5617
all 5618
* 4198 5
s 5620
= 304 5621
imp 5622 89
all 5623
imp 5624 89
* 1 5621
+ 5626 241
= 17 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5625 5632
imp 5633 89
imp 5634 89
imp 5619 5635
imp 5636 89
imp 5637 89
imp 259 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
= 343 5511
imp 5647 89
all 5648
imp 5649 89
+ 5516 127
= 17 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5650 5656
imp 5657 89
imp 5658 89
imp 5509 5659
imp 5660 89
imp 5661 89
imp 259 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 1190
imp 5671 89
imp 5672 89
imp 5646 5673
imp 5674 89
imp 5675 89
imp 5611 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5609 5690
imp 5691 89
imp 5604 5692
imp 5693 89
imp 5201 1443
imp 3542 5695
imp 5177 5696
imp 5694 5697
all 5698
all 5699
all 5700
all 5701
+ 1120 1
= 5703 382
imp 5704 89
all 5705
imp 5706 89
imp 5707 1102
= 1104 1119
imp 5709 89
all 5710
imp 5711 89
= 1109 3507
v n21
= 169 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 299
all 5719
all 5720
s 5502
* 5722 5
s 5723
= 304 5724
imp 5725 89
all 5726
imp 5727 89
* 1 5724
+ 5729 241
= 17 5730
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
imp 5728 5735
imp 5736 89
imp 5737 89
imp 5721 5738
imp 5739 89
imp 5740 89
imp 259 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 1193
imp 5750 89
imp 5751 89
imp 5713 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5712 5766
imp 5767 89
imp 5708 5768
imp 5769 89
= 1033 1156
imp 4125 1444
imp 5771 5772
imp 5770 5773
all 5774
all 5775
all 5776
all 5777
all 5778
spec 1453 382 2385
spec 5779 241 5780
spec 5702 127 5781
spec 5598 112 5782
spec 5487 17 5783
spec 5387 5 5784
spec 5263 1 5785
mp 1214 5786 2385
mp 1034 5787 2385
mp 1070 5788 2385
mp 1094 5789 2385
mp 410 5790 2385
refl 1095
law 5792
subst 5164 1095 17 5791 5793
subst 4516 1095 0 5162 5794
mp 2060 5142 5795
intro 5796
refl 0
law 5798
subst 191 0 127 2385 5799
mp 1102 5797 5800
intro 5801
mp 5094 5106 5802
mp 2914 2385 5803
intro 5804
gen 5805
mp 5091 5092 5806
intro 5807
dne 5808
mp 583 2385 5809
intro 5810
gen 5811
mp 5088 5089 5812
intro 5813
dne 5814
mp 716 2385 5815
intro 5816
gen 5817
mp 5088 5089 5818
intro 5819
dne 5820
mp 471 2385 5821
intro 5822
gen 5823
mp 597 2385 5824
intro 5825
dne 5826
intro 5827
intro 5828
gen 5829
gen 5830
gen 5831
mp 2047 5062 5832
intro 5833
= 2945 17
imp 5835 89
all 5836
imp 5837 89
imp 5838 191
= 25 380
imp 5840 89
all 5841
imp 5842 89
= 1033 383
imp 2975 1735
imp 5845 89
imp 5846 89
imp 5844 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5843 5861
imp 5862 89
imp 5839 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
all 5868
imp 2041 5869
all 5870
imp 471 191
imp 4733 89
all 5873
imp 5874 89
= 1033 0
= 304 246
imp 5877 89
all 5878
imp 5879 89
+ 251 241
= 17 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5880 5886
imp 5887 89
imp 5888 89
imp 450 5889
imp 5890 89
imp 5891 89
imp 259 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 1735
imp 5901 89
imp 5902 89
imp 5876 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5875 5917
imp 5918 89
imp 5872 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
all 5924
ind 2041
imp 235 238
imp 216 89
all 5928
imp 5929 89
= 240 0
imp 5900 419
imp 5932 89
imp 5933 89
imp 5931 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5930 5948
imp 5949 89
imp 5927 5950
imp 5951 89
spec 5922 0 2385
imp 235 5952
spec 442 0 2385
spec 5954 1 5955
spec 5102 1 5103
spec 97 1 2385
mp 97 5957 5958
subst 191 0 1 2385 5799
mp 191 2385 5960
intro 5961
mp 5100 5959 5962
mp 235 5956 5963
mp 5952 5953 5964
intro 5965
mp 5924 2385 5966
intro 5967
imp 235 1231
imp 5900 1880
imp 5970 89
imp 5971 89
imp 5931 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5930 5986
imp 5987 89
imp 5969 5988
imp 5989 89
spec 5922 51 2385
= 1 5
refl 1
law 5993
subst 5992 1 0 2385 5994
spec 1312 0 2385
subst 5990 0 1 5995 5996
mp 5990 5991 5997
intro 5998
mp 5924 2385 5999
intro 6000
mp 192 5968 6001
intro 6002
dne 6003
gen 6004
mp 5925 5926 6005
spec 198 1 2385
mp 192 6007 2385
imp 2131 89
all 6009
imp 6010 89
imp 2809 89
all 6012
= 304 17
imp 6014 89
all 6015
imp 6016 89
imp 6017 191
= 25 241
imp 6019 89
all 6020
imp 6021 89
= 1033 305
imp 1503 1735
imp 6024 89
imp 6025 89
imp 6023 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6022 6040
imp 6041 89
imp 6018 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
spec 6047 1 2385
= 1644 127
imp 6049 89
all 6050
imp 6051 89
imp 6052 191
= 128 303
imp 6054 89
all 6055
imp 6056 89
= 1467 306
imp 1685 2672
imp 6059 89
imp 6060 89
imp 6058 6061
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
imp 6057 6075
imp 6076 89
imp 6053 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
= 304 380
imp 6083 89
all 6084
imp 6085 89
imp 6086 191
= 1912 305
imp 1503 1951
imp 6089 89
imp 6090 89
imp 6088 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 2729 6105
imp 6106 89
imp 6087 6107
imp 6108 89
imp 6109 89
all 6110
imp 3298 89
spec 6112 6 2385
= 3651 241
imp 6114 89
all 6115
imp 6116 89
imp 6117 191
= 2721 383
imp 6119 89
all 6120
imp 6121 89
= 2731 1043
imp 3692 2759
imp 6124 89
imp 6125 89
imp 6123 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6122 6140
imp 6141 89
imp 6118 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6052 216
imp 1538 1692
imp 6149 89
imp 6150 89
imp 1685 6151
imp 6152 89
imp 6153 89
imp 6058 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6057 6168
imp 6169 89
imp 6148 6170
imp 6171 89
spec 6145 8 2385
= 3651 5
imp 6174 89
all 6175
imp 6176 89
= 18 0
imp 6177 6178
= 8 383
imp 6180 89
all 6181
imp 6182 89
= 240 1043
+ 382 241
* 59 6185
= 6186 17
imp 6187 89
imp 410 6188
imp 6189 89
imp 6190 89
imp 372 6191
imp 6192 89
imp 6193 89
imp 3692 6194
imp 6195 89
imp 6196 89
imp 6184 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6183 6211
imp 6212 89
imp 6179 6213
imp 6214 89
= 1 127
refl 112
law 6217
subst 6216 112 168 2385 6218
= 3241 127
imp 6220 89
all 6221
imp 6222 89
imp 6223 2060
= 128 382
imp 6225 89
all 6226
imp 6227 89
= 1467 334
imp 3275 2889
imp 6230 89
imp 6231 89
imp 6229 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6228 6246
imp 6247 89
imp 6224 6248
imp 6249 89
= 3241 342
imp 6251 89
all 6252
imp 6253 89
imp 6254 191
= 1578 334
imp 3275 1621
imp 6257 89
imp 6258 89
imp 6256 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 3012 6273
imp 6274 89
imp 6255 6275
imp 6276 89
= 3651 342
imp 6278 89
all 6279
imp 6280 89
imp 6281 4733
= 343 383
imp 6283 89
all 6284
imp 6285 89
= 1578 1043
imp 1614 4741
imp 6288 89
imp 6289 89
imp 3692 6290
imp 6291 89
imp 6292 89
imp 6287 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6286 6307
imp 6308 89
imp 6282 6309
imp 6310 89
imp 6277 6311
imp 6250 6312
= 1097 241
imp 6314 89
all 6315
imp 6316 89
imp 6317 1461
= 2721 344
imp 6319 89
all 6320
imp 6321 89
= 2731 260
imp 1147 2922
imp 6324 89
imp 6325 89
imp 6323 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6322 6340
imp 6341 89
imp 6318 6342
imp 6343 89
= 1097 303
imp 6345 89
all 6346
imp 6347 89
imp 6348 191
= 304 344
imp 6350 89
all 6351
imp 6352 89
= 3994 260
imp 1147 4159
imp 6355 89
imp 6356 89
imp 6354 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6353 6371
imp 6372 89
imp 6349 6373
imp 6374 89
= 3718 303
imp 6376 89
all 6377
imp 6378 89
imp 6379 216
= 304 345
imp 6381 89
all 6382
imp 6383 89
= 3994 1511
imp 4056 1692
imp 6386 89
imp 6387 89
imp 3764 6388
imp 6389 89
imp 6390 89
imp 6385 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6384 6405
imp 6406 89
imp 6380 6407
imp 6408 89
imp 6375 6409
imp 6344 6410
all 6411
spec 4945 17 4946
spec 6412 5 6413
spec 6313 1 6414
mp 3112 6415 2385
mp 6109 6416 2385
subst 6215 168 112 6219 6417
mp 6172 6173 6418
intro 6419
mp 6147 2385 6420
intro 6421
gen 6422
mp 6111 6113 6423
intro 6424
dne 6425
mp 6082 2385 6426
intro 6427
gen 6428
mp 6013 6048 6429
intro 6430
dne 6431
mp 6011 2385 6432
intro 6433
gen 6434
mp 196 6008 6435
intro 6436
dne 6437
mp 5868 2385 6438
intro 6439
= 2841 5
imp 6441 89
all 6442
imp 6443 89
imp 6444 1231
= 8 168
imp 6446 89
all 6447
imp 6448 89
= 240 303
imp 2886 1880
imp 6451 89
imp 6452 89
imp 6450 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6449 6467
imp 6468 89
imp 6445 6469
imp 6470 89
spec 5866 51 2385
= 2945 5
imp 6473 89
all 6474
imp 6475 89
imp 6476 1231
= 8 380
imp 6478 89
all 6479
imp 6480 89
= 240 383
imp 2975 1880
imp 6483 89
imp 6484 89
imp 6482 6485
imp 6486 89
imp 6487 89
all 6488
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
imp 6481 6499
imp 6500 89
imp 6477 6501
imp 6502 89
spec 1312 6 2385
subst 6503 0 1 5995 6504
mp 6471 6472 6505
intro 6506
mp 5868 2385 6507
intro 6508
mp 192 6440 6509
intro 6510
dne 6511
gen 6512
intro 6513
gen 6514
mp 5871 6006 6515
mp 2042 5834 6516
intro 6517
imp 1765 89
= 112 17
imp 6520 89
= 17 112
imp 6522 89
imp 4516 89
imp 6524 2424
imp 853 6525
spec 210 17 2385
spec 6526 112 6527
imp 2834 89
= 8 241
imp 6530 89
all 6531
imp 6532 89
imp 6529 6533
spec 1316 112 2385
spec 6534 17 6535
mp 6519 6536 2385
mp 1770 6528 6537
subst 3594 17 112 2385 4433
mp 6520 2385 6539
intro 6540
mp 6523 6538 6541
imp 1648 6178
imp 1614 6191
imp 6544 89
imp 6545 89
imp 1685 6546
imp 6547 89
imp 6548 89
imp 1650 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 785 6563
imp 6564 89
imp 6543 6565
imp 6566 89
imp 1572 1461
imp 1614 1544
imp 6569 89
imp 6570 89
imp 1503 6571
imp 6572 89
imp 6573 89
imp 1579 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 1577 6588
imp 6589 89
imp 6568 6590
imp 6591 89
imp 1460 2060
imp 1503 2889
imp 6594 89
imp 6595 89
imp 1468 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 1466 6610
imp 6611 89
imp 6593 6612
imp 6613 89
+ 342 5
= 6615 241
imp 4671 3184
imp 3275 3195
imp 6618 89
imp 6619 89
imp 4677 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 4676 6634
imp 6635 89
imp 6617 6636
imp 6637 89
= 113 0
imp 4463 6639
+ 344 127
* 59 6641
= 6642 17
imp 6643 89
imp 410 6644
imp 6645 89
imp 6646 89
imp 4056 6647
imp 6648 89
imp 6649 89
imp 3692 6650
imp 6651 89
imp 6652 89
imp 4469 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 4468 6667
imp 6668 89
imp 6640 6669
imp 6670 89
imp 4732 6671
imp 6638 6672
imp 6616 6673
+ 303 17
= 6675 382
imp 6676 4847
all 6677
= 5029 344
imp 5168 1461
imp 5201 1544
imp 6681 89
imp 6682 89
imp 3542 6683
imp 6684 89
imp 6685 89
imp 5177 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 5175 6700
imp 6701 89
imp 6680 6702
imp 6703 89
= 3500 345
imp 6705 89
all 6706
imp 6707 89
imp 6708 191
= 1097 305
imp 6710 89
all 6711
imp 6712 89
+ 1511 112
= 6714 1035
= 343 3739
imp 6716 89
all 6717
imp 6718 89
+ 3744 127
= 17 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6719 6725
imp 6726 89
imp 6727 89
imp 3736 6728
imp 6729 89
imp 6730 89
imp 259 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 1618
imp 6740 89
imp 6741 89
imp 3542 6742
imp 6743 89
imp 6744 89
imp 6715 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6713 6759
imp 6760 89
imp 6709 6761
imp 6762 89
= 3846 345
imp 6764 89
all 6765
imp 6766 89
imp 6767 216
= 1097 306
imp 6769 89
all 6770
imp 6771 89
= 6714 1476
imp 6739 1692
imp 6774 89
imp 6775 89
imp 3892 6776
imp 6777 89
imp 6778 89
imp 6773 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6772 6793
imp 6794 89
imp 6768 6795
imp 6796 89
imp 6763 6797
imp 6704 6798
imp 6679 6799
all 6800
all 6801
= 1455 305
= 4081 127
imp 6804 89
all 6805
imp 6806 89
imp 6807 1461
= 128 334
imp 6809 89
all 6810
imp 6811 89
= 1467 1156
imp 4125 1547
imp 6814 89
imp 6815 89
imp 6813 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6812 6830
imp 6831 89
imp 6808 6832
imp 6833 89
= 4081 342
imp 6835 89
all 6836
imp 6837 89
imp 6838 191
= 343 334
imp 6840 89
all 6841
imp 6842 89
= 1578 1156
imp 4125 1621
imp 6845 89
imp 6846 89
imp 6844 6847
imp 6848 89
imp 6849 89
all 6850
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
imp 6843 6861
imp 6862 89
imp 6839 6863
imp 6864 89
= 3984 342
imp 6866 89
all 6867
imp 6868 89
imp 6869 216
= 343 1043
imp 6871 89
all 6872
imp 6873 89
= 1578 1157
imp 4032 1695
imp 6876 89
imp 6877 89
imp 6875 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6874 6892
imp 6893 89
imp 6870 6894
imp 6895 89
imp 6865 6896
imp 6834 6897
imp 6803 6898
all 6899
all 6900
all 6901
spec 1723 127 2385
spec 6902 112 6903
spec 6802 1 6904
spec 6678 17 6905
spec 6674 5 6906
mp 1908 6907 2385
mp 6614 6908 2385
mp 6592 6909 2385
mp 6567 2385 6910
intro 6911
gen 6912
mp 1910 6542 6913
intro 6914
dne 6915
mp 2031 2385 6916
intro 6917
imp 1648 191
imp 1685 1621
imp 6920 89
imp 6921 89
imp 1650 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 785 6936
imp 6937 89
imp 6919 6938
imp 6939 89
= 1 18
= 13 51
= 1 17
= 381 112
imp 6944 89
all 6945
imp 6946 89
imp 6947 1231
= 113 112
imp 6949 89
all 6950
imp 6951 89
= 1771 382
imp 1820 1288
imp 6954 89
imp 6955 89
imp 1070 6956
imp 6957 89
imp 6958 89
imp 6953 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6952 6973
imp 6974 89
imp 6948 6975
imp 6976 89
imp 6947 1461
imp 1070 1823
imp 6979 89
imp 6980 89
imp 6953 6981
imp 6982 89
imp 6983 89
all 6984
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
imp 6952 6995
imp 6996 89
imp 6978 6997
imp 6998 89
= 343 127
imp 7000 89
all 7001
imp 7002 89
imp 7003 2060
= 1467 344
imp 1796 2889
imp 7006 89
imp 7007 89
imp 7005 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 3453 7022
imp 7023 89
imp 7004 7024
imp 7025 89
imp 7003 191
imp 1796 2672
imp 7028 89
imp 7029 89
imp 7005 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 3453 7044
imp 7045 89
imp 7027 7046
imp 7047 89
= 17 1
imp 7048 7049
imp 7026 7050
= 304 241
imp 7052 89
all 7053
imp 7054 89
imp 7055 1461
= 2721 241
imp 7057 89
all 7058
imp 7059 89
= 2731 305
imp 1503 2922
imp 7062 89
imp 7063 89
imp 7061 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 7060 7078
imp 7079 89
imp 7056 7080
imp 7081 89
imp 7055 191
imp 1503 2759
imp 7084 89
imp 7085 89
imp 7061 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7060 7100
imp 7101 89
imp 7083 7102
imp 7103 89
imp 7104 104
imp 7082 7105
all 7106
= 3241 112
imp 7108 89
all 7109
imp 7110 89
imp 7111 1461
= 113 382
imp 7113 89
all 7114
imp 7115 89
= 1771 334
imp 3275 1823
imp 7118 89
imp 7119 89
imp 7117 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7116 7134
imp 7135 89
imp 7112 7136
imp 7137 89
imp 7111 191
imp 3275 1848
imp 7140 89
imp 7141 89
imp 7117 7142
imp 7143 89
imp 7144 89
all 7145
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
imp 7116 7156
imp 7157 89
imp 7139 7158
imp 7159 89
imp 7160 104
imp 7138 7161
all 7162
all 7163
spec 1874 17 2385
spec 7164 17 7165
spec 7107 5 7166
spec 7051 51 7167
= 7 127
imp 7169 89
all 7170
imp 7171 89
imp 7172 2060
= 1467 127
imp 1258 2889
imp 7175 89
imp 7176 89
imp 7174 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 853 7191
imp 7192 89
imp 7173 7193
imp 7194 89
subst 7195 112 17 2385 2385
mp 6999 7168 7196
spec 1901 17 2385
mp 6977 7197 7198
refl 5
law 7200
subst 6943 5 51 7199 7201
= 231 51
imp 1642 191
imp 1572 7204
imp 3296 191
imp 3245 7206
all 7207
spec 1760 112 2385
spec 7208 168 7209
spec 7205 1 7210
= 7 342
imp 7212 89
all 7213
imp 7214 89
subst 6216 112 17 2385 6218
spec 92 168 2385
subst 7215 17 112 7216 7217
mp 1906 7211 7218
mp 1972 7219 2385
subst 5992 1 0 7220 5994
subst 7203 0 1 7221 2597
subst 6942 51 5 7202 7222
refl 8
law 7224
subst 6941 8 51 7223 7225
imp 7215 1231
= 1578 127
imp 1614 1288
imp 7229 89
imp 7230 89
imp 1258 7231
imp 7232 89
imp 7233 89
imp 7228 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 2424 7248
imp 7249 89
imp 7227 7250
imp 7251 89
= 380 193
refl 168
law 7254
subst 7253 17 112 7216 7255
spec 1901 168 2385
subst 7252 168 380 7256 7257
subst 6940 51 8 7226 7258
mp 2031 2385 7259
intro 7260
mp 6521 6918 7261
intro 7262
dne 7263
mp 2031 2385 7264
intro 7265
= 13 0
imp 1460 191
imp 1503 2672
imp 7269 89
imp 7270 89
imp 1468 7271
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
imp 1466 7285
imp 7286 89
imp 7268 7287
imp 7288 89
imp 7289 191
imp 1460 7290
spec 7208 17 7209
spec 7291 5 7292
mp 1765 7293 2385
mp 1844 7294 2385
subst 6943 5 0 7295 7201
= 2 0
imp 853 2834
imp 1460 7298
spec 3362 17 3363
spec 7299 168 7300
mp 1765 7301 2385
spec 102 17 2385
mp 2642 7302 7303
mp 1906 7211 7304
mp 1972 7305 2385
subst 5992 1 0 7306 5994
add0 0
law 7308
subst 7297 0 1 7307 7309
subst 7267 0 5 7296 7310
subst 6941 8 0 7311 7225
= 1644 5
imp 7313 89
all 7314
imp 7315 89
imp 7316 238
= 8 303
imp 7318 89
all 7319
imp 7320 89
= 240 306
imp 1685 419
imp 7323 89
imp 7324 89
imp 7322 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7321 7339
imp 7340 89
imp 7317 7341
imp 7342 89
imp 7316 7343
spec 442 380 2385
spec 7344 168 7345
= 1644 6
imp 7347 89
all 7348
imp 7349 89
imp 2834 7350
spec 175 380 2385
spec 7351 17 7352
mp 1765 7353 2385
mp 1977 7346 7354
subst 6940 0 8 7312 7355
mp 2031 2385 7356
intro 7357
mp 6519 7266 7358
intro 7359
dne 7360
intro 7361
intro 7362
gen 7363
gen 7364
gen 7365
gen 7366
mp 2037 6518 7367
intro 7368
spec 1031 1 2385
= 169 17
imp 7371 89
all 7372
imp 7373 89
imp 7374 1231
= 1033 241
imp 1094 1288
imp 7377 89
imp 7378 89
imp 333 7379
imp 7380 89
imp 7381 89
imp 7376 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 2519 7396
imp 7397 89
imp 7375 7398
imp 7399 89
* 52 51
= 7401 1
= 2448 5
= 2450 17
= 1283 5
imp 7405 6977
imp 1341 7406
imp 1437 7407
imp 1437 7408
imp 7404 7409
= 3382 112
= 304 385
imp 7412 89
all 7413
imp 7414 89
+ 390 241
= 17 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 7415 7421
imp 7422 89
imp 7423 89
imp 379 7424
imp 7425 89
imp 7426 89
imp 259 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
= 343 385
imp 7436 89
all 7437
imp 7438 89
+ 390 127
= 17 7440
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 7439 7445
imp 7446 89
imp 7447 89
imp 379 7448
imp 7449 89
imp 7450 89
imp 259 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7003 1231
imp 1538 1288
imp 7461 89
imp 7462 89
imp 1796 7463
imp 7464 89
imp 7465 89
imp 7005 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 3453 7480
imp 7481 89
imp 7460 7482
imp 7483 89
imp 1284 7484
imp 1341 7485
imp 7459 7486
imp 7435 7487
imp 7411 7488
all 7489
= 3384 127
imp 7055 1231
imp 2756 1288
imp 7493 89
imp 7494 89
imp 1503 7495
imp 7496 89
imp 7497 89
imp 7061 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7060 7512
imp 7513 89
imp 7492 7514
imp 7515 89
imp 1284 7516
imp 1341 7517
imp 372 7518
imp 1258 7519
imp 7491 7520
all 7521
all 7522
= 3241 382
imp 7524 89
all 7525
imp 7526 89
imp 7527 1231
= 1104 382
imp 7529 89
all 7530
imp 7531 89
= 1109 334
imp 1184 1288
imp 7534 89
imp 7535 89
imp 3275 7536
imp 7537 89
imp 7538 89
imp 7533 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7532 7553
imp 7554 89
imp 7528 7555
imp 7556 89
imp 1284 7557
imp 410 7558
imp 1094 7559
imp 333 7560
imp 7376 7561
all 7562
all 7563
all 7564
= 1097 344
imp 7566 89
all 7567
imp 7568 89
imp 7569 1102
= 5171 344
imp 7571 89
all 7572
imp 7573 89
= 5176 260
imp 5201 1190
imp 7576 89
imp 7577 89
imp 1147 7578
imp 7579 89
imp 7580 89
imp 7575 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7574 7595
imp 7596 89
imp 7570 7597
imp 7598 89
imp 1096 7599
imp 410 7600
imp 1820 7601
imp 1070 7602
imp 6953 7603
all 7604
all 7605
all 7606
all 7607
= 3500 382
imp 7609 89
all 7610
imp 7611 89
imp 7612 1102
= 1104 305
imp 7614 89
all 7615
imp 7616 89
= 1109 1035
imp 3542 1193
imp 7619 89
imp 7620 89
imp 7618 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7617 7635
imp 7636 89
imp 7613 7637
imp 7638 89
imp 1096 7639
imp 410 7640
imp 1094 7641
imp 1796 7642
imp 2788 7643
all 7644
all 7645
all 7646
all 7647
all 7648
spec 1225 5 2385
spec 7649 5 7650
spec 7608 51 7651
spec 7565 0 7652
spec 7523 1 7653
spec 7490 1 7654
spec 7410 51 7655
mp 7403 7656 2454
mp 987 7657 2385
mp 987 7658 2385
mp 462 7659 2385
* 5 51
* 7661 51
= 7662 1
spec 53 1 2385
= 7662 52
refl 7401
law 7666
subst 7665 52 1 7664 7667
subst 7663 52 1 7664 7668
mp 7402 7660 7669
mp 7400 2385 7670
intro 7671
gen 7672
mp 1030 7370 7673
intro 7674
dne 7675
gen 7676
mp 1902 7369 7677
intro 7678
imp 5380 89
all 7680
spec 1031 127 2385
= 127 112
= 241 127
= 69 193
imp 7685 89
all 7686
= 59 0
imp 7688 89
spec 198 59 2385
= 0 59
spec 5108 59 5109
= 231 148
imp 7693 89
all 7694
imp 7695 89
imp 235 7696
imp 716 7697
spec 478 5 2385
spec 7698 1 7699
spec 5135 5 5136
mp 1820 7701 2385
mp 471 7700 7702
imp 5086 235
spec 1726 112 2385
spec 7704 1 7705
mp 410 7706 2385
mp 235 7703 7707
mp 475 7692 7708
= 1 69
refl 59
law 7711
subst 7710 59 0 2385 7712
mp 7691 7709 7713
intro 7714
mp 7689 7690 7715
= 382 241
* 382 193
* 241 193
= 7718 7719
* 344 193
= 7721 7718
= 344 382
imp 7722 7723
* 305 193
= 7725 221
= 305 5
imp 7726 7727
all 7728
spec 229 382 2385
spec 7729 241 7730
spec 7724 1 7731
* 344 1
* 382 1
= 7733 7734
* 344 572
= 7736 1
* 69 382
* 241 69
* 572 344
= 7740 1
= 127 1
* 572 382
= 7743 1
* 17 241
* 5 7745
* 382 572
= 1 7747
= 7747 1
* 5 17
* 241 7750
* 17 112
* 382 7752
= 7753 1
* 241 17
* 5 7755
* 382 112
* 17 7757
= 7758 70
* 1 382
= 7734 7760
spec 66 241 2385
spec 7761 17 7762
refl 7756
law 7764
subst 7759 7755 7745 7763 7765
* 5 241
* 7767 17
* 17 382
* 7769 1
* 17 7734
= 7770 7771
* 148 1
* 112 59
= 7773 7774
all 7775
spec 86 5 2385
spec 7776 241 7777
spec 7772 17 7778
* 241 5
* 7780 17
* 382 17
* 7782 112
* 1 112
= 7783 7784
spec 7761 5 7762
refl 7781
law 7787
subst 7785 7780 7767 7786 7788
= 1 7783
* 7782 1
* 382 70
= 7791 7792
* 344 5
* 7794 1
* 344 59
= 7795 7796
all 7797
spec 86 241 2385
spec 7798 5 7799
spec 7793 17 7800
subst 7790 7781 7751 7801 7788
subst 7754 7781 7768 7789 7802
subst 7754 7768 7756 7779 7803
subst 7754 7756 7746 7766 7804
= 7747 7734
= 480 7784
spec 66 17 2385
spec 7807 5 7808
refl 7739
law 7810
subst 7806 69 7750 7809 7811
subst 7749 7751 7746 7805 7812
subst 7748 7739 7746 7813 7811
* 7750 241
* 7752 1
* 17 480
= 7816 7817
spec 7776 17 7777
spec 7818 241 7819
= 7743 7760
refl 5163
law 7822
subst 7821 69 7750 7809 7823
subst 7744 7815 7746 7820 7824
subst 7744 7746 7739 7814 7825
= 1 7743
= 3241 1478
imp 7828 89
all 7829
imp 7830 89
+ 1483 382
= 17 7832
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 7831 7837
imp 7838 89
imp 7839 89
imp 1475 7840
imp 7841 89
imp 7842 89
imp 259 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
= 6641 305
imp 5267 5169
imp 5300 5207
imp 7854 89
imp 7855 89
imp 4125 7856
imp 7857 89
imp 7858 89
imp 5276 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 5274 7873
imp 7874 89
imp 7853 7875
imp 7876 89
imp 5391 5268
imp 5424 5306
imp 7879 89
imp 7880 89
imp 4299 7881
imp 7882 89
imp 7883 89
imp 5400 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 5398 7898
imp 7899 89
imp 7878 7900
imp 7901 89
+ 305 241
= 7903 334
= 1097 1159
imp 7905 89
all 7906
imp 7907 89
+ 1164 344
= 17 7909
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 7908 7914
imp 7915 89
imp 7916 89
imp 1155 7917
imp 7918 89
imp 7919 89
imp 259 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
* 480 382
= 7929 127
imp 5380 7930
imp 7851 7931
imp 7928 7932
imp 7904 7933
imp 7902 7934
imp 5492 5392
imp 5560 5430
imp 7937 89
imp 7938 89
imp 5536 7939
imp 7940 89
imp 7941 89
imp 5501 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 5499 7956
imp 7957 89
imp 7936 7958
imp 7959 89
+ 334 382
= 7961 260
= 3500 1122
imp 7963 89
all 7964
imp 7965 89
+ 1127 305
= 17 7967
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 7966 7972
imp 7973 89
imp 7974 89
imp 1118 7975
imp 7976 89
imp 7977 89
imp 259 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
= 3187 241
imp 5480 7987
imp 1184 7988
imp 7986 7989
imp 7962 7990
imp 7960 7991
all 7992
imp 5603 5493
imp 5670 5566
imp 7995 89
imp 7996 89
imp 5646 7997
imp 7998 89
imp 7999 89
imp 5611 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 5609 8014
imp 8015 89
imp 7994 8016
imp 8017 89
+ 260 344
= 8019 1035
imp 5134 1186
imp 5201 8021
imp 3542 8022
imp 8020 8023
imp 8018 8024
all 8025
all 8026
= 5703 1156
imp 8028 89
all 8029
imp 8030 89
= 334 0
imp 8031 8032
+ 1156 1
= 8034 1119
imp 8035 89
all 8036
imp 8037 89
+ 1111 112
= 8039 3507
= 343 5621
imp 8041 89
all 8042
imp 8043 89
+ 5626 127
= 17 8045
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 8044 8050
imp 8051 89
imp 8052 89
imp 5619 8053
imp 8054 89
imp 8055 89
imp 259 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
* 59 1119
= 8065 17
imp 8066 89
imp 410 8067
imp 8068 89
imp 8069 89
imp 8064 8070
imp 8071 89
imp 8072 89
imp 5749 8073
imp 8074 89
imp 8075 89
imp 8040 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8038 8090
imp 8091 89
imp 8033 8092
imp 8093 89
imp 410 5203
imp 5300 8095
imp 4125 8096
imp 5276 8097
imp 8094 8098
all 8099
all 8100
all 8101
+ 3515 1
= 8103 1119
imp 8104 89
all 8105
imp 8106 89
imp 8107 1102
+ 1119 1
= 8109 1148
imp 8110 89
all 8111
imp 8112 89
+ 3507 112
= 8114 3996
v n22
= 169 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 299
all 8121
all 8122
s 5612
* 8124 5
s 8125
= 304 8126
imp 8127 89
all 8128
imp 8129 89
* 1 8126
+ 8131 241
= 17 8132
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 8130 8137
imp 8138 89
imp 8139 89
imp 8123 8140
imp 8141 89
imp 8142 89
imp 259 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
= 343 5724
imp 8152 89
all 8153
imp 8154 89
+ 5729 127
= 17 8156
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
imp 8155 8161
imp 8162 89
imp 8163 89
imp 5721 8164
imp 8165 89
imp 8166 89
imp 259 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8175 1190
imp 8176 89
imp 8177 89
imp 8151 8178
imp 8179 89
imp 8180 89
imp 8115 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8113 8195
imp 8196 89
imp 8108 8197
imp 8198 89
imp 5424 1443
imp 4299 8200
imp 5400 8201
imp 8199 8202
all 8203
all 8204
all 8205
all 8206
+ 3729 1
= 8208 382
imp 8209 89
all 8210
imp 8211 89
imp 8212 1102
= 1104 1111
imp 8214 89
all 8215
imp 8216 89
= 1109 4197
v n23
= 169 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 299
all 8224
all 8225
s 5714
* 8227 5
s 8228
= 304 8229
imp 8230 89
all 8231
imp 8232 89
* 1 8229
+ 8234 241
= 17 8235
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 8233 8240
imp 8241 89
imp 8242 89
imp 8226 8243
imp 8244 89
imp 8245 89
imp 259 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 1193
imp 8255 89
imp 8256 89
imp 8218 8257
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
imp 8217 8271
imp 8272 89
imp 8213 8273
imp 8274 89
= 1033 1148
imp 5536 1444
imp 8276 8277
imp 8275 8278
all 8279
all 8280
all 8281
all 8282
all 8283
spec 1453 305 2385
spec 8284 344 8285
spec 8207 241 8286
spec 8102 127 8287
spec 8027 112 8288
spec 7993 17 8289
spec 7935 5 8290
mp 7877 8291 2385
mp 7852 8292 2385
mp 7851 8293 2385
mp 1796 8294 2385
mp 372 8295 2385
subst 7827 5163 112 8296 7823
subst 7742 5163 7739 7826 8297
* 480 344
= 8299 127
imp 5380 8300
imp 7851 8301
imp 7928 8302
imp 7904 8303
imp 5454 8304
= 1185 241
imp 5480 8306
imp 1184 8307
imp 7986 8308
imp 7962 8309
imp 5590 8310
all 8311
imp 5603 8032
imp 5670 8070
imp 8314 89
imp 8315 89
imp 5646 8316
imp 8317 89
imp 8318 89
imp 5611 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 5609 8333
imp 8334 89
imp 8313 8335
imp 8336 89
imp 5134 5203
imp 5201 8338
imp 3542 8339
imp 8020 8340
imp 8337 8341
all 8342
all 8343
= 260 0
imp 8031 8345
* 59 1148
= 8347 17
imp 8348 89
imp 410 8349
imp 8350 89
imp 8351 89
imp 8064 8352
imp 8353 89
imp 8354 89
imp 5749 8355
imp 8356 89
imp 8357 89
imp 8040 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8038 8372
imp 8373 89
imp 8346 8374
imp 8375 89
imp 410 5302
imp 5300 8377
imp 4125 8378
imp 5276 8379
imp 8376 8380
all 8381
all 8382
all 8383
spec 8207 382 8286
spec 8384 127 8385
spec 8344 112 8386
spec 8312 17 8387
spec 8305 5 8388
mp 5330 8389 2385
mp 7852 8390 2385
mp 7851 8391 2385
mp 1796 8392 2385
mp 372 8393 2385
subst 7741 112 7739 8298 8394
* 5 7769
= 1 7740
* 7750 382
spec 7818 382 7819
* 1 344
= 7740 8400
refl 7738
law 8402
subst 8401 69 7750 7809 8403
subst 7741 8398 8396 8399 8404
subst 8397 7738 8396 8405 8403
* 382 7750
* 344 7752
= 8408 1
* 5 7782
* 344 112
* 17 8411
= 8412 70
= 7733 8400
spec 66 382 2385
spec 8414 17 8415
refl 8410
law 8417
subst 8413 7782 7769 8416 8418
* 5 382
* 8420 17
* 17 344
* 8422 1
* 17 7733
= 8423 8424
spec 7776 382 7777
spec 8425 17 8426
* 382 5
* 8428 17
* 344 17
* 8430 112
= 8431 7784
spec 8414 5 8415
refl 8429
law 8434
subst 8432 8428 8420 8433 8435
= 1 8431
* 8430 1
* 344 70
= 8438 8439
* 305 5
* 8441 1
* 305 59
= 8442 8443
all 8444
spec 86 382 2385
spec 8445 5 8446
spec 8440 17 8447
subst 8437 8429 8407 8448 8435
subst 8409 8429 8421 8436 8449
subst 8409 8421 8410 8427 8450
subst 8409 8410 8396 8419 8451
= 7736 7733
* 382 69
refl 8454
law 8455
subst 8453 69 7750 7809 8456
subst 7737 8407 8396 8452 8457
subst 7737 8396 7738 8406 8458
subst 7737 7738 7739 8395 8459
subst 7735 69 193 2385 8460
mp 7720 7732 8461
mp 7717 2385 8462
intro 8463
gen 8464
mp 7687 7716 8465
intro 8466
dne 8467
mp 7684 2385 8468
intro 8469
gen 8470
mp 5091 5092 8471
intro 8472
dne 8473
mp 7683 2385 8474
intro 8475
gen 8476
mp 7681 7682 8477
intro 8478
dne 8479
mp 6520 2385 8480
intro 8481
gen 8482
mp 7681 7682 8483
intro 8484
dne 8485
mp 37 2385 8486
intro 8487
gen 8488
mp 1769 6537 8489
intro 8490
dne 8491
mp 104 2385 8492
intro 8493
spec 7291 1 7292
mp 1765 8495 2385
mp 1869 8496 2385
subst 5992 1 0 8497 5994
subst 7049 0 1 8498 7295
mp 104 2385 8499
intro 8500
mp 6519 8494 8501
intro 8502
dne 8503
intro 8504
intro 8505
gen 8506
gen 8507
gen 8508
gen 8509
mp 1875 7679 8510
intro 8511
mp 1732 2385 2385
intro 8513
intro 8514
mp 1755 2385 8515
intro 8516
dne 8517
mp 1731 8518 2385
intro 8519
intro 8520
gen 8521
gen 8522
gen 8523
mp 1761 8512 8524
intro 8525
imp 1368 235
all 8527
imp 1726 8528
all 8529
imp 1341 235
all 8531
ind 1726
spec 1343 1 2385
mp 1341 8534 2385
subst 5992 1 51 8535 5994
spec 466 0 2385
subst 235 51 1 8536 8537
intro 8538
gen 8539
mp 8532 8533 8540
= 169 345
imp 8542 89
all 8543
imp 8544 89
imp 8545 299
all 8546
all 8547
* 1643 5
s 8549
= 381 8550
imp 8551 89
all 8552
imp 8553 89
* 1 8550
+ 8555 112
= 17 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 8554 8561
imp 8562 89
imp 8563 89
imp 8548 8564
imp 8565 89
imp 8566 89
imp 259 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
= 5 529
imp 8576 89
imp 410 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8575 8582
spec 1412 5 2385
spec 8583 1 8584
mp 1368 8585 2385
subst 6943 5 1403 2385 7201
= 231 380
imp 8588 89
all 8589
imp 8590 89
= 231 342
imp 8592 89
all 8593
imp 8594 89
= 231 786
imp 8596 89
all 8597
imp 8598 89
imp 235 8599
imp 8595 8600
spec 478 168 2385
spec 8601 1 8602
spec 466 17 2385
mp 8591 8603 8604
imp 410 235
spec 8606 1 2385
mp 1402 8607 2385
mp 235 8605 8608
subst 235 1403 5 8587 8609
intro 8610
mp 1404 2385 2385
intro 8612
intro 8613
mp 1406 2385 8614
intro 8615
dne 8616
mp 1404 8611 8617
intro 8618
mp 1402 2385 2385
intro 8620
intro 8621
mp 1406 2385 8622
intro 8623
dne 8624
mp 1402 8619 8625
intro 8626
mp 1407 8627 2385
mp 471 2385 8628
intro 8629
gen 8630
mp 1409 8586 8631
intro 8632
dne 8633
intro 8634
gen 8635
intro 8636
gen 8637
mp 8530 8541 8638
mp 1727 8526 8639
intro 8640
imp 4463 6178
imp 4056 6191
imp 8643 89
imp 8644 89
imp 3692 8645
imp 8646 89
imp 8647 89
imp 4469 8648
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
imp 8659 89
all 8660
imp 8661 89
imp 4468 8662
imp 8663 89
imp 8642 8664
imp 8665 89
+ 112 17
= 8667 0
imp 4522 8668
+ 344 382
* 59 8670
= 8671 17
imp 8672 89
imp 410 8673
imp 8674 89
imp 8675 89
imp 4553 8676
imp 8677 89
imp 8678 89
imp 3764 8679
imp 8680 89
imp 8681 89
imp 4529 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 4527 8696
imp 8697 89
imp 8669 8698
imp 8699 89
imp 6767 5931
+ 305 344
* 59 8702
= 8703 17
imp 8704 89
imp 410 8705
imp 8706 89
imp 8707 89
imp 6739 8708
imp 8709 89
imp 8710 89
imp 3892 8711
imp 8712 89
imp 8713 89
imp 6773 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 6772 8728
imp 8729 89
imp 8701 8730
imp 8731 89
* 303 1
* 384 8733
* 8734 240
* 345 17
= 8735 8736
* 306 112
s 8738
+ 8739 1
= 8740 2861
imp 8741 89
all 8742
imp 8743 89
+ 2866 8738
= 17 8745
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
imp 8744 8750
imp 8751 89
imp 8752 89
imp 2858 8753
imp 8754 89
imp 8755 89
imp 259 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
* 1043 127
s 8765
+ 8766 1
= 8767 1923
imp 8768 89
all 8769
imp 8770 89
+ 1928 8765
= 17 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 8771 8777
imp 8778 89
imp 8779 89
imp 1920 8780
imp 8781 89
imp 8782 89
imp 259 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
* 1511 241
s 8792
+ 8793 1
= 8794 1589
imp 8795 89
all 8796
imp 8797 89
+ 1594 8792
= 17 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8798 8804
imp 8805 89
imp 8806 89
imp 1586 8807
imp 8808 89
imp 8809 89
imp 259 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
+ 383 303
= 8819 345
+ 345 383
= 8821 306
* 1476 382
s 8823
+ 8824 1
= 8825 1660
imp 8826 89
all 8827
imp 8828 89
+ 1665 8823
= 17 8830
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
imp 8829 8835
imp 8836 89
imp 8837 89
imp 1657 8838
imp 8839 89
imp 8840 89
imp 259 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
= 381 1923
imp 8850 89
all 8851
imp 8852 89
+ 1928 112
= 17 8854
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 8853 8859
imp 8860 89
imp 8861 89
imp 1920 8862
imp 8863 89
imp 8864 89
imp 259 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
* 8736 1
* 8874 1686
= 8875 8738
= 3984 306
imp 8877 89
all 8878
imp 8879 89
= 1686 0
imp 8880 8881
= 3500 1043
imp 8883 89
all 8884
imp 8885 89
+ 1476 112
= 8887 1157
= 343 3867
imp 8889 89
all 8890
imp 8891 89
+ 3872 127
= 17 8893
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
imp 8892 8898
imp 8899 89
imp 8900 89
imp 3864 8901
imp 8902 89
imp 8903 89
imp 259 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
+ 334 305
* 59 8913
= 8914 17
imp 8915 89
imp 410 8916
imp 8917 89
imp 8918 89
imp 8912 8919
imp 8920 89
imp 8921 89
imp 4032 8922
imp 8923 89
imp 8924 89
imp 8888 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8886 8939
imp 8940 89
imp 8882 8941
imp 8942 89
imp 8876 8943
imp 8873 8944
imp 8818 8945
imp 8849 8946
imp 8822 8947
+ 306 345
= 8949 1043
* 1157 344
s 8951
+ 8952 1
= 8953 3667
imp 8954 89
all 8955
imp 8956 89
+ 3672 8951
= 17 8958
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
imp 8957 8963
imp 8964 89
imp 8965 89
imp 3664 8966
imp 8967 89
imp 8968 89
imp 259 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
= 381 1589
imp 8978 89
all 8979
imp 8980 89
+ 1594 112
= 17 8982
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
imp 8981 8987
imp 8988 89
imp 8989 89
imp 1586 8990
imp 8991 89
imp 8992 89
imp 259 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
= 6186 8765
= 4186 1043
imp 9003 89
all 9004
imp 9005 89
= 6185 0
imp 9006 9007
= 4081 1511
imp 9009 89
all 9010
imp 9011 89
+ 1157 112
= 9013 1120
= 343 4007
imp 9015 89
all 9016
imp 9017 89
+ 4012 127
= 17 9019
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 9018 9024
imp 9025 89
imp 9026 89
imp 4004 9027
imp 9028 89
imp 9029 89
imp 259 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
+ 260 334
* 59 9039
= 9040 17
imp 9041 89
imp 410 9042
imp 9043 89
imp 9044 89
imp 9038 9045
imp 9046 89
imp 9047 89
imp 4233 9048
imp 9049 89
imp 9050 89
imp 9014 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 9012 9065
imp 9066 89
imp 9008 9067
imp 9068 89
imp 9002 9069
imp 9001 9070
imp 4056 9071
imp 8977 9072
imp 8950 9073
all 9074
+ 1043 306
= 9076 1511
= 381 1660
imp 9078 89
all 9079
imp 9080 89
+ 1665 112
= 17 9082
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
imp 9081 9087
imp 9088 89
imp 9089 89
imp 1657 9090
imp 9091 89
imp 9092 89
imp 259 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
+ 1658 1
= 9102 1511
imp 9103 89
all 9104
imp 9105 89
= 8670 0
imp 9106 9107
= 4255 1476
imp 9109 89
all 9110
imp 9111 89
+ 1120 112
= 9113 3515
= 169 5722
imp 9115 89
all 9116
imp 9117 89
imp 9118 299
all 9119
all 9120
s 3997
* 9122 5
s 9123
= 304 9124
imp 9125 89
all 9126
imp 9127 89
* 1 9124
+ 9129 241
= 17 9130
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 9128 9135
imp 9136 89
imp 9137 89
imp 9121 9138
imp 9139 89
imp 9140 89
imp 259 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
= 343 4208
imp 9150 89
all 9151
imp 9152 89
+ 4213 127
= 17 9154
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
imp 9153 9159
imp 9160 89
imp 9161 89
imp 4205 9162
imp 9163 89
imp 9164 89
imp 259 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
+ 1035 260
* 59 9174
= 9175 17
imp 9176 89
imp 410 9177
imp 9178 89
imp 9179 89
imp 9173 9180
imp 9181 89
imp 9182 89
imp 9149 9183
imp 9184 89
imp 9185 89
imp 9114 9186
imp 9187 89
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9112 9200
imp 9201 89
imp 9108 9202
imp 9203 89
imp 8672 9204
imp 9101 9205
imp 4553 9206
imp 3764 9207
imp 9077 9208
all 9209
all 9210
+ 3665 1
= 9212 1476
imp 9213 89
all 9214
imp 9215 89
= 8702 0
imp 9216 9217
= 5488 1157
imp 9219 89
all 9220
imp 9221 89
+ 3515 112
= 9223 3729
= 169 8124
imp 9225 89
all 9226
imp 9227 89
imp 9228 299
all 9229
all 9230
s 4198
* 9232 5
s 9233
= 304 9234
imp 9235 89
all 9236
imp 9237 89
* 1 9234
+ 9239 241
= 17 9240
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
imp 9238 9245
imp 9246 89
imp 9247 89
imp 9231 9248
imp 9249 89
imp 9250 89
imp 259 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
= 343 9124
imp 9260 89
all 9261
imp 9262 89
+ 9129 127
= 17 9264
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 9263 9269
imp 9270 89
imp 9271 89
imp 9121 9272
imp 9273 89
imp 9274 89
imp 259 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
+ 1156 1035
* 59 9284
= 9285 17
imp 9286 89
imp 410 9287
imp 9288 89
imp 9289 89
imp 9283 9290
imp 9291 89
imp 9292 89
imp 9259 9293
imp 9294 89
imp 9295 89
imp 9224 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9222 9310
imp 9311 89
imp 9218 9312
imp 9313 89
imp 8704 9314
imp 410 9315
imp 6739 9316
imp 3892 9317
imp 6773 9318
all 9319
all 9320
all 9321
+ 3737 1
= 9323 1157
imp 9324 89
all 9325
imp 9326 89
imp 9327 1102
= 5599 1120
imp 9329 89
all 9330
imp 9331 89
+ 3729 112
= 9333 3857
= 169 8227
imp 9335 89
all 9336
imp 9337 89
imp 9338 299
all 9339
all 9340
s 5722
* 9342 5
s 9343
= 304 9344
imp 9345 89
all 9346
imp 9347 89
* 1 9344
+ 9349 241
= 17 9350
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
imp 9348 9355
imp 9356 89
imp 9357 89
imp 9341 9358
imp 9359 89
imp 9360 89
imp 259 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
= 343 9234
imp 9370 89
all 9371
imp 9372 89
+ 9239 127
= 17 9374
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
imp 9373 9379
imp 9380 89
imp 9381 89
imp 9231 9382
imp 9383 89
imp 9384 89
imp 259 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 1190
imp 9394 89
imp 9395 89
imp 9369 9396
imp 9397 89
imp 9398 89
imp 9334 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 9332 9413
imp 9414 89
imp 9328 9415
imp 9416 89
imp 1096 9417
imp 410 9418
imp 8912 9419
imp 4032 9420
imp 8888 9421
all 9422
all 9423
all 9424
all 9425
= 1033 1120
+ 3865 1
= 9428 382
imp 9429 89
all 9430
imp 9431 89
imp 9432 1102
= 1104 3515
imp 9434 89
all 9435
imp 9436 89
= 1109 3997
s 8116
= 169 9439
imp 9440 89
all 9441
imp 9442 89
imp 9443 299
all 9444
all 9445
s 8124
* 9447 5
s 9448
= 304 9449
imp 9450 89
all 9451
imp 9452 89
* 1 9449
+ 9454 241
= 17 9455
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
imp 9453 9460
imp 9461 89
imp 9462 89
imp 9446 9463
imp 9464 89
imp 9465 89
imp 259 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 1193
imp 9475 89
imp 9476 89
imp 9438 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 9437 9491
imp 9492 89
imp 9433 9493
imp 9494 89
imp 1096 9495
imp 410 9496
imp 1094 9497
imp 4233 9498
imp 9427 9499
all 9500
all 9501
all 9502
all 9503
all 9504
spec 1225 345 2385
spec 9505 383 9506
spec 9426 240 9507
spec 9322 303 9508
spec 9211 8736 9509
spec 9075 384 9510
spec 8948 8733 9511
= 8821 1
+ 383 241
s 9514
+ 345 382
s 9516
= 9517 193
refl 9515
law 9519
subst 9518 9514 344 2385 9520
+ 241 382
+ 51 9522
+ 51 9523
= 1 9517
= 9517 1
+ 9523 51
+ 382 344
+ 51 9528
+ 9529 51
= 9530 1
+ 9522 51
+ 51 9532
+ 9528 51
+ 51 9534
= 9535 231
= 9534 1
+ 51 382
+ 241 9538
+ 382 231
+ 51 1104
= 9540 9541
+ 344 8
+ 5 5171
= 9543 9544
all 9545
spec 34 241 2385
spec 9546 51 9547
spec 9542 382 9548
+ 382 51
+ 241 9550
+ 344 51
+ 382 9552
= 9553 1104
+ 1 344
= 5171 9555
spec 15 382 2385
spec 9556 51 9557
refl 9551
law 9559
subst 9554 9550 9538 9558 9560
+ 9528 1
+ 382 5171
= 9562 9563
+ 344 5
+ 9565 1
= 9566 9543
all 9567
spec 23 241 2385
spec 9568 382 9569
spec 9564 51 9570
subst 9537 9551 9539 9561 9571
subst 9537 9539 9523 9549 9572
refl 9533
law 9574
subst 9536 9532 9523 9573 9575
+ 9529 1
+ 51 9562
= 9577 9578
+ 2438 1
+ 51 8
= 9580 9581
all 9582
spec 23 51 2385
spec 9583 9522 9584
spec 9579 51 9585
subst 9531 9533 9524 9576 9586
s 9523
= 1 9530
+ 9523 0
s 9590
+ 9529 0
s 9592
= 9593 193
add0 9523
law 9595
refl 9591
law 9597
subst 9594 9590 9523 9596 9598
addS 9523 0
law 9600
subst 9531 9591 9588 9599 9601
refl 9527
law 9603
subst 9589 9527 9588 9602 9604
= 9516 1
+ 9538 241
+ 51 344
+ 9608 382
= 9609 1
+ 51 6185
+ 51 8670
= 9612 231
spec 9556 241 9557
refl 9611
law 9615
subst 9613 6185 9522 9614 9616
+ 9608 1
+ 51 5171
= 9618 9619
spec 9583 382 9584
spec 9620 241 9621
subst 9610 9611 9523 9617 9622
+ 1 382
= 9516 9624
= 345 1
= 1 9552
= 9552 1
+ 382 0
s 9629
+ 344 0
s 9631
= 9632 193
add0 382
law 9634
refl 9630
law 9636
subst 9633 9629 382 9635 9637
addS 382 0
law 9639
subst 9628 9630 383 9638 9640
refl 9550
law 9642
subst 9627 9550 383 9641 9643
subst 9626 9550 9538 9558 9644
refl 9514
law 9646
subst 9625 383 9538 9645 9647
subst 9606 9607 9523 9623 9648
subst 9518 9514 9523 9649 9520
subst 9526 9588 9527 9605 9650
subst 9526 9527 9524 9587 9651
subst 9525 9515 9524 9652 9520
+ 51 241
+ 9538 9654
+ 9608 9538
= 9656 1
+ 382 9654
+ 51 9658
+ 344 9538
+ 51 9660
= 9661 231
= 9660 1
+ 344 231
= 9664 9619
+ 305 8
+ 5 5270
= 9666 9667
all 9668
spec 34 382 2385
spec 9669 51 9670
spec 9665 241 9671
subst 9663 9611 9523 9617 9672
refl 9659
law 9674
subst 9662 9658 9523 9673 9675
spec 9620 9654 9621
subst 9657 9659 9524 9676 9677
+ 9538 303
+ 9608 383
= 9680 9618
= 383 1
+ 241 51
= 1104 9624
spec 15 241 2385
spec 9684 51 9685
= 1 9550
= 9550 1
+ 241 0
s 9689
= 9630 193
add0 241
law 9692
refl 9690
law 9694
subst 9691 9689 241 9693 9695
addS 241 0
law 9697
subst 9688 9690 303 9696 9698
refl 9683
law 9700
subst 9687 9683 303 9699 9701
subst 9682 9683 9654 9686 9702
refl 9679
law 9704
subst 9681 303 9654 9703 9705
+ 1 383
= 8821 9707
refl 8819
law 9709
subst 9708 383 9538 9645 9710
subst 9513 9679 9655 9706 9711
subst 9513 9655 9524 9678 9712
subst 9513 9524 9515 9653 9713
subst 9513 9515 345 9521 9714
mp 8820 9512 9715
= 381 1478
imp 9717 89
all 9718
imp 9719 89
+ 1483 112
= 17 9721
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
imp 9720 9726
imp 9727 89
imp 9728 89
imp 1475 9729
imp 9730 89
imp 9731 89
imp 259 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
* 1476 112
s 9741
+ 9742 1
= 9743 1660
imp 9744 89
all 9745
imp 9746 89
+ 1665 9741
= 17 9748
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
imp 9747 9753
imp 9754 89
imp 9755 89
imp 1657 9756
imp 9757 89
imp 9758 89
imp 259 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9740 9767
spec 1027 344 2385
spec 9768 17 9769
mp 1796 9770 2385
mp 8818 9716 9771
* 1511 112
s 9773
+ 9774 1
= 9775 1589
imp 9776 89
all 9777
imp 9778 89
+ 1594 9773
= 17 9780
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
imp 9779 9785
imp 9786 89
imp 9787 89
imp 1586 9788
imp 9789 89
imp 9790 89
imp 259 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 5134 9799
spec 1027 382 2385
spec 9800 5 9801
mp 1820 9802 2385
mp 8791 9772 9803
* 1043 112
s 9805
+ 9806 1
= 9807 1923
imp 9808 89
all 9809
imp 9810 89
+ 1928 9805
= 17 9812
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 9811 9817
imp 9818 89
imp 9819 89
imp 1920 9820
imp 9821 89
imp 9822 89
imp 259 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 5480 9831
spec 1027 241 2385
spec 9832 1 9833
mp 5380 9834 2385
mp 8764 9804 9835
* 8736 384
* 9837 1686
= 9838 1
* 5 8733
* 9840 127
* 383 9841
* 384 1
* 9843 112
* 303 9844
+ 9842 9845
* 17 384
* 9847 241
* 345 9848
* 8736 5
* 9850 127
* 383 9851
+ 9849 9852
= 9853 1
* 383 17
* 303 17
+ 9855 9856
* 345 112
* 383 112
+ 9858 9859
* 193 112
= 9860 9861
= 1 305
= 1 9516
subst 9864 9514 344 2385 9647
refl 344
law 9866
subst 9863 344 9514 9865 9867
= 9860 1
+ 7745 7769
+ 17 9870
+ 17 9871
* 9515 17
* 9517 112
= 1 9874
= 9874 1
* 9524 17
+ 51 9529
* 9878 112
= 9879 1
* 9523 17
+ 2562 9881
* 51 112
* 9529 112
+ 9883 9884
= 9885 1
+ 17 9881
+ 112 9884
= 9888 113
= 9884 1
* 9522 17
+ 2562 9891
* 9528 112
+ 9883 9893
= 9894 1
+ 17 9891
+ 112 9893
= 9897 113
= 9893 1
+ 7755 7782
+ 7757 8411
= 9901 1
+ 7745 7782
* 112 382
+ 9904 8411
+ 9904 1
= 9905 9906
refl 9903
law 9908
subst 9907 7782 7769 8416 9909
+ 1 8411
= 9901 9911
refl 9900
law 9913
subst 9912 7755 7745 7763 9914
subst 9902 9903 9870 9910 9915
* 9528 1
+ 7734 7733
= 9917 9918
* 9565 1
+ 7733 59
= 9920 9921
all 9922
spec 80 241 2385
spec 9923 382 9924
spec 9919 17 9925
subst 9899 9900 9870 9916 9926
refl 9896
law 9928
subst 9898 9891 9870 9927 9929
+ 1 9893
= 9894 9931
spec 56 17 2385
refl 9892
law 9934
subst 9932 2562 17 9933 9935
subst 9895 9896 9871 9930 9936
* 9529 1
+ 55 9917
= 9938 9939
spec 2584 9522 2585
spec 9940 17 9941
subst 9890 9892 9871 9937 9942
refl 9887
law 9944
subst 9889 9881 9871 9943 9945
+ 1 9884
= 9885 9947
refl 9882
law 9949
subst 9948 2562 17 9933 9950
subst 9886 9887 9872 9946 9951
* 9878 1
+ 55 9938
= 9953 9954
spec 2584 9523 2585
spec 9955 17 9956
subst 9880 9882 9872 9952 9957
= 9874 7784
refl 9873
law 9960
subst 9959 9515 9524 9652 9961
subst 9876 9877 9872 9958 9962
subst 9875 9873 9872 9963 9961
+ 17 7769
+ 17 7745
+ 9965 9966
* 112 344
+ 112 9968
+ 112 9904
+ 9969 9970
= 9971 1
+ 7769 9966
+ 17 9973
+ 9968 9970
+ 112 9975
= 9976 113
= 9975 1
+ 7769 7745
+ 17 9979
+ 9968 9904
+ 112 9981
= 9982 113
+ 9968 1
+ 1 9968
= 9984 9985
spec 15 7769 2385
spec 9986 7745 9987
refl 9980
law 9989
subst 9983 9979 9870 9988 9990
+ 9968 113
+ 112 9984
= 9992 9993
* 127 305
+ 9995 8
+ 9995 1
+ 5 9997
= 9996 9998
all 9999
spec 34 7769 2385
spec 10000 17 10001
spec 9994 7745 10002
subst 9978 9980 9871 9991 10003
refl 9974
law 10005
subst 9977 9973 9871 10004 10006
+ 9969 1
= 10008 9993
+ 2526 1
+ 127 8
= 10010 10011
all 10012
spec 23 17 2385
spec 10013 7769 10014
spec 10009 9966 10015
subst 9972 9974 9872 10007 10016
+ 9965 9856
+ 9969 9859
= 10019 10008
= 9859 1
* 9654 17
* 9538 112
= 10023 1
+ 2562 7755
+ 9883 7757
= 10026 1
+ 17 7755
+ 112 7757
= 10029 113
refl 10028
law 10031
subst 10030 7755 7745 7763 10032
+ 1 7757
= 10026 10034
refl 10025
law 10036
subst 10035 2562 17 9933 10037
subst 10027 10028 9966 10033 10038
* 9538 1
+ 55 7734
= 10040 10041
spec 2584 241 2585
spec 10042 17 10043
subst 10024 10025 9966 10039 10044
= 9859 7784
refl 9856
law 10047
subst 10046 303 9654 9703 10048
subst 10021 10022 9966 10045 10049
refl 10018
law 10051
subst 10020 9856 9966 10050 10052
+ 1 9859
= 9860 10054
= 9858 1
* 9538 17
* 9608 112
= 10058 1
+ 2562 7782
+ 9883 8411
= 10061 1
+ 17 7782
+ 112 8411
= 10064 113
refl 10063
law 10066
subst 10065 7782 7769 8416 10067
= 10061 9911
refl 10060
law 10070
subst 10069 2562 17 9933 10071
subst 10062 10063 9965 10068 10072
* 9608 1
+ 55 7733
= 10074 10075
spec 2584 382 2585
spec 10076 17 10077
subst 10059 10060 9965 10073 10078
= 9858 7784
refl 9855
law 10081
subst 10080 383 9538 9645 10082
subst 10056 10057 9965 10079 10083
refl 9857
law 10085
subst 10055 9855 9965 10084 10086
subst 9869 10018 9967 10053 10087
subst 9869 9967 9872 10017 10088
subst 9869 9872 9873 9964 10089
subst 9862 9514 344 9868 10090
* 345 1
+ 10092 9852
= 10093 9860
= 1 9848
+ 382 303
= 10096 344
imp 5168 1102
imp 3542 7578
imp 10099 89
imp 10100 89
imp 5177 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 5175 10115
imp 10116 89
imp 10098 10117
imp 10118 89
+ 344 383
= 10120 305
imp 8873 5258
imp 1796 10122
imp 7851 10123
imp 10121 10124
imp 7877 10125
+ 305 345
= 10127 334
imp 9001 5381
imp 2756 10129
imp 7928 10130
imp 10128 10131
imp 7902 10132
all 10133
+ 334 306
= 10135 260
imp 9101 3188
imp 1184 10137
imp 1147 10138
imp 10136 10139
imp 7960 10140
all 10141
all 10142
imp 5201 5591
imp 3542 10144
imp 5177 10145
imp 8018 10146
all 10147
all 10148
all 10149
imp 8031 1102
imp 8064 1190
imp 10152 89
imp 10153 89
imp 5749 10154
imp 10155 89
imp 10156 89
imp 8040 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 8038 10171
imp 10172 89
imp 10151 10173
imp 10174 89
imp 5300 1443
imp 4125 10176
imp 5276 10177
imp 10175 10178
all 10179
all 10180
all 10181
all 10182
= 8103 382
imp 10184 89
all 10185
imp 10186 89
imp 10187 1102
= 1104 1148
imp 10189 89
all 10190
imp 10191 89
= 1109 3996
imp 8151 1193
imp 10194 89
imp 10195 89
imp 10193 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 10192 10210
imp 10211 89
imp 10188 10212
imp 10213 89
= 1033 1119
imp 4299 1444
imp 10215 10216
imp 10214 10217
all 10218
all 10219
all 10220
all 10221
all 10222
spec 1453 344 2385
spec 10223 382 10224
spec 10183 127 10225
spec 10150 303 10226
spec 10143 17 10227
spec 10134 5 10228
spec 10126 8733 10229
mp 10119 10230 2385
= 10120 1
subst 9864 9514 9523 9649 9647
= 10120 5171
refl 10096
law 10235
subst 10234 303 9654 9703 10236
subst 10232 9658 9523 9673 10237
subst 10232 9523 9514 10233 10238
subst 10232 9514 344 2385 10239
mp 10097 10231 10240
mp 1796 10241 2385
mp 1820 10242 2385
mp 8764 10243 9835
refl 9841
law 10245
subst 10095 9841 17 10244 10246
* 383 1
+ 9858 10248
= 10249 9860
= 1 9851
= 9514 344
imp 6708 3184
imp 6739 3192
imp 10254 89
imp 10255 89
imp 3542 10256
imp 10257 89
imp 10258 89
imp 6715 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 6713 10273
imp 10274 89
imp 10253 10275
imp 10276 89
= 4081 306
imp 10278 89
all 10279
imp 10280 89
imp 10281 1102
= 3500 334
imp 10283 89
all 10284
imp 10285 89
= 8887 1156
imp 8912 1190
imp 10288 89
imp 10289 89
imp 4125 10290
imp 10291 89
imp 10292 89
imp 10287 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10286 10307
imp 10308 89
imp 10282 10309
imp 10310 89
= 9516 305
* 8874 127
= 10313 112
imp 5480 10314
imp 8818 10315
imp 7851 10316
imp 10312 10317
imp 10311 10318
= 4255 1043
imp 10320 89
all 10321
imp 10322 89
imp 10323 5169
= 4081 260
imp 10325 89
all 10326
imp 10327 89
= 9013 1119
imp 9038 5207
imp 10330 89
imp 10331 89
imp 4299 10332
imp 10333 89
imp 10334 89
imp 10329 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10328 10349
imp 10350 89
imp 10324 10351
imp 10352 89
+ 306 344
= 10354 334
= 1539 127
imp 5134 10356
imp 4056 10357
imp 7928 10358
imp 10355 10359
imp 10353 10360
all 10361
= 5488 1511
imp 10363 89
all 10364
imp 10365 89
imp 10366 5268
= 4255 1035
imp 10368 89
all 10369
imp 10370 89
= 9113 1148
imp 9173 5306
imp 10373 89
imp 10374 89
imp 5536 10375
imp 10376 89
imp 10377 89
imp 10372 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10371 10392
imp 10393 89
imp 10367 10394
imp 10395 89
+ 1043 305
= 10397 260
imp 9740 2063
imp 4553 10399
imp 1147 10400
imp 10398 10401
imp 10396 10402
all 10403
all 10404
= 5599 1476
imp 10406 89
all 10407
imp 10408 89
imp 10409 5392
= 5488 1156
imp 10411 89
all 10412
imp 10413 89
= 9223 1111
imp 9283 5430
imp 10416 89
imp 10417 89
imp 5646 10418
imp 10419 89
imp 10420 89
imp 10415 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 10414 10435
imp 10436 89
imp 10410 10437
imp 10438 89
imp 410 3188
imp 6739 10440
imp 3542 10441
imp 6715 10442
imp 10439 10443
all 10444
all 10445
all 10446
= 5703 1157
imp 10448 89
all 10449
imp 10450 89
imp 10451 1102
= 5599 1119
imp 10453 89
all 10454
imp 10455 89
= 9333 3507
imp 5749 9396
imp 10458 89
imp 10459 89
imp 10457 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
imp 10456 10474
imp 10475 89
imp 10452 10476
imp 10477 89
imp 8912 1443
imp 4125 10479
imp 10287 10480
imp 10478 10481
all 10482
all 10483
all 10484
all 10485
spec 10223 383 10224
spec 10486 112 10487
spec 10447 241 10488
spec 10405 17 10489
spec 10362 384 10490
spec 10319 1 10491
mp 10277 10492 2385
mp 10252 10493 2385
mp 1796 10494 2385
mp 8791 10495 9803
mp 5380 10496 2385
refl 9844
law 10498
subst 10251 9844 17 10497 10499
subst 10250 17 9844 10500 10086
subst 10094 17 9841 10247 10501
subst 9854 9857 8736 10091 10502
* 5 112
* 1 10504
* 112 241
* 5 10506
* 1 10507
* 241 382
* 112 10509
* 5 10510
* 1 10511
* 5 9904
* 1 10513
* 5 127
* 1 10515
* 127 241
* 5 10517
* 1 10518
* 127 10509
* 5 10520
* 1 10521
* 127 382
* 5 10523
* 1 10524
+ 10522 10525
+ 10519 10526
+ 10516 10527
+ 10514 10528
+ 10512 10529
+ 10508 10530
+ 10505 10531
= 1 9853
+ 10512 10514
+ 10508 10534
+ 10505 10535
+ 10528 10536
* 17 10509
* 5 10538
* 382 344
* 241 10540
* 17 10541
* 5 10542
* 241 344
* 17 10544
* 5 10545
+ 10543 10546
+ 10539 10547
+ 7746 10548
* 17 127
* 5 10550
* 17 10523
* 5 10552
* 127 10540
* 17 10554
* 5 10555
* 127 344
* 17 10557
* 5 10558
+ 10556 10559
+ 10553 10560
+ 10551 10561
+ 10549 10562
= 10563 1
+ 10514 10527
+ 10512 10565
+ 10508 10566
+ 10505 10567
+ 10516 10568
+ 10559 10548
+ 10556 10570
+ 10553 10571
+ 10551 10572
+ 7746 10573
= 10574 1
+ 10516 10567
+ 10505 10576
+ 7746 10572
+ 10551 10578
+ 10551 1
= 10579 10580
= 10578 1
+ 10516 10566
+ 10508 10583
+ 7746 10571
+ 10553 10585
+ 10553 1
= 10586 10587
= 10585 1
+ 10516 10565
+ 10512 10590
+ 7746 10570
+ 10556 10592
+ 10556 1
= 10593 10594
+ 10559 1
+ 7746 10596
+ 7746 1
+ 10559 10598
= 10597 10599
* 17 9904
+ 10601 8
+ 10601 1
+ 5 10603
= 10602 10604
all 10605
spec 34 10516 2385
spec 10606 10514 10607
spec 10600 10527 10608
refl 10591
law 10610
subst 10595 10590 10529 10609 10611
+ 7746 10594
+ 10556 10598
= 10613 10614
spec 10606 10512 10607
spec 10615 10565 10616
subst 10589 10591 10530 10612 10617
refl 10584
law 10619
subst 10588 10583 10530 10618 10620
+ 7746 10587
+ 10553 10598
= 10622 10623
spec 10606 10508 10607
spec 10624 10566 10625
subst 10582 10584 10531 10621 10626
refl 10577
law 10628
subst 10581 10576 10531 10627 10629
+ 7746 10580
+ 10551 10598
= 10631 10632
spec 10606 10505 10607
spec 10633 10567 10634
subst 10575 10577 10532 10630 10635
+ 10527 10536
+ 10516 10637
+ 10548 10562
+ 7746 10639
= 10640 10598
= 10639 1
+ 10514 10526
+ 10512 10643
+ 10508 10644
+ 10505 10645
+ 10519 10646
+ 10559 10547
+ 10556 10648
+ 10553 10649
+ 10551 10650
+ 10539 10651
= 10652 1
+ 10519 10645
+ 10505 10654
+ 10539 10650
+ 10551 10656
= 10657 10580
= 10656 1
+ 10519 10644
+ 10508 10660
+ 10539 10649
+ 10553 10662
= 10663 10587
= 10662 1
+ 10519 10643
+ 10512 10666
+ 10539 10648
+ 10556 10668
= 10669 10594
+ 10539 10596
+ 10539 1
+ 10559 10672
= 10671 10673
* 112 10540
* 17 10675
+ 10676 8
+ 10676 1
+ 5 10678
= 10677 10679
all 10680
spec 34 10519 2385
spec 10681 10514 10682
spec 10674 10526 10683
refl 10667
law 10685
subst 10670 10666 10565 10684 10686
+ 10539 10594
+ 10556 10672
= 10688 10689
spec 10681 10512 10682
spec 10690 10643 10691
subst 10665 10667 10566 10687 10692
refl 10661
law 10694
subst 10664 10660 10566 10693 10695
+ 10539 10587
+ 10553 10672
= 10697 10698
spec 10681 10508 10682
spec 10699 10644 10700
subst 10659 10661 10567 10696 10701
refl 10655
law 10703
subst 10658 10654 10567 10702 10704
+ 10539 10580
+ 10551 10672
= 10706 10707
spec 10681 10505 10682
spec 10708 10645 10709
subst 10653 10655 10568 10705 10710
+ 10526 10536
+ 10519 10712
+ 10547 10562
+ 10539 10714
= 10715 10672
= 10714 1
+ 10514 10525
+ 10512 10718
+ 10508 10719
+ 10505 10720
+ 10522 10721
+ 10559 10546
+ 10556 10723
+ 10553 10724
+ 10551 10725
+ 10543 10726
= 10727 1
+ 10522 10720
+ 10505 10729
+ 10543 10725
+ 10551 10731
= 10732 10580
= 10731 1
+ 10522 10719
+ 10508 10735
+ 10543 10724
+ 10553 10737
= 10738 10587
= 10737 1
+ 10522 10718
+ 10512 10741
+ 10543 10723
+ 10556 10743
= 10744 10594
+ 10543 10596
+ 10543 1
+ 10559 10747
= 10746 10748
* 344 305
* 382 10750
* 112 10751
* 17 10752
+ 10753 8
+ 10753 1
+ 5 10755
= 10754 10756
all 10757
spec 34 10522 2385
spec 10758 10514 10759
spec 10749 10525 10760
refl 10742
law 10762
subst 10745 10741 10643 10761 10763
+ 10543 10594
+ 10556 10747
= 10765 10766
spec 10758 10512 10759
spec 10767 10718 10768
subst 10740 10742 10644 10764 10769
refl 10736
law 10771
subst 10739 10735 10644 10770 10772
+ 10543 10587
+ 10553 10747
= 10774 10775
spec 10758 10508 10759
spec 10776 10719 10777
subst 10734 10736 10645 10773 10778
refl 10730
law 10780
subst 10733 10729 10645 10779 10781
+ 10543 10580
+ 10551 10747
= 10783 10784
spec 10758 10505 10759
spec 10785 10720 10786
subst 10728 10730 10646 10782 10787
+ 10525 10536
+ 10522 10789
+ 10546 10562
+ 10543 10791
= 10792 10747
= 10791 1
+ 10525 10535
+ 10505 10795
+ 10546 10561
+ 10551 10797
= 10798 10580
= 10797 1
+ 10525 10534
+ 10508 10801
+ 10546 10560
+ 10553 10803
= 10804 10587
= 10803 1
+ 10525 10514
+ 10512 10807
+ 10546 10559
+ 10556 10809
= 10810 10594
+ 10546 1
+ 1 10546
= 10812 10813
spec 15 10525 2385
spec 10814 10514 10815
refl 10808
law 10817
subst 10811 10807 10718 10816 10818
+ 10546 10594
+ 10556 10812
= 10820 10821
* 382 305
* 112 10823
* 17 10824
+ 10825 8
+ 10825 1
+ 5 10827
= 10826 10828
all 10829
spec 34 10525 2385
spec 10830 10512 10831
spec 10822 10514 10832
subst 10806 10808 10719 10819 10833
refl 10802
law 10835
subst 10805 10801 10719 10834 10836
+ 10546 10587
+ 10553 10812
= 10838 10839
spec 10830 10508 10831
spec 10840 10534 10841
subst 10800 10802 10720 10837 10842
refl 10796
law 10844
subst 10799 10795 10720 10843 10845
+ 10546 10580
+ 10551 10812
= 10847 10848
spec 10830 10505 10831
spec 10849 10535 10850
subst 10794 10796 10721 10846 10851
refl 10790
law 10853
subst 10793 10789 10721 10852 10854
+ 10547 1
+ 10543 10812
= 10856 10857
+ 10753 5
+ 10859 1
= 10860 10754
all 10861
spec 23 10522 2385
spec 10862 10525 10863
spec 10858 10536 10864
subst 10717 10790 10722 10855 10865
subst 10717 10722 10646 10788 10866
refl 10713
law 10868
subst 10716 10712 10646 10867 10869
+ 10548 1
+ 10539 10856
= 10871 10872
+ 10676 5
+ 10874 1
= 10875 10677
all 10876
spec 23 10519 2385
spec 10877 10526 10878
spec 10873 10536 10879
subst 10642 10713 10647 10870 10880
subst 10642 10647 10568 10711 10881
refl 10638
law 10883
subst 10641 10637 10568 10882 10884
+ 10549 1
+ 7746 10871
= 10886 10887
+ 10601 5
+ 10889 1
= 10890 10602
all 10891
spec 23 10516 2385
spec 10892 10527 10893
spec 10888 10536 10894
subst 10564 10638 10569 10885 10895
subst 10564 10569 10532 10636 10896
+ 10528 9845
+ 10549 9852
= 10899 10886
= 9852 1
+ 10505 10514
* 9654 10902
+ 10551 10559
* 9538 10904
= 10905 1
+ 10508 10512
+ 10902 10907
+ 10553 10556
+ 10904 10909
= 10910 1
+ 10514 10907
+ 10505 10912
+ 10559 10909
+ 10551 10914
= 10915 10580
= 10914 1
+ 10514 10512
+ 10508 10918
+ 10559 10556
+ 10553 10920
= 10921 10587
+ 1 10559
= 10596 10923
spec 15 10514 2385
spec 10924 10512 10925
refl 10919
law 10927
subst 10922 10918 10534 10926 10928
+ 10559 10587
+ 10553 10596
= 10930 10931
* 241 305
* 112 10933
* 17 10934
+ 10935 8
+ 10935 1
+ 5 10937
= 10936 10938
all 10939
spec 34 10514 2385
spec 10940 10508 10941
spec 10932 10512 10942
subst 10917 10919 10535 10929 10943
refl 10913
law 10945
subst 10916 10912 10535 10944 10946
+ 10904 1
+ 10551 10596
= 10948 10949
* 17 10506
+ 10951 5
+ 10952 1
+ 10951 8
= 10953 10954
all 10955
spec 23 10505 2385
spec 10956 10514 10957
spec 10950 10907 10958
subst 10911 10913 10536 10947 10959
* 51 10902
* 241 10902
+ 10961 10962
* 51 10904
* 382 10904
+ 10964 10965
= 10966 1
+ 10902 10962
+ 10904 10965
= 10969 10948
= 10965 1
* 241 10505
* 241 10514
+ 10972 10973
* 382 10551
* 382 10559
+ 10975 10976
= 10977 1
+ 10508 10973
+ 10553 10976
= 10980 10587
= 10976 1
* 241 10513
* 1 10983
* 382 10558
* 5 10985
= 10986 59
= 10985 1
* 241 9904
* 5 10989
* 382 10557
* 17 10991
= 10992 70
= 10991 1
* 10506 382
* 10523 1
* 127 7734
= 10996 10997
* 7780 1
* 241 59
= 10999 11000
all 11001
spec 86 112 2385
spec 11002 241 11003
spec 10998 382 11004
* 241 112
* 11006 382
* 382 127
* 11008 344
= 11009 8400
spec 7761 112 7762
refl 11007
law 11012
subst 11010 11006 10506 11011 11013
= 1 11009
* 11008 1
* 127 1
* 382 11017
= 11016 11018
spec 7798 112 7799
spec 11019 382 11020
subst 11015 11007 10989 11021 11013
subst 10994 11007 10995 11014 11022
subst 10994 10995 10510 11005 11023
refl 10990
law 11025
subst 10993 10989 10510 11024 11026
* 7767 9904
spec 7772 9904 7778
* 7780 9904
* 7782 10557
* 1 10557
= 11031 11032
refl 11030
law 11034
subst 11033 7780 7767 7786 11035
= 1 11031
spec 7793 9904 7800
subst 11037 11030 10983 11038 11035
subst 10988 11030 11028 11036 11039
subst 10988 11028 10990 11029 11040
subst 10988 10990 10511 11027 11041
refl 10984
law 11043
subst 10987 10983 10511 11042 11044
* 1 241
* 11046 10513
* 8420 1
* 5 7734
= 11048 11049
spec 86 1 2385
spec 85 241 11051
spec 11050 10513 11052
* 241 1
* 11054 10513
* 8428 10558
* 1 10558
= 11056 11057
spec 7761 1 7762
refl 11055
law 11060
subst 11058 11054 11046 11059 11061
= 1 11056
* 8428 1
* 382 59
= 11064 11065
spec 7798 1 7799
spec 11066 10513 11067
subst 11063 11055 10973 11068 11061
subst 10982 11055 11047 11062 11069
subst 10982 11047 10984 11053 11070
subst 10982 10984 10512 11045 11071
refl 10979
law 11073
subst 10981 10973 10512 11072 11074
+ 1 10976
= 10977 11076
= 10975 1
* 241 10504
* 1 11079
* 382 10550
* 5 11081
= 11082 59
= 11081 1
* 5 11006
* 17 11008
= 11086 70
refl 11085
law 11088
subst 11087 11006 10506 11011 11089
* 7767 112
spec 7772 112 7778
* 7780 112
* 7782 127
* 1 127
= 11094 11095
refl 11093
law 11097
subst 11096 7780 7767 7786 11098
= 1 11094
spec 7793 112 7800
subst 11100 11093 11079 11101 11098
subst 11084 11093 11091 11099 11102
subst 11084 11091 11085 11092 11103
subst 11084 11085 10507 11090 11104
refl 11080
law 11106
subst 11083 11079 10507 11105 11107
* 11046 10504
spec 11050 10504 11052
* 11054 10504
* 8428 10550
* 1 10550
= 11112 11113
refl 11111
law 11115
subst 11114 11054 11046 11059 11116
= 1 11112
spec 11066 10504 11067
subst 11118 11111 10972 11119 11116
subst 11078 11111 11109 11117 11120
subst 11078 11109 11080 11110 11121
subst 11078 11080 10508 11108 11122
refl 10974
law 11124
subst 11077 10972 10508 11123 11125
subst 10978 10979 10907 11075 11126
* 382 10580
+ 10975 7734
= 11128 11129
* 344 8
+ 7794 7733
= 11131 11132
all 11133
spec 74 241 2385
spec 11134 10505 11135
spec 11130 10514 11136
subst 10971 10974 10907 11127 11137
refl 10968
law 11139
subst 10970 10962 10907 11138 11140
+ 1 10965
= 10966 11142
= 10964 1
* 51 10505
* 51 10514
+ 11145 11146
* 51 10551
* 51 10559
+ 11148 11149
= 11150 1
+ 10505 11146
+ 10551 11149
= 11153 10580
spec 56 10514 2385
refl 11152
law 11156
subst 11154 11146 10514 11155 11157
+ 1 11149
= 11150 11159
spec 56 10505 2385
refl 11147
law 11162
subst 11160 11145 10505 11161 11163
subst 11151 11152 10902 11158 11164
* 51 10580
+ 11148 55
= 11166 11167
* 51 8
+ 245 55
= 11169 11170
all 11171
spec 74 51 2385
spec 11172 10505 11173
spec 11168 10514 11174
subst 11144 11147 10902 11165 11175
refl 10963
law 11177
subst 11143 10961 10902 11176 11178
subst 10967 10968 10908 11141 11179
spec 10042 10902 10043
subst 10906 10963 10908 11180 11181
subst 10906 10908 10536 10960 11182
* 9654 9844
* 9538 9851
= 11185 10040
= 9851 1
* 1 8420
+ 64 11188
* 11189 112
* 5 8422
+ 7750 11191
* 11192 127
= 11193 1
* 64 112
* 11188 112
+ 11195 11196
* 7750 127
* 11191 127
+ 11198 11199
= 11200 1
+ 10505 11196
+ 10551 11199
= 11203 10580
= 11199 1
* 8420 112
* 1 11206
* 8422 127
* 5 11208
= 11209 59
= 11208 1
* 5 7757
* 344 127
* 17 11213
= 11214 70
spec 8414 112 8415
refl 11212
law 11217
subst 11215 7757 9904 11216 11218
spec 8425 112 8426
subst 11211 11212 10513 11219 11220
refl 11207
law 11222
subst 11210 11206 10513 11221 11223
* 11191 1
* 5 8423
= 11225 11226
spec 85 8420 11051
spec 11227 112 11228
subst 11205 11207 10514 11224 11229
refl 11202
law 11231
subst 11204 11196 10514 11230 11232
+ 1 11199
= 11200 11234
* 7750 1
* 5 70
= 11236 11237
spec 85 5 11051
spec 11238 112 11239
refl 11197
law 11241
subst 11235 11195 10505 11240 11242
subst 11201 11202 10902 11233 11243
* 11192 1
+ 11236 11225
= 11245 11246
+ 7752 5
* 11248 1
+ 7816 59
= 11249 11250
all 11251
spec 80 64 2385
spec 11252 11188 11253
spec 11247 112 11254
subst 11194 11197 10902 11244 11255
= 9851 11095
= 9850 1
+ 5 8420
* 11259 1
+ 17 8422
* 11261 5
= 11262 1
+ 59 11048
* 8422 5
+ 69 11265
= 11266 1
+ 64 11048
+ 7750 11265
+ 7750 1
= 11269 11270
= 11265 1
* 5 7760
* 5 344
* 17 11274
= 11275 1
* 64 382
spec 11238 382 11239
* 69 344
= 11279 8400
refl 2062
law 11281
subst 11280 59 64 5157 11282
= 1 11279
spec 7776 1 7777
spec 84 382 11285
subst 11284 2062 11273 11286 11282
subst 11276 2062 11277 11283 11287
subst 11276 11277 11188 11278 11288
* 17 7794
= 11290 70
spec 8414 1 8415
refl 11049
law 11293
subst 11291 7734 7760 11292 11294
spec 8425 1 8426
subst 11272 11049 11273 11295 11296
subst 11272 11273 11188 11289 11297
refl 11268
law 11299
subst 11271 11048 11188 11298 11300
+ 1 11265
= 11266 11302
refl 11264
law 11304
subst 11303 59 64 5157 11305
subst 11267 11268 11189 11301 11306
* 11261 1
+ 70 8423
= 11308 11309
* 135 1
+ 480 59
= 11311 11312
all 11313
spec 80 5 2385
spec 11314 8420 11315
spec 11310 1 11316
subst 11263 11264 11189 11307 11317
= 9850 64
= 8736 1
* 9538 5
* 9608 17
= 11322 1
+ 245 8428
+ 2562 8430
= 11325 1
+ 5 8428
+ 17 8430
= 11328 25
refl 11327
law 11330
subst 11329 8428 8420 8433 11331
+ 1 8430
= 11325 11333
refl 11324
law 11335
subst 11334 245 5 2568 11336
subst 11326 11327 11259 11332 11337
spec 10076 5 10077
subst 11323 11324 11259 11338 11339
= 8736 2589
refl 384
law 11342
subst 11341 383 9538 9645 11343
subst 11320 11321 11259 11340 11344
refl 9843
law 11346
subst 11319 384 11259 11345 11347
subst 11258 11260 11189 11318 11348
subst 11257 9843 11189 11349 10499
subst 11187 11190 10902 11256 11350
refl 11184
law 11352
subst 11186 9844 10902 11351 11353
* 1 9851
= 9852 11355
refl 9845
law 11357
subst 11356 303 9654 9703 11358
subst 10901 11184 10903 11354 11359
subst 10901 10903 10536 11183 11360
refl 10898
law 11362
subst 10900 9845 10536 11361 11363
+ 1 9852
= 9853 11365
= 9849 1
+ 10516 10519
* 9538 11368
+ 7746 10539
* 9608 11370
= 11371 1
+ 11368 10526
+ 11370 1
+ 7746 10672
= 11374 11375
spec 10892 10519 10893
spec 11376 10526 11377
* 51 11368
* 382 11368
+ 11379 11380
* 51 11370
* 344 11370
+ 11382 11383
= 11384 1
+ 11368 11380
+ 11370 11383
= 11387 11374
= 11383 1
+ 10525 10522
spec 10814 10522 10815
* 382 10516
* 382 10519
+ 11392 11393
* 344 7746
* 344 10539
+ 11395 11396
= 11397 1
+ 10525 11393
+ 10546 11396
= 11400 10812
= 11396 1
* 382 10518
* 1 11403
* 344 10538
* 5 11405
= 11406 59
= 11405 1
* 382 10517
* 5 11409
* 344 10509
* 17 11411
= 11412 70
= 11411 1
* 382 241
* 127 11415
* 344 382
* 241 11417
= 11418 11054
spec 8414 241 8415
refl 11416
law 11421
subst 11419 11415 10509 11420 11422
* 10523 241
* 10544 1
* 241 7733
= 11425 11426
all 11066
spec 86 127 2385
spec 11428 382 11429
spec 11427 241 11430
* 11008 241
* 344 241
* 11433 382
= 11434 7760
spec 8414 127 8415
refl 11432
law 11437
subst 11435 11008 10523 11436 11438
= 1 11434
* 11433 1
* 344 11054
= 11441 11442
spec 8445 127 8446
spec 11443 241 11444
subst 11440 11432 11409 11445 11438
subst 11414 11432 11424 11439 11446
subst 11414 11424 11416 11431 11447
subst 11414 11416 10520 11423 11448
refl 11410
law 11450
subst 11413 11409 10520 11449 11451
* 8420 10517
spec 8425 10517 8426
* 8428 10517
* 8430 10509
* 1 10509
= 11456 11457
refl 11455
law 11459
subst 11458 8428 8420 8433 11460
= 1 11456
spec 8440 10517 8447
subst 11462 11455 11403 11463 11460
subst 11408 11455 11453 11461 11464
subst 11408 11453 11410 11454 11465
subst 11408 11410 10521 11452 11466
refl 11404
law 11468
subst 11407 11403 10521 11467 11469
* 7760 10518
* 11274 1
* 5 7733
= 11472 11473
spec 85 382 11051
spec 11474 10518 11475
* 7734 10518
* 7794 10538
* 1 10538
= 11478 11479
refl 11477
law 11481
subst 11480 7734 7760 11292 11482
= 1 11478
spec 8445 1 8446
spec 7797 10518 11485
subst 11484 11477 11393 11486 11482
subst 11402 11477 11471 11483 11487
subst 11402 11471 11404 11476 11488
subst 11402 11404 10522 11470 11489
refl 11399
law 11491
subst 11401 11393 10522 11490 11492
+ 1 11396
= 11397 11494
= 11395 1
* 382 10515
* 1 11497
* 344 7745
* 5 11499
= 11500 59
= 11499 1
* 5 11008
* 17 11433
= 11504 70
refl 11503
law 11506
subst 11505 11008 10523 11436 11507
* 8420 127
spec 8425 127 8426
* 8428 127
* 8430 241
= 11512 11046
refl 11511
law 11514
subst 11513 8428 8420 8433 11515
= 1 11512
spec 8440 127 8447
subst 11517 11511 11497 11518 11515
subst 11502 11511 11509 11516 11519
subst 11502 11509 11503 11510 11520
subst 11502 11503 10524 11508 11521
refl 11498
law 11523
subst 11501 11497 10524 11522 11524
* 7760 10515
spec 11474 10515 11475
* 7734 10515
* 7794 7745
* 1 7745
= 11529 11530
refl 11528
law 11532
subst 11531 7734 7760 11292 11533
= 1 11529
spec 7797 10515 11485
subst 11535 11528 11392 11536 11533
subst 11496 11528 11526 11534 11537
subst 11496 11526 11498 11527 11538
subst 11496 11498 10525 11525 11539
refl 11394
law 11541
subst 11495 11392 10525 11540 11542
subst 11398 11399 11390 11493 11543
* 344 10598
+ 11395 7733
= 11545 11546
* 305 8
* 305 1
+ 8441 11549
= 11548 11550
all 11551
spec 74 382 2385
spec 11552 10516 11553
spec 11547 10519 11554
subst 11389 11394 11390 11544 11555
subst 11389 11390 10526 11391 11556
refl 11386
law 11558
subst 11388 11380 10526 11557 11559
+ 1 11383
= 11384 11561
= 11382 1
* 51 10516
* 51 10519
+ 11564 11565
* 51 7746
* 51 10539
+ 11567 11568
= 11569 1
+ 10516 11565
+ 7746 11568
= 11572 10598
spec 56 10519 2385
refl 11571
law 11575
subst 11573 11565 10519 11574 11576
+ 1 11568
= 11569 11578
spec 56 10516 2385
refl 11566
law 11581
subst 11579 11564 10516 11580 11582
subst 11570 11571 11368 11577 11583
* 51 10598
+ 11567 55
= 11585 11586
spec 11172 10516 11173
spec 11587 10519 11588
subst 11563 11566 11368 11584 11589
refl 11381
law 11591
subst 11562 11379 11368 11590 11592
subst 11385 11386 11373 11560 11593
spec 10076 11368 10077
subst 11372 11381 11373 11594 11595
subst 11372 11373 10528 11378 11596
* 9538 9841
* 9608 9848
= 11599 10074
= 9848 1
* 1 7767
+ 64 11602
* 11603 127
+ 7750 8396
* 11605 241
= 11606 1
* 64 127
* 11602 127
+ 11608 11609
* 8396 241
+ 7815 11611
= 11612 1
+ 10516 11609
+ 7746 11611
= 11615 10598
= 11611 1
* 7767 127
* 1 11618
* 7769 241
* 5 11620
= 11621 59
= 11620 1
* 241 127
* 5 11624
* 17 11415
= 11626 70
spec 7761 127 7762
refl 11625
law 11629
subst 11627 11624 10517 11628 11630
spec 7772 127 7778
subst 11623 11625 10518 11631 11632
refl 11619
law 11634
subst 11622 11618 10518 11633 11635
* 8396 1
* 5 7770
= 11637 11638
spec 85 7767 11051
spec 11639 127 11640
subst 11617 11619 10519 11636 11641
refl 11614
law 11643
subst 11616 11609 10519 11642 11644
+ 1 11611
= 11612 11646
spec 11238 127 11239
refl 11610
law 11649
subst 11647 11608 10516 11648 11650
subst 11613 11614 11368 11645 11651
* 11605 1
+ 11236 11637
= 11653 11654
spec 11252 11602 11253
spec 11655 127 11656
subst 11607 11610 11368 11652 11657
= 9848 11046
= 9847 1
+ 1 11046
* 5 11661
* 17 11259
= 11663 1
* 5 11046
+ 59 11665
* 17 8420
+ 69 11667
= 11668 1
+ 64 11665
+ 7750 11667
= 11671 11270
= 11667 1
* 64 241
spec 11238 241 11239
= 7738 7760
refl 1539
law 11677
subst 11676 59 64 5157 11678
= 1 7738
spec 84 241 11285
subst 11680 1539 11665 11681 11678
subst 11673 1539 11674 11679 11682
subst 11673 11674 11602 11675 11683
refl 11670
law 11685
subst 11672 11665 11602 11684 11686
+ 1 11667
= 11668 11688
refl 11666
law 11690
subst 11689 59 64 5157 11691
subst 11669 11670 11603 11687 11692
* 112 8
+ 148 480
= 11694 11695
all 11696
spec 74 5 2385
spec 11697 1 11698
spec 72 11046 11699
subst 11664 11666 11603 11693 11700
= 9847 70
= 384 1
* 9654 1
= 11321 1
+ 55 11054
= 11324 1
+ 1 11054
= 11327 8
refl 11708
law 11710
subst 11709 11054 11046 11059 11711
+ 1 8428
= 11324 11713
spec 56 1 2385
refl 11706
law 11716
subst 11714 55 1 11715 11717
subst 11707 11708 11661 11712 11718
spec 10042 1 10043
subst 11705 11706 11661 11719 11720
= 384 64
refl 8733
law 11723
subst 11722 303 9654 9703 11724
subst 11703 11704 11661 11721 11725
refl 9840
law 11727
subst 11702 8733 11661 11726 11728
subst 11660 11662 11603 11701 11729
subst 11659 9840 11603 11730 10246
subst 11601 11604 11368 11658 11731
refl 11598
law 11733
subst 11600 9841 11368 11732 11734
* 1 9848
= 9849 11736
refl 9842
law 11738
subst 11737 383 9538 9645 11739
subst 11367 11598 11369 11735 11740
subst 11367 11369 10528 11597 11741
refl 9846
law 11743
subst 11366 9842 10528 11742 11744
subst 9854 10898 10537 11364 11745
subst 9854 10537 10532 10897 11746
subst 10533 9846 10532 11747 11744
* 5 10509
* 1 11749
+ 11750 11188
+ 11602 11751
+ 64 11752
+ 112 127
* 11753 11754
* 17 10540
* 5 11756
+ 11757 11191
+ 8396 11758
+ 7750 11759
+ 127 241
* 11760 11761
= 11762 1
+ 10505 10516
+ 11764 10567
+ 10551 7746
+ 11766 10572
= 11767 1
+ 11766 1
= 11769 10632
spec 10956 10516 10957
spec 11770 10567 11771
subst 11768 10577 10532 10630 11772
* 64 11754
* 11752 11754
+ 11774 11775
* 7750 11761
* 11759 11761
+ 11777 11778
= 11779 1
+ 11764 11775
+ 11766 11778
= 11782 11769
= 11778 1
+ 10508 10519
+ 11785 10644
+ 10553 10539
+ 11787 10649
= 11788 1
+ 11787 1
= 11790 10698
* 112 10544
* 17 11792
+ 11793 5
+ 11794 1
+ 11793 8
= 11795 11796
all 11797
spec 23 10508 2385
spec 11798 10519 11799
spec 11791 10644 11800
subst 11789 10661 10567 10696 11801
* 11602 11754
* 11751 11754
+ 11803 11804
* 8396 11761
* 11758 11761
+ 11806 11807
= 11808 1
+ 11785 11804
+ 11787 11807
= 11811 11790
= 11807 1
+ 10512 10522
+ 11814 10718
+ 10556 10543
+ 11816 10723
= 11817 1
+ 11816 1
= 11819 10766
* 241 10750
* 112 11821
* 17 11822
+ 11823 5
+ 11824 1
+ 11823 8
= 11825 11826
all 11827
spec 23 10512 2385
spec 11828 10522 11829
spec 11820 10718 11830
subst 11818 10742 10644 10764 11831
* 11750 11754
* 11188 11754
+ 11833 11834
* 11757 11761
* 11191 11761
+ 11836 11837
= 11838 1
+ 11814 11834
+ 11816 11837
= 11841 11819
= 11837 1
* 11188 127
+ 11196 11844
* 11191 241
+ 11199 11846
= 11847 1
+ 10514 11844
+ 10559 11846
= 11850 10596
= 11846 1
* 1 11509
* 8422 241
* 5 11854
= 11855 59
= 11854 1
subst 11857 11503 10524 11508 11510
refl 11853
law 11859
subst 11856 11509 10524 11858 11860
spec 11227 127 11228
subst 11852 11853 10525 11861 11862
refl 11849
law 11864
subst 11851 11844 10525 11863 11865
+ 1 11846
= 11847 11867
refl 11845
law 11869
subst 11868 11196 10514 11230 11870
subst 11848 11849 10718 11866 11871
* 11191 128
+ 11199 11225
= 11873 11874
* 112 305
* 17 11876
* 11877 8
* 11877 5
* 11877 1
+ 11879 11880
= 11878 11881
all 11882
spec 74 11188 2385
spec 11883 112 11884
spec 11875 127 11885
subst 11843 11845 10718 11872 11886
refl 11840
law 11888
subst 11842 11834 10718 11887 11889
+ 1 11837
= 11838 11891
= 11836 1
* 11750 112
* 11750 127
+ 11894 11895
* 11757 127
* 11757 241
+ 11897 11898
= 11899 1
+ 10512 11895
+ 10556 11898
= 11902 10594
= 11898 1
* 11749 127
* 1 11905
* 11756 241
* 5 11907
= 11908 59
= 11907 1
* 10509 127
* 5 11911
* 10540 241
* 17 11913
= 11914 70
= 11913 1
* 241 10523
* 382 10544
= 11918 1
* 10517 382
* 10509 1
* 241 7734
= 11921 11922
spec 11428 241 11429
spec 11923 382 11924
* 11624 382
* 11415 344
= 11927 8400
refl 11926
law 11929
subst 11928 11624 10517 11628 11930
= 1 11927
* 11415 1
* 382 11054
= 11933 11934
spec 7798 127 7799
spec 11935 382 11936
subst 11932 11926 11917 11937 11930
subst 11919 11926 11920 11931 11938
subst 11919 11920 10520 11925 11939
* 241 11008
* 382 11433
= 11942 7734
refl 11941
law 11944
subst 11943 11008 10523 11436 11945
* 10540 1
* 382 7733
= 11947 11948
spec 7798 382 7799
spec 11949 127 11950
subst 11916 11941 11917 11946 11951
subst 11916 11917 10520 11940 11952
refl 11912
law 11954
subst 11915 11911 10520 11953 11955
* 11756 1
* 17 11947
= 11957 11958
spec 7776 10509 7777
spec 11959 127 11960
subst 11910 11912 10521 11956 11961
refl 11906
law 11963
subst 11909 11905 10521 11962 11964
* 11757 1
* 5 11957
= 11966 11967
spec 85 11749 11051
spec 11968 127 11969
subst 11904 11906 10522 11965 11970
refl 11901
law 11972
subst 11903 11895 10522 11971 11973
+ 1 11898
= 11899 11975
= 11897 1
* 11749 112
* 1 11978
* 11756 127
* 5 11980
= 11981 59
= 11980 1
* 10509 112
* 5 11984
* 10540 127
* 17 11986
= 11987 70
= 11986 1
* 241 7757
* 382 11213
= 11991 7734
refl 11990
law 11993
subst 11992 7757 9904 11216 11994
spec 11949 112 11950
subst 11989 11990 10989 11995 11996
subst 11989 10989 10510 11024 11997
refl 11985
law 11999
subst 11988 11984 10510 11998 12000
spec 11959 112 11960
subst 11983 11985 10511 12001 12002
refl 11979
law 12004
subst 11982 11978 10511 12003 12005
spec 11968 112 11969
subst 11977 11979 10512 12006 12007
refl 11896
law 12009
subst 11976 11894 10512 12008 12010
subst 11900 11901 11814 11974 12011
* 11757 128
+ 11897 11966
= 12013 12014
* 112 10750
* 17 12016
* 12017 8
* 12017 5
* 12017 1
+ 12019 12020
= 12018 12021
all 12022
spec 74 11750 2385
spec 12023 112 12024
spec 12015 127 12025
subst 11893 11896 11814 12012 12026
refl 11835
law 12028
subst 11892 11833 11814 12027 12029
subst 11839 11840 11815 11890 12030
* 11758 1
+ 11966 11225
= 12032 12033
+ 12017 5
* 12035 1
+ 12020 59
= 12036 12037
all 12038
spec 80 11750 2385
spec 12039 11188 12040
spec 12034 11754 12041
subst 11813 11835 11815 12031 12042
subst 11813 11815 10644 11832 12043
refl 11810
law 12045
subst 11812 11804 10644 12044 12046
+ 1 11807
= 11808 12048
= 11806 1
* 11602 112
+ 12051 11609
* 8396 127
+ 12053 11611
= 12054 1
+ 10508 11609
+ 10553 11611
= 12057 10587
refl 12056
law 12059
subst 12058 11609 10519 11642 12060
= 12054 11646
= 12053 1
* 1 11091
* 7769 127
* 5 12065
= 12066 59
= 12065 1
subst 12068 11085 10507 11090 11092
refl 12064
law 12070
subst 12067 11091 10507 12069 12071
spec 11639 112 11640
subst 12063 12064 10508 12072 12073
refl 12052
law 12075
subst 12062 12051 10508 12074 12076
subst 12055 12056 11785 12061 12077
* 8396 128
+ 12053 11637
= 12079 12080
* 17 9968
* 12082 8
* 12082 5
* 12082 1
+ 12084 12085
= 12083 12086
all 12087
spec 74 11602 2385
spec 12088 112 12089
spec 12081 127 12090
subst 12050 12052 11785 12078 12091
refl 11805
law 12093
subst 12049 11803 11785 12092 12094
subst 11809 11810 11786 12047 12095
* 11759 1
+ 11637 12032
= 12097 12098
+ 12082 5
* 12100 1
+ 12085 59
= 12101 12102
all 12103
spec 80 11602 2385
spec 12104 11751 12105
spec 12099 11754 12106
subst 11784 11805 11786 12096 12107
subst 11784 11786 10567 11802 12108
refl 11781
law 12110
subst 11783 11775 10567 12109 12111
+ 1 11778
= 11779 12113
= 11777 1
+ 11195 11608
+ 11198 7815
= 12117 1
+ 10505 11608
+ 10551 7815
= 12120 10580
refl 12119
law 12122
subst 12121 11608 10516 11648 12123
+ 1 7815
= 12117 12125
refl 12116
law 12127
subst 12126 11195 10505 11240 12128
subst 12118 12119 11764 12124 12129
* 7750 128
+ 11198 11236
= 12131 12132
* 7752 8
* 7752 5
+ 12135 7816
= 12134 12136
all 12137
spec 74 64 2385
spec 12138 112 12139
spec 12133 127 12140
subst 12115 12116 11764 12130 12141
refl 11776
law 12143
subst 12114 11774 11764 12142 12144
subst 11780 11781 11765 12112 12145
* 11760 1
+ 11236 12097
= 12147 12148
spec 11252 11752 11253
spec 12149 11754 12150
subst 11763 11776 11765 12146 12151
subst 11763 11765 10532 11773 12152
* 11753 240
* 11760 1686
= 12155 12147
+ 1 241
= 2721 12157
spec 15 127 2385
spec 12158 112 12159
refl 12154
law 12161
subst 12156 240 11754 12160 12162
* 1 1686
= 9838 12164
= 9837 1
* 11259 11661
* 11261 11259
= 12168 1
+ 11603 11751
+ 11605 1
+ 8396 1
+ 7750 12172
= 12171 12173
+ 11248 1
+ 7752 8
= 12175 12176
all 12177
spec 23 64 2385
spec 12178 11602 12179
spec 12174 11751 12180
* 8420 11661
+ 11662 12182
* 8422 11259
+ 11663 12184
= 12185 1
+ 11603 12182
+ 11605 12184
= 12188 12171
= 12184 1
+ 11188 11750
+ 11191 1
+ 1 11191
= 12192 12193
spec 15 11188 2385
spec 12194 11750 12195
* 8420 11046
+ 11048 12197
* 8422 8420
+ 11265 12199
= 12200 1
+ 11188 12197
+ 11191 12199
= 12203 12192
= 12199 1
* 5 11457
* 5 10540
* 17 12207
= 12208 1
* 64 10509
spec 11238 10509 11239
* 59 10509
* 69 10540
* 1 10540
= 12213 12214
refl 12212
law 12216
subst 12215 59 64 5157 12217
= 1 12213
spec 84 10509 11285
subst 12219 12212 12206 12220 12217
subst 12209 12212 12210 12218 12221
subst 12209 12210 11750 12211 12222
* 382 11046
* 5 12224
* 344 8420
* 17 12226
= 12227 70
= 12226 1
* 1 11415
* 5 11417
= 12231 59
refl 12230
law 12233
subst 12232 11415 10509 11420 12234
* 7760 241
spec 11474 241 11475
* 7734 241
* 7794 382
= 12239 7760
refl 12238
law 12241
subst 12240 7734 7760 11292 12242
= 1 12239
spec 7797 241 11485
subst 12244 12238 12224 12245 12242
subst 12229 12238 12236 12243 12246
subst 12229 12236 12230 12237 12247
subst 12229 12230 11457 12235 12248
refl 12225
law 12250
subst 12228 12224 11457 12249 12251
spec 8425 11046 8426
subst 12205 12225 12206 12252 12253
subst 12205 12206 11750 12223 12254
refl 12202
law 12256
subst 12204 12197 11750 12255 12257
+ 1 12199
= 12200 12259
refl 12198
law 12261
subst 12260 11048 11188 11298 12262
subst 12201 12202 12191 12258 12263
* 8422 8
+ 11265 8423
= 12265 12266
* 11876 8
* 11876 5
* 11876 1
+ 12269 12270
= 12268 12271
all 12272
spec 74 8420 2385
spec 12273 1 12274
spec 12267 11046 12275
subst 12190 12198 12191 12264 12276
subst 12190 12191 11751 12196 12277
refl 12187
law 12279
subst 12189 12182 11751 12278 12280
+ 1 12184
= 12185 12282
refl 12183
law 12284
subst 12283 11662 11603 11701 12285
subst 12186 12187 12170 12281 12286
spec 11310 11661 11316
subst 12169 12183 12170 12287 12288
subst 12169 12170 11753 12181 12289
* 11259 8733
* 11261 384
= 12292 11308
refl 12291
law 12294
subst 12293 8733 11661 11726 12295
* 1 384
= 9837 12297
refl 8734
law 12299
subst 12298 384 11259 11345 12300
subst 12166 12291 12167 12296 12301
subst 12166 12167 11753 12290 12302
refl 8735
law 12304
subst 12165 8734 11753 12303 12305
subst 9839 12154 11755 12163 12306
subst 9839 11755 10532 12153 12307
subst 9839 10532 9846 11748 12308
subst 9839 9846 8736 10503 12309
mp 8737 9836 12310
mp 8732 2385 12311
intro 12312
gen 12313
mp 7681 7682 12314
intro 12315
dne 12316
mp 8700 2385 12317
intro 12318
gen 12319
mp 7681 7682 12320
intro 12321
dne 12322
mp 8666 2385 12323
intro 12324
gen 12325
mp 7681 7682 12326
intro 12327
dne 12328
intro 12329
intro 12330
intro 12331
gen 12332
gen 12333
gen 12334
gen 12335
gen 12336
mp 1724 8641 12337
intro 12338
mp 1211 2385 2385
intro 12340
intro 12341
mp 1213 2385 12342
intro 12343
dne 12344
spec 1106 112 2385
mp 1034 12346 2385
intro 12347
mp 1108 12345 12348
= 5163 112
= 7743 127
* 127 112
* 12352 344
= 12353 241
* 11624 305
= 12355 382
* 11415 334
= 12357 1
= 1 344
= 4081 1122
imp 12360 89
all 12361
imp 12362 89
+ 1127 334
= 17 12364
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
imp 12363 12369
imp 12370 89
imp 12371 89
imp 1118 12372
imp 12373 89
imp 12374 89
imp 259 12375
imp 12376 89
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
= 4255 3517
imp 12384 89
all 12385
imp 12386 89
+ 3522 260
= 17 12388
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
imp 12387 12393
imp 12394 89
imp 12395 89
imp 3514 12396
imp 12397 89
imp 12398 89
imp 259 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
= 381 3517
imp 12408 89
all 12409
imp 12410 89
+ 3522 112
= 17 12412
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
imp 12411 12417
imp 12418 89
imp 12419 89
imp 3514 12420
imp 12421 89
imp 12422 89
imp 259 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
= 344 1
imp 12431 12432
imp 12407 12433
= 381 4100
imp 12435 89
all 12436
imp 12437 89
+ 4105 112
= 17 12439
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
imp 12438 12444
imp 12445 89
imp 12446 89
imp 4098 12447
imp 12448 89
imp 12449 89
imp 259 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
imp 12458 104
imp 5424 12459
all 12460
spec 1441 260 2385
spec 12461 382 12462
spec 12434 17 12463
mp 12383 12464 2385
mp 1147 12465 2385
refl 382
law 12467
subst 12359 382 17 12466 12468
* 11046 334
= 12470 112
= 1 382
= 3500 1159
imp 12473 89
all 12474
imp 12475 89
+ 1164 305
= 17 12477
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 12476 12482
imp 12483 89
imp 12484 89
imp 1155 12485
imp 12486 89
imp 12487 89
imp 259 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
= 381 1122
imp 12497 89
all 12498
imp 12499 89
+ 1127 112
= 17 12501
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
imp 12500 12506
imp 12507 89
imp 12508 89
imp 1118 12509
imp 12510 89
imp 12511 89
imp 259 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
= 382 1
imp 12520 12521
imp 12383 12522
imp 12431 104
imp 5300 12524
all 12525
spec 1441 334 2385
spec 12526 241 12527
spec 12523 5 12528
mp 12496 12529 2385
mp 1184 12530 2385
refl 241
law 12532
subst 12472 241 5 12531 12533
* 70 334
= 12535 112
= 1097 1513
imp 12537 89
all 12538
imp 12539 89
+ 1518 344
= 17 12541
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
imp 12540 12546
imp 12547 89
imp 12548 89
imp 1510 12549
imp 12550 89
imp 12551 89
imp 259 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
= 3500 1478
imp 12561 89
all 12562
imp 12563 89
+ 1483 305
= 17 12565
imp 12566 89
all 12567
imp 12568 89
imp 12569 89
imp 12564 12570
imp 12571 89
imp 12572 89
imp 1475 12573
imp 12574 89
imp 12575 89
imp 259 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
= 241 1
imp 9740 12585
imp 12584 12586
= 381 1159
imp 12588 89
all 12589
imp 12590 89
+ 1164 112
= 17 12592
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
imp 12591 12597
imp 12598 89
imp 12599 89
imp 1155 12600
imp 12601 89
imp 12602 89
imp 259 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
imp 12611 104
imp 1184 12612
all 12613
spec 1441 344 2385
spec 12614 127 12615
spec 12587 1 12616
mp 12560 12617 2385
imp 734 299
all 12619
all 12620
* 380 5
s 12622
= 343 12623
imp 12624 89
all 12625
imp 12626 89
* 1 12623
+ 12628 127
= 17 12629
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
imp 12627 12634
imp 12635 89
imp 12636 89
imp 12621 12637
imp 12638 89
imp 12639 89
imp 259 12640
imp 12641 89
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
+ 334 344
= 1109 12649
+ 1 305
= 3375 12651
= 127 305
imp 12652 12653
= 12157 13
= 241 5
imp 12655 12656
all 12657
spec 46 112 2385
spec 12658 344 12659
spec 12654 334 12660
+ 260 127
= 12662 1
+ 260 305
= 1 12664
refl 12649
law 12666
subst 12665 12649 260 2385 12667
subst 12663 260 12649 12668 2385
mp 12650 12661 12669
subst 12648 112 344 12670 2385
mp 5134 12618 12671
subst 5144 127 1 12672 5146
subst 12536 1 127 12673 2385
subst 12471 5 241 12534 12674
subst 12358 17 382 12469 12675
intro 12676
mp 1186 2385 2385
intro 12678
intro 12679
mp 1188 2385 12680
intro 12681
dne 12682
mp 1186 12677 12683
intro 12684
mp 410 2385 2385
intro 12686
intro 12687
mp 1188 2385 12688
intro 12689
dne 12690
mp 410 12685 12691
intro 12692
mp 1189 2385 2385
intro 12694
intro 12695
mp 1191 2385 12696
intro 12697
dne 12698
mp 1189 12693 12699
intro 12700
mp 1184 2385 2385
intro 12702
intro 12703
mp 1191 2385 12704
intro 12705
dne 12706
mp 1184 12701 12707
intro 12708
mp 1192 2385 2385
intro 12710
intro 12711
mp 1194 2385 12712
intro 12713
dne 12714
mp 1192 12709 12715
intro 12716
mp 1147 2385 2385
intro 12718
intro 12719
mp 1194 2385 12720
intro 12721
dne 12722
mp 1147 12717 12723
intro 12724
mp 1195 2385 2385
intro 12726
intro 12727
mp 1197 2385 12728
intro 12729
dne 12730
mp 1195 12725 12731
intro 12732
mp 1110 2385 2385
intro 12734
intro 12735
mp 1197 2385 12736
intro 12737
dne 12738
mp 1110 12733 12739
intro 12740
mp 1198 12741 2385
mp 12356 2385 12742
intro 12743
gen 12744
mp 1200 2385 12745
intro 12746
dne 12747
mp 12354 2385 12748
intro 12749
gen 12750
mp 1203 2385 12751
intro 12752
dne 12753
mp 12351 2385 12754
intro 12755
gen 12756
mp 1206 2385 12757
intro 12758
dne 12759
mp 12350 2385 12760
intro 12761
gen 12762
mp 1209 12349 12763
intro 12764
dne 12765
intro 12766
intro 12767
intro 12768
intro 12769
intro 12770
gen 12771
gen 12772
gen 12773
gen 12774
gen 12775
gen 12776
gen 12777
mp 1454 12339 12778
intro 12779
= 343 8550
imp 12781 89
all 12782
imp 12783 89
+ 8555 127
= 17 12785
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
imp 12784 12790
imp 12791 89
imp 12792 89
imp 8548 12793
imp 12794 89
imp 12795 89
imp 259 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 8575 104
imp 12804 12805
all 12806
all 12807
imp 1441 12808
all 12809
imp 1341 104
imp 1282 12811
all 12812
all 12813
ind 1441
spec 1343 5 2385
mp 1282 12816 2385
subst 7049 51 1 8536 12817
intro 12818
intro 12819
gen 12820
gen 12821
mp 12814 12815 12822
= 17 529
imp 12824 89
imp 410 12825
imp 12826 89
imp 12827 89
all 12828
= 169 306
imp 12830 89
all 12831
imp 12832 89
imp 12833 299
all 12834
all 12835
* 3650 5
s 12837
= 381 12838
imp 12839 89
all 12840
imp 12841 89
* 1 12838
+ 12843 112
= 17 12844
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
imp 12842 12849
imp 12850 89
imp 12851 89
imp 12836 12852
imp 12853 89
imp 12854 89
imp 259 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
imp 12860 89
all 12861
imp 12862 89
= 5 789
imp 12864 89
imp 5086 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12863 12870
spec 1412 17 2385
spec 12871 5 12872
mp 12804 12873 2385
= 17 789
imp 12875 89
imp 5086 12876
imp 12877 89
imp 12878 89
all 12879
= 343 12838
imp 12881 89
all 12882
imp 12883 89
+ 12843 127
= 17 12885
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
imp 12884 12890
imp 12891 89
imp 12892 89
imp 12836 12893
imp 12894 89
imp 12895 89
imp 259 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
= 169 1043
imp 12905 89
all 12906
imp 12907 89
imp 12908 299
all 12909
all 12910
* 3717 5
s 12912
= 381 12913
imp 12914 89
all 12915
imp 12916 89
* 1 12913
+ 12918 112
= 17 12919
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
imp 12917 12924
imp 12925 89
imp 12926 89
imp 12911 12927
imp 12928 89
imp 12929 89
imp 259 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
= 5 8733
imp 12939 89
imp 5380 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
imp 12938 12945
spec 1412 112 2385
spec 12946 5 12947
mp 12904 12948 2385
= 9856 1
mp 12875 2385 2385
intro 12951
intro 12952
mp 12877 2385 12953
intro 12954
dne 12955
subst 3594 17 789 12956 4433
= 9856 8733
imp 5380 7049
imp 333 12959
imp 5480 104
imp 1820 12961
all 12962
spec 12963 5 2385
spec 12960 1 12964
= 112 786
imp 12966 89
imp 372 12967
mp 372 2385 2385
intro 12969
intro 12970
mp 12968 2385 12971
intro 12972
dne 12973
mp 372 12965 12974
mp 5086 2385 2385
intro 12976
intro 12977
mp 12877 2385 12978
intro 12979
dne 12980
mp 5086 12975 12981
refl 786
law 12983
subst 12958 5 1 12982 12984
subst 12950 789 17 12957 12985
mp 12966 2385 2385
intro 12987
intro 12988
mp 12968 2385 12989
intro 12990
dne 12991
subst 7742 786 17 12986 12992
mp 6520 2385 12993
intro 12994
gen 12995
mp 12880 12949 12996
intro 12997
dne 12998
mp 37 2385 12999
intro 13000
gen 13001
mp 12829 12874 13002
intro 13003
dne 13004
intro 13005
intro 13006
gen 13007
gen 13008
intro 13009
gen 13010
mp 12810 12823 13011
mp 1442 12780 13012
intro 13013
imp 12829 89
= 112 789
imp 13016 89
imp 5086 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
s 9856
= 7 13023
imp 13024 89
all 13025
imp 13026 89
* 1 13023
+ 13028 5
= 112 13029
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
imp 13027 13034
imp 13035 89
imp 13036 89
all 13037
= 241 272
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
imp 270 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
all 13048
spec 561 5 2385
spec 13049 1 13050
spec 559 112 13051
= 127 8733
imp 13053 89
imp 5380 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
spec 13057 1 2385
= 127 252
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
imp 250 13065
imp 13066 89
= 382 272
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
imp 270 13072
imp 13073 89
= 382 291
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
imp 289 13079
imp 13080 89
imp 13074 13081
imp 376 13082
all 13083
all 13084
= 169 385
imp 13086 89
all 13087
imp 13088 89
+ 390 17
= 127 13090
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
imp 13089 13095
imp 13096 89
imp 13097 89
imp 13085 13098
imp 13099 89
imp 13100 89
imp 13067 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
spec 5084 17 2385
s 2562
= 244 13108
imp 13109 89
all 13110
imp 13111 89
* 1 13108
+ 13113 51
= 112 13114
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
imp 13112 13119
imp 13120 89
* 283 127
s 13122
= 282 13123
imp 13124 89
all 13125
imp 13126 89
* 1 13123
+ 13128 280
= 241 13129
imp 13130 89
all 13131
imp 13132 89
imp 13133 89
imp 13127 13134
imp 13135 89
imp 962 13136
imp 1372 13137
all 13138
all 13139
imp 13140 13037
imp 13141 89
imp 13142 89
imp 13121 13143
imp 13144 89
spec 13104 5 2385
mp 13121 2385 2385
= 7 607
imp 13148 89
all 13149
imp 13150 89
* 1 607
+ 13152 5
= 382 13153
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
imp 13151 13158
imp 13159 89
+ 12623 1
* 2944 241
s 13162
= 13161 13163
imp 13164 89
all 13165
imp 13166 89
* 1 13163
+ 13168 12622
= 382 13169
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
imp 13167 13174
imp 13175 89
imp 13160 13176
imp 4919 13177
* 283 382
s 13179
= 282 13180
imp 13181 89
all 13182
imp 13183 89
* 1 13180
+ 13185 280
= 344 13186
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
imp 13184 13191
imp 13192 89
imp 749 13193
imp 12908 13194
all 13195
spec 13196 5 2385
spec 13178 1 13197
= 5171 345
imp 13199 89
all 13200
imp 13201 89
= 5270 5
imp 13203 89
all 13204
imp 13205 89
imp 13206 2414
imp 4888 13207
spec 2427 382 2430
spec 13208 383 13209
mp 1372 13210 2385
spec 102 382 2385
mp 13202 13211 13212
mp 8545 13198 13213
mp 962 13214 2385
intro 13215
intro 13216
gen 13217
gen 13218
mp 13140 2385 13219
mp 13036 13220 2385
intro 13221
mp 13142 13147 13222
intro 13223
mp 13145 13146 13224
intro 13225
mp 13106 13107 13226
intro 13227
mp 5086 2385 13228
+ 1377 1
* 1643 17
s 13231
= 13230 13232
imp 13233 89
all 13234
imp 13235 89
* 1 13232
+ 13237 1376
= 112 13238
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
imp 13236 13243
imp 13244 89
= 343 13232
imp 13246 89
all 13247
imp 13248 89
+ 13237 127
= 112 13250
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
imp 13249 13255
imp 13256 89
* 3650 112
s 13258
= 304 13259
imp 13260 89
all 13261
imp 13262 89
* 1 13259
+ 13264 241
= 127 13265
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 13263 13270
imp 13271 89
= 7 13259
imp 13273 89
all 13274
imp 13275 89
+ 13264 5
= 127 13277
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
imp 13276 13282
imp 13283 89
imp 13284 7742
imp 13272 13285
* 3717 127
s 13287
= 169 13288
imp 13289 89
all 13290
imp 13291 89
* 1 13288
+ 13293 17
= 241 13294
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
imp 13292 13299
imp 13300 89
= 7 13288
imp 13302 89
all 13303
imp 13304 89
+ 13293 5
= 241 13306
imp 13307 89
all 13308
imp 13309 89
imp 13310 89
imp 13305 13311
imp 13312 89
imp 13313 104
imp 13301 13314
all 13315
= 169 607
imp 13317 89
all 13318
imp 13319 89
+ 13152 17
= 382 13321
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
imp 13320 13326
imp 13327 89
imp 13160 104
imp 13328 13329
all 13330
all 13331
= 344 685
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
imp 683 13337
imp 13338 89
= 344 835
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 834 13344
imp 13345 89
imp 13346 104
imp 13339 13347
all 13348
all 13349
all 13350
spec 848 17 2385
spec 13351 5 13352
spec 13332 342 13353
spec 13316 112 13354
spec 13286 789 13355
mp 13257 13356 2385
= 304 303
imp 13358 89
all 13359
imp 13360 89
= 3241 383
imp 13362 89
all 13363
imp 13364 89
s 9859
= 7 13366
imp 13367 89
all 13368
imp 13369 89
* 1 13366
+ 13371 5
= 127 13372
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
imp 13370 13377
imp 13378 89
+ 385 1
= 13380 13259
imp 13381 89
all 13382
imp 13383 89
+ 13264 384
= 127 13385
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 13384 13390
imp 13391 89
imp 13379 13392
imp 13365 13393
imp 8545 13137
all 13395
spec 13396 127 2385
spec 13394 1 13397
spec 92 342 2385
mp 13361 13398 13399
mp 13036 13400 2385
mp 13245 13357 13401
mp 13016 13229 13402
intro 13403
mp 13019 13060 13404
intro 13405
mp 13059 2385 13406
intro 13407
gen 13408
mp 13038 13052 13409
intro 13410
dne 13411
intro 13412
mp 1356 2385 2385
intro 13414
intro 13415
mp 1358 2385 13416
intro 13417
dne 13418
mp 1356 13413 13419
intro 13420
mp 994 2385 2385
intro 13422
intro 13423
mp 1358 2385 13424
intro 13425
dne 13426
mp 994 13421 13427
intro 13428
mp 1359 2385 2385
intro 13430
intro 13431
mp 1361 2385 13432
intro 13433
dne 13434
mp 1359 13429 13435
intro 13436
mp 259 2385 2385
intro 13438
intro 13439
mp 1361 2385 13440
intro 13441
dne 13442
mp 259 13437 13443
intro 13444
mp 1362 13445 2385
mp 13022 2385 13446
intro 13447
gen 13448
mp 1364 2385 13449
intro 13450
dne 13451
mp 13015 2385 13452
intro 13453
gen 13454
mp 1367 2385 13455
intro 13456
dne 13457
intro 13458
gen 13459
gen 13460
mp 1413 13014 13461
intro 13462
= 5 51
= 17 51
= 343 13108
imp 13466 89
all 13467
imp 13468 89
+ 13113 127
= 112 13470
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 13469 13475
imp 13476 89
= 7 13108
imp 13478 89
all 13479
imp 13480 89
+ 13113 5
= 112 13482
imp 13483 89
all 13484
imp 13485 89
imp 13486 89
imp 13481 13487
imp 13488 89
imp 13489 4516
imp 13477 13490
s 9883
= 169 13492
imp 13493 89
all 13494
imp 13495 89
* 1 13492
+ 13497 17
= 127 13498
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
imp 13496 13503
imp 13504 89
= 7 13492
imp 13506 89
all 13507
imp 13508 89
+ 13497 5
= 127 13510
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
imp 13509 13515
imp 13516 89
imp 13517 104
imp 13505 13518
all 13519
= 382 685
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
imp 683 13525
imp 13526 89
= 382 835
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
imp 834 13532
imp 13533 89
imp 13534 104
imp 13527 13535
all 13536
all 13537
all 13538
spec 848 5 2385
spec 13539 1 13540
spec 846 0 13541
spec 13520 17 13542
spec 13491 51 13543
mp 1329 13544 2385
mp 259 13545 2385
intro 13546
mp 1329 2385 2385
intro 13548
intro 13549
mp 1331 2385 13550
intro 13551
dne 13552
mp 1329 13547 13553
intro 13554
mp 450 2385 2385
intro 13556
intro 13557
mp 1331 2385 13558
intro 13559
dne 13560
mp 450 13555 13561
intro 13562
mp 1332 2385 2385
intro 13564
intro 13565
mp 1334 2385 13566
intro 13567
dne 13568
mp 1332 13563 13569
intro 13570
mp 1334 2385 13440
intro 13572
dne 13573
mp 259 13571 13574
intro 13575
mp 1335 13576 2385
mp 13465 2385 13577
intro 13578
gen 13579
mp 1337 2385 13580
intro 13581
dne 13582
mp 13464 2385 13583
intro 13584
gen 13585
mp 1340 2385 13586
intro 13587
dne 13588
intro 13589
gen 13590
mp 1344 13463 13591
intro 13592
imp 204 89
spec 780 1 2385
spec 779 5 13595
mp 13594 13596 2385
mp 186 2385 13597
intro 13598
dne 13599
intro 13600
gen 13601
gen 13602
mp 1317 13593 13603
intro 13604
imp 447 1231
= 2 17
imp 13607 89
all 13608
imp 13609 89
= 1233 241
imp 333 1291
imp 13612 89
imp 13613 89
imp 13611 13614
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 13610 13628
imp 13629 89
imp 13606 13630
imp 13631 89
* 55 51
= 13633 1
= 2428 5
= 2390 17
= 13633 5
= 381 0
imp 13638 89
all 13639
imp 13640 89
imp 13641 1231
= 2 112
imp 13643 89
all 13644
imp 13645 89
= 1233 382
imp 1070 1291
imp 13648 89
imp 13649 89
imp 13647 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13646 13664
imp 13665 89
imp 13642 13666
imp 13667 89
imp 13637 13668
imp 1402 13669
imp 462 13670
imp 1437 13671
imp 13636 13672
= 1233 112
= 343 0
imp 13675 89
all 13676
imp 13677 89
imp 13678 1231
= 2 127
imp 13680 89
all 13681
imp 13682 89
= 1233 344
imp 1796 1291
imp 13685 89
imp 13686 89
imp 13684 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
imp 13683 13701
imp 13702 89
imp 13679 13703
imp 13704 89
imp 1284 13705
imp 410 13706
imp 1282 13707
imp 7435 13708
imp 13674 13709
all 13710
= 2498 127
= 304 0
imp 13713 89
all 13714
imp 13715 89
imp 13716 1231
= 1233 305
imp 1503 1291
imp 13719 89
imp 13720 89
imp 13718 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
imp 5098 13735
imp 13736 89
imp 13717 13737
imp 13738 89
imp 1284 13739
imp 5086 13740
imp 1282 13741
imp 1258 13742
imp 13712 13743
all 13744
all 13745
= 3241 0
imp 13747 89
all 13748
imp 13749 89
imp 13750 1231
= 2 382
imp 13752 89
all 13753
imp 13754 89
= 1233 334
imp 3275 1291
imp 13757 89
imp 13758 89
imp 13756 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
all 13771
imp 13772 89
imp 13755 13773
imp 13774 89
imp 13751 13775
imp 13776 89
imp 1284 13777
imp 410 13778
imp 1282 13779
imp 333 13780
imp 13611 13781
all 13782
all 13783
all 13784
= 1097 0
imp 13786 89
all 13787
imp 13788 89
imp 13789 1102
= 2 344
imp 13791 89
all 13792
imp 13793 89
= 1233 260
imp 1282 1190
imp 13796 89
imp 13797 89
imp 1147 13798
imp 13799 89
imp 13800 89
imp 13795 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13794 13815
imp 13816 89
imp 13790 13817
imp 13818 89
imp 1096 13819
imp 410 13820
imp 1282 13821
imp 1070 13822
imp 13647 13823
all 13824
all 13825
all 13826
all 13827
spec 7649 0 7650
spec 13828 51 13829
spec 13785 5 13830
spec 13746 1 13831
spec 13711 51 13832
spec 13673 1 13833
mp 13635 13834 2465
mp 987 13835 2385
mp 462 13836 2385
mp 987 13837 2385
* 245 51
= 13839 1
= 13839 52
refl 13633
law 13842
subst 13841 55 1 11715 13843
subst 13840 52 1 7664 13844
mp 13634 13838 13845
mp 13632 2385 13846
intro 13847
gen 13848
mp 1030 7370 13849
intro 13850
dne 13851
gen 13852
mp 1313 13605 13853
intro 13854
spec 181 382 2385
= 5171 5
imp 13857 89
all 13858
imp 13859 89
= 3500 5
imp 13861 89
all 13862
imp 13863 89
imp 13860 13864
imp 5168 13865
= 4081 17
imp 13867 89
all 13868
imp 13869 89
= 4081 5
imp 13871 89
all 13872
imp 13873 89
imp 108 13874
imp 13870 13875
all 13876
spec 125 383 2385
spec 13877 241 13878
spec 13866 382 13879
mp 1101 13880 2385
mp 1108 13881 12348
mp 7569 13856 13882
intro 13883
dne 13884
intro 13885
mp 1103 2385 13886
imp 5480 3189
imp 13888 89
imp 13889 89
imp 2756 13890
imp 13891 89
imp 13892 89
imp 3275 13893
imp 13894 89
imp 13895 89
imp 5456 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
spec 1208 112 2385
imp 5381 89
imp 5380 13909
imp 13910 89
imp 13911 89
imp 1538 13912
imp 13913 89
imp 13914 89
imp 5356 13915
imp 13916 89
imp 13917 89
imp 5332 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
spec 13905 17 2385
imp 5258 89
imp 5086 13928
imp 13929 89
imp 13930 89
imp 1070 13931
imp 13932 89
imp 13933 89
imp 5256 13934
imp 13935 89
imp 13936 89
imp 5232 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
spec 13924 5 2385
spec 13940 1 2385
mp 1034 2385 2385
mp 1070 2385 2385
mp 1094 2385 2385
mp 1096 12686 2385
intro 13948
mp 1617 13947 13949
intro 13950
mp 1734 13946 13951
intro 13952
mp 1737 13945 13953
intro 13954
mp 1740 13944 13955
intro 13956
mp 13942 13943 13957
intro 13958
mp 13926 13927 13959
intro 13960
mp 13907 13908 13961
intro 13962
intro 13963
mp 1211 13887 13964
intro 13965
intro 13966
intro 13967
intro 13968
intro 13969
intro 13970
gen 13971
gen 13972
gen 13973
gen 13974
gen 13975
gen 13976
gen 13977
mp 1226 13855 13978
intro 13979
imp 1368 89
all 13981
imp 13982 89
imp 1031 13983
all 13984
imp 1341 89
all 13986
imp 13987 89
ind 1031
spec 13986 51 2385
mp 462 13990 2385
intro 13991
mp 13988 13989 13992
imp 8575 89
all 13994
imp 13995 89
spec 13994 58 2385
* 303 112
s 13998
+ 13999 1
= 14000 8550
imp 14001 89
all 14002
imp 14003 89
+ 8555 13998
= 17 14005
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
imp 14004 14010
imp 14011 89
imp 14012 89
imp 8548 14013
imp 14014 89
imp 14015 89
imp 259 14016
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
all 14022
imp 14023 89
imp 1402 14024
spec 1027 5 2385
spec 14025 1 14026
mp 987 14027 2385
mp 1025 13997 14028
intro 14029
mp 13996 2385 14030
intro 14031
gen 14032
mp 1030 2385 14033
intro 14034
dne 14035
intro 14036
gen 14037
mp 13985 13993 14038
mp 1032 13980 14039
intro 14040
* 303 127
s 14042
+ 14043 1
= 14044 8550
imp 14045 89
all 14046
imp 14047 89
+ 8555 14042
= 17 14049
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
imp 14048 14054
imp 14055 89
imp 14056 89
imp 8548 14057
imp 14058 89
imp 14059 89
imp 259 14060
imp 14061 89
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
* 383 241
s 14069
+ 14070 1
= 14071 12838
imp 14072 89
all 14073
imp 14074 89
+ 12843 14069
= 17 14076
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 14075 14081
imp 14082 89
imp 14083 89
imp 12836 14084
imp 14085 89
imp 14086 89
imp 259 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
= 7 604
imp 14096 89
all 14097
imp 14098 89
* 1 604
+ 14100 5
= 382 14101
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
imp 14099 14106
imp 14107 89
imp 14108 279
imp 12833 14109
all 14110
all 14111
imp 14112 89
imp 14083 14113
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
all 14119
imp 749 279
imp 12908 14121
all 14122
all 14123
imp 14124 89
imp 12926 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
* 380 17
= 334 908
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
imp 906 14139
imp 14140 89
imp 14141 279
imp 900 14142
all 14143
all 14144
imp 14145 89
imp 896 14146
imp 14147 89
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
all 14152
imp 14153 89
all 14154
all 14155
spec 931 5 2385
spec 14156 1 14157
spec 929 380 14158
spec 14133 14134 14159
* 345 382
s 14161
+ 14162 1
= 14163 12913
imp 14164 89
all 14165
imp 14166 89
+ 12918 14161
= 17 14168
imp 14169 89
all 14170
imp 14171 89
imp 14172 89
imp 14167 14173
imp 14174 89
imp 14175 89
imp 12911 14176
imp 14177 89
imp 14178 89
imp 259 14179
imp 14180 89
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
* 306 344
s 14188
+ 14189 1
= 14190 2861
imp 14191 89
all 14192
imp 14193 89
+ 2866 14188
= 17 14195
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
imp 14194 14200
imp 14201 89
imp 14202 89
imp 2858 14203
imp 14204 89
imp 14205 89
imp 259 14206
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
all 14212
imp 14213 89
= 112 252
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 250 14219
imp 14220 89
= 241 291
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
imp 289 14226
imp 14227 89
imp 13045 14228
imp 12908 14229
all 14230
all 14231
= 112 14168
imp 14233 89
all 14234
imp 14235 89
imp 14236 89
imp 14167 14237
imp 14238 89
imp 14239 89
imp 14232 14240
imp 14241 89
imp 14242 89
imp 14221 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
spec 14212 5 2385
spec 14246 1 2385
= 244 13492
imp 14251 89
all 14252
imp 14253 89
+ 13497 51
= 127 14255
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
imp 14254 14260
imp 14261 89
= 231 383
imp 14263 89
all 14264
imp 14265 89
= 231 345
imp 14267 89
all 14268
imp 14269 89
* 51 127
s 14271
= 7 14272
imp 14273 89
all 14274
imp 14275 89
* 1 14272
+ 14277 5
= 241 14278
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
imp 14276 14283
imp 14284 89
imp 14285 13489
imp 14270 14286
spec 14111 0 2385
spec 14287 51 14288
spec 466 241 2385
mp 14266 14289 14290
mp 14262 14291 2385
mp 259 2385 14292
= 5 344
imp 14294 89
* 283 241
s 14296
= 282 14297
imp 14298 89
all 14299
imp 14300 89
* 1 14297
+ 14302 280
= 382 14303
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
imp 14301 14308
imp 14309 89
= 2841 306
imp 14311 89
all 14312
imp 14313 89
= 2945 1043
imp 14315 89
all 14316
imp 14317 89
* 2944 382
s 14319
= 7 14320
imp 14321 89
all 14322
imp 14323 89
* 1 14320
+ 14325 5
= 344 14326
imp 14327 89
all 14328
imp 14329 89
imp 14330 89
imp 14324 14331
imp 14332 89
* 2944 127
s 14334
= 7 14335
imp 14336 89
all 14337
imp 14338 89
* 1 14335
+ 14340 5
= 241 14341
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
imp 14339 14346
imp 14347 89
imp 14333 14348
imp 14318 14349
imp 915 14108
imp 2855 14351
all 14352
spec 14353 6 2385
spec 14350 58 14354
= 2945 6
imp 14356 89
all 14357
imp 14358 89
imp 2414 14359
spec 175 6 2385
spec 14360 344 14361
mp 376 14362 2385
mp 14314 14355 14363
= 381 334
imp 14365 89
all 14366
imp 14367 89
* 380 382
s 14369
= 7 14370
imp 14371 89
all 14372
imp 14373 89
* 1 14370
+ 14375 5
= 344 14376
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
imp 14374 14381
imp 14382 89
= 13161 14320
imp 14384 89
all 14385
imp 14386 89
+ 14325 12622
= 344 14388
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
imp 14387 14393
imp 14394 89
imp 14383 14395
imp 14368 14396
* 283 344
s 14398
= 282 14399
imp 14400 89
all 14401
imp 14402 89
* 1 14399
+ 14404 280
= 305 14405
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
imp 14403 14410
imp 14411 89
imp 915 14412
imp 264 14413
all 14414
spec 14415 5 2385
spec 14397 1 14416
mp 376 14417 2385
all 14353
imp 1917 948
all 14420
all 14421
= 381 1043
imp 14423 89
all 14424
imp 14425 89
imp 842 14383
imp 14426 14427
imp 14422 14428
* 168 334
s 14430
= 7 14431
imp 14432 89
all 14433
imp 14434 89
* 1 14431
+ 14436 5
= 260 14437
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
imp 14435 14442
imp 14443 89
imp 14444 915
imp 1583 14445
all 14446
all 14447
imp 14108 915
imp 2855 14449
imp 14448 14450
all 14451
* 168 260
s 14453
= 7 14454
imp 14455 89
all 14456
imp 14457 89
* 1 14454
+ 14459 5
= 1035 14460
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
imp 14458 14465
imp 14466 89
imp 14467 947
imp 734 14468
all 14469
all 14470
imp 749 947
imp 955 14472
imp 14471 14473
all 14474
all 14475
* 168 1035
s 14477
= 7 14478
imp 14479 89
all 14480
imp 14481 89
* 1 14478
+ 14483 5
= 1156 14484
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
imp 14482 14489
imp 14490 89
= 260 742
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
imp 740 14496
imp 14497 89
imp 14491 14498
imp 734 14499
all 14500
all 14501
= 305 861
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
imp 859 14507
imp 14508 89
imp 14509 14444
imp 955 14510
imp 14502 14511
all 14512
all 14513
all 14514
* 168 1156
s 14516
= 7 14517
imp 14518 89
all 14519
imp 14520 89
* 1 14517
+ 14522 5
= 1119 14523
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
imp 14521 14528
imp 14529 89
imp 14530 749
imp 734 14531
all 14532
all 14533
imp 962 14467
imp 955 14535
imp 14534 14536
all 14537
all 14538
all 14539
all 14540
= 1148 940
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 938 14546
imp 14547 89
imp 14548 749
imp 734 14549
all 14550
all 14551
= 1156 742
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 740 14557
imp 14558 89
imp 962 14559
imp 955 14560
imp 14552 14561
all 14562
all 14563
all 14564
all 14565
all 14566
spec 971 241 2385
spec 14567 127 14568
spec 14541 112 14569
spec 14515 17 14570
spec 14476 345 14571
spec 14452 5 14572
spec 14429 1 14573
mp 14419 14574 2385
mp 12833 14575 2385
mp 279 14576 2385
mp 14108 14418 14577
mp 14310 14364 14578
intro 14579
imp 7049 89
imp 14581 2414
imp 121 14582
spec 210 5 2385
spec 14583 344 14584
spec 3574 344 3575
mp 12833 14586 2385
mp 3499 14585 14587
mp 14295 14588 2385
mp 376 14580 14589
mp 298 2385 14590
intro 14591
* 6 17
s 14593
+ 14594 1
s 6
* 14596 127
s 14597
= 14595 14598
imp 14599 89
all 14600
imp 14601 89
* 1 14598
+ 14603 14593
= 241 14604
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
imp 14602 14609
imp 14610 89
subst 6943 5 344 2385 7201
+ 1045 1
* 1921 127
s 14614
= 14613 14615
imp 14616 89
all 14617
imp 14618 89
* 1 14615
+ 14620 1044
= 241 14621
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
imp 14619 14626
imp 14627 89
= 7 8739
imp 14629 89
all 14630
imp 14631 89
* 1 8739
+ 14633 5
= 127 14634
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 14632 14639
imp 14640 89
= 1097 8739
imp 14642 89
all 14643
imp 14644 89
+ 14633 344
= 127 14646
imp 14647 89
all 14648
imp 14649 89
imp 14650 89
imp 14645 14651
imp 14652 89
= 3500 8766
imp 14654 89
all 14655
imp 14656 89
* 1 8766
+ 14658 305
= 241 14659
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
imp 14657 14664
imp 14665 89
= 7 8766
imp 14667 89
all 14668
imp 14669 89
+ 14658 5
= 241 14671
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
imp 14670 14676
imp 14677 89
imp 14678 12432
imp 14666 14679
= 169 8793
imp 14681 89
all 14682
imp 14683 89
* 1 8793
+ 14685 17
= 382 14686
imp 14687 89
all 14688
imp 14689 89
imp 14690 89
imp 14684 14691
imp 14692 89
= 7 8793
imp 14694 89
all 14695
imp 14696 89
+ 14685 5
= 382 14698
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
imp 14697 14703
imp 14704 89
imp 14705 104
imp 14693 14706
all 14707
= 169 14370
imp 14709 89
all 14710
imp 14711 89
+ 14375 17
= 344 14713
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
imp 14712 14718
imp 14719 89
imp 14383 104
imp 14720 14721
all 14722
all 14723
= 305 685
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
imp 683 14729
imp 14730 89
= 305 835
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
imp 834 14736
imp 14737 89
imp 14738 104
imp 14731 14739
all 14740
all 14741
all 14742
spec 848 112 2385
spec 14743 17 14744
spec 14724 344 14745
spec 14708 382 14746
spec 14680 1 14747
* 306 241
s 14749
= 1097 14750
imp 14751 89
all 14752
imp 14753 89
* 1 14750
+ 14755 344
= 382 14756
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 14754 14761
imp 14762 89
= 3500 306
imp 14764 89
all 14765
imp 14766 89
= 4081 1043
imp 14768 89
all 14769
imp 14770 89
* 1043 382
s 14772
= 7 14773
imp 14774 89
all 14775
imp 14776 89
* 1 14773
+ 14778 5
= 344 14779
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
imp 14777 14784
imp 14785 89
imp 14786 14678
imp 14771 14787
spec 14353 344 2385
spec 14788 382 14789
spec 92 345 2385
mp 14767 14790 14791
mp 14763 14792 2385
mp 14653 14748 14793
= 169 648
imp 14795 89
all 14796
imp 14797 89
* 1 648
+ 14799 17
= 241 14800
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
imp 14798 14805
imp 14806 89
subst 14807 5 344 2385 2385
mp 14641 14794 14808
subst 14628 382 1 14809 2385
subst 14611 344 5 14612 14810
mp 298 2385 14811
intro 14812
mp 14295 14592 14813
intro 14814
dne 14815
intro 14816
intro 14817
gen 14818
gen 14819
mp 12836 2385 14820
mp 14083 14821 2385
intro 14822
mp 14086 14293 14823
intro 14824
mp 14089 14250 14825
intro 14826
mp 14248 14249 14827
intro 14828
intro 14829
mp 14112 2385 2385
intro 14831
intro 14832
mp 14114 2385 14833
intro 14834
dne 14835
mp 14112 14830 14836
intro 14837
mp 14083 2385 2385
intro 14839
intro 14840
mp 14114 2385 14841
intro 14842
dne 14843
mp 14083 14838 14844
intro 14845
mp 14115 14846 2385
mp 14214 2385 14847
intro 14848
gen 14849
mp 14117 2385 14850
intro 14851
dne 14852
mp 14187 2385 14853
intro 14854
gen 14855
mp 14120 14160 14856
intro 14857
dne 14858
intro 14859
mp 896 2385 2385
intro 14861
intro 14862
mp 977 2385 14863
intro 14864
dne 14865
mp 896 14860 14866
intro 14867
mp 975 2385 2385
intro 14869
intro 14870
mp 977 2385 14871
intro 14872
dne 14873
mp 975 14868 14874
intro 14875
mp 978 2385 2385
intro 14877
intro 14878
mp 980 2385 14879
intro 14880
dne 14881
mp 978 14876 14882
intro 14883
mp 980 2385 13440
intro 14885
dne 14886
mp 259 14884 14887
intro 14888
mp 981 14889 2385
mp 14095 2385 14890
intro 14891
gen 14892
mp 983 2385 14893
intro 14894
dne 14895
mp 14068 2385 14896
intro 14897
gen 14898
mp 986 2385 14899
intro 14900
dne 14901
intro 14902
gen 14903
gen 14904
mp 1028 14041 14905
intro 14906
* 380 344
s 14908
= 7 14909
imp 14910 89
all 14911
imp 14912 89
* 1 14909
+ 14914 5
= 305 14915
imp 14916 89
all 14917
imp 14918 89
imp 14919 89
imp 14913 14920
imp 14921 89
imp 14922 89
all 14923
imp 947 89
all 14925
imp 14926 89
= 260 272
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
imp 270 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
all 14937
spec 561 382 2385
spec 14938 241 14939
spec 14927 5 14940
= 169 14909
imp 14942 89
all 14943
imp 14944 89
+ 14914 17
= 305 14946
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
imp 14945 14951
imp 14952 89
* 342 305
s 14954
= 7 14955
imp 14956 89
all 14957
imp 14958 89
* 1 14955
+ 14960 5
= 334 14961
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
imp 14959 14966
imp 14967 89
* 342 382
s 14969
= 169 14970
imp 14971 89
all 14972
imp 14973 89
* 1 14970
+ 14975 17
= 344 14976
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
imp 14974 14981
imp 14982 89
= 7 14970
imp 14984 89
all 14985
imp 14986 89
+ 14975 5
= 344 14988
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
imp 14987 14993
imp 14994 89
imp 14995 104
imp 14983 14996
* 303 344
s 14998
= 169 14999
imp 15000 89
all 15001
imp 15002 89
* 1 14999
+ 15004 17
= 305 15005
imp 15006 89
all 15007
imp 15008 89
imp 15009 89
imp 15003 15010
imp 15011 89
= 7 14999
imp 15013 89
all 15014
imp 15015 89
+ 15004 5
= 305 15017
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
imp 15016 15022
imp 15023 89
imp 15024 104
imp 15012 15025
all 15026
* 380 305
s 15028
= 169 15029
imp 15030 89
all 15031
imp 15032 89
* 1 15029
+ 15034 17
= 334 15035
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
imp 15033 15040
imp 15041 89
= 7 15029
imp 15043 89
all 15044
imp 15045 89
+ 15034 5
= 334 15047
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
imp 15046 15052
imp 15053 89
imp 15054 104
imp 15042 15055
all 15056
all 15057
= 260 685
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
imp 683 15063
imp 15064 89
= 260 835
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
imp 834 15070
imp 15071 89
imp 15072 104
imp 15065 15073
all 15074
all 15075
all 15076
spec 848 241 2385
spec 15077 127 15078
spec 15058 17 15079
spec 15027 1 15080
spec 14997 5 15081
imp 14968 14995
imp 1577 15083
imp 900 14445
all 15085
spec 15086 17 2385
spec 15084 1 15087
mp 1911 15088 2385
mp 14922 15089 2385
mp 13160 15082 15090
mp 13328 15091 2385
subst 14968 1 5 15092 2385
mp 14953 2385 15093
intro 15094
gen 15095
mp 14924 14941 15096
intro 15097
dne 15098
intro 15099
intro 15100
intro 15101
gen 15102
gen 15103
gen 15104
gen 15105
gen 15106
gen 15107
gen 15108
mp 972 14907 15109
intro 15110
imp 587 510
imp 235 15112
all 15113
+ 241 17
+ 15115 1
= 15116 5
imp 15117 89
all 15118
imp 15119 89
imp 15120 89
imp 15114 15121
imp 15122 89
imp 15123 89
imp 235 15124
imp 15125 89
imp 15126 89
all 15127
+ 1771 1
= 15129 5
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
imp 513 15134
imp 15135 89
imp 15136 89
imp 235 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
spec 523 113 2385
spec 15142 5 15143
imp 947 279
imp 1372 15145
all 15146
all 15147
imp 15148 89
imp 1425 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
imp 915 868
imp 900 15158
all 15159
all 15160
imp 15161 89
all 15162
imp 6533 510
imp 235 15164
all 15165
imp 947 868
imp 1372 15167
all 15168
all 15169
imp 15170 89
all 15171
imp 15172 89
imp 3168 15173
imp 15166 15174
imp 235 15175
imp 14444 868
imp 734 15177
all 15178
all 15179
imp 15180 89
all 15181
imp 15182 89
imp 13860 15183
imp 513 15184
imp 235 15185
all 15186
= 1035 742
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
imp 740 15192
imp 15193 89
imp 15194 868
imp 734 15195
all 15196
all 15197
imp 15198 89
all 15199
imp 15200 89
imp 13206 15201
imp 513 15202
imp 235 15203
all 15204
all 15205
spec 881 127 2385
spec 15206 112 15207
spec 15187 17 15208
spec 15176 1 15209
mp 235 15210 2385
mp 15114 15211 2385
= 2721 15115
imp 15213 89
all 15214
imp 15215 89
= 1104 1771
imp 15217 89
all 15218
imp 15219 89
imp 15133 3168
imp 15220 15221
= 5171 17
imp 15223 89
all 15224
imp 15225 89
imp 108 13860
imp 15226 15227
all 15228
spec 125 127 2385
spec 15229 2526 15230
spec 15222 1 15231
= 2526 2526
spec 15214 5 2385
refl 2526
law 15235
mp 15233 15234 15236
intro 15237
mp 15216 15232 15238
mp 15120 15239 2385
mp 2827 15212 15240
imp 14444 279
imp 376 15242
all 15243
all 15244
imp 15245 89
imp 7423 15246
imp 15247 89
imp 15248 89
all 15249
imp 15250 89
imp 15251 89
all 15252
imp 15253 89
= 343 13999
imp 15255 89
all 15256
imp 15257 89
* 1 13999
+ 15259 127
= 5 15260
imp 15261 89
all 15262
imp 15263 89
imp 15264 89
imp 15258 15265
imp 15266 89
= 127 14101
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
imp 14099 15272
imp 15273 89
= 112 14101
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
imp 14099 15279
imp 15280 89
imp 15274 15281
imp 1372 15282
all 15283
all 15284
imp 15285 89
imp 15267 15286
imp 15287 89
imp 15288 89
all 15289
imp 6533 639
imp 235 15291
all 15292
= 8 382
imp 15294 89
all 15295
imp 15296 89
imp 15297 720
imp 235 15298
all 15299
* 383 127
s 15301
= 169 15302
imp 15303 89
all 15304
imp 15305 89
* 1 15302
+ 15307 17
= 5 15308
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
imp 15306 15313
imp 15314 89
= 241 742
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
imp 740 15320
imp 15321 89
imp 15322 756
imp 376 15323
all 15324
all 15325
imp 15326 89
imp 15315 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
imp 506 15332
imp 15300 15333
imp 716 15334
imp 506 591
imp 235 15336
all 15337
= 5 13321
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
imp 13320 15343
imp 15344 89
= 382 908
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
imp 906 15350
imp 15351 89
= 112 908
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
imp 906 15357
imp 15358 89
imp 15352 15359
imp 734 15360
all 15361
all 15362
imp 15363 89
imp 15345 15364
imp 15365 89
imp 15366 89
all 15367
imp 15368 89
imp 587 15369
imp 15338 15370
imp 583 15371
all 15372
spec 772 1 2385
spec 771 5 15374
spec 15373 112 15375
spec 15335 17 15376
mp 471 15377 2385
mp 15293 15378 2385
= 15129 17
imp 15380 89
all 15381
imp 15382 89
= 113 1771
imp 15384 89
all 15385
imp 15386 89
= 128 6641
imp 15388 89
all 15389
imp 15390 89
+ 6641 1
= 15392 5
imp 15393 89
all 15394
imp 15395 89
imp 15396 853
imp 15391 15397
= 2721 17
imp 15399 89
all 15400
imp 15401 89
imp 108 2827
imp 15402 15403
all 15404
spec 125 17 2385
spec 15405 15115 15406
spec 15398 5 15407
= 3420 15115
spec 15385 241 2385
= 113 3446
spec 15 17 2385
spec 15411 241 15412
mp 15409 15410 15413
intro 15414
mp 15387 15408 15415
mp 15383 15416 2385
mp 117 15379 15417
= 3241 347
imp 15419 89
all 15420
imp 15421 89
+ 352 382
= 17 15423
imp 15424 89
all 15425
imp 15426 89
imp 15427 89
imp 15422 15428
imp 15429 89
imp 14467 279
imp 338 15431
all 15432
all 15433
imp 15434 89
imp 15430 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
spec 15441 1 2385
imp 947 15281
imp 1372 15445
all 15446
all 15447
imp 15448 89
imp 15267 15449
imp 15450 89
spec 15249 17 2385
mp 15267 2385 2385
= 241 14376
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 14374 15458
imp 15459 89
= 127 14376
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
imp 14374 15465
imp 15466 89
imp 15460 15467
imp 4888 15468
= 241 908
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
imp 906 15474
imp 15475 89
imp 15352 15476
imp 338 15477
all 15478
spec 15479 5 2385
spec 15469 1 15480
mp 1372 15481 2385
* 380 334
s 15483
= 7 15484
imp 15485 89
all 15486
imp 15487 89
* 1 15484
+ 15489 5
= 260 15490
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
imp 15488 15495
imp 15496 89
imp 15497 15460
imp 4888 15498
imp 14467 15352
imp 338 15500
all 15501
spec 15502 5 2385
spec 15499 1 15503
mp 1372 15504 2385
mp 947 15505 2385
mp 15274 15482 15506
intro 15507
intro 15508
gen 15509
gen 15510
mp 15448 15453 15511
intro 15512
mp 15451 15452 15513
intro 15514
mp 15251 15444 15515
intro 15516
intro 15517
mp 15285 2385 2385
intro 15519
intro 15520
mp 15287 2385 15521
intro 15522
dne 15523
mp 15285 15518 15524
intro 15525
intro 15453
intro 15527
mp 15287 2385 15528
intro 15529
dne 15530
mp 15267 15526 15531
intro 15532
mp 15288 15533 2385
mp 15443 2385 15534
intro 15535
gen 15536
mp 15290 15418 15537
intro 15538
dne 15539
mp 15254 2385 15540
intro 15541
gen 15542
mp 15163 15241 15543
intro 15544
dne 15545
intro 15546
mp 15120 2385 2385
intro 15548
intro 15549
mp 15122 2385 15550
intro 15551
dne 15552
mp 15120 15547 15553
intro 15554
mp 15114 2385 2385
intro 15556
intro 15557
mp 15122 2385 15558
intro 15559
dne 15560
mp 15114 15555 15561
intro 15562
mp 15123 2385 2385
intro 15564
intro 15565
mp 15125 2385 15566
intro 15567
dne 15568
mp 15123 15563 15569
intro 15570
mp 235 2385 2385
intro 15572
intro 15573
mp 15125 2385 15574
intro 15575
dne 15576
mp 235 15571 15577
intro 15578
mp 15126 15579 2385
mp 15157 2385 15580
intro 15581
gen 15582
mp 15128 15144 15583
intro 15584
dne 15585
gen 15586
gen 15587
gen 15588
gen 15589
mp 932 15111 15590
intro 15591
imp 915 15281
imp 2667 15593
all 15594
all 15595
imp 15596 89
all 15597
imp 15598 89
imp 506 15599
all 15600
spec 15600 5 2385
mp 2519 15602 2547
intro 15603
= 169 342
imp 15605 89
all 15606
imp 15607 89
imp 15608 15593
all 15609
all 15610
imp 15611 89
all 15612
imp 15613 89
imp 646 15614
imp 15600 15615
all 15616
imp 447 869
all 15618
all 15619
imp 15620 89
all 15621
imp 15622 89
imp 13610 15623
ind 15600
= 0 272
imp 15626 89
all 15627
imp 15628 89
imp 15629 89
imp 270 15630
imp 15631 89
imp 14108 15632
imp 447 15633
all 15634
all 15635
spec 15621 0 2385
spec 181 5 2385
imp 97 2414
imp 13641 15639
spec 2427 0 2430
spec 15640 5 15641
mp 447 15642 2385
spec 97 5 2385
mp 13610 15643 15644
mp 7374 15638 15645
intro 15646
dne 15647
intro 15648
intro 15649
gen 15650
gen 15651
mp 15636 15637 15652
intro 15653
intro 15654
mp 15624 15625 15655
mp 506 2385 2385
= 169 303
imp 15658 89
all 15659
imp 15660 89
imp 947 756
imp 15661 15662
all 15663
all 15664
imp 15665 89
all 15666
imp 15667 89
imp 14383 89
all 15669
imp 915 89
all 15671
imp 15672 89
= 334 272
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
imp 270 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
all 15683
spec 561 241 2385
spec 15684 127 15685
spec 15673 5 15686
imp 14444 15359
imp 991 15688
all 15689
all 15690
imp 15691 89
all 15692
imp 15693 89
* 342 241
s 15695
= 169 15696
imp 15697 89
all 15698
imp 15699 89
* 1 15696
+ 15701 17
= 5 15702
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
imp 15700 15707
imp 15708 89
imp 15476 15359
imp 900 15710
all 15711
all 15712
imp 15713 89
imp 15709 15714
imp 15715 89
imp 15716 89
all 15717
= 59 382
imp 15719 89
all 15720
imp 15721 89
imp 6533 15722
imp 235 15723
all 15724
* 303 382
s 15726
= 169 15727
imp 15728 89
all 15729
imp 15730 89
* 1 15727
+ 15732 17
= 5 15733
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
imp 15731 15738
imp 15739 89
= 382 940
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
imp 938 15745
imp 15746 89
= 112 940
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
imp 938 15752
imp 15753 89
imp 15747 15754
imp 1372 15755
all 15756
all 15757
imp 15758 89
imp 15740 15759
imp 15760 89
imp 15761 89
all 15762
imp 15763 89
imp 6533 15764
imp 15725 15765
imp 2914 15766
= 59 344
imp 15768 89
all 15769
imp 15770 89
imp 506 15771
imp 235 15772
all 15773
= 5 14946
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 14945 15779
imp 15780 89
= 344 14437
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
imp 14435 15786
imp 15787 89
= 112 14437
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
imp 14435 15793
imp 15794 89
imp 15788 15795
imp 734 15796
all 15797
all 15798
imp 15799 89
imp 15781 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
imp 15297 15805
imp 15774 15806
imp 3004 15807
all 15808
= 305 742
imp 15810 89
all 15811
imp 15812 89
imp 15813 89
imp 740 15814
imp 15815 89
imp 15816 756
imp 734 15817
all 15818
all 15819
imp 15820 89
imp 730 15821
imp 15822 89
imp 15823 89
all 15824
imp 15825 89
imp 506 15826
imp 723 15827
imp 716 15828
all 15829
all 15830
spec 772 5 2385
spec 15831 112 15832
spec 15809 17 15833
spec 15767 1 15834
mp 583 15835 2385
imp 4404 15722
imp 235 15837
spec 15838 1 2385
mp 235 15839 2385
imp 2827 108
imp 6022 15841
spec 125 1 2385
spec 124 112 15843
spec 15842 241 15844
mp 587 15845 2385
mp 6228 15846 2385
mp 15297 15840 15847
intro 15848
intro 15849
gen 15850
mp 594 15836 15851
= 5171 127
imp 15853 89
all 15854
imp 15855 89
imp 13206 108
imp 3499 15857
spec 124 382 15843
spec 15858 112 15859
* 342 344
s 15861
= 7 15862
imp 15863 89
all 15864
imp 15865 89
* 1 15862
+ 15867 5
= 305 15868
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
imp 15866 15873
imp 15874 89
= 8 305
imp 15876 89
all 15877
imp 15878 89
imp 15875 15879
= 8 334
imp 15881 89
all 15882
imp 15883 89
imp 947 15884
all 15885
= 8 260
imp 15887 89
all 15888
imp 15889 89
imp 14934 15890
all 15891
all 15892
spec 777 382 2385
spec 15893 241 15894
spec 15886 17 15895
spec 15880 1 15896
mp 14383 15897 2385
mp 4404 15860 15898
mp 15856 15899 2385
mp 587 15852 15900
imp 14467 15754
imp 8545 15902
all 15903
all 15904
imp 15905 89
all 15906
imp 15907 89
spec 15906 1 2385
= 5 241
imp 15910 89
= 382 15047
imp 15912 89
all 15913
imp 15914 89
imp 15915 89
imp 15046 15916
imp 15917 89
= 127 15047
imp 15919 89
all 15920
imp 15921 89
imp 15922 89
imp 15046 15923
imp 15924 89
imp 15918 15925
imp 3819 15926
= 241 14437
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
imp 14435 15932
imp 15933 89
imp 15788 15934
imp 376 15935
all 15936
spec 15937 5 2385
spec 15927 1 15938
mp 900 15939 2385
* 380 260
s 15941
= 7 15942
imp 15943 89
all 15944
imp 15945 89
* 1 15942
+ 15947 5
= 1035 15948
imp 15949 89
all 15950
imp 15951 89
imp 15952 89
imp 15946 15953
imp 15954 89
imp 15955 15918
imp 3819 15956
imp 14491 15788
imp 376 15958
all 15959
spec 15960 5 2385
spec 15957 1 15961
mp 900 15962 2385
mp 14444 15963 2385
mp 15476 15940 15964
intro 15965
spec 14583 241 14584
mp 991 3576 2385
mp 3250 15967 15968
mp 15911 15969 2385
mp 900 15966 15970
mp 15359 2385 15971
intro 15972
* 6 305
s 15974
= 169 15975
imp 15976 89
all 15977
imp 15978 89
* 1 15975
+ 15980 17
= 127 15981
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 15979 15986
imp 15987 89
subst 6943 5 241 2385 7201
* 383 334
s 15990
= 7 15991
imp 15992 89
all 15993
imp 15994 89
* 1 15991
+ 15996 5
= 260 15997
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
imp 15995 16002
imp 16003 89
* 345 305
s 16005
= 7 16006
imp 16007 89
all 16008
imp 16009 89
* 1 16006
+ 16011 5
= 127 16012
imp 16013 89
all 16014
imp 16015 89
imp 16016 89
imp 16010 16017
imp 16018 89
= 343 15991
imp 16020 89
all 16021
imp 16022 89
+ 15996 127
= 260 16024
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
imp 16023 16029
imp 16030 89
* 345 260
s 16032
= 304 16033
imp 16034 89
all 16035
imp 16036 89
* 1 16033
+ 16038 241
= 1035 16039
imp 16040 89
all 16041
imp 16042 89
imp 16043 89
imp 16037 16044
imp 16045 89
= 7 16033
imp 16047 89
all 16048
imp 16049 89
+ 16038 5
= 1035 16051
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
imp 16050 16056
imp 16057 89
imp 16058 7742
imp 16046 16059
* 306 1035
s 16061
= 169 16062
imp 16063 89
all 16064
imp 16065 89
* 1 16062
+ 16067 17
= 1156 16068
imp 16069 89
all 16070
imp 16071 89
imp 16072 89
imp 16066 16073
imp 16074 89
= 7 16062
imp 16076 89
all 16077
imp 16078 89
+ 16067 5
= 1156 16080
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 16079 16085
imp 16086 89
imp 16087 104
imp 16075 16088
all 16089
* 380 1156
s 16091
= 169 16092
imp 16093 89
all 16094
imp 16095 89
* 1 16092
+ 16097 17
= 1119 16098
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
imp 16096 16103
imp 16104 89
= 7 16092
imp 16106 89
all 16107
imp 16108 89
+ 16097 5
= 1119 16110
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
imp 16109 16115
imp 16116 89
imp 16117 104
imp 16105 16118
all 16119
all 16120
= 1148 685
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
imp 683 16126
imp 16127 89
= 1148 835
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 834 16133
imp 16134 89
imp 16135 104
imp 16128 16136
all 16137
all 16138
all 16139
spec 848 334 2385
spec 16140 305 16141
spec 16121 241 16142
spec 16090 112 16143
spec 16060 1 16144
mp 16031 16145 2385
mp 16004 16146 2385
subst 16019 112 1 16147 2385
intro 16148
* 6 260
s 16150
= 169 16151
imp 16152 89
all 16153
imp 16154 89
* 1 16151
+ 16156 17
= 1035 16157
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
imp 16155 16162
imp 16163 89
subst 12472 241 5 15989 12533
subst 16164 5 241 16165 2385
mp 16004 16149 16166
subst 15988 241 5 15989 16167
mp 15359 2385 16168
intro 16169
mp 15911 15973 16170
intro 16171
dne 16172
intro 16173
intro 16174
gen 16175
gen 16176
mp 15691 15909 16177
intro 16178
intro 16179
mp 15713 2385 2385
intro 16181
intro 16182
mp 15715 2385 16183
intro 16184
dne 16185
mp 15713 16180 16186
intro 16187
mp 15709 2385 2385
intro 16189
intro 16190
mp 15715 2385 16191
intro 16192
dne 16193
mp 15709 16188 16194
intro 16195
mp 15716 16196 2385
mp 15908 2385 16197
intro 16198
gen 16199
mp 15718 15901 16200
intro 16201
dne 16202
mp 15694 2385 16203
intro 16204
gen 16205
mp 15670 15687 16206
intro 16207
dne 16208
mp 15668 2385 16209
intro 16210
gen 16211
mp 15598 15657 16212
intro 16213
dne 16214
intro 16215
imp 186 108
imp 2638 16217
spec 124 193 15843
spec 16218 17 16219
spec 102 1 2385
mp 102 16220 16221
mp 646 16222 2385
mp 506 16216 16223
intro 16224
intro 16225
gen 16226
mp 15617 15656 16227
mp 15601 15604 16228
intro 16229
intro 16230
intro 16231
gen 16232
gen 16233
gen 16234
gen 16235
mp 882 15592 16236
intro 16237
+ 693 5
= 16239 241
imp 16240 89
all 16241
imp 16242 89
imp 16243 89
imp 834 16244
imp 16245 89
+ 693 17
= 16247 241
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
imp 683 16252
imp 16253 89
= 381 15696
imp 16255 89
all 16256
imp 16257 89
* 15696 1
+ 16259 112
= 16260 382
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
imp 16258 16265
imp 16266 89
= 7 15696
imp 16268 89
all 16269
imp 16270 89
+ 16259 5
= 16272 382
imp 16273 89
all 16274
imp 16275 89
imp 16276 89
imp 16271 16277
imp 16278 89
imp 16279 7049
imp 16267 16280
* 15727 1
+ 16282 17
= 16283 344
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
imp 15731 16288
imp 16289 89
= 7 15727
imp 16291 89
all 16292
imp 16293 89
+ 16282 5
= 16295 344
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
imp 16294 16300
imp 16301 89
imp 16302 104
imp 16290 16303
all 16304
= 805 305
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
imp 804 16310
imp 16311 89
= 530 305
imp 16313 89
all 16314
imp 16315 89
imp 16316 89
imp 528 16317
imp 16318 89
imp 16319 104
imp 16312 16320
all 16321
all 16322
spec 824 127 2385
spec 16323 265 16324
spec 16305 5 16325
spec 16281 1 16326
+ 15701 5
= 382 16328
imp 16329 89
all 16330
imp 16331 89
imp 16332 89
imp 16271 16333
imp 16334 89
imp 16335 16279
* 736 1
+ 16337 5
= 16338 344
imp 16339 89
all 16340
imp 16341 89
imp 16342 89
imp 740 16343
imp 16344 89
imp 749 16345
all 16346
= 305 272
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
imp 270 16352
imp 16353 89
= 544 305
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
imp 270 16359
imp 16360 89
imp 16354 16361
all 16362
all 16363
spec 829 127 2385
spec 16364 112 16365
spec 16347 17 16366
spec 16336 5 16367
mp 692 16368 2385
mp 16254 16327 16369
spec 16336 1 16367
mp 842 16371 2385
mp 16246 16370 16372
intro 16373
intro 16374
gen 16375
gen 16376
gen 16377
gen 16378
gen 16379
mp 849 16238 16380
intro 16381
mp 270 2385 2385
intro 16383
intro 16384
mp 278 2385 16385
intro 16386
dne 16387
mp 270 2385 16388
mp 276 2385 2385
intro 16390
intro 16391
mp 278 2385 16392
intro 16393
dne 16394
spec 16249 1 2385
* 651 5
+ 16397 17
= 16398 1
subst 5144 127 272 2385 5146
= 16398 42
= 693 684
spec 66 266 2385
spec 16402 1 16403
refl 544
law 16405
subst 16401 543 271 16404 16406
subst 16399 272 127 16400 16407
mp 545 16396 16408
intro 16409
mp 16251 2385 16410
intro 16411
gen 16412
mp 275 16395 16413
intro 16414
dne 16415
mp 548 16389 16416
intro 16417
intro 16418
gen 16419
gen 16420
gen 16421
gen 16422
mp 830 16382 16423
intro 16424
imp 791 89
all 16426
+ 786 17
= 787 16428
= 3375 3446
imp 16430 7683
spec 12658 17 12659
spec 16431 786 16432
+ 9856 127
= 16434 1
+ 8733 112
+ 9856 112
= 16436 16437
imp 506 7049
imp 121 16439
spec 214 5 2385
spec 16440 1 16441
= 381 303
imp 16443 89
all 16444
imp 16445 89
+ 1376 112
= 16447 382
+ 8733 127
= 16449 382
imp 16450 204
imp 16448 16451
imp 6286 16452
+ 384 127
= 16454 344
+ 10248 241
= 16456 344
imp 16457 204
imp 16455 16458
imp 6384 16459
all 16460
= 3241 306
imp 16462 89
all 16463
imp 16464 89
+ 346 241
= 16466 305
+ 10092 17
= 16468 305
imp 16469 204
imp 16467 16470
imp 16465 16471
all 16472
all 16473
+ 307 112
= 16475 334
* 306 1
+ 16477 17
= 16478 334
imp 16479 204
imp 16476 16480
imp 6874 16481
all 16482
all 16483
all 16484
= 787 260
= 790 260
imp 16487 204
imp 16486 16488
imp 785 16489
all 16490
all 16491
all 16492
all 16493
spec 799 241 2385
spec 16494 127 16495
spec 16485 17 16496
spec 16474 112 16497
spec 16461 1 16498
spec 16453 5 16499
mp 16446 16500 2385
mp 791 16501 2385
mp 788 16502 2385
mp 108 16442 16503
= 16434 382
= 16436 382
imp 16506 506
imp 16505 16507
imp 4468 16508
+ 384 241
= 16510 344
+ 10248 127
= 16512 344
imp 16513 204
imp 16511 16514
imp 4527 16515
all 16516
+ 346 382
= 16518 305
imp 16519 16470
imp 6772 16520
all 16521
all 16522
spec 16485 112 16496
spec 16523 17 16524
spec 16517 5 16525
spec 16509 1 16526
mp 785 16527 2385
mp 788 16528 2385
mp 791 16529 2385
mp 204 16504 16530
subst 6943 5 1 16531 7201
subst 5992 1 5 16532 5994
refl 16428
law 16534
subst 16438 5 1 16533 16535
= 1 16447
refl 790
law 16538
subst 16537 790 241 2385 16539
subst 12521 790 16428 16536 16540
subst 16435 241 16428 16541 2385
mp 16429 16433 16542
mp 6520 2385 16543
intro 16544
gen 16545
mp 16427 2385 16546
intro 16547
dne 16548
mp 37 2385 16549
intro 16550
gen 16551
mp 808 2385 16552
intro 16553
dne 16554
intro 16555
mp 816 2385 2385
intro 16557
intro 16558
mp 818 2385 16559
intro 16560
dne 16561
mp 816 16556 16562
intro 16563
mp 528 2385 2385
intro 16565
intro 16566
mp 818 2385 16567
intro 16568
dne 16569
mp 528 16564 16570
intro 16571
mp 819 16572 2385
intro 16573
mp 809 2385 2385
intro 16575
intro 16576
mp 811 2385 16577
intro 16578
dne 16579
mp 809 16574 16580
intro 16581
mp 804 2385 2385
intro 16583
intro 16584
mp 811 2385 16585
intro 16586
dne 16587
mp 804 16582 16588
intro 16589
mp 812 16590 2385
intro 16591
intro 16592
gen 16593
gen 16594
gen 16595
gen 16596
mp 825 16425 16597
intro 16598
s 16434
+ 16600 1
= 16601 16434
imp 16602 89
all 16603
imp 16604 89
spec 181 787 2385
+ 16447 1
= 16607 16434
imp 16608 89
all 16609
imp 16610 89
= 16601 16447
imp 16612 89
all 16613
imp 16614 89
+ 9859 241
s 16616
+ 16617 1
+ 9855 127
= 16618 16619
imp 16620 89
all 16621
imp 16622 89
+ 16619 1
= 16624 5
imp 16625 89
all 16626
imp 16627 89
= 16618 5
imp 16629 89
all 16630
imp 16631 89
imp 16628 16632
imp 16623 16633
* 345 127
+ 16635 382
s 16636
+ 16637 1
= 16638 17
imp 16639 89
all 16640
imp 16641 89
= 16638 5
imp 16643 89
all 16644
imp 16645 89
imp 108 16646
imp 16642 16647
all 16648
s 787
spec 125 16650 2385
spec 16649 790 16651
spec 16634 787 16652
+ 9856 303
+ 16654 1
= 16655 16447
imp 16656 89
all 16657
imp 16658 89
= 16601 16654
imp 16660 89
all 16661
imp 16662 89
+ 9859 383
= 16618 16664
imp 16665 89
all 16666
imp 16667 89
+ 16664 1
= 16669 5
imp 16670 89
all 16671
imp 16672 89
imp 16673 16632
imp 16668 16674
+ 786 342
spec 16649 16676 16651
spec 16675 790 16677
+ 9856 342
+ 16679 1
= 16680 16654
imp 16681 89
all 16682
imp 16683 89
= 16601 16679
imp 16685 89
all 16686
imp 16687 89
+ 9859 303
= 16618 16689
imp 16690 89
all 16691
imp 16692 89
+ 16689 1
= 16694 5
imp 16695 89
all 16696
imp 16697 89
imp 16698 16632
imp 16693 16699
+ 786 380
spec 16649 16701 16651
spec 16700 16676 16702
= 16650 16701
= 16600 1
imp 16705 16632
spec 110 16650 2385
spec 16706 16701 16707
= 1 16679
addS 786 112
law 16710
refl 16701
law 16712
subst 16709 16701 16650 16711 16713
mp 16704 16708 16714
mp 16688 16703 16715
+ 9856 1
= 16717 9856
imp 16718 89
all 16719
imp 16720 89
+ 9859 1
= 16722 9859
imp 16723 89
all 16724
imp 16725 89
+ 9859 5
= 16694 16727
imp 16728 89
all 16729
imp 16730 89
imp 2834 16731
imp 16726 16732
+ 16635 1
= 16734 16635
imp 16735 89
all 16736
imp 16737 89
+ 16635 17
+ 16739 1
+ 16635 5
= 16740 16741
imp 16742 89
all 16743
imp 16744 89
imp 108 16745
imp 16738 16746
all 16747
+ 14749 1
= 16749 112
imp 16750 89
all 16751
imp 16752 89
+ 14749 17
+ 16754 1
= 16755 135
imp 16756 89
all 16757
imp 16758 89
imp 108 16759
imp 16753 16760
all 16761
all 16762
spec 144 786 2385
spec 16763 786 16764
spec 16748 380 16765
spec 16733 342 16766
spec 92 786 2385
mp 16721 16767 16768
mp 785 16769 2385
mp 16684 16716 16770
mp 16663 16678 16771
+ 1376 1
= 16773 16447
imp 16774 89
all 16775
imp 16776 89
= 16655 1376
imp 16778 89
all 16779
imp 16780 89
= 16669 9855
imp 16782 89
all 16783
imp 16784 89
+ 9855 1
= 16786 5
imp 16787 89
all 16788
imp 16789 89
imp 16790 16673
imp 16785 16791
+ 16635 345
+ 16793 1
= 16794 17
imp 16795 89
all 16796
imp 16797 89
= 16794 5
imp 16799 89
all 16800
imp 16801 89
imp 108 16802
imp 16798 16803
all 16804
spec 125 16676 2385
spec 16805 789 16806
spec 16792 790 16807
* 303 168
+ 16809 1
= 16810 1376
imp 16811 89
all 16812
imp 16813 89
= 16655 16809
imp 16815 89
all 16816
imp 16817 89
* 383 380
= 16669 16819
imp 16820 89
all 16821
imp 16822 89
+ 16819 1
= 16824 5
imp 16825 89
all 16826
imp 16827 89
imp 16828 16673
imp 16823 16829
* 342 6
spec 16805 16831 16806
spec 16830 789 16832
= 16676 16831
= 16654 1
imp 16835 16673
spec 110 16676 2385
spec 16836 16831 16837
= 1 16809
mulS 342 5
law 16840
refl 16831
law 16842
subst 16839 16831 16676 16841 16843
mp 16834 16838 16844
mp 16818 16833 16845
= 16824 384
imp 16847 89
all 16848
imp 16849 89
imp 2414 16850
imp 13365 16851
= 1097 345
imp 16853 89
all 16854
imp 16855 89
+ 8736 1
= 16857 346
imp 16858 89
all 16859
imp 16860 89
imp 108 16861
imp 16856 16862
all 16863
* 306 17
+ 16865 1
= 16866 148
imp 16867 89
all 16868
imp 16869 89
imp 108 16870
imp 4852 16871
all 16872
all 16873
spec 157 342 2385
spec 16874 342 16875
spec 16864 6 16876
spec 16852 1 16877
mp 13361 16878 13399
mp 186 16879 2385
mp 16814 16846 16880
mp 16781 16808 16881
= 790 790
spec 16775 17 2385
mp 16883 16884 16539
intro 16885
mp 16777 16882 16886
mp 16659 16772 16887
mp 16615 16653 16888
= 790 787
= 16447 1
imp 16891 16628
spec 110 790 2385
spec 16892 787 16893
= 1 16434
refl 787
law 16896
subst 16895 787 241 2385 16897
subst 16891 241 787 16898 2385
mp 16890 16894 16899
mp 16611 16889 16900
mp 16605 16606 16901
intro 16902
mp 186 16903 13597
intro 16904
dne 16905
intro 16906
intro 16907
intro 16908
gen 16909
gen 16910
gen 16911
gen 16912
gen 16913
gen 16914
mp 800 16599 16915
intro 16916
imp 5992 89
spec 210 1 2385
spec 209 5 16919
imp 514 506
spec 206 5 2385
spec 16921 1 16922
mp 200 16923 2385
mp 204 16920 16924
imp 7049 121
spec 110 5 2385
spec 16926 1 16927
subst 5992 1 5 2385 5994
mp 104 16928 16929
mp 108 2385 16930
intro 16931
mp 16918 16925 16932
intro 16933
gen 16934
gen 16935
mp 781 16917 16936
intro 16937
+ 5 271
= 16939 127
spec 6020 271 2385
* 5 651
+ 17 16942
= 16943 1
spec 2442 271 2443
subst 16944 272 127 16400 16945
mp 16940 16941 16946
intro 16947
mp 6022 2385 16948
intro 16949
gen 16950
mp 275 16395 16951
intro 16952
dne 16953
intro 16954
gen 16955
gen 16956
gen 16957
gen 16958
mp 778 16938 16959
intro 16960
* 6 241
s 16962
* 16963 1
* 15696 17
s 16965
= 16964 16966
imp 16967 89
all 16968
imp 16969 89
imp 7172 16970
all 16971
imp 16972 89
all 16973
imp 204 591
imp 235 16975
all 16976
* 6 382
s 16978
* 16979 1
* 14370 17
s 16981
= 16980 16982
imp 16983 89
all 16984
imp 16985 89
imp 646 16986
all 16987
imp 16988 89
all 16989
imp 16990 89
imp 16977 16991
imp 583 16992
spec 665 17 2385
spec 16993 5 16994
mp 716 16995 2385
mp 723 16996 2385
+ 15701 112
= 5 16998
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
imp 16258 17003
imp 17004 89
imp 915 15359
imp 900 17006
all 17007
all 17008
imp 17009 89
imp 17005 17010
imp 17011 89
imp 17012 89
all 17013
imp 17014 89
s 16397
* 650 241
+ 17017 17
* 17016 17018
+ 241 17019
= 17020 685
imp 17021 89
all 17022
imp 17023 89
imp 17024 89
imp 683 17025
imp 17026 89
* 15727 112
s 17028
* 15726 344
+ 17030 127
* 17029 17031
+ 344 17032
= 17033 742
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
imp 740 17038
imp 17039 89
imp 749 17040
imp 734 17041
all 17042
all 17043
imp 17044 89
imp 17027 17045
imp 17046 89
s 543
* 265 127
+ 17049 5
* 17048 17050
+ 127 17051
spec 17013 17052 2385
= 25 650
imp 17054 89
all 17055
imp 17056 89
imp 121 3573
spec 175 5 2385
spec 17058 265 17059
= 128 650
imp 17061 89
all 17062
imp 17063 89
imp 2827 121
imp 3090 17065
spec 2651 112 2652
spec 17066 265 17067
mp 2786 17068 2385
+ 14271 1
= 17070 650
imp 17071 89
all 17072
imp 17073 89
= 128 14271
imp 17075 89
all 17076
imp 17077 89
* 51 241
= 2721 17079
imp 17080 89
all 17081
imp 17082 89
+ 17079 1
= 17084 5
imp 17085 89
all 17086
imp 17087 89
imp 17088 2827
imp 17083 17089
spec 3171 9883 3172
spec 17090 265 17091
= 112 9883
imp 7742 2827
spec 110 112 2385
spec 17094 9883 17095
= 1 14271
spec 56 112 2385
refl 9883
law 17099
subst 17097 9883 112 17098 17100
mp 17093 17096 17101
mp 17078 17092 17102
= 17084 786
imp 17104 89
all 17105
imp 17106 89
imp 2827 17107
imp 8595 17108
= 231 303
imp 17110 89
all 17111
imp 17112 89
+ 2562 1
= 17114 1376
imp 17115 89
all 17116
imp 17117 89
imp 108 17118
imp 17113 17119
all 17120
= 17114 148
imp 17122 89
all 17123
imp 17124 89
imp 108 17125
imp 716 17126
all 17127
all 17128
spec 157 51 2385
spec 17129 168 17130
spec 17121 112 17131
spec 17109 112 17132
mp 8591 17133 8604
mp 3453 17134 3586
mp 17074 17103 17135
mp 17064 17069 17136
mp 17057 17060 17137
mp 683 2385 17138
* 1 17050
+ 17140 127
* 17141 266
+ 17142 5
= 17052 17143
spec 17022 17141 2385
s 693
* 17146 17018
+ 241 17147
* 1 17018
+ 17149 241
* 17150 651
+ 17151 17
= 17148 17152
s 16259
* 15695 382
+ 17155 5
* 17154 17156
+ 382 17157
* 1 17156
+ 17159 382
* 17160 15696
+ 17161 5
= 17158 17162
all 17163
s 16282
* 15726 17
+ 17166 5
* 17165 17167
+ 17 17168
* 1 17167
+ 17170 17
* 17171 15727
+ 17172 5
= 17169 17173
all 17174
all 17175
spec 678 265 2385
spec 17176 127 17177
spec 17164 5 17178
spec 17153 1 17179
mp 17144 17145 17180
intro 17181
mp 17024 17139 17182
intro 17183
mp 17027 2385 17184
= 16337 17032
imp 17186 89
all 17187
imp 17188 89
* 14909 1
= 17190 5
imp 17191 89
all 17192
imp 17193 89
+ 305 5
= 17195 14946
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
imp 14945 17200
imp 17201 89
imp 17194 17202
imp 14953 17203
+ 17155 112
* 16966 17205
= 169 14955
imp 17207 89
all 17208
imp 17209 89
+ 14960 17
= 334 17211
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
imp 17210 17216
imp 17217 89
* 14955 1
= 17219 5
imp 17220 89
all 17221
imp 17222 89
+ 334 5
= 17224 17211
imp 17225 89
all 17226
imp 17227 89
imp 17228 89
imp 17210 17229
imp 17230 89
imp 17223 17231
imp 17218 17232
all 17233
= 169 15484
imp 17235 89
all 17236
imp 17237 89
+ 15489 17
= 260 17239
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
imp 17238 17244
imp 17245 89
* 15484 1
= 17247 5
imp 17248 89
all 17249
imp 17250 89
+ 260 5
= 17252 17239
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
imp 17238 17257
imp 17258 89
imp 17251 17259
imp 17246 17260
all 17261
all 17262
= 1035 685
imp 17264 89
all 17265
imp 17266 89
imp 17267 89
imp 683 17268
imp 17269 89
+ 1035 5
= 17271 685
imp 17272 89
all 17273
imp 17274 89
imp 17275 89
imp 683 17276
imp 17277 89
imp 697 17278
imp 17270 17279
all 17280
all 17281
all 17282
spec 711 382 2385
spec 17283 241 17284
spec 17263 5 17285
spec 17234 1 17286
spec 17204 17206 17287
mp 749 17288 2385
= 16337 17029
imp 17290 89
all 17291
imp 17292 89
* 383 344
s 17294
* 17295 127
s 17296
= 17190 17297
imp 17298 89
all 17299
imp 17300 89
* 17297 5
= 17190 17302
imp 17303 89
all 17304
imp 17305 89
imp 17301 17306
= 17219 17
imp 17308 89
all 17309
imp 17310 89
= 17219 69
imp 17312 89
all 17313
imp 17314 89
imp 17311 17315
all 17316
spec 491 16963 2385
spec 17317 16966 17318
spec 17307 17205 17319
= 7 382
imp 17321 89
all 17322
imp 17323 89
* 6 344
s 17325
* 17326 1
= 17327 17297
imp 17328 89
all 17329
imp 17330 89
imp 17324 17331
spec 17332 5 2385
mp 734 17333 2385
mp 17293 17320 17334
mp 17189 17289 17335
intro 17336
intro 17337
gen 17338
gen 17339
mp 17044 17185 17340
intro 17341
mp 17047 17053 17342
intro 17343
mp 17015 2385 17344
intro 17345
gen 17346
mp 16974 16997 17347
intro 17348
dne 17349
intro 17350
intro 17351
intro 17352
gen 17353
gen 17354
gen 17355
gen 17356
mp 773 16961 17357
intro 17358
mp 683 2385 2385
intro 17360
intro 17361
mp 691 2385 17362
intro 17363
dne 17364
mp 683 2385 17365
mp 689 2385 2385
intro 17367
intro 17368
mp 691 2385 17369
intro 17370
dne 17371
+ 382 17
= 17373 16998
imp 17374 89
all 17375
imp 17376 89
= 16259 17
imp 17378 89
all 17379
+ 15732 127
= 1467 17381
imp 17382 89
all 17383
imp 17384 89
* 8 15696
+ 17386 112
= 17373 17387
spec 17383 8 2385
* 18 15727
+ 17390 127
= 3446 17391
* 5 15696
+ 17393 112
subst 12359 382 17394 2385 12468
* 17 15727
+ 17396 127
+ 17397 1
= 17398 17391
* 15727 5
= 1 17400
refl 16259
law 17402
subst 17401 16259 17 2385 17403
subst 3594 17 16259 17404 4433
+ 17397 17400
= 17406 1
* 1 10517
+ 7767 112
+ 10518 17409
+ 5 17410
+ 11046 17411
+ 17408 17412
+ 1 17413
= 1 17391
= 17391 1
+ 10518 7767
+ 5 17417
+ 11046 17418
+ 17408 17419
+ 1 17420
+ 17421 112
+ 10538 7769
+ 17 17423
+ 8420 17424
+ 11749 17425
+ 5 17426
+ 17427 127
= 17428 1
+ 17420 112
+ 1 17430
+ 17426 127
+ 5 17432
= 17433 8
= 17432 1
+ 17419 112
+ 17408 17436
+ 17425 127
+ 11749 17438
+ 11749 1
= 17439 17440
= 17438 1
+ 17418 112
+ 11046 17443
+ 17424 127
+ 8420 17445
+ 8420 1
= 17446 17447
= 17445 1
+ 17417 112
+ 5 17450
+ 17423 127
+ 17 17452
= 17453 25
+ 17423 1
+ 7769 1
+ 10538 17456
= 17455 17457
+ 10675 5
+ 17459 1
+ 10675 8
= 17460 17461
all 17462
spec 23 10518 2385
spec 17463 7767 17464
spec 17458 112 17465
refl 17451
law 17467
subst 17454 17450 17410 17466 17468
+ 17424 1
+ 17 17455
= 17470 17471
+ 112 8
= 159 17473
all 17474
spec 23 5 2385
spec 17475 17417 17476
spec 17472 112 17477
subst 17449 17451 17411 17469 17478
refl 17444
law 17480
subst 17448 17443 17411 17479 17481
+ 17425 1
+ 8420 17470
= 17483 17484
+ 8422 5
+ 17486 1
+ 8422 8
= 17487 17488
all 17489
spec 23 11046 2385
spec 17490 17418 17491
spec 17485 112 17492
subst 17442 17444 17412 17482 17493
refl 17437
law 17495
subst 17441 17436 17412 17494 17496
+ 17426 1
+ 11749 17483
= 17498 17499
+ 11756 5
+ 17501 1
+ 11756 8
= 17502 17503
all 17504
spec 23 17408 2385
spec 17505 17419 17506
spec 17500 112 17507
subst 17435 17437 17413 17497 17508
refl 17431
law 17510
subst 17434 17430 17413 17509 17511
+ 17427 1
+ 5 17498
= 17513 17514
spec 23 1 2385
spec 22 17420 17516
spec 17515 112 17517
subst 17429 17431 17414 17512 17518
= 17391 3375
= 17390 1
+ 10517 241
+ 51 17522
* 13 17523
+ 5 17
+ 10509 382
+ 51 17526
* 17525 17527
= 17528 1
+ 17408 11046
+ 1 17530
+ 17531 17418
+ 11749 8420
+ 5 17533
+ 17534 17424
= 17535 1
+ 17530 17418
+ 1 17537
+ 17533 17424
+ 5 17539
= 17540 8
+ 17533 1
+ 11749 17447
= 17542 17543
spec 17505 11046 17506
spec 17544 17418 17545
refl 17538
law 17547
subst 17541 17537 17420 17546 17548
+ 17534 1
+ 5 17542
= 17550 17551
spec 22 17530 17516
spec 17552 17418 17553
subst 17536 17538 17421 17549 17554
* 1 17523
* 5 17523
+ 17556 17557
* 5 17527
* 17 17527
+ 17559 17560
= 17561 1
+ 17531 17557
+ 17534 17560
= 17564 17550
= 17560 1
* 5 17522
+ 7661 17567
* 17 51
* 17 17526
+ 17569 17570
= 17571 1
+ 5 17567
+ 17 17570
= 17574 25
+ 10509 1
* 17 17576
+ 10538 70
= 17577 17578
spec 11697 10517 11698
spec 17579 241 17580
refl 17573
law 17582
subst 17575 17567 17417 17581 17583
+ 1 17570
= 17571 17585
spec 53 5 2385
refl 17568
law 17588
subst 17586 7661 5 17587 17589
subst 17572 17573 17418 17584 17590
* 17 231
+ 17569 70
= 17592 17593
spec 11697 51 11698
spec 17594 17522 17595
subst 17566 17568 17418 17591 17596
refl 17563
law 17598
subst 17565 17557 17418 17597 17599
+ 1 17560
= 17561 17601
= 17559 1
* 1 17522
+ 52 17604
* 5 17526
+ 7661 17606
= 17607 1
+ 1 17604
+ 5 17606
= 17610 8
* 5 17576
+ 11749 59
= 17612 17613
spec 74 1 2385
spec 73 10517 17615
spec 17614 241 17616
refl 17609
law 17618
subst 17611 17604 17530 17617 17619
+ 1 17606
= 17607 17621
refl 17605
law 17623
subst 17622 52 1 7664 17624
subst 17608 17609 17531 17620 17625
* 5 231
+ 7661 59
= 17627 17628
spec 73 51 17615
spec 17629 17522 17630
subst 17603 17605 17531 17626 17631
refl 17558
law 17633
subst 17602 17556 17531 17632 17634
subst 17562 17563 17532 17600 17635
* 17525 1
+ 59 70
= 17637 17638
spec 80 1 2385
spec 79 5 17640
spec 17639 17523 17641
subst 17529 17558 17532 17636 17642
subst 17529 17532 17421 17555 17643
* 13 15696
* 17525 15727
= 17646 17637
= 15727 1
+ 17522 51
+ 17526 51
= 17650 1
+ 10517 9654
+ 10509 231
+ 51 17576
= 17653 17654
+ 10540 8
+ 10540 1
+ 5 17657
= 17656 17658
all 17659
spec 34 10517 2385
spec 17660 51 17661
spec 17655 241 17662
+ 10517 9683
+ 10509 9550
= 17665 17576
refl 17664
law 17667
subst 17666 9683 9654 9686 17668
+ 17526 1
+ 10509 1104
= 17670 17671
+ 10540 5
+ 17673 1
= 17674 17656
all 17675
spec 23 10517 2385
spec 17676 241 17677
spec 17672 51 17678
subst 17651 17664 17652 17669 17679
subst 17651 17652 17523 17663 17680
s 17522
= 1 17650
+ 17522 0
s 17684
+ 17526 0
s 17686
= 17687 193
add0 17522
law 17689
refl 17685
law 17691
subst 17688 17684 17522 17690 17692
addS 17522 0
law 17694
subst 17651 17685 17682 17693 17695
refl 17649
law 17697
subst 17683 17649 17682 17696 17698
= 15727 193
= 15726 1
+ 51 127
* 17702 241
* 9654 382
= 17704 1
+ 241 10517
spec 9684 10517 9685
+ 17079 10517
* 51 382
+ 17709 10509
+ 1 10509
= 17710 17711
spec 56 241 2385
refl 17708
law 17714
subst 17712 17079 241 17713 17715
= 11704 11706
spec 2584 127 2585
spec 17717 241 17718
subst 17705 17708 17706 17716 17719
subst 17705 17706 17522 17707 17720
= 15726 7760
= 303 1
spec 12158 51 12159
= 1 9683
= 9683 1
= 9690 193
add0 127
law 17728
refl 3385
law 17730
subst 17727 3384 127 17729 17731
addS 127 0
law 17733
subst 17726 3385 342 17732 17734
refl 3379
law 17736
subst 17725 3379 342 17735 17737
subst 17723 3379 17702 17724 17738
refl 15695
law 17740
subst 17722 342 17702 17739 17741
subst 17701 17703 17522 17721 17742
refl 15696
law 17744
subst 17700 15695 17522 17743 17745
subst 17648 17682 17649 17699 17746
subst 17648 17649 17523 17681 17747
refl 17645
law 17749
subst 17647 15696 17523 17748 17750
= 17390 15732
spec 2442 1 2443
refl 17386
law 17754
subst 17752 8 13 17753 17755
subst 17521 17645 17524 17751 17756
subst 17521 17524 17421 17644 17757
refl 17387
law 17759
subst 17520 17386 17421 17758 17760
subst 17416 17422 17414 17519 17761
subst 17415 17387 17414 17762 17760
+ 17411 17531
+ 7769 127
+ 10538 17765
+ 17 17766
+ 17767 17534
= 17768 1
+ 11046 17410
+ 17408 17770
+ 1 17771
+ 5 17772
+ 8420 17766
+ 11749 17774
+ 5 17775
+ 17 17776
= 17777 1
+ 5 17771
+ 1 17779
+ 17 17775
+ 5 17781
= 17782 8
= 17781 1
+ 5 17770
+ 17408 17785
+ 17 17774
+ 11749 17787
= 17788 17440
+ 17 17447
+ 8420 25
= 17790 17791
+ 5 113
= 17473 17793
all 17794
spec 34 5 2385
spec 17795 11046 17796
spec 17792 17410 17797
refl 17786
law 17799
subst 17789 17785 17412 17798 17800
+ 17 17440
+ 11749 25
= 17802 17803
spec 17795 17408 17796
spec 17804 17770 17805
subst 17784 17786 17413 17801 17806
refl 17780
law 17808
subst 17783 17779 17413 17807 17809
spec 17795 1 17796
spec 32 17771 17811
subst 17778 17780 17414 17810 17812
+ 17410 17531
+ 5 17814
+ 17766 17534
+ 17 17816
= 17817 25
= 17816 1
+ 11046 17409
+ 17408 17820
+ 1 17821
+ 10518 17822
+ 8420 17765
+ 11749 17824
+ 5 17825
+ 10538 17826
= 17827 1
+ 10518 17821
+ 1 17829
+ 10538 17825
+ 5 17831
= 17832 8
= 17831 1
+ 10518 17820
+ 17408 17835
+ 10538 17824
+ 11749 17837
= 17838 17440
+ 10538 17447
+ 10538 1
+ 8420 17841
= 17840 17842
+ 10675 1
+ 5 17844
= 17461 17845
all 17846
spec 34 10518 2385
spec 17847 11046 17848
spec 17843 17409 17849
refl 17836
law 17851
subst 17839 17835 17770 17850 17852
+ 10538 17440
+ 11749 17841
= 17854 17855
spec 17847 17408 17848
spec 17856 17820 17857
subst 17834 17836 17771 17853 17858
refl 17830
law 17860
subst 17833 17829 17771 17859 17861
+ 10538 8
+ 5 17841
= 17863 17864
spec 17847 1 17848
spec 17865 17821 17866
subst 17828 17830 17772 17862 17867
+ 17409 17531
+ 10518 17869
+ 17765 17534
+ 10538 17871
= 17872 17841
= 17871 1
+ 11046 112
+ 17408 17875
+ 1 17876
+ 7767 17877
+ 8420 127
+ 11749 17879
+ 5 17880
+ 7769 17881
= 17882 1
+ 7767 17876
+ 1 17884
+ 7769 17880
+ 5 17886
= 17887 8
= 17886 1
+ 7767 17875
+ 17408 17890
+ 7769 17879
+ 11749 17892
= 17893 17440
+ 7769 17447
+ 8420 17456
= 17895 17896
+ 9968 8
+ 5 9984
= 17898 17899
all 17900
spec 34 7767 2385
spec 17901 11046 17902
spec 17897 112 17903
refl 17891
law 17905
subst 17894 17890 17820 17904 17906
+ 7769 17440
+ 11749 17456
= 17908 17909
spec 17901 17408 17902
spec 17910 17875 17911
subst 17889 17891 17821 17907 17912
refl 17885
law 17914
subst 17888 17884 17821 17913 17915
+ 7769 8
+ 5 17456
= 17917 17918
spec 17901 1 17902
spec 17919 17876 17920
subst 17883 17885 17822 17916 17921
+ 112 17531
+ 7767 17923
+ 127 17534
+ 7769 17925
= 17926 17456
= 17925 1
+ 112 17530
+ 1 17929
+ 127 17533
+ 5 17931
= 17932 8
= 17931 1
+ 112 11046
+ 17408 17935
+ 127 8420
+ 11749 17937
= 17938 17440
spec 3376 11046 3377
refl 17936
law 17941
subst 17939 17935 17875 17940 17942
+ 127 17440
+ 11749 128
= 17944 17945
+ 241 8
+ 5 2721
= 17947 17948
all 17949
spec 34 112 2385
spec 17950 17408 17951
spec 17946 11046 17952
subst 17934 17936 17876 17943 17953
refl 17930
law 17955
subst 17933 17929 17876 17954 17956
+ 5 128
= 10011 17958
spec 17950 1 17951
spec 17959 17530 17960
subst 17928 17930 17877 17957 17961
refl 17924
law 17963
subst 17927 17923 17877 17962 17964
+ 17765 1
+ 7769 128
= 17966 17967
+ 9968 5
+ 17969 1
= 17970 17898
all 17971
spec 23 7767 2385
spec 17972 112 17973
spec 17968 17531 17974
subst 17874 17924 17878 17965 17975
subst 17874 17878 17822 17922 17976
refl 17870
law 17978
subst 17873 17869 17822 17977 17979
+ 17766 1
+ 10538 17966
= 17981 17982
spec 17463 17409 17464
spec 17983 17531 17984
subst 17819 17870 17823 17980 17985
subst 17819 17823 17772 17868 17986
refl 17815
law 17988
subst 17818 17814 17772 17987 17989
+ 17767 1
+ 17 17981
= 17991 17992
spec 17475 17410 17476
spec 17993 17531 17994
subst 17769 17815 17773 17990 17995
subst 17769 17773 17414 17813 17996
+ 17411 16259
+ 17767 17400
= 17999 17991
= 17400 1
* 17523 1
* 17527 5
= 18003 1
* 17522 1
+ 55 18005
* 17526 5
+ 245 18007
= 18008 1
+ 1 18005
+ 5 18007
= 18011 8
= 18007 1
* 10517 1
+ 18014 11054
* 10509 5
+ 18016 8428
= 18017 1
+ 17408 11054
+ 11749 8428
= 18020 17440
refl 18019
law 18022
subst 18021 11054 11046 11059 18023
= 18017 11713
= 18016 1
* 127 11046
* 241 8420
= 18028 1
* 11095 241
* 7767 1
* 5 11054
= 18031 18032
spec 85 127 11051
spec 18033 241 18034
* 11017 241
* 7780 382
= 18037 7760
= 11054 11046
spec 66 127 2385
spec 18039 1 18040
refl 18036
law 18042
subst 18038 11017 11095 18041 18043
= 1 18037
spec 11428 1 11429
spec 11001 241 18046
subst 18045 18036 18027 18047 18043
subst 18029 18036 18030 18044 18048
subst 18029 18030 17408 18035 18049
* 127 11054
* 241 8428
= 18052 11054
refl 18051
law 18054
subst 18053 11054 11046 11059 18055
spec 11923 1 11924
subst 18026 18051 18027 18056 18057
subst 18026 18027 17408 18050 18058
refl 18015
law 18060
subst 18025 18014 17408 18059 18061
subst 18018 18019 17530 18024 18062
* 17526 1
+ 11921 7734
= 18064 18065
* 17673 1
+ 11947 59
= 18067 18068
all 18069
spec 80 10517 2385
spec 18070 241 18071
spec 18066 1 18072
subst 18013 18015 17530 18063 18073
refl 18010
law 18075
subst 18012 18005 17530 18074 18076
+ 1 18007
= 18008 18078
refl 18006
law 18080
subst 18079 55 1 11715 18081
subst 18009 18010 17531 18077 18082
* 17527 1
+ 55 18064
= 18084 18085
spec 2584 17522 2585
spec 18086 1 18087
subst 18004 18006 17531 18083 18088
= 17400 64
subst 18090 15696 17523 17748 17403
subst 18001 18002 17531 18089 18091
refl 17998
law 18093
subst 18000 16259 17531 18092 18094
+ 1 17400
= 17406 18096
= 17397 1
= 17397 3375
= 17396 1
= 17396 70
refl 17393
law 18102
subst 18101 15696 17523 17748 18103
subst 18100 17557 17418 17597 18104
refl 17394
law 18106
subst 18099 17393 17418 18105 18107
subst 18098 17443 17411 17479 18108
+ 17394 16259
refl 18110
law 18111
subst 18097 17394 17411 18109 18112
subst 17407 17998 17764 18095 18113
subst 17407 17764 17414 17997 18114
subst 17407 17414 17387 17763 18115
subst 17399 16259 17 17405 18116
subst 17392 17394 382 17395 18117
mp 17388 17389 18118
intro 18119
mp 17385 2385 18120
intro 18121
gen 18122
mp 17380 2385 18123
intro 18124
dne 18125
mp 17377 2385 18126
intro 18127
gen 18128
mp 688 17372 18129
intro 18130
dne 18131
mp 702 17366 18132
intro 18133
intro 18134
intro 18135
gen 18136
gen 18137
gen 18138
gen 18139
gen 18140
mp 712 17359 18141
intro 18142
+ 12352 17
* 883 18144
+ 112 18145
= 18146 1
* 1 7752
* 112 112
* 17 18149
* 1 18150
+ 17 7752
+ 5 18152
+ 18151 18153
+ 18148 18154
+ 10505 18155
+ 64 18156
* 5 18144
+ 18158 112
* 18159 342
+ 18160 17
= 1 18161
= 18161 1
+ 18151 18152
+ 18148 18164
+ 10505 18165
+ 64 18166
+ 18167 5
* 112 127
* 5 18169
* 127 127
* 112 18171
* 5 18172
+ 112 18169
+ 18173 18174
+ 18170 18175
+ 10551 18176
+ 7750 18177
+ 18178 17
= 18179 1
+ 18166 5
+ 64 18181
+ 18177 17
+ 7750 18183
= 18184 11270
= 18183 1
+ 18165 5
+ 10505 18187
+ 18176 17
+ 10551 18189
= 18190 10580
= 18189 1
+ 18164 5
+ 18148 18193
+ 18175 17
+ 18170 18195
+ 18170 1
= 18196 18197
= 18195 1
+ 18152 5
+ 18151 18200
+ 18174 17
+ 18173 18202
+ 18173 1
= 18203 18204
= 18202 1
+ 5 7752
+ 17 18207
+ 112 25
+ 17 113
= 18209 18210
all 17959
spec 34 17 2385
spec 18212 5 18213
spec 18211 7752 18214
+ 17 11248
+ 18169 17
+ 112 18217
= 18218 113
+ 18169 1
+ 1 18169
= 18220 18221
spec 15 7752 2385
spec 18222 5 18223
refl 18216
law 18225
subst 18219 11248 18207 18224 18226
+ 18174 1
+ 112 18220
= 18228 18229
spec 10013 7752 10014
spec 18230 5 18231
subst 18206 18216 18208 18227 18232
subst 18206 18208 18153 18215 18233
refl 18201
law 18235
subst 18205 18200 18153 18234 18236
+ 18175 1
+ 18173 18228
= 18238 18239
* 241 241
* 127 18241
* 17 18242
+ 18243 5
+ 18244 1
+ 18243 8
= 18245 18246
all 18247
spec 23 18151 2385
spec 18248 18152 18249
spec 18240 5 18250
subst 18199 18201 18154 18237 18251
refl 18194
law 18253
subst 18198 18193 18154 18252 18254
+ 18176 1
+ 18170 18238
= 18256 18257
* 17 10517
+ 18259 5
+ 18260 1
+ 18259 8
= 18261 18262
all 18263
spec 23 18148 2385
spec 18264 18164 18265
spec 18258 5 18266
subst 18192 18194 18155 18255 18267
refl 18188
law 18269
subst 18191 18187 18155 18268 18270
+ 18177 1
+ 10551 18256
= 18272 18273
spec 10956 18165 10957
spec 18274 5 18275
subst 18186 18188 18156 18271 18276
refl 18182
law 18278
subst 18185 18181 18156 18277 18279
+ 18178 1
+ 7750 18272
= 18281 18282
spec 12178 18166 12179
spec 18283 5 18284
subst 18180 18182 18157 18280 18285
= 18161 42
= 18160 1
+ 18148 17
+ 64 18289
* 18290 3371
+ 18170 112
+ 7750 18292
* 18293 17702
= 18294 1
+ 64 10505
+ 18296 18165
+ 7750 10551
+ 18298 1
+ 7750 10580
= 18299 18300
spec 12178 10505 12179
spec 18301 18165 18302
* 64 3371
* 18289 3371
+ 18304 18305
* 7750 17702
* 18292 17702
+ 18307 18308
= 18309 1
+ 18296 18305
+ 18298 18308
= 18312 18299
= 18308 1
+ 18148 18151
+ 18315 18152
+ 18170 18173
+ 18317 1
+ 18170 18204
= 18318 18319
spec 18264 18151 18265
spec 18320 18152 18321
* 18148 3371
* 17 3371
+ 18323 18324
* 18170 17702
* 112 17702
+ 18326 18327
= 18328 1
+ 18315 18324
+ 18317 18327
= 18331 18318
= 18327 1
+ 17569 7752
* 112 51
+ 18335 18169
= 18336 18221
spec 53 17 2385
refl 18334
law 18339
subst 18337 17569 17 18338 18340
* 112 231
+ 18335 480
= 18342 18343
* 127 8
* 127 5
+ 18346 11017
= 18345 18347
all 18348
spec 74 17 2385
spec 18349 51 18350
spec 18344 112 18351
subst 18333 18334 18152 18341 18352
refl 18330
law 18354
subst 18332 18324 18152 18353 18355
+ 1 18327
= 18328 18357
= 18326 1
* 18148 51
* 18148 112
+ 18360 18361
* 18170 51
* 18170 127
+ 18363 18364
= 18365 1
+ 18148 18361
+ 18170 18364
= 18368 18197
= 18364 1
* 7752 112
* 1 18371
* 18169 127
* 5 18373
= 18374 59
* 18169 1
* 112 11017
= 18376 18377
* 18346 1
* 127 59
= 18379 18380
all 18381
spec 86 17 2385
spec 18382 112 18383
spec 18378 112 18384
refl 18372
law 18386
subst 18375 18371 18150 18385 18387
* 18170 1
* 5 18376
= 18389 18390
spec 85 7752 11051
spec 18391 112 18392
subst 18370 18372 18151 18388 18393
refl 18367
law 18395
subst 18369 18361 18151 18394 18396
+ 1 18364
= 18365 18398
spec 53 18148 2385
refl 18362
law 18401
subst 18399 18360 18148 18400 18402
subst 18366 18367 18315 18397 18403
* 18170 231
+ 18363 18389
= 18405 18406
* 18259 8
* 18259 5
* 18259 1
+ 18409 18410
= 18408 18411
all 18412
spec 74 18148 2385
spec 18413 51 18414
spec 18407 112 18415
subst 18359 18362 18315 18404 18416
refl 18325
law 18418
subst 18358 18323 18315 18417 18419
subst 18329 18330 18316 18356 18420
* 18292 1
+ 18389 480
= 18422 18423
* 18260 1
+ 18410 59
= 18425 18426
all 18427
spec 80 18148 2385
spec 18428 17 18429
spec 18424 3371 18430
subst 18314 18325 18316 18421 18431
subst 18314 18316 18165 18322 18432
refl 18311
law 18434
subst 18313 18305 18165 18433 18435
+ 1 18308
= 18309 18437
= 18307 1
* 64 51
+ 18440 11195
* 7750 51
+ 18442 11198
= 18443 1
+ 64 11195
+ 7750 11198
= 18446 11270
refl 18445
law 18448
subst 18447 11195 10505 11240 18449
+ 1 11198
= 18443 18451
spec 53 64 2385
refl 18441
law 18454
subst 18452 18440 64 18453 18455
subst 18444 18445 18296 18450 18456
* 7750 231
+ 18442 11236
= 18458 18459
spec 12138 51 12139
spec 18460 112 18461
subst 18439 18441 18296 18457 18462
refl 18306
law 18464
subst 18438 18304 18296 18463 18465
subst 18310 18311 18297 18436 18466
* 18293 1
+ 11236 18422
= 18468 18469
spec 11252 18289 11253
spec 18470 3371 18471
subst 18295 18306 18297 18467 18472
subst 18295 18297 18167 18303 18473
* 18290 380
* 18293 342
= 18476 18468
refl 18475
law 18478
subst 18477 380 3371 3406 18479
* 1 342
= 18160 18481
= 18159 1
+ 64 18148
+ 18484 17
+ 7750 18170
+ 18486 1
+ 7750 18197
= 18487 18488
spec 12178 18148 12179
spec 18489 17 18490
= 18159 3446
= 18158 1
* 1 18207
* 5 25
+ 7750 59
= 18495 18496
spec 73 5 17615
spec 18497 7752 18498
= 18158 59
= 18144 1
= 18144 42
= 11017 11095
spec 66 112 2385
spec 18503 17 18504
refl 668
law 18506
subst 18502 572 7752 18505 18507
subst 18501 11248 18207 18224 18508
refl 671
law 18510
subst 18500 668 18207 18509 18511
subst 18493 18494 18484 18499 18512
refl 672
law 18514
subst 18492 671 18484 18513 18515
subst 18483 18485 18290 18491 18516
refl 673
law 18518
subst 18482 672 18290 18517 18519
subst 18288 18475 18291 18480 18520
subst 18288 18291 18167 18474 18521
refl 674
law 18523
subst 18287 673 18167 18522 18524
subst 18163 18168 18157 18286 18525
subst 18162 674 18157 18526 18524
+ 18151 18207
+ 18148 18528
+ 10505 18529
+ 64 18530
+ 17 18531
+ 17 18169
+ 18173 18533
+ 18170 18534
+ 10551 18535
+ 7750 18536
+ 112 18537
= 18538 1
+ 17 18530
+ 64 18540
+ 112 18536
+ 7750 18542
= 18543 11270
= 18542 1
+ 17 18529
+ 10505 18546
+ 112 18535
+ 10551 18548
= 18549 10580
= 18548 1
+ 17 18528
+ 18148 18552
+ 112 18534
+ 18170 18554
= 18555 18197
= 18554 1
+ 18151 18208
+ 112 18533
+ 18173 18559
= 18560 18204
refl 18558
law 18562
subst 18561 18208 18153 18215 18563
+ 112 18204
+ 18173 113
= 18565 18566
spec 18212 18151 18213
spec 18567 18207 18568
subst 18557 18558 18154 18564 18569
refl 18553
law 18571
subst 18556 18552 18154 18570 18572
+ 112 18197
+ 18170 113
= 18574 18575
spec 18212 18148 18213
spec 18576 18528 18577
subst 18551 18553 18155 18573 18578
refl 18547
law 18580
subst 18550 18546 18155 18579 18581
+ 112 10580
+ 10551 113
= 18583 18584
spec 18212 10505 18213
spec 18585 18529 18586
subst 18545 18547 18156 18582 18587
refl 18541
law 18589
subst 18544 18540 18156 18588 18590
+ 112 11270
+ 7750 113
= 18592 18593
spec 18212 64 18213
spec 18594 18530 18595
subst 18539 18541 18157 18591 18596
= 18146 113
= 18145 1
+ 1 7784
+ 51 18600
* 18601 18207
+ 5 10515
+ 51 18603
* 18604 18533
= 18605 1
+ 10505 18315
+ 64 18607
+ 18207 18608
+ 10551 18317
+ 7750 18610
+ 18533 18611
= 18612 1
+ 18151 7752
+ 18148 18614
+ 10505 18615
+ 64 18616
+ 5 18617
+ 18173 18169
+ 18170 18619
+ 10551 18620
+ 7750 18621
+ 17 18622
= 18623 1
+ 5 18616
+ 64 18625
+ 17 18621
+ 7750 18627
= 18628 11270
= 18627 1
+ 5 18615
+ 10505 18631
+ 17 18620
+ 10551 18633
= 18634 10580
= 18633 1
+ 5 18614
+ 18148 18637
+ 17 18619
+ 18170 18639
= 18640 18197
+ 17 18204
+ 18173 25
= 18642 18643
spec 17795 18151 17796
spec 18644 7752 18645
refl 18638
law 18647
subst 18641 18637 18528 18646 18648
+ 17 18197
+ 18170 25
= 18650 18651
spec 17795 18148 17796
spec 18652 18614 18653
subst 18636 18638 18529 18649 18654
refl 18632
law 18656
subst 18635 18631 18529 18655 18657
+ 17 10580
+ 10551 25
= 18659 18660
spec 17795 10505 17796
spec 18661 18615 18662
subst 18630 18632 18530 18658 18663
refl 18626
law 18665
subst 18629 18625 18530 18664 18666
+ 17 11270
+ 7750 25
= 18668 18669
spec 17795 64 17796
spec 18670 18616 18671
subst 18624 18626 18531 18667 18672
+ 7752 18608
+ 5 18674
+ 18169 18611
+ 17 18676
= 18677 25
= 18676 1
+ 7752 18607
+ 64 18680
+ 18169 18610
+ 7750 18682
= 18683 11270
= 18682 1
+ 7752 18315
+ 10505 18686
+ 18169 18317
+ 10551 18688
= 18689 10580
= 18688 1
+ 7752 18151
+ 18148 18692
+ 18169 18173
+ 18170 18694
= 18695 18197
spec 18222 18151 18223
refl 18693
law 18698
subst 18696 18692 18614 18697 18699
+ 18169 18197
+ 18170 18220
= 18701 18702
+ 10517 8
+ 10517 1
+ 5 18705
= 18704 18706
all 18707
spec 34 7752 2385
spec 18708 18148 18709
spec 18703 18151 18710
subst 18691 18693 18615 18700 18711
refl 18687
law 18713
subst 18690 18686 18615 18712 18714
+ 18169 10580
+ 10551 18220
= 18716 18717
spec 18708 10505 18709
spec 18718 18315 18719
subst 18685 18687 18616 18715 18720
refl 18681
law 18722
subst 18684 18680 18616 18721 18723
+ 18169 11270
+ 7750 18220
= 18725 18726
spec 18708 64 18709
spec 18727 18607 18728
subst 18679 18681 18617 18724 18729
refl 18675
law 18731
subst 18678 18674 18617 18730 18732
+ 18533 1
+ 17 18220
= 18734 18735
spec 17475 7752 17476
spec 18736 18608 18737
subst 18613 18675 18618 18733 18738
subst 18613 18618 18531 18673 18739
* 51 18207
* 18600 18207
+ 18741 18742
* 51 18533
* 18603 18533
+ 18744 18745
= 18746 1
+ 18207 18742
+ 18533 18745
= 18749 18734
= 18745 1
+ 10505 18151
+ 18484 18752
+ 10551 18173
+ 18486 18754
= 18755 1
+ 18148 18752
+ 64 18757
+ 18170 18754
+ 7750 18759
= 18760 11270
+ 18170 10580
+ 10551 18197
= 18762 18763
+ 18259 1
+ 5 18765
= 18262 18766
all 18767
spec 34 18148 2385
spec 18768 10505 18769
spec 18764 18151 18770
refl 18758
law 18772
subst 18761 18757 18607 18771 18773
spec 18489 18752 18490
subst 18756 18758 18608 18774 18775
* 7784 18207
+ 18494 18777
* 5 18533
* 10515 18533
+ 18779 18780
= 18781 1
+ 18484 18777
+ 18486 18780
= 18784 18487
= 18780 1
* 7784 5
* 7784 7752
+ 18787 18788
* 10515 17
* 10515 18169
+ 18790 18791
= 18792 1
+ 10505 18788
+ 10551 18791
= 18795 10580
= 18791 1
* 112 7752
* 1 18798
* 127 18169
* 5 18800
= 18801 59
= 18800 1
* 572 112
* 12352 127
= 18805 11095
refl 18804
law 18807
subst 18806 572 7752 18505 18808
= 1 18805
* 12352 1
* 127 480
= 18811 18812
spec 11002 17 11003
spec 18813 112 18814
subst 18810 18804 18798 18815 18808
subst 18803 18804 18371 18809 18816
subst 18803 18371 18150 18385 18817
refl 18799
law 18819
subst 18802 18798 18150 18818 18820
* 10515 1
* 5 11017
= 18822 18823
spec 85 112 11051
spec 18824 7752 18825
subst 18797 18799 18151 18821 18826
refl 18794
law 18828
subst 18796 18788 18151 18827 18829
+ 1 18791
= 18792 18831
= 18790 1
* 1 148
* 5 146
= 18835 59
spec 18503 5 18504
refl 18834
law 18838
subst 18836 148 10504 18837 18839
spec 18824 5 18825
subst 18833 18834 10505 18840 18841
refl 18789
law 18843
subst 18832 18787 10505 18842 18844
subst 18793 18794 18752 18830 18845
* 10515 25
+ 18790 18822
= 18847 18848
* 7745 8
* 7745 5
* 7745 1
+ 18851 18852
= 18850 18853
all 18854
spec 74 7784 2385
spec 18855 5 18856
spec 18849 7752 18857
subst 18786 18789 18752 18846 18858
refl 18783
law 18860
subst 18785 18777 18752 18859 18861
+ 1 18780
= 18781 18863
refl 18778
law 18865
subst 18864 18494 18484 18499 18866
subst 18782 18783 18753 18862 18867
* 18603 1
+ 59 18822
= 18869 18870
spec 79 7784 17640
spec 18871 18207 18872
subst 18751 18778 18753 18868 18873
subst 18751 18753 18608 18776 18874
refl 18748
law 18876
subst 18750 18742 18608 18875 18877
+ 1 18745
= 18746 18879
= 18744 1
* 51 7752
+ 245 18882
* 51 18169
+ 2562 18884
= 18885 1
+ 5 18882
+ 17 18884
= 18888 25
spec 56 7752 2385
refl 18887
law 18891
subst 18889 18882 7752 18890 18892
+ 1 18884
= 18885 18894
refl 18883
law 18896
subst 18895 245 5 2568 18897
subst 18886 18887 18207 18893 18898
* 51 25
+ 2562 55
= 18900 18901
spec 11172 5 11173
spec 18902 7752 18903
subst 18881 18883 18207 18899 18904
refl 18743
law 18906
subst 18880 18741 18207 18905 18907
subst 18747 18748 18609 18878 18908
* 18604 1
+ 55 18869
= 18910 18911
spec 2584 18600 2585
spec 18912 18207 18913
subst 18606 18743 18609 18909 18914
subst 18606 18609 18531 18740 18915
* 18601 668
* 18604 18144
= 18918 18910
refl 18917
law 18920
subst 18919 668 18207 18509 18921
* 1 18144
= 18145 18923
= 883 1
+ 18600 51
+ 18603 51
= 18927 1
+ 51 7784
+ 1 18929
+ 5 231
= 18931 9581
spec 34 1 2385
spec 33 51 18933
spec 18932 7784 18934
+ 7784 51
+ 1 18936
+ 10515 51
+ 5 18938
= 18939 8
+ 10515 1
+ 1 10515
= 18941 18942
spec 15 7784 2385
spec 18943 51 18944
refl 18937
law 18946
subst 18940 18936 18929 18945 18947
+ 18603 1
+ 5 18941
= 18949 18950
spec 22 7784 17516
spec 18951 51 18952
subst 18928 18937 18930 18948 18953
subst 18928 18930 18601 18935 18954
s 18600
= 1 18927
+ 18600 0
s 18958
+ 18603 0
s 18960
= 18961 193
add0 18600
law 18963
refl 18959
law 18965
subst 18962 18958 18600 18964 18966
addS 18600 0
law 18968
subst 18928 18959 18956 18967 18969
refl 18926
law 18971
subst 18957 18926 18956 18970 18972
= 883 193
= 786 1
* 3371 1
* 17702 5
= 18977 1
+ 55 480
+ 245 18346
= 18980 1
+ 1 480
+ 5 18346
= 18983 8
spec 18503 1 18504
refl 18982
law 18986
subst 18984 480 7784 18985 18987
+ 1 18346
= 18980 18989
refl 18979
law 18991
subst 18990 55 1 11715 18992
subst 18981 18982 18600 18988 18993
* 17702 1
+ 55 11017
= 18995 18996
spec 2584 112 2585
spec 18997 1 18998
subst 18978 18979 18600 18994 18999
= 786 64
refl 529
law 19002
subst 19001 380 3371 3406 19003
subst 18975 18976 18600 19000 19004
refl 667
law 19006
subst 18974 529 18600 19005 19007
subst 18925 18956 18926 18973 19008
subst 18925 18926 18601 18955 19009
refl 669
law 19011
subst 18924 667 18601 19010 19012
subst 18599 18917 18602 18922 19013
subst 18599 18602 18531 18916 19014
refl 670
law 19016
subst 18598 669 18531 19015 19017
subst 18147 18532 18157 18597 19018
subst 18147 18157 674 18527 19019
gen 19020
gen 19021
gen 19022
gen 19023
mp 679 18143 19024
intro 19025
imp 646 16970
all 19027
imp 19028 89
all 19029
imp 19030 89
imp 204 19031
all 19032
spec 19032 1 2385
spec 92 1 2385
mp 92 19034 19035
intro 19036
imp 528 16970
all 19038
imp 19039 89
all 19040
imp 19041 89
imp 602 19042
imp 19032 19043
all 19044
imp 1230 657
all 19046
imp 19047 89
all 19048
imp 19049 89
imp 97 19050
ind 19032
* 6 112
s 19053
* 19054 1
* 266 0
s 19056
= 19055 19057
imp 19058 89
all 19059
imp 19060 89
imp 1230 19061
all 19062
spec 19048 0 2385
spec 181 1 2385
imp 97 186
imp 447 19066
imp 108 2414
imp 1731 19068
all 19069
spec 125 193 2385
spec 19070 0 19071
spec 19067 1 19072
mp 1230 19073 2385
mp 97 19074 5958
mp 180 19065 19075
intro 19076
dne 19077
intro 19078
gen 19079
mp 19063 19064 19080
intro 19081
intro 19082
mp 19051 19052 19083
spec 16218 5 16219
mp 102 19085 16221
mp 602 19086 2385
mp 204 2385 19087
* 15727 17
s 19089
= 16980 19090
imp 19091 89
all 19092
imp 19093 89
imp 7215 19094
all 19095
imp 19096 89
all 19097
imp 19098 89
* 607 5
= 19100 17154
imp 19101 89
all 19102
imp 19103 89
imp 19104 89
all 19105
* 736 5
= 19107 17165
imp 19108 89
all 19109
imp 19110 89
imp 19111 89
all 19112
imp 19113 89
imp 7172 19114
imp 3453 19115
imp 15725 19116
imp 2914 19117
imp 15297 15771
imp 235 19119
all 19120
* 902 5
s 17190
= 19122 19123
imp 19124 89
all 19125
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
imp 602 19130
imp 6022 19131
imp 19121 19132
imp 3004 19133
all 19134
= 231 344
imp 19136 89
all 19137
imp 19138 89
= 59 305
imp 19140 89
all 19141
imp 19142 89
imp 587 19143
imp 235 19144
all 19145
* 934 5
* 15029 1
s 19148
= 19147 19149
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
all 19154
imp 19155 89
imp 602 19156
imp 598 19157
imp 19146 19158
imp 19139 19159
all 19160
all 19161
spec 623 112 2385
spec 19162 17 19163
spec 19135 17 19164
spec 19118 5 19165
mp 583 19166 2385
mp 594 19167 2385
spec 92 17 2385
mp 6952 19168 19169
mp 955 19170 2385
= 7 303
imp 19172 89
all 19173
imp 19174 89
* 17295 17
s 19176
= 17327 19177
imp 19178 89
all 19179
imp 19180 89
imp 19175 19181
all 19182
imp 19183 89
all 19184
imp 19185 89
= 7 383
imp 19187 89
all 19188
imp 19189 89
* 15975 1
* 16006 17
s 19192
= 19191 19193
imp 19194 89
all 19195
imp 19196 89
imp 19190 19197
all 19198
imp 19199 89
all 19200
imp 19201 89
* 127 19177
+ 19203 17
* 17295 19204
s 19205
= 17327 19206
imp 19207 89
all 19208
imp 19209 89
imp 19175 19210
all 19211
* 17 17154
+ 19213 1
spec 19200 19214 2385
* 934 1
= 19216 5
imp 19217 89
all 19218
imp 19219 89
s 17400
* 17029 19221
* 112 19221
+ 19223 5
* 15727 19224
s 19225
= 1 19206
* 17295 1
s 19228
* 127 19229
+ 19230 1
* 17295 19231
s 19232
* 17297 19229
= 19233 19234
* 16006 1
s 19236
* 5 19237
+ 19238 1
* 16006 19239
s 19240
* 16006 5
s 19242
* 19243 19237
= 19241 19244
all 19245
spec 634 15727 2385
spec 19246 112 19247
spec 19235 5 19248
refl 19226
law 19250
subst 19227 19226 19222 19249 19251
imp 6216 89
* 17297 19177
= 17327 19254
imp 19255 89
all 19256
imp 19257 89
* 16006 241
s 19259
= 19216 19260
imp 19261 89
all 19262
imp 19263 89
* 19260 5
= 19216 19265
imp 19266 89
all 19267
imp 19268 89
imp 19264 19269
= 17247 17
imp 19271 89
all 19272
imp 19273 89
= 17247 69
imp 19275 89
all 19276
imp 19277 89
imp 19274 19278
all 19279
* 193 382
s 19281
spec 491 19282 2385
spec 19280 17029 19283
spec 19270 19221 19284
= 19191 19260
imp 19286 89
all 19287
imp 19288 89
imp 17324 19289
spec 19290 1 2385
spec 209 127 16919
spec 494 1 2385
spec 493 127 19293
mp 19175 19294 2385
mp 6533 19292 19295
mp 19253 19296 2385
mp 3183 19291 19297
mp 17331 19285 19298
mp 19258 2385 19299
intro 19300
* 16006 112
s 19302
* 19260 19303
= 19191 19304
imp 19305 89
all 19306
imp 19307 89
subst 5992 1 127 2385 5994
* 383 305
s 19310
* 19311 1
= 19312 5
imp 19313 89
all 19314
imp 19315 89
* 19221 17029
= 1 19254
* 17297 1
* 1 17297
= 19319 19320
spec 66 17029 2385
spec 19321 19221 19322
refl 19222
law 19324
subst 19318 19222 19317 19323 19325
* 14999 1
= 19327 19177
imp 19328 89
all 19329
imp 19330 89
= 19312 19303
imp 19332 89
all 19333
imp 19334 89
* 19303 5
= 19312 19336
imp 19337 89
all 19338
imp 19339 89
imp 19335 19340
* 345 334
s 19342
* 19343 1
= 19344 17
imp 19345 89
all 19346
imp 19347 89
= 19344 69
imp 19349 89
all 19350
imp 19351 89
imp 19348 19352
all 19353
spec 491 14970 2385
spec 19354 19221 19355
spec 19341 17029 19356
* 14970 17
= 19358 19221
spec 19329 17 2385
mp 19359 19360 2385
intro 19361
mp 19331 19357 19362
subst 19316 19317 19222 19326 19363
subst 19308 127 1 19309 19364
mp 19258 2385 19365
intro 19366
mp 19253 19301 19367
intro 19368
dne 19369
subst 19220 19222 19226 19252 19370
intro 19371
gen 19372
mp 19212 19215 19373
intro 19374
mp 19202 2385 19375
intro 19376
gen 19377
mp 19103 2385 19378
intro 19379
dne 19380
mp 19186 2385 19381
intro 19382
gen 19383
mp 19106 19171 19384
intro 19385
dne 19386
mp 19099 2385 19387
intro 19388
gen 19389
mp 19030 19088 19390
intro 19391
dne 19392
intro 19393
intro 19394
gen 19395
mp 19045 19084 19396
mp 19033 19037 19397
intro 19398
intro 19399
gen 19400
gen 19401
mp 666 19026 19402
intro 19403
s 148
* 17 19405
+ 19406 5
* 112 19407
s 19408
= 19409 1
* 17 17
* 5 19411
* 1 19412
+ 2589 7750
+ 19413 19414
+ 51 19415
s 572
* 19417 19405
= 1 19418
= 19418 1
+ 51 7750
+ 51 2589
* 19421 19422
+ 51 7752
+ 51 10504
* 19424 19425
= 19426 1
+ 19413 7750
+ 19422 19428
* 5 18150
+ 19430 7752
+ 19425 19431
= 19432 1
+ 2589 19428
+ 51 19434
+ 10504 19431
+ 51 19436
= 19437 231
+ 19430 1
+ 10504 19439
+ 10504 1
+ 19430 19441
= 19440 19442
+ 10550 8
+ 10550 1
+ 5 19445
= 19444 19446
all 19447
spec 34 2589 2385
spec 19448 19413 19449
spec 19443 7750 19450
refl 19435
law 19452
subst 19438 19434 19415 19451 19453
+ 19425 1
+ 51 19441
= 19455 19456
spec 9583 2589 9584
spec 19457 19428 19458
subst 19433 19435 19416 19454 19459
* 51 19422
* 7750 19422
+ 19461 19462
* 51 19425
* 7752 19425
+ 19464 19465
= 19466 1
+ 19422 19462
+ 19425 19465
= 19469 19455
= 19465 1
+ 7750 19413
+ 7752 1
+ 1 7752
= 19473 19474
spec 15 7750 2385
spec 19475 19413 19476
* 7750 2589
+ 18442 19478
* 7752 51
* 7752 10504
+ 19480 19481
= 19482 1
+ 7750 19478
+ 7752 19481
= 19485 19473
= 19481 1
* 1 19411
* 5 19488
* 5 18149
* 17 19490
= 19491 1
* 64 19411
spec 11238 19411 11239
* 59 19411
* 69 18149
* 1 18149
= 19496 19497
refl 19495
law 19499
subst 19498 59 64 5157 19500
= 1 19496
spec 84 19411 11285
subst 19502 19495 19489 19503 19500
subst 19492 19495 19493 19501 19504
subst 19492 19493 19413 19494 19505
* 17 2589
* 5 19507
* 112 10504
* 17 19509
= 19510 70
= 19509 1
* 2589 17
* 10504 1
* 5 480
= 19514 19515
spec 85 17 11051
spec 19516 17 19517
* 70 17
* 148 112
= 19520 7784
spec 7807 1 7808
refl 19519
law 19523
subst 19521 70 2589 19522 19524
= 1 19520
spec 18382 1 18383
spec 7775 17 19527
subst 19526 19519 19507 19528 19524
subst 19512 19519 19513 19525 19529
subst 19512 19513 19488 19518 19530
refl 19508
law 19532
subst 19511 19507 19488 19531 19533
spec 7818 2589 7819
subst 19487 19508 19489 19534 19535
subst 19487 19489 19413 19506 19536
refl 19484
law 19538
subst 19486 19478 19413 19537 19539
+ 1 19481
= 19482 19541
spec 53 7750 2385
refl 19479
law 19544
subst 19542 18442 7750 19543 19545
subst 19483 19484 19472 19540 19546
* 7752 231
+ 19480 7816
= 19548 19549
* 18169 8
* 18169 5
+ 19552 18376
= 19551 19553
all 19554
spec 74 7750 2385
spec 19555 51 19556
spec 19550 2589 19557
subst 19471 19479 19472 19547 19558
subst 19471 19472 19428 19477 19559
refl 19468
law 19561
subst 19470 19462 19428 19560 19562
+ 1 19465
= 19466 19564
= 19464 1
* 51 51
* 51 2589
+ 19567 19568
* 51 10504
+ 19567 19570
= 19571 1
+ 51 19568
+ 51 19570
= 19574 231
spec 56 2589 2385
refl 19573
law 19577
subst 19575 19568 2589 19576 19578
+ 1 19570
= 19571 19580
spec 56 51 2385
refl 19569
law 19583
subst 19581 19567 51 19582 19584
subst 19572 19573 19422 19579 19585
* 51 231
+ 19567 55
= 19587 19588
spec 11172 51 11173
spec 19589 2589 19590
subst 19566 19569 19422 19586 19591
refl 19463
law 19593
subst 19565 19461 19422 19592 19594
subst 19467 19468 19429 19563 19595
* 19424 1
+ 55 7816
= 19597 19598
spec 2584 7750 2585
spec 19599 19422 19600
subst 19427 19463 19429 19596 19601
subst 19427 19429 19416 19460 19602
* 19421 625
* 19424 19405
= 19605 19597
= 19405 1
+ 2589 51
+ 1 10504
= 19441 19609
spec 15 2589 2385
spec 19610 51 19611
s 2589
+ 10504 51
= 1 19614
= 19614 1
+ 2589 0
s 19617
+ 10504 0
s 19619
= 19620 193
add0 2589
law 19622
refl 19618
law 19624
subst 19621 19617 2589 19623 19625
addS 2589 0
law 19627
subst 19616 19618 19613 19626 19628
refl 19608
law 19630
subst 19615 19608 19613 19629 19631
= 19405 193
refl 625
law 19634
subst 19633 70 2589 19522 19635
subst 19607 19613 19608 19632 19636
subst 19607 19608 19422 19612 19637
refl 19604
law 19639
subst 19606 625 19422 19638 19640
* 1 19405
= 19418 19642
= 19417 1
+ 7750 51
spec 19475 51 19476
s 7750
+ 7752 51
= 1 19648
= 19648 1
+ 7750 0
s 19651
+ 7752 0
s 19653
= 19654 193
add0 7750
law 19656
refl 19652
law 19658
subst 19655 19651 7750 19657 19659
addS 7750 0
law 19661
subst 19650 19652 19647 19660 19662
refl 19645
law 19664
subst 19649 19645 19647 19663 19665
= 19417 193
refl 630
law 19668
subst 19667 69 7750 7809 19669
subst 19644 19647 19645 19666 19670
subst 19644 19645 19421 19646 19671
refl 631
law 19673
subst 19643 630 19421 19672 19674
subst 19420 19604 19423 19641 19675
subst 19420 19423 19416 19603 19676
subst 19419 631 19416 19677 19674
+ 19415 51
+ 10504 7752
+ 19430 19680
+ 19681 51
= 19682 1
+ 51 19414
+ 19413 19684
+ 19430 231
+ 51 19439
= 19686 19687
* 17 18172
+ 19689 8
+ 19689 1
+ 5 19691
= 19690 19692
all 19693
spec 34 19413 2385
spec 19694 51 19695
spec 19688 19414 19696
+ 19414 51
+ 19413 19698
+ 19680 51
+ 19430 19700
= 19701 19439
= 19700 1
+ 2589 19421
+ 10504 231
= 19705 19456
spec 19448 51 19449
spec 19706 7750 19707
+ 2589 19645
+ 10504 19648
= 19710 19441
refl 19709
law 19712
subst 19711 19645 19421 19646 19713
+ 19680 1
+ 10504 19473
= 19715 19716
+ 10550 5
+ 19718 1
= 19719 19444
all 19720
spec 23 2589 2385
spec 19721 7750 19722
spec 19717 51 19723
subst 19703 19709 19704 19714 19724
subst 19703 19704 19684 19708 19725
refl 19699
law 19727
subst 19702 19698 19684 19726 19728
+ 19681 1
+ 19430 19715
= 19730 19731
+ 19689 5
+ 19733 1
= 19734 19690
all 19735
spec 23 19413 2385
spec 19736 19414 19737
spec 19732 51 19738
subst 19683 19699 19685 19729 19739
subst 19683 19685 19416 19697 19740
s 19415
= 1 19682
+ 19415 0
s 19744
+ 19681 0
s 19746
= 19747 193
add0 19415
law 19749
refl 19745
law 19751
subst 19748 19744 19415 19750 19752
addS 19415 0
law 19754
subst 19683 19745 19742 19753 19755
refl 19679
law 19757
subst 19743 19679 19742 19756 19758
= 19409 193
= 19408 1
* 1 7750
+ 19762 5
+ 1 19763
* 17 19764
* 5 7752
+ 19766 17
+ 5 19767
* 112 19768
= 19769 1
* 17 19763
+ 70 19771
* 112 19767
+ 148 19773
= 19774 1
+ 2589 19771
+ 10504 19773
= 19777 19441
= 19773 1
* 17 19762
+ 19780 69
* 112 19766
+ 19782 572
= 19783 1
+ 19413 69
+ 19430 572
= 19786 19439
refl 19785
law 19788
subst 19787 69 7750 7809 19789
+ 1 572
= 19783 19791
= 19782 1
* 17 7750
* 1 19794
* 5 18798
= 19796 59
= 18798 1
* 7750 17
spec 7818 17 7819
* 69 17
= 18804 7784
refl 19801
law 19803
subst 19802 69 7750 7809 19804
= 1 18804
* 572 1
* 112 70
= 19807 19808
spec 18382 5 18383
spec 19809 17 19810
subst 19806 19801 19794 19811 19804
subst 19798 19801 19799 19805 19812
subst 19798 19799 19412 19800 19813
refl 19795
law 19815
subst 19797 19794 19412 19814 19816
* 2589 7750
spec 19516 7750 19517
* 70 7750
* 148 7752
= 19821 18148
refl 19820
law 19823
subst 19822 70 2589 19522 19824
= 1 19821
spec 7775 7750 19527
subst 19826 19820 19780 19827 19824
subst 19793 19820 19818 19825 19828
subst 19793 19818 19795 19819 19829
subst 19793 19795 19413 19817 19830
refl 19781
law 19832
subst 19792 19780 19413 19831 19833
subst 19784 19785 19428 19790 19834
+ 19766 1
* 112 19836
+ 19782 480
= 19837 19838
spec 18349 19762 18350
spec 19839 5 19840
subst 19779 19781 19428 19835 19841
refl 19776
law 19843
subst 19778 19771 19428 19842 19844
+ 1 19773
= 19774 19846
refl 19772
law 19848
subst 19847 70 2589 19522 19849
subst 19775 19776 19434 19845 19850
spec 18349 1 18350
spec 11696 19763 19852
subst 19770 19772 19434 19851 19853
subst 19770 19434 19415 19451 19854
= 19408 480
= 19407 1
+ 19763 1
+ 19767 5
= 19859 1
+ 19762 13
+ 19766 8
+ 5 19836
= 19862 19863
* 17 18169
+ 19865 8
+ 19865 1
+ 5 19867
= 19866 19868
all 19869
spec 34 19762 2385
spec 19870 1 19871
spec 19864 5 19872
+ 19762 8
+ 19766 18
= 19875 19836
refl 19874
law 19877
subst 19876 8 13 17753 19878
+ 19767 1
+ 19766 25
= 19880 19881
+ 19865 5
+ 19883 1
= 19884 19866
all 19885
spec 23 19762 2385
spec 19886 5 19887
spec 19882 1 19888
subst 19860 19874 19861 19879 19889
subst 19860 19861 19764 19873 19890
= 19407 13
= 19406 1
* 5 19422
* 17 19425
= 19895 1
+ 5 19762
spec 2442 19762 2443
* 5 2589
+ 7661 19899
* 17 10504
+ 17569 19901
= 19902 1
+ 5 19899
+ 17 19901
= 19905 25
= 19901 1
* 64 17
spec 11238 17 11239
* 59 17
* 69 112
= 19911 7784
refl 19910
law 19913
subst 19912 59 64 5157 19914
= 1 19911
spec 84 17 11285
subst 19916 19910 19899 19917 19914
subst 19907 19910 19908 19915 19918
subst 19907 19908 19762 19909 19919
refl 19904
law 19921
subst 19906 19899 19762 19920 19922
+ 1 19901
= 19902 19924
refl 19900
law 19926
subst 19925 7661 5 17587 19927
subst 19903 19904 19897 19923 19928
spec 17594 2589 17595
subst 19896 19900 19897 19929 19930
subst 19896 19897 19763 19898 19931
= 19406 70
refl 626
law 19934
subst 19933 625 19422 19638 19935
subst 19893 19894 19763 19932 19936
refl 627
law 19938
subst 19892 626 19763 19937 19939
subst 19857 19858 19764 19891 19940
refl 628
law 19942
subst 19856 627 19764 19941 19943
subst 19761 19765 19415 19855 19944
refl 629
law 19946
subst 19760 628 19415 19945 19947
subst 19410 19742 19679 19759 19948
subst 19410 19679 19416 19741 19949
subst 19410 19416 631 19678 19950
gen 19951
gen 19952
gen 19953
mp 635 19404 19954
intro 19955
* 14370 5
* 14970 1
s 19958
= 19957 19959
imp 19960 89
all 19961
imp 19962 89
imp 19963 89
all 19964
imp 19965 89
= 58 241
imp 19967 89
all 19968
spec 15724 193 2385
spec 466 1 2385
mp 466 19970 19971
imp 853 186
imp 2667 19973
spec 19070 17 19071
spec 19974 112 19975
+ 193 5
= 19977 17
spec 644 5 2385
+ 6 17
= 19980 1
+ 51 13
+ 168 5
= 1 19983
= 19983 1
+ 51 17
+ 19986 5
= 19987 1
+ 51 18
= 19989 231
refl 9581
law 19991
subst 19990 8 13 17753 19992
+ 19986 1
+ 51 25
= 19994 19995
spec 9583 5 9584
spec 19996 1 19997
subst 19988 9581 19982 19993 19998
= 19983 13
refl 7
law 20001
subst 20000 6 2438 2472 20002
subst 19985 9580 19982 19999 20003
subst 19984 7 19982 20004 20002
+ 231 5
spec 9583 1 9584
spec 9582 5 20007
= 19980 42
= 6 1
+ 1 51
spec 15 1 2385
spec 14 51 20012
= 1 2441
= 2441 1
+ 1 0
s 20016
= 2449 193
add0 1
law 20019
refl 20017
law 20021
subst 20018 20016 1 20020 20022
addS 1 0
law 20024
subst 20015 20017 193 20023 20025
refl 20011
law 20027
subst 20014 20011 193 20026 20028
subst 20010 20011 231 20013 20029
refl 19977
law 20031
subst 20009 193 231 20030 20032
subst 19981 20006 19982 20008 20033
subst 19981 19982 7 20005 20034
subst 19981 7 17 2385 20035
mp 19978 19979 20036
intro 20037
mp 646 19976 20038
mp 1770 20039 2385
mp 7172 19972 20040
* 15862 5
s 19327
= 20042 20043
imp 20044 89
all 20045
imp 20046 89
imp 20047 89
all 20048
imp 20049 89
* 14370 1
* 14369 14369
* 14369 20052
s 20053
= 20051 20054
imp 20055 89
all 20056
= 231 14369
imp 20058 89
all 20059
imp 20060 89
spec 570 603 2385
spec 8601 241 8602
mp 8591 20063 8604
mp 3004 20064 2385
mp 20061 20062 20065
* 303 305
s 20067
* 20068 5
s 19312
= 20069 20070
imp 20071 89
all 20072
imp 20073 89
imp 20074 89
all 20075
imp 20076 89
* 342 17
* 342 15861
* 20078 20079
+ 20080 5
* 15862 20081
= 20082 20043
imp 20083 89
all 20084
imp 20085 89
* 380 14369
* 12622 20087
+ 20088 1
spec 20075 20089 2385
* 14370 20089
* 14970 20088
s 20092
= 20091 20093
spec 20084 20088 2385
= 20082 1
* 14370 20088
+ 20097 20051
* 15862 20080
+ 20099 20042
= 20100 1
+ 20097 20054
* 15861 15861
* 15861 20103
s 20104
+ 20099 20105
= 20106 1
* 735 20088
s 20108
+ 20097 20109
* 14908 20080
s 20111
+ 20099 20112
= 20113 1
+ 14370 735
* 20115 20088
s 20116
+ 15862 14908
* 20118 20080
s 20119
* 1 20080
s 20121
= 20120 20122
= 1 14999
= 14999 1
+ 380 168
* 20126 382
s 20127
+ 342 380
* 20129 344
s 20130
= 20131 1
+ 14369 735
s 20133
= 1 20118
+ 15862 1
+ 15861 1
s 20137
= 20136 20138
spec 11 14369 2385
spec 20139 735 20140
refl 20115
law 20142
subst 20135 20115 20134 20141 20143
= 20131 193
* 20129 1
+ 789 529
= 20146 20147
+ 303 5
* 20149 1
+ 8733 59
= 20150 20151
all 20152
spec 80 380 2385
spec 20153 168 20154
spec 20148 382 20155
refl 20128
law 20157
subst 20145 20127 20133 20156 20158
subst 20132 20134 20115 20144 20159
s 8400
= 14999 20161
s 1455
= 1 20129
addS 380 17
law 20165
refl 20126
law 20167
subst 20164 20126 20163 20166 20168
= 303 193
+ 342 112
= 1 20171
refl 1455
law 20173
subst 20172 1455 127 2385 20174
refl 342
law 20176
subst 20170 127 1455 20175 20177
subst 17723 20163 20126 20169 20178
refl 14970
law 20180
subst 20162 342 20126 20179 20181
subst 20125 20128 20115 20160 20182
subst 20124 14970 20115 20183 20181
refl 20117
law 20185
subst 20123 20115 14970 20184 20186
+ 20097 20108
s 20188
+ 20099 20111
s 20190
= 20191 193
= 1 20119
* 20118 1
* 15862 1
* 14908 1
+ 20195 20196
= 20194 20197
+ 20068 5
* 20199 1
* 20068 1
+ 20201 59
= 20200 20202
all 20203
spec 80 14370 2385
spec 20204 735 20205
spec 20198 20088 20206
refl 20116
law 20208
subst 20193 20116 20188 20207 20209
refl 20189
law 20211
subst 20192 20188 20116 20210 20212
addS 20097 20108
law 20214
subst 20114 20189 20117 20213 20215
subst 20114 20117 20093 20187 20216
+ 20099 193
= 20106 20218
= 1 20111
= 20111 1
* 168 12622
* 382 20087
* 20222 20223
* 344 20079
* 1 20225
= 20226 20104
* 380 20078
= 1 20228
= 20228 1
* 380 280
* 342 14134
= 20232 789
refl 20231
law 20234
subst 20233 280 382 2385 20235
+ 19766 10504
+ 7750 20237
+ 5 20238
= 1 20232
= 20232 1
+ 5 7750
* 3371 20242
* 17702 18152
= 20244 1
+ 20242 20237
+ 18152 1
+ 17 19473
= 20247 20248
spec 17475 7750 17476
spec 20249 20237 20250
* 51 20242
* 112 20242
+ 20252 20253
* 51 18152
* 127 18152
+ 20255 20256
= 20257 1
+ 20242 20253
+ 18152 20256
= 20260 20247
= 20256 1
+ 10504 19766
+ 1 10550
= 19445 20264
spec 15 10504 2385
spec 20265 19766 20266
* 112 7750
+ 148 20268
* 127 7752
+ 146 20270
= 20271 1
+ 10504 20268
+ 10550 20270
= 20274 19445
= 20270 1
* 5 572
* 17 12352
= 20278 70
refl 20277
law 20280
subst 20279 572 7752 18505 20281
* 10504 17
* 10550 1
* 17 11017
= 20284 20285
spec 7776 112 7777
spec 20286 17 20287
* 148 17
* 146 112
= 20290 7784
refl 20289
law 20292
subst 20291 148 10504 18837 20293
= 1 20290
* 146 1
* 127 70
= 20296 20297
spec 11002 5 11003
spec 20298 17 20299
subst 20295 20289 20268 20300 20293
subst 20276 20289 20283 20294 20301
subst 20276 20283 20277 20288 20302
subst 20276 20277 19766 20282 20303
refl 20273
law 20305
subst 20275 20268 19766 20304 20306
+ 1 20270
= 20271 20308
refl 20269
law 20310
subst 20309 148 10504 18837 20311
subst 20272 20273 20263 20307 20312
* 127 25
+ 146 11017
= 20314 20315
* 241 8
+ 7780 11054
= 20317 20318
all 20319
spec 74 112 2385
spec 20320 5 20321
spec 20316 7750 20322
subst 20262 20269 20263 20313 20323
subst 20262 20263 20237 20267 20324
refl 20259
law 20326
subst 20261 20253 20237 20325 20327
+ 1 20256
= 20257 20329
= 20255 1
* 51 7750
+ 245 20332
+ 2562 18882
= 20334 1
+ 5 20332
+ 17 18882
= 20337 25
spec 56 7750 2385
refl 20336
law 20340
subst 20338 20332 7750 20339 20341
+ 1 18882
= 20334 20343
refl 20333
law 20345
subst 20344 245 5 2568 20346
subst 20335 20336 20242 20342 20347
spec 18902 7750 18903
subst 20331 20333 20242 20348 20349
refl 20254
law 20351
subst 20330 20252 20242 20350 20352
subst 20258 20259 20246 20328 20353
spec 18997 20242 18998
subst 20245 20254 20246 20354 20355
subst 20245 20246 20239 20251 20356
* 3371 280
* 17702 14134
= 20359 18995
= 14134 1
* 19986 5
* 3371 17
= 20363 1
+ 245 69
+ 2562 572
= 20366 1
+ 5 69
+ 17 572
= 20369 25
refl 20368
law 20371
subst 20370 69 7750 7809 20372
= 20366 19791
refl 20365
law 20375
subst 20374 245 5 2568 20376
subst 20367 20368 20242 20373 20377
= 18976 18979
spec 2584 17 2585
spec 20379 5 20380
subst 20364 20365 20242 20378 20381
= 14134 2589
= 380 1
spec 15411 51 15412
= 1 3374
= 3374 1
= 3383 193
add0 17
law 20389
refl 2451
law 20391
subst 20388 2450 17 20390 20392
addS 17 0
law 20394
subst 20387 2451 168 20393 20395
refl 2445
law 20397
subst 20386 2445 168 20396 20398
subst 20384 2445 19986 20385 20399
refl 280
law 20401
subst 20383 168 19986 20400 20402
subst 20361 20362 20242 20382 20403
refl 20358
law 20405
subst 20360 280 20242 20404 20406
* 1 14134
= 20232 20408
subst 20409 380 3371 3406 20235
subst 20241 20358 20243 20407 20410
subst 20241 20243 20239 20357 20411
subst 20240 20231 20239 20412 20235
+ 5 10504
* 19986 20414
+ 17 10550
* 3371 20416
= 20417 1
+ 7750 19766
+ 20414 20419
+ 7752 19865
+ 20416 20421
= 20422 1
+ 10504 20419
+ 5 20424
+ 10550 20421
+ 17 20426
= 20427 25
= 20426 1
+ 7750 20263
+ 10550 19865
+ 7752 20431
= 20432 19473
refl 20430
law 20434
subst 20433 20263 20237 20267 20435
+ 10550 19473
+ 7752 19445
= 20437 20438
+ 10506 8
+ 10506 1
+ 5 20441
= 20440 20442
all 20443
spec 34 10504 2385
spec 20444 7750 20445
spec 20439 19766 20446
subst 20429 20430 20238 20436 20447
refl 20425
law 20449
subst 20428 20424 20238 20448 20450
+ 20416 1
+ 17 19445
= 20452 20453
spec 17475 10504 17476
spec 20454 20419 20455
subst 20423 20425 20239 20451 20456
* 51 20414
* 17 20414
+ 20458 20459
* 51 20416
* 112 20416
+ 20461 20462
= 20463 1
+ 20414 20459
+ 20416 20462
= 20466 20452
= 20462 1
+ 69 19901
* 112 10550
+ 572 20470
= 20471 1
+ 7750 19901
+ 7752 20470
= 20474 19473
= 20470 1
* 7750 112
spec 7818 112 7819
* 572 127
= 20479 11095
refl 19911
law 20481
subst 20480 69 7750 7809 20482
= 1 20479
spec 19809 112 19810
subst 20484 19911 19901 20485 20482
subst 20476 19911 20477 20483 20486
subst 20476 20477 19766 20478 20487
refl 20473
law 20489
subst 20475 19901 19766 20488 20490
+ 1 20470
= 20471 20492
refl 20469
law 20494
subst 20493 69 7750 7809 20495
subst 20472 20473 20419 20491 20496
* 112 25
+ 572 480
= 20498 20499
spec 18349 5 18350
spec 20500 10504 20501
subst 20468 20469 20419 20497 20502
refl 20465
law 20504
subst 20467 20459 20419 20503 20505
+ 1 20462
= 20463 20507
= 20461 1
+ 245 19570
* 51 10550
+ 2562 20511
= 20512 1
+ 5 19570
+ 17 20511
= 20515 25
spec 56 10504 2385
refl 20514
law 20518
subst 20516 19570 10504 20517 20519
+ 1 20511
= 20512 20521
refl 20510
law 20523
subst 20522 245 5 2568 20524
subst 20513 20514 20414 20520 20525
spec 18902 10504 18903
subst 20509 20510 20414 20526 20527
refl 20460
law 20529
subst 20508 20458 20414 20528 20530
subst 20464 20465 20420 20506 20531
spec 20379 20414 20380
subst 20418 20460 20420 20532 20533
subst 20418 20420 20239 20457 20534
* 19986 12622
* 3371 20078
= 20537 18976
= 20078 1
* 3371 5
* 17702 17
= 20541 1
+ 245 148
+ 2562 146
= 20544 1
+ 5 148
+ 17 146
= 20547 25
refl 20546
law 20549
subst 20548 148 10504 18837 20550
+ 1 146
= 20544 20552
refl 20543
law 20554
subst 20553 245 5 2568 20555
subst 20545 20546 20414 20551 20556
spec 18997 5 18998
subst 20542 20543 20414 20557 20558
= 20078 2589
refl 12622
law 20561
subst 20560 380 3371 3406 20562
subst 20539 20540 20414 20559 20563
refl 20536
law 20565
subst 20538 12622 20414 20564 20566
* 1 20078
= 20228 20568
refl 20222
law 20570
subst 20569 168 19986 20400 20571
subst 20230 20536 20415 20567 20572
subst 20230 20415 20239 20535 20573
subst 20230 20239 20231 20413 20574
subst 20230 20231 14369 20236 20575
subst 20229 20222 14369 20576 20571
* 15861 1
= 20578 20104
= 1 20225
= 20225 1
* 382 380
* 20582 14369
* 344 342
* 20584 15861
* 1 15861
= 20585 20586
spec 8414 380 8415
refl 20583
law 20589
subst 20587 20582 14369 20588 20590
= 1 20585
* 20584 1
* 344 789
= 20593 20594
spec 8445 380 8446
spec 20595 14369 20596
subst 20592 20583 20223 20597 20590
subst 20581 20583 20052 20591 20598
refl 20223
law 20600
subst 20580 20223 20052 20599 20601
refl 20053
law 20603
subst 20579 20052 20223 20602 20604
subst 20227 14369 20222 20577 20605
* 20078 1
* 14908 20607
* 20228 7733
= 20608 20609
* 14954 59
* 786 11549
= 20611 20612
all 20613
* 9856 59
* 1376 70
= 20615 20616
all 20617
all 20618
spec 578 168 2385
spec 20619 382 20620
spec 20614 12622 20621
spec 20610 20087 20622
subst 20221 20224 20053 20606 20623
refl 20108
law 20625
subst 20220 20108 20053 20624 20626
refl 20102
law 20628
subst 20219 20053 20108 20627 20629
subst 20107 20110 20093 20217 20630
+ 20099 1
= 20100 20632
refl 20098
law 20634
subst 20633 20051 20054 2385 20635
subst 20101 20102 20093 20631 20636
+ 20080 1
* 15862 20638
+ 20099 20195
= 20639 20640
* 20068 8
+ 20069 20201
= 20642 20643
all 20644
spec 74 14370 2385
spec 20645 20088 20646
spec 20641 1 20647
subst 20096 20098 20093 20637 20648
mp 20094 20095 20649
intro 20650
mp 20086 20090 20651
intro 20652
mp 20077 2385 20653
intro 20654
gen 20655
mp 20057 20066 20656
intro 20657
dne 20658
mp 20050 2385 20659
intro 20660
gen 20661
mp 19969 20041 20662
intro 20663
dne 20664
mp 19966 2385 20665
intro 20666
gen 20667
mp 601 2385 20668
intro 20669
dne 20670
intro 20671
intro 20672
intro 20673
intro 20674
gen 20675
gen 20676
gen 20677
gen 20678
mp 624 19956 20679
intro 20680
* 12352 69
= 20682 1
* 112 83
* 112 69
* 127 20685
= 20686 1
* 112 11237
* 146 148
= 1 20689
spec 20298 70 20299
refl 574
law 20692
subst 20690 574 20688 20691 20693
= 20686 11017
= 20685 1
* 17 148
= 1 20697
= 20697 1
= 20697 70
refl 11237
law 20701
subst 20700 70 2589 19522 20702
subst 20699 19899 19762 19920 20703
subst 20698 11237 19762 20704 20702
* 17 64
= 20268 1
* 1 69
= 20277 59
refl 20708
law 20710
subst 20709 69 7750 7809 20711
* 2589 5
spec 19516 5 19517
* 70 5
= 20289 2589
refl 20715
law 20717
subst 20716 70 2589 19522 20718
= 1 20289
spec 7775 5 19527
subst 20720 20715 20706 20721 20718
subst 20707 20715 20713 20719 20722
subst 20707 20713 20708 20714 20723
subst 20707 20708 19762 20712 20724
= 20685 480
refl 83
law 20727
subst 20726 59 64 5157 20728
subst 20696 20706 19762 20725 20729
subst 20696 19762 11237 20705 20730
refl 20684
law 20732
subst 20695 83 11237 20731 20733
subst 20687 20688 574 20694 20734
spec 18813 59 18814
subst 20683 20684 574 20735 20736
gen 20737
gen 20738
gen 20739
gen 20740
mp 579 20681 20741
intro 20742
spec 236 1 2385
mp 235 20744 2385
* 17 19411
s 20746
= 1403 20747
imp 20748 89
all 20749
imp 20750 89
s 59
* 6 20752
= 20753 565
spec 20749 20752 2385
s 64
* 193 20756
* 1 1
* 1 20758
s 20759
= 20757 20760
subst 6943 5 193 2385 7201
* 6 5
s 20763
* 14596 20764
= 20765 1
+ 20758 20759
+ 20758 20767
+ 20758 20768
+ 1 20769
+ 1 20770
+ 1 20771
+ 51 20772
+ 51 20773
* 193 193
* 193 20775
s 20776
* 6 6
* 6 20778
s 20779
= 1 20780
= 20780 1
+ 20773 51
+ 563 564
+ 563 20784
+ 563 20785
+ 5 20786
+ 5 20787
+ 5 20788
+ 51 20789
+ 20790 51
= 20791 1
+ 20772 51
+ 51 20793
+ 20789 51
+ 51 20795
= 20796 231
= 20795 1
+ 51 20771
+ 1 20799
spec 18932 20771 18934
+ 20771 51
+ 1 20802
+ 20788 51
+ 5 20804
= 20805 8
= 20804 1
+ 51 20770
+ 1 20808
spec 18932 20770 18934
+ 20770 51
+ 1 20811
+ 20787 51
+ 5 20813
= 20814 8
= 20813 1
+ 51 20769
+ 1 20817
spec 18932 20769 18934
+ 20769 51
+ 1 20820
+ 20786 51
+ 5 20822
= 20823 8
= 20822 1
+ 51 20768
+ 20758 20826
+ 563 231
+ 563 1
+ 51 20829
= 20828 20830
+ 19411 8
+ 19411 1
+ 5 20833
= 20832 20834
all 20835
spec 34 20758 2385
spec 20836 51 20837
spec 20831 20768 20838
+ 20768 51
+ 20758 20840
+ 20785 51
+ 563 20842
= 20843 20829
= 20842 1
+ 51 20767
+ 20758 20846
spec 20831 20767 20838
+ 20767 51
+ 20758 20849
+ 20784 51
+ 563 20851
= 20852 20829
= 20851 1
+ 51 20759
+ 20758 20855
spec 20831 20759 20838
+ 20759 51
+ 20758 20858
+ 564 51
+ 563 20860
= 20861 20829
+ 564 1
+ 1 564
= 20863 20864
spec 15 20759 2385
spec 20865 51 20866
refl 20859
law 20868
subst 20862 20858 20855 20867 20869
+ 20784 1
+ 563 20863
= 20871 20872
+ 19411 5
+ 20874 1
= 20875 20832
all 20876
spec 23 20758 2385
spec 20877 20759 20878
spec 20873 51 20879
subst 20854 20859 20856 20870 20880
subst 20854 20856 20846 20857 20881
refl 20850
law 20883
subst 20853 20849 20846 20882 20884
+ 20785 1
+ 563 20871
= 20886 20887
spec 20877 20767 20878
spec 20888 51 20889
subst 20845 20850 20847 20885 20890
subst 20845 20847 20826 20848 20891
refl 20841
law 20893
subst 20844 20840 20826 20892 20894
+ 20786 1
+ 563 20886
= 20896 20897
spec 20877 20768 20878
spec 20898 51 20899
subst 20825 20841 20827 20895 20900
subst 20825 20827 20817 20839 20901
refl 20821
law 20903
subst 20824 20820 20817 20902 20904
+ 20787 1
+ 5 20896
= 20906 20907
spec 22 20769 17516
spec 20908 51 20909
subst 20816 20821 20818 20905 20910
subst 20816 20818 20808 20819 20911
refl 20812
law 20913
subst 20815 20811 20808 20912 20914
+ 20788 1
+ 5 20906
= 20916 20917
spec 22 20770 17516
spec 20918 51 20919
subst 20807 20812 20809 20915 20920
subst 20807 20809 20799 20810 20921
refl 20803
law 20923
subst 20806 20802 20799 20922 20924
+ 20789 1
+ 5 20916
= 20926 20927
spec 22 20771 17516
spec 20928 51 20929
subst 20798 20803 20800 20925 20930
subst 20798 20800 20773 20801 20931
refl 20794
law 20933
subst 20797 20793 20773 20932 20934
+ 20790 1
+ 51 20926
= 20936 20937
spec 9583 20772 9584
spec 20938 51 20939
subst 20792 20794 20774 20935 20940
s 20773
= 1 20791
+ 20773 0
s 20944
+ 20790 0
s 20946
= 20947 193
add0 20773
law 20949
refl 20945
law 20951
subst 20948 20944 20773 20950 20952
addS 20773 0
law 20954
subst 20792 20945 20942 20953 20955
refl 20783
law 20957
subst 20943 20783 20942 20956 20958
= 20780 193
= 20779 1
+ 1 20758
+ 1 20962
+ 51 20963
* 231 20964
+ 5 563
+ 5 20966
+ 51 20967
* 2438 20968
= 20969 1
+ 1 20768
+ 20964 20971
+ 5 20785
+ 20968 20973
= 20974 1
+ 20963 20971
+ 51 20976
+ 20967 20973
+ 51 20978
= 20979 231
= 20978 1
+ 20962 20971
+ 1 20982
+ 20966 20973
+ 5 20984
= 20985 8
= 20984 1
+ 20758 20971
+ 1 20988
+ 563 20973
+ 5 20990
= 20991 8
+ 563 8
+ 5 20829
= 20993 20994
spec 20836 1 20837
spec 20995 20768 20996
refl 20989
law 20998
subst 20992 20988 20770 20997 20999
+ 20966 1
= 21001 20994
spec 22 20758 17516
spec 21002 20971 21003
subst 20987 20989 20771 21000 21004
refl 20983
law 21006
subst 20986 20982 20771 21005 21007
+ 20967 1
+ 5 21001
= 21009 21010
spec 22 20962 17516
spec 21011 20971 21012
subst 20981 20983 20772 21008 21013
refl 20977
law 21015
subst 20980 20976 20772 21014 21016
+ 20968 1
+ 51 21009
= 21018 21019
spec 9583 20963 9584
spec 21020 20971 21021
subst 20975 20977 20773 21017 21022
* 51 20964
* 1 20964
+ 21024 21025
* 51 20968
* 5 20968
+ 21027 21028
= 21029 1
+ 20964 21025
+ 20968 21028
= 21032 21018
= 21028 1
* 1 20963
+ 52 21035
* 5 20967
+ 7661 21037
= 21038 1
+ 1 21035
+ 5 21037
= 21041 8
= 21037 1
* 1 20962
+ 20758 21044
* 5 20966
+ 563 21046
= 21047 20829
* 5 8
+ 563 59
= 21049 21050
spec 73 1 17615
spec 21051 20758 21052
refl 21045
law 21054
subst 21048 21044 20767 21053 21055
spec 21051 20962 21052
subst 21043 21045 20768 21056 21057
refl 21040
law 21059
subst 21042 21035 20768 21058 21060
+ 1 21037
= 21038 21062
refl 21036
law 21064
subst 21063 52 1 7664 21065
subst 21039 21040 20971 21061 21066
spec 17629 20963 17630
subst 21034 21036 20971 21067 21068
refl 21031
law 21070
subst 21033 21025 20971 21069 21071
+ 1 21028
= 21029 21073
= 21027 1
* 51 20963
+ 19567 21076
* 51 20967
+ 19567 21078
= 21079 1
+ 51 21076
+ 51 21078
= 21082 231
= 21078 1
* 51 20962
+ 55 21085
* 51 20966
+ 245 21087
= 21088 1
+ 1 21085
+ 5 21087
= 21091 8
= 21087 1
* 51 20758
+ 55 21094
* 51 563
+ 245 21096
= 21097 1
+ 1 21094
+ 5 21096
= 21100 8
spec 56 20758 2385
refl 21099
law 21103
subst 21101 21094 20758 21102 21104
+ 1 21096
= 21097 21106
refl 21095
law 21108
subst 21107 55 1 11715 21109
subst 21098 21099 20962 21105 21110
spec 11172 1 11173
spec 11171 20758 21112
subst 21093 21095 20962 21111 21113
refl 21090
law 21115
subst 21092 21085 20962 21114 21116
+ 1 21087
= 21088 21118
refl 21086
law 21120
subst 21119 55 1 11715 21121
subst 21089 21090 20963 21117 21122
spec 11171 20962 21112
subst 21084 21086 20963 21123 21124
refl 21081
law 21126
subst 21083 21076 20963 21125 21127
+ 1 21078
= 21079 21129
refl 21077
law 21131
subst 21130 19567 51 19582 21132
subst 21080 21081 20964 21128 21133
spec 19589 20963 19590
subst 21075 21077 20964 21134 21135
refl 21026
law 21137
subst 21074 21024 20964 21136 21138
subst 21030 21031 20972 21072 21139
spec 2584 1 2585
spec 2583 20964 21141
subst 20970 21026 20972 21140 21142
subst 20970 20972 20773 21023 21143
* 231 20775
* 2438 20778
= 21146 2581
= 20778 1
* 231 231
* 2438 2438
= 21150 1
+ 231 20962
spec 9582 20962 20007
* 1 231
+ 19587 21154
* 51 2438
* 5 2438
+ 21156 21157
= 21158 1
+ 231 21154
+ 2438 21157
= 21161 9580
= 21157 1
+ 52 20758
+ 7661 563
+ 1 563
= 21165 21166
refl 21164
law 21168
subst 21167 52 1 7664 21169
spec 17629 1 17630
subst 21163 21164 20962 21170 21171
refl 21160
law 21173
subst 21162 21154 20962 21172 21174
+ 1 21157
= 21158 21176
= 21156 1
+ 19567 245
= 21179 1
+ 51 55
+ 51 245
= 21182 231
refl 21181
law 21184
subst 21183 55 1 11715 21185
+ 1 245
= 21179 21187
refl 19588
law 21189
subst 21188 19567 51 19582 21190
subst 21180 21181 231 21186 21191
spec 19589 1 19590
subst 21178 19588 231 21192 21193
refl 21155
law 21195
subst 21177 19587 231 21194 21196
subst 21159 21160 21152 21175 21197
spec 2583 231 21141
subst 21151 21155 21152 21198 21199
subst 21151 21152 20964 21153 21200
* 231 193
* 2438 6
= 21203 2581
refl 21202
law 21205
subst 21204 193 231 20030 21206
* 1 6
= 20778 21208
refl 20775
law 21210
subst 21209 193 231 20030 21211
subst 21148 21202 21149 21207 21212
subst 21148 21149 20964 21201 21213
refl 21145
law 21215
subst 21147 20775 20964 21214 21216
* 1 20778
= 20779 21218
refl 20776
law 21220
subst 21219 193 231 20030 21221
subst 20961 21145 20965 21217 21222
subst 20961 20965 20773 21144 21223
refl 20777
law 21225
subst 20960 20776 20773 21224 21226
subst 20782 20942 20783 20959 21227
subst 20782 20783 20774 20941 21228
subst 20781 20777 20774 21229 21226
+ 51 231
+ 51 20962
* 21231 21232
+ 51 2438
+ 51 20966
* 21234 21235
= 21236 1
+ 1 20971
+ 51 21238
+ 21232 21239
+ 5 20973
+ 51 21241
+ 21235 21242
= 21243 1
+ 20962 21239
+ 51 21245
+ 20966 21242
+ 51 21247
= 21248 231
= 21247 1
+ 20758 21239
+ 1 21251
+ 563 21242
+ 5 21253
= 21254 8
= 21253 1
+ 20758 21238
+ 51 21257
+ 563 21241
+ 51 21259
= 21260 231
= 21259 1
spec 20995 20971 20996
subst 21262 20989 20771 21000 21263
refl 21258
law 21265
subst 21261 21257 20771 21264 21266
spec 20831 21238 20838
subst 21256 21258 20799 21267 21268
refl 21252
law 21270
subst 21255 21251 20799 21269 21271
spec 21002 21239 21003
subst 21250 21252 20800 21272 21273
subst 21250 20800 20773 20801 21274
refl 21246
law 21276
subst 21249 21245 20773 21275 21277
+ 21235 1
+ 51 21001
= 21279 21280
spec 9583 20962 9584
spec 21281 21239 21282
subst 21244 21246 20774 21278 21283
* 51 21232
* 231 21232
+ 21285 21286
* 51 21235
* 2438 21235
+ 21288 21289
= 21290 1
+ 21232 21286
+ 21235 21289
= 21293 21279
= 21289 1
+ 1 20767
+ 21232 21296
+ 5 20784
+ 21235 21298
= 21299 1
+ 20962 21296
+ 51 21301
+ 20966 21298
+ 51 21303
= 21304 231
= 21303 1
+ 20758 21296
+ 1 21307
+ 563 21298
+ 5 21309
= 21310 8
spec 20995 20767 20996
refl 21308
law 21313
subst 21311 21307 20971 21312 21314
spec 21002 21296 21003
subst 21306 21308 21238 21315 21316
refl 21302
law 21318
subst 21305 21301 21238 21317 21319
spec 21281 21296 21282
subst 21300 21302 21239 21320 21321
* 1 21232
+ 21285 21323
* 5 21235
+ 21288 21325
= 21326 1
+ 21232 21323
+ 21235 21325
= 21329 21279
= 21325 1
+ 52 21044
+ 7661 21046
= 21333 1
+ 1 21044
+ 5 21046
= 21336 8
refl 21335
law 21338
subst 21337 21044 20767 21053 21339
+ 1 21046
= 21333 21341
refl 21332
law 21343
subst 21342 52 1 7664 21344
subst 21334 21335 21296 21340 21345
spec 17629 20962 17630
subst 21331 21332 21296 21346 21347
refl 21328
law 21349
subst 21330 21323 21296 21348 21350
+ 1 21325
= 21326 21352
= 21288 1
+ 19567 21085
+ 19567 21087
= 21356 1
+ 51 21085
+ 51 21087
= 21359 231
refl 21358
law 21361
subst 21360 21085 20962 21114 21362
= 21356 21118
refl 21355
law 21365
subst 21364 19567 51 19582 21366
subst 21357 21358 21232 21363 21367
spec 19589 20962 19590
subst 21354 21355 21232 21368 21369
refl 21324
law 21371
subst 21353 21285 21232 21370 21372
subst 21327 21328 21297 21351 21373
spec 2583 21232 21141
subst 21295 21324 21297 21374 21375
subst 21295 21297 21239 21322 21376
refl 21292
law 21378
subst 21294 21286 21239 21377 21379
+ 1 21289
= 21290 21381
refl 21287
law 21383
subst 21382 21285 21232 21370 21384
subst 21291 21292 21240 21380 21385
* 21234 1
+ 55 2581
= 21387 21388
spec 2584 231 2585
spec 21389 21232 21390
subst 21237 21287 21240 21386 21391
subst 21237 21240 20774 21284 21392
* 193 1
s 21394
* 21231 21395
* 21234 20764
= 21397 21387
= 20764 1
+ 20962 51
+ 20966 51
= 21401 1
+ 51 20758
+ 1 21403
spec 18932 20758 18934
+ 20758 51
+ 1 21406
+ 563 51
+ 5 21408
= 21409 8
= 20829 21166
spec 15 20758 2385
spec 21411 51 21412
refl 21407
law 21414
subst 21410 21406 21403 21413 21415
spec 21002 51 21003
subst 21402 21407 21404 21416 21417
subst 21402 21404 21232 21405 21418
s 20962
= 1 21401
+ 20962 0
s 21422
+ 20966 0
s 21424
= 21425 193
add0 20962
law 21427
refl 21423
law 21429
subst 21426 21422 20962 21428 21430
addS 20962 0
law 21432
subst 21402 21423 21420 21431 21433
refl 21400
law 21435
subst 21421 21400 21420 21434 21436
= 20764 193
= 20763 1
* 231 1
* 2438 5
= 21441 1
+ 55 20758
+ 245 563
= 21444 21166
refl 21443
law 21446
subst 21445 55 1 11715 21447
spec 2583 1 21141
subst 21442 21443 20962 21448 21449
= 20763 64
refl 21394
law 21452
subst 21451 193 231 20030 21453
subst 21439 21440 20962 21450 21454
refl 21395
law 21456
subst 21438 21394 20962 21455 21457
subst 21399 21420 21400 21437 21458
subst 21399 21400 21232 21419 21459
refl 21396
law 21461
subst 21398 21395 21232 21460 21462
* 1 20764
= 20765 21464
s 193
= 14596 1
+ 231 51
+ 2438 51
= 21469 1
+ 51 20011
+ 51 2441
= 21472 231
refl 21471
law 21474
subst 21473 20011 231 20013 21475
spec 9582 51 20007
subst 21470 21471 21231 21476 21477
s 231
= 1 21469
+ 231 0
s 21481
+ 2438 0
s 21483
= 21484 193
add0 231
law 21486
refl 21482
law 21488
subst 21485 21481 231 21487 21489
addS 231 0
law 21491
subst 21470 21482 21479 21490 21492
refl 21468
law 21494
subst 21480 21468 21479 21493 21495
= 14596 193
refl 21466
law 21498
subst 21497 193 231 20030 21499
subst 21467 21479 21468 21496 21500
subst 21467 21468 21231 21478 21501
* 21466 21395
refl 21503
law 21504
subst 21465 21466 21231 21502 21505
subst 20766 21396 21233 21463 21506
subst 20766 21233 20774 21393 21507
subst 20766 20774 20777 21230 21508
subst 20761 193 5 20762 21509
mp 20754 20755 21510
intro 21511
mp 20751 2385 21512
intro 21513
gen 21514
mp 196 20745 21515
intro 21516
dne 21517
intro 21518
gen 21519
mp 571 20743 21520
intro 21521
imp 551 89
all 21523
= 16239 17
imp 21525 89
all 21526
imp 21527 89
imp 21528 89
imp 834 21529
imp 21530 89
imp 21531 89
all 21532
imp 21533 89
* 193 5
spec 541 21535 2385
spec 21534 17 21536
imp 842 89
all 21538
imp 21539 89
spec 21538 1 2385
imp 16246 842
* 604 1
+ 21543 5
= 21544 382
imp 21545 89
all 21546
imp 21547 89
imp 21548 89
imp 14099 21549
imp 21550 89
imp 21551 14108
all 21552
= 544 344
imp 21554 89
all 21555
imp 21556 89
imp 21557 89
imp 270 21558
imp 21559 89
= 344 272
imp 21561 89
all 21562
imp 21563 89
imp 21564 89
imp 270 21565
imp 21566 89
imp 21560 21567
all 21568
all 21569
spec 555 112 2385
spec 21570 17 21571
spec 21553 5 21572
spec 21542 1 21573
mp 551 21574 2385
mp 279 21541 21575
intro 21576
mp 21540 2385 21577
intro 21578
gen 21579
mp 21524 21537 21580
intro 21581
dne 21582
gen 21583
gen 21584
gen 21585
mp 562 21522 21586
intro 21587
mp 550 2385 16385
intro 21589
dne 21590
mp 270 2385 21591
mp 548 2385 2385
intro 21593
intro 21594
mp 550 2385 21595
intro 21596
dne 21597
spec 687 1 2385
= 1 16398
subst 21600 544 127 2385 16406
subst 12585 544 272 16407 21601
mp 273 21599 21602
intro 21603
mp 689 2385 21604
intro 21605
gen 21606
mp 547 21598 21607
intro 21608
dne 21609
mp 276 21592 21610
intro 21611
intro 21612
gen 21613
gen 21614
gen 21615
gen 21616
mp 556 21588 21617
intro 21618
= 530 168
imp 21620 89
all 21621
imp 21622 89
imp 21623 89
imp 528 21624
imp 21625 89
imp 21626 89
all 21627
imp 21628 89
imp 540 21629
all 21630
= 7 168
imp 21632 89
all 21633
imp 21634 89
+ 1403 5
= 21636 0
imp 21637 89
all 21638
imp 21639 89
imp 21640 89
imp 21635 21641
imp 21642 89
imp 21643 89
all 21644
imp 21645 89
ind 540
+ 58 0
= 21648 0
imp 21649 89
all 21650
imp 21651 89
imp 21652 89
imp 466 21653
imp 21654 89
spec 21644 0 2385
mp 466 2385 19971
* 193 0
+ 21658 0
= 21659 0
spec 21650 0 2385
* 6 0
+ 21662 0
= 21663 1
mul0 193
law 21665
add0 21658
law 21667
subst 21664 21658 0 21666 21668
mp 21660 21661 21669
intro 21670
mp 21652 21657 21671
intro 21672
mp 21655 21656 21673
intro 21674
mp 21646 21647 21675
+ 789 5
= 21677 380
imp 21678 89
all 21679
imp 21680 89
imp 21681 89
imp 7215 21682
imp 21683 89
imp 21684 89
all 21685
imp 21686 89
mp 534 2385 2385
intro 21688
intro 21689
mp 536 2385 21690
intro 21691
dne 21692
+ 8733 5
= 21694 342
imp 21695 89
all 21696
imp 21697 89
imp 21698 89
imp 19175 21699
imp 21700 89
imp 21701 89
all 21702
imp 21703 89
= 6 380
imp 21705 89
= 2841 342
imp 21707 89
all 21708
imp 21709 89
+ 789 168
= 21711 380
imp 21712 89
all 21713
imp 21714 89
imp 21715 89
imp 21710 21716
imp 21717 89
spec 21702 6 2385
imp 2434 89
imp 21720 6476
imp 2414 21721
spec 210 6 2385
spec 21722 380 21723
mp 15608 21724 2385
mp 21706 21725 2385
mp 21710 2385 21726
+ 529 6
= 21728 168
spec 21713 1 2385
+ 786 168
= 21731 1
s 530
s 16428
= 21734 193
refl 21733
law 21736
subst 21735 530 17 2385 21737
addS 529 5
law 21739
subst 21732 21733 168 21738 21740
mp 21729 21730 21741
intro 21742
mp 21715 21727 21743
intro 21744
mp 21718 21719 21745
intro 21746
mp 21704 2385 21747
intro 21748
+ 789 0
= 21750 380
imp 21751 89
all 21752
imp 21753 89
imp 21754 89
imp 8595 21755
imp 21756 89
spec 21702 0 2385
spec 466 112 2385
mp 8595 2385 21759
* 380 193
+ 21761 0
= 21762 168
spec 21752 193 2385
+ 16831 0
= 21765 1
+ 529 380
= 16676 1
+ 64 1
+ 64 168
= 21769 21770
= 1 342
= 1 168
refl 6
law 21774
subst 21773 6 380 2385 21775
refl 380
law 21777
subst 21772 380 6 21776 21778
+ 58 6
refl 21780
law 21781
subst 21771 6 380 21779 21782
subst 21768 21728 168 21741 21783
mulS 380 1
law 21785
add0 21761
law 21787
subst 21766 21761 21767 21786 21788
subst 21766 21767 168 21784 21789
mp 21763 21764 21790
intro 21791
mp 21754 21760 21792
intro 21793
mp 21757 21758 21794
intro 21795
mp 21704 2385 21796
intro 21797
mp 21706 21749 21798
intro 21799
dne 21800
mp 21704 2385 21801
intro 21802
gen 21803
mp 533 21693 21804
intro 21805
dne 21806
intro 21807
mp 536 2385 16567
intro 21809
dne 21810
mp 528 21808 21811
mp 21687 2385 21812
intro 21813
gen 21814
mp 539 2385 21815
intro 21816
dne 21817
intro 21818
gen 21819
mp 21631 21676 21820
gen 21821
mp 542 21619 21822
intro 21823
imp 6481 510
imp 235 21825
all 21826
imp 21827 514
imp 21828 89
imp 21829 89
imp 235 21830
imp 21831 89
imp 21832 89
all 21833
imp 21834 89
imp 522 21835
all 21836
imp 5930 510
imp 235 21838
all 21839
imp 21840 200
imp 21841 89
imp 21842 89
imp 235 21843
imp 21844 89
imp 21845 89
all 21846
imp 21847 89
ind 522
= 59 168
imp 21850 89
all 21851
imp 21852 89
imp 5930 21853
imp 235 21854
all 21855
imp 102 89
imp 21856 21857
imp 21858 89
imp 21859 89
imp 466 21860
imp 21861 89
spec 21846 193 2385
= 231 0
imp 21864 89
all 21865
imp 21866 89
spec 181 0 2385
spec 2630 1 2631
spec 2629 0 21869
mp 235 21870 2385
mp 5930 21871 2385
mp 21867 21868 21872
intro 21873
dne 21874
intro 21875
intro 21876
gen 21877
mp 21856 2385 21878
mp 102 21879 16221
intro 21880
mp 21859 21657 21881
intro 21882
mp 21862 21863 21883
intro 21884
mp 21848 21849 21885
= 8 342
imp 21887 89
all 21888
imp 21889 89
imp 21890 510
imp 235 21891
all 21892
imp 853 89
imp 21893 21894
imp 21895 89
imp 21896 89
imp 235 21897
imp 21898 89
imp 21899 89
all 21900
imp 21901 89
* 5 168
= 231 21903
imp 21904 89
all 21905
imp 21906 89
* 17 380
= 59 21908
imp 21909 89
all 21910
imp 21911 89
imp 6481 21912
imp 235 21913
all 21914
= 113 21903
imp 21916 89
all 21917
imp 21918 89
imp 21919 89
imp 21915 21920
imp 21921 89
imp 21922 89
imp 21907 21923
imp 21924 89
spec 21900 21208 2385
= 231 168
imp 21927 89
all 21928
imp 21929 89
spec 478 1 2385
spec 477 6 21931
mp 235 21932 2385
spec 466 5 2385
mp 21930 21933 21934
mp 21907 2385 21935
imp 21773 89
= 70 112
imp 21938 89
all 21939
imp 21940 89
= 70 148
imp 21942 89
all 21943
imp 21944 89
imp 21941 21945
spec 491 1 2385
spec 490 5 21947
spec 21946 168 21948
imp 587 639
imp 235 21950
spec 21951 1 2385
mp 235 21952 2385
spec 493 17 19293
spec 209 168 16919
mp 6481 21955 2385
mp 21937 21956 2385
mp 528 21954 21957
mp 506 21953 21958
mp 510 21949 21959
mp 21912 2385 21960
intro 21961
= 64 21903
spec 21910 5 2385
= 2589 21908
subst 5992 1 168 2385 5994
* 1 380
= 529 21967
spec 66 168 2385
spec 21968 5 21969
subst 21965 168 1 21966 21970
mp 21963 21964 21971
intro 21972
mp 21912 2385 21973
intro 21974
mp 21937 21962 21975
intro 21976
dne 21977
intro 21978
intro 21979
gen 21980
mp 21915 2385 21981
= 8 21903
imp 21983 89
all 21984
imp 21985 89
spec 15405 1 15406
spec 2650 21208 21987
mp 121 21988 2385
spec 501 1 2385
spec 500 6 21990
mp 21930 21991 21934
mp 21986 21989 21992
mp 21919 21982 21993
intro 21994
mp 21922 21936 21995
intro 21996
mp 21925 21926 21997
intro 21998
intro 21999
mp 121 2385 2385
intro 22001
intro 22002
mp 515 2385 22003
intro 22004
dne 22005
mp 121 22000 22006
intro 22007
mp 513 2385 2385
intro 22009
intro 22010
mp 515 2385 22011
intro 22012
dne 22013
mp 513 22008 22014
intro 22015
mp 516 2385 2385
intro 22017
intro 22018
mp 518 2385 22019
intro 22020
dne 22021
mp 516 22016 22022
intro 22023
mp 518 2385 15574
intro 22025
dne 22026
mp 235 22024 22027
intro 22028
mp 519 22029 2385
mp 21902 2385 22030
intro 22031
gen 22032
mp 521 2385 22033
intro 22034
dne 22035
intro 22036
gen 22037
mp 21837 21886 22038
gen 22039
mp 524 21824 22040
intro 22041
+ 17569 1
= 22043 69
imp 22044 89
all 22045
imp 22046 89
= 25 17569
imp 22048 89
all 22049
imp 22050 89
= 113 18335
imp 22052 89
all 22053
imp 22054 89
+ 18335 1
= 22056 5
imp 22057 89
all 22058
imp 22059 89
imp 22060 121
imp 22055 22061
spec 2651 7661 2652
spec 22062 59 22063
= 5 7661
spec 16926 7661 16927
= 1 17569
refl 7661
law 22068
subst 22067 7661 5 17587 22069
mp 22065 22066 22070
mp 22051 22064 22071
= 22056 148
imp 22073 89
all 22074
imp 22075 89
imp 235 22076
imp 6952 22077
= 147 18346
imp 22079 89
all 22080
imp 22081 89
imp 108 22082
imp 3453 22083
all 22084
+ 7755 1
= 22086 148
imp 22087 89
all 22088
imp 22089 89
imp 108 22090
imp 2725 22091
all 22092
all 22093
spec 157 5 2385
spec 22094 5 22095
spec 22085 51 22096
spec 22078 1 22097
mp 2519 22098 2547
mp 235 22099 2385
mp 22047 22072 22100
intro 22101
gen 22102
gen 22103
mp 502 22042 22104
intro 22105
+ 2445 1
= 22107 2441
imp 22108 89
all 22109
imp 22110 89
= 10010 18
imp 22112 89
all 22113
imp 22114 89
imp 22115 2648
all 22116
spec 166 5 2385
spec 22117 1 22118
spec 164 51 22119
= 169 2441
imp 22121 89
all 22122
imp 22123 89
= 22107 168
imp 22125 89
all 22126
imp 22127 89
+ 3374 1
= 22129 380
imp 22130 89
all 22131
imp 22132 89
= 22129 5
imp 22134 89
all 22135
imp 22136 89
imp 2414 22137
imp 22133 22138
+ 3379 1
= 22140 17
imp 22141 89
all 22142
imp 22143 89
= 22140 5
imp 22145 89
all 22146
imp 22147 89
imp 108 22148
imp 22144 22149
all 22150
spec 125 2441 2385
spec 22151 6 22152
spec 22139 20011 22153
= 2441 6
imp 2447 22137
spec 110 2441 2385
spec 22156 6 22157
subst 21773 6 2438 2472 21775
subst 2447 2438 6 22159 2444
mp 22155 22158 22160
mp 22128 22154 22161
= 7 2441
imp 22163 89
all 22164
imp 22165 89
= 381 168
imp 22167 89
all 22168
imp 22169 89
imp 186 2414
imp 22170 22171
spec 2427 193 2430
spec 22172 20011 22173
mp 173 22174 2385
= 193 20011
imp 20010 186
spec 110 193 2385
spec 22177 20011 22178
subst 20014 20011 231 20013 20028
subst 20010 231 20011 22180 20030
mp 22176 22179 22181
mp 22166 22175 22182
mp 22124 22162 22183
mp 22111 22120 22184
intro 22185
gen 22186
gen 22187
mp 495 22106 22188
intro 22189
= 11017 572
imp 22191 89
all 22192
imp 22193 89
* 112 64
= 22195 69
spec 22192 64 2385
* 127 7750
= 22198 1
* 480 5
* 18346 17
= 22201 2589
refl 22200
law 22203
subst 22202 480 17 2385 22204
= 1 22201
spec 11002 1 11003
spec 18381 5 22207
subst 22206 22200 22195 22208 22204
subst 22199 22200 69 22205 22209
mp 22196 22197 22210
intro 22211
mp 22194 2385 22212
intro 22213
gen 22214
mp 483 2385 22215
intro 22216
dne 22217
intro 22218
gen 22219
gen 22220
gen 22221
mp 492 22190 22222
intro 22223
+ 19567 1
= 22225 69
imp 22226 89
all 22227
imp 22228 89
= 231 19567
imp 22230 89
all 22231
imp 22232 89
= 22225 5
imp 22234 89
all 22235
imp 22236 89
imp 22237 235
imp 22233 22238
spec 2630 19567 2631
spec 22239 59 22240
= 51 19567
= 51 1
imp 22243 235
spec 110 51 2385
spec 22244 19567 22245
= 1 19567
refl 19567
law 22248
subst 22247 19567 51 19582 22249
mp 22242 22246 22250
mp 22233 22241 22251
= 22225 148
imp 22253 89
all 22254
imp 22255 89
imp 235 22256
imp 716 22257
= 17114 18346
imp 22259 89
all 22260
imp 22261 89
imp 108 22262
imp 583 22263
all 22264
spec 17129 5 17130
spec 22265 51 22266
spec 22258 1 22267
mp 471 22268 2385
mp 235 22269 2385
mp 22229 22252 22270
intro 22271
intro 22272
gen 22273
gen 22274
mp 479 22224 22275
intro 22276
imp 97 466
spec 175 0 2385
spec 22278 1 22279
mp 97 22280 5958
gen 22281
mp 467 22277 22282
intro 22283
= 51 252
imp 22285 89
all 22286
imp 22287 89
imp 22288 89
imp 250 22289
imp 22290 89
= 51 272
imp 22292 89
all 22293
imp 22294 89
imp 22295 89
imp 270 22296
imp 22297 89
= 51 291
imp 22299 89
all 22300
imp 22301 89
imp 22302 89
imp 289 22303
imp 22304 89
imp 22298 22305
imp 447 22306
all 22307
all 22308
imp 22291 89
imp 22309 22310
imp 22311 89
imp 22312 89
imp 22291 22313
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
spec 460 51 2385
s 19567
= 244 22320
imp 22321 89
all 22322
imp 22323 89
* 1 22320
+ 22325 51
= 51 22326
imp 22327 89
all 22328
imp 22329 89
imp 22330 89
imp 22324 22331
imp 22332 89
* 168 51
s 22334
= 7 22335
imp 22336 89
all 22337
imp 22338 89
* 1 22335
+ 22340 5
= 51 22341
imp 22342 89
all 22343
imp 22344 89
imp 22345 89
imp 22339 22346
imp 22347 89
* 283 51
s 22349
= 282 22350
imp 22351 89
all 22352
imp 22353 89
* 1 22350
+ 22355 280
= 51 22356
imp 22357 89
all 22358
imp 22359 89
imp 22360 89
imp 22354 22361
imp 22362 89
imp 22348 22363
imp 447 22364
all 22365
all 22366
imp 22333 89
imp 22367 22368
imp 22369 89
imp 22370 89
imp 22333 22371
imp 22372 89
spec 22316 51 2385
+ 243 0
= 22375 22320
spec 22322 0 2385
= 22375 1
= 1 22320
= 22320 1
= 22320 193
refl 22320
law 22382
subst 22381 19567 51 19582 22383
subst 22380 243 2557 2606 22384
subst 22379 22320 2557 22385 22383
+ 2557 0
add0 2557
law 22388
= 22375 20016
refl 22375
law 22391
subst 22390 243 2557 2606 22392
subst 22378 22387 2557 22389 22393
subst 22378 2557 22320 22386 22394
mp 22376 22377 22395
intro 22396
mp 22324 2385 22397
* 0 22320
+ 22399 51
= 51 22400
spec 22328 0 2385
= 1 22400
= 22400 1
+ 0 51
spec 3 51 2385
= 22400 20011
= 22399 1
* 0 2557
spec 49 2557 2385
= 22399 48
refl 22399
law 22412
subst 22411 22320 2557 22385 22413
subst 22408 22409 0 22410 22414
refl 22400
law 22416
subst 22407 22399 0 22415 22417
subst 22404 22405 51 22406 22418
subst 22403 22400 51 22419 22417
mp 22401 22402 22420
intro 22421
mp 22330 22398 22422
intro 22423
mp 22333 2385 22424
mp 22367 2385 15652
mp 22333 22426 22424
intro 22427
mp 22370 22425 22428
intro 22429
mp 22373 22374 22430
intro 22431
mp 22318 22319 22432
intro 22433
mp 462 22284 22434
intro 22435
intro 5799
mp 239 2385 22437
spec 2427 1 2430
spec 19069 5 22439
mp 186 22440 2385
mp 204 22441 2385
mp 7374 15638 22442
intro 22443
dne 22444
intro 22445
mp 437 22438 22446
intro 22447
intro 22448
gen 22449
gen 22450
mp 443 22436 22451
intro 22452
spec 5108 1 5109
mp 235 22454 2385
mp 5099 22455 5995
intro 22456
mp 192 6007 22457
intro 22458
gen 22459
mp 237 22453 22460
intro 22461
imp 117 89
= 221 220
* 112 193
= 220 22465
imp 22466 6522
imp 1770 22467
= 22465 221
= 112 5
imp 22469 22470
imp 2648 22471
all 22472
spec 226 5 2385
spec 22473 17 22474
spec 22468 1 22475
imp 21894 587
spec 206 17 2385
spec 22477 5 22478
mp 22463 22479 2385
mp 598 22476 22480
* 112 6
= 1 22482
refl 220
law 22484
subst 22483 220 221 2385 22485
mp 22464 22481 22486
subst 6943 5 17 22487 7201
mp 37 2385 22488
intro 22489
= 22465 220
imp 22491 6520
imp 132 22492
* 127 193
= 22494 221
= 127 5
imp 22495 22496
imp 15402 22497
all 22498
spec 226 17 2385
spec 22499 5 22500
spec 22493 1 22501
mp 117 22502 2385
mp 222 22503 2385
mp 37 2385 22504
intro 22505
mp 22463 22490 22506
intro 22507
dne 22508
intro 22509
gen 22510
gen 22511
gen 22512
mp 230 22462 22513
intro 22514
= 21208 0
= 127 128
= 1 3384
refl 3382
law 22519
subst 22518 3382 112 3388 22520
subst 22517 0 1 5995 22521
subst 7742 113 17 2385 22522
intro 22523
= 21769 0
= 11270 0
imp 22526 191
spec 218 64 2385
spec 22527 1 22528
+ 7750 5
= 22530 1
= 1 21903
mulS 1 5
law 22533
refl 21208
law 22535
subst 22532 21208 21769 22534 22536
subst 22531 21208 0 2385 22537
mp 22525 22529 22538
mp 191 22524 22539
intro 22540
+ 22482 21208
+ 22482 0
= 22542 22543
+ 1 21903
= 22545 20016
= 21903 0
imp 22546 22547
+ 1 21908
= 22549 13
= 21908 5
imp 22550 22551
all 22552
spec 46 21208 2385
spec 22553 0 22554
spec 22548 22482 22555
* 127 168
+ 22557 21903
= 22558 1
* 113 6
* 2526 168
= 22561 1
* 17 6
* 112 168
= 22564 1
+ 22557 0
= 1 22566
add0 22482
law 22568
refl 22543
law 22570
subst 22567 22543 22482 22569 22571
= 1 22557
refl 22482
law 22574
subst 22573 22482 22563 2385 22575
subst 22565 22482 22543 22572 22576
* 1 168
= 22561 22578
refl 22560
law 22580
subst 22579 113 17 2385 22581
subst 22562 22563 22543 22577 22582
+ 10504 112
+ 64 22584
+ 1 22585
= 1 22561
* 3446 2438
* 3410 19986
= 22589 1
+ 1 64
+ 22591 22584
+ 20242 1
+ 5 11270
= 22593 22594
spec 22 64 17516
spec 22595 22584 22596
* 1 2438
* 112 2438
+ 22598 22599
* 5 19986
* 127 19986
+ 22601 22602
= 22603 1
+ 22591 22599
+ 20242 22602
= 22606 22593
= 22602 1
+ 112 10504
spec 3376 10504 3377
+ 18335 148
* 127 51
+ 22612 146
= 22613 1
+ 112 148
+ 127 146
= 22616 128
refl 22615
law 22618
subst 22617 148 10504 18837 22619
= 22613 20552
spec 53 112 2385
refl 22611
law 22623
subst 22621 18335 112 22622 22624
subst 22614 22615 22609 22620 22625
* 127 231
+ 22612 11017
= 22627 22628
spec 20320 51 20321
spec 22629 5 22630
subst 22608 22611 22609 22626 22631
subst 22608 22609 22584 22610 22632
refl 22605
law 22634
subst 22607 22599 22584 22633 22635
+ 1 22602
= 22603 22637
= 22601 1
+ 52 64
+ 7661 7750
+ 1 7750
= 22641 22642
refl 22640
law 22644
subst 22643 52 1 7664 22645
spec 17629 5 17630
subst 22639 22640 22591 22646 22647
refl 22600
law 22649
subst 22638 22598 22591 22648 22650
subst 22604 22605 22592 22636 22651
* 3410 1
+ 59 11017
= 22653 22654
spec 79 112 17640
spec 22655 2438 22656
subst 22590 22600 22592 22652 22657
subst 22590 22592 22586 22597 22658
* 3446 6
* 3410 168
= 22661 22653
refl 22660
law 22663
subst 22662 6 2438 2472 22664
spec 3376 1 3377
subst 22579 113 3446 22666 22581
subst 22562 22660 22588 22665 22667
subst 22562 22588 22586 22659 22668
subst 22587 22560 22586 22669 22581
+ 22584 22591
+ 10550 127
+ 22672 20242
= 22673 1
+ 64 112
+ 1 22675
+ 10504 22676
+ 7750 127
+ 5 22678
+ 10550 22679
= 22680 1
+ 10504 22675
+ 1 22682
+ 10550 22678
+ 5 22684
= 22685 8
+ 10550 11270
+ 7750 19445
= 22687 22688
spec 20444 64 20445
spec 22689 112 22690
refl 22683
law 22692
subst 22686 22682 22585 22691 22693
spec 20444 1 20445
spec 19447 22675 22695
subst 22681 22683 22586 22694 22696
+ 112 22591
+ 10504 22698
+ 127 20242
+ 10550 22700
= 22701 19445
= 22700 1
+ 112 64
+ 1 22704
+ 127 7750
+ 5 22706
= 22707 8
spec 3376 64 3377
refl 22705
law 22710
subst 22708 22704 22675 22709 22711
spec 17959 64 17960
subst 22703 22705 22676 22712 22713
refl 22699
law 22715
subst 22702 22698 22676 22714 22716
+ 22672 1
+ 10550 128
= 22718 22719
+ 10506 5
+ 22721 1
= 22722 20440
all 22723
spec 23 10504 2385
spec 22724 112 22725
spec 22720 22591 22726
subst 22674 22699 22677 22717 22727
subst 22674 22677 22586 22697 22728
+ 22584 21208
+ 22672 21903
= 22731 22718
= 21903 1
= 21903 59
subst 22734 6 2438 2472 22536
subst 22733 22598 22591 22648 22735
refl 22730
law 22737
subst 22732 21208 22591 22736 22738
= 22558 22545
= 22557 1
= 22557 11017
subst 22742 6 2438 2472 22575
subst 22741 22599 22584 22633 22743
refl 22542
law 22745
subst 22740 22482 22584 22744 22746
subst 22559 22730 22671 22739 22747
subst 22559 22671 22586 22729 22748
subst 22559 22586 22560 22670 22749
subst 22559 22560 22543 22583 22750
mp 22544 22556 22751
mp 22516 22541 22752
mp 6520 2385 22753
intro 22754
gen 22755
mp 116 2385 22756
intro 22757
dne 22758
intro 22759
intro 22760
gen 22761
gen 22762
gen 22763
mp 227 22515 22764
intro 22765
+ 5 193
= 22767 0
= 193 0
imp 22768 22769
imp 217 22770
all 22771
= 20016 0
imp 22773 238
ind 217
mp 22774 22775 22437
= 9 0
nz 8
law 22778
s 18
= 22780 1
+ 17 6
= 1 22782
addS 5 1
law 22784
refl 22767
law 22786
subst 22783 22767 9 22785 22787
subst 22781 22767 0 2385 22788
mp 22777 22779 22789
intro 22790
dne 22791
intro 22792
intro 22793
gen 22794
mp 22772 22776 22795
gen 22796
mp 219 22766 22797
intro 22798
spec 14583 1 14584
mp 108 22800 2385
mp 187 22801 2385
mp 186 22440 22802
mp 204 22803 2385
mp 7374 15638 22804
intro 22805
dne 22806
intro 22807
intro 22808
gen 22809
gen 22810
mp 215 22799 22811
intro 22812
spec 1763 1 2385
= 6615 1
= 1 133
refl 135
law 22817
subst 22816 135 17 2385 22818
subst 3594 17 135 22819 4433
= 6615 128
+ 51 3446
+ 112 193
+ 127 6
= 1 22824
= 22824 1
+ 112 231
+ 127 2438
= 22828 1
+ 51 113
+ 51 2526
= 22831 231
refl 22830
law 22833
subst 22832 113 3446 22666 22834
+ 127 231
+ 51 128
= 22836 22837
spec 17950 51 17951
spec 22838 1 22839
subst 22829 22830 22822 22835 22840
= 22824 128
refl 22823
law 22843
subst 22842 193 231 20030 22844
subst 22826 22827 22822 22841 22845
subst 22825 22823 22822 22846 22844
+ 3371 1
+ 17702 5
= 22849 1
+ 17702 1
= 22851 22837
spec 9583 112 9584
spec 22852 1 22853
subst 22850 22830 22822 22835 22854
= 6615 13
refl 381
law 22857
subst 22856 380 3371 3406 22858
subst 22815 22848 22822 22855 22859
subst 22815 22822 22823 22847 22860
subst 22821 193 5 20762 22861
subst 22815 135 17 22820 22862
mp 1728 22814 22863
intro 22864
mp 1765 2385 22865
intro 22866
gen 22867
mp 196 6008 22868
intro 22869
dne 22870
mp 1731 2385 22871
intro 22872
= 112 113
= 1 3382
refl 2450
law 22876
subst 22875 2450 17 20390 22877
subst 22874 0 1 5995 22878
subst 4516 25 5 2385 22879
mp 37 2385 22880
intro 22881
dne 22882
mp 1731 2385 22883
intro 22884
mp 192 22873 22885
intro 22886
dne 22887
mp 1731 2385 22888
intro 22889
gen 22890
mp 107 2385 22891
intro 22892
dne 22893
intro 22894
intro 22895
gen 22896
gen 22897
mp 211 22813 22898
intro 22899
imp 1314 6449
all 22901
imp 206 22902
all 22903
imp 97 89
imp 22905 5930
all 22906
ind 206
mp 97 2385 5958
intro 22909
dne 22910
intro 22911
gen 22912
mp 22907 22908 22913
spec 175 1 2385
spec 174 17 22915
spec 22477 1 2385
= 343 6
imp 22918 89
all 22919
imp 22920 89
imp 853 22921
spec 175 17 2385
spec 22922 1 22923
mp 121 22924 2385
subst 2424 193 5 20762 22925
mp 1731 2385 22926
intro 22927
mp 514 22917 22928
mp 506 22916 22929
subst 21890 193 5 20762 22930
mp 5843 2385 22931
intro 22932
gen 22933
mp 196 6008 22934
intro 22935
dne 22936
mp 6449 2385 22937
intro 22938
spec 97 6 2385
subst 6481 0 1 5995 22940
mp 6449 2385 22941
intro 22942
mp 192 22939 22943
intro 22944
dne 22945
intro 22946
gen 22947
intro 22948
gen 22949
mp 22904 22914 22950
mp 207 22900 22951
intro 22952
imp 22769 89
= 6 193
imp 22955 89
all 22956
imp 22957 89
imp 22954 22958
imp 198 22959
all 22960
imp 238 89
= 0 193
imp 22963 89
all 22964
imp 22965 89
imp 22962 22966
ind 198
mp 238 2385 5799
intro 22969
dne 22970
intro 22971
mp 22967 22968 22972
= 193 193
spec 22956 1 2385
refl 193
law 22976
mp 22974 22975 22977
intro 22978
intro 22979
intro 22980
gen 22981
mp 22961 22973 22982
mp 199 22953 22983
intro 22984
spec 110 1 2385
spec 109 5 22986
subst 6943 5 1 2385 7201
mp 5992 22987 22988
mp 204 22441 22989
mp 7374 15638 22990
intro 22991
intro 22992
gen 22993
gen 22994
mp 190 22985 22995
intro 22996
nz 1
law 22998
= 22767 2448
+ 1 6
= 23001 20016
= 6 0
imp 23002 23003
+ 1 168
= 23005 13
= 168 5
imp 23006 23007
all 23008
spec 46 193 2385
spec 23009 0 23010
spec 23004 5 23011
= 22782 1
= 1 2450
refl 2448
law 23015
subst 23014 2448 5 2454 23016
subst 19985 5 2448 23017 2385
+ 17 2438
= 23019 1
+ 17 231
= 23021 19995
spec 17795 51 17796
spec 23022 1 23023
subst 23020 9581 19982 19993 23024
= 22782 25
subst 23026 193 231 20030 22787
subst 23013 18931 19982 23025 23027
subst 23013 19982 7 20005 23028
subst 23013 7 2448 23018 23029
mp 23000 23012 23030
mp 22769 22999 23031
mp 89 2385 23032
intro 23033
gen 23034
mp 179 2385 23035
intro 23036
dne 23037
intro 23038
gen 23039
mp 182 22997 23040
intro 23041
spec 22168 1 2385
= 5003 193
= 1 135
refl 25
law 23046
subst 23045 25 5 2385 23047
subst 6943 5 25 23048 7201
= 5003 1
+ 51 42
s 25
= 1 5004
= 5004 1
+ 42 51
+ 5 112
+ 23056 51
= 23057 1
+ 1 19986
spec 18932 17 18934
+ 1 2445
+ 5 3374
= 23062 8
refl 23061
law 23064
subst 23063 2445 19986 20385 23065
+ 23056 1
= 23067 17793
spec 22 17 17516
spec 23068 51 23069
subst 23058 23061 23059 23066 23070
subst 23058 23059 23051 23060 23071
s 42
= 1 23057
+ 42 0
s 23075
+ 23056 0
s 23077
= 23078 193
add0 42
law 23080
refl 23076
law 23082
subst 23079 23075 42 23081 23083
addS 42 0
law 23085
subst 23058 23076 23073 23084 23086
refl 23055
law 23088
subst 23074 23055 23073 23087 23089
= 5004 193
spec 15411 1 15412
refl 23052
law 23093
subst 23091 25 42 23092 23094
subst 23054 23073 23055 23090 23095
subst 23054 23055 23051 23072 23096
subst 23053 23052 23051 23097 23094
+ 3371 5
= 23099 1
+ 51 135
= 23101 231
refl 19995
law 23103
subst 23102 25 42 23092 23104
= 22848 22830
spec 9583 17 9584
spec 23106 1 23107
subst 23100 19995 23051 23105 23108
= 5003 13
refl 169
law 23111
subst 23110 168 19986 20400 23112
subst 23050 19994 23051 23109 23113
subst 23050 23051 23052 23098 23114
subst 23044 25 5 23049 23115
mp 170 23043 23116
intro 23117
mp 22170 2385 23118
intro 23119
gen 23120
mp 107 2385 23121
intro 23122
dne 23123
intro 23124
gen 23125
gen 23126
mp 176 23042 23127
intro 23128
spec 130 1 2385
+ 113 5
= 23131 18
= 10010 113
= 2526 112
imp 23133 23134
= 15116 8
= 15115 5
imp 23136 23137
all 23138
spec 40 113 2385
spec 23139 17 23140
spec 23135 5 23141
+ 2526 17
= 23143 1
+ 1 23056
+ 133 5
= 1 23146
= 23146 1
+ 17 127
+ 23149 5
= 23150 1
+ 5 3446
spec 32 112 17811
+ 17 2526
= 23154 25
refl 17793
law 23156
subst 23155 113 3446 22666 23157
+ 23149 1
+ 17 128
= 23159 23160
spec 17475 112 17476
spec 23161 1 23162
subst 23151 17793 23152 23158 23163
subst 23151 23152 23145 23153 23164
= 23146 13
spec 3376 5 3377
refl 159
law 23168
subst 23166 135 23056 23167 23169
subst 23148 23067 23145 23165 23170
subst 23147 159 23145 23171 23169
+ 3446 5
+ 3410 17
= 23174 1
+ 1 135
+ 5 133
= 23177 8
refl 23176
law 23179
subst 23178 135 23056 23167 23180
= 3411 17958
spec 22 112 17516
spec 23182 5 23183
subst 23175 23176 23145 23181 23184
= 23143 42
refl 23131
law 23187
subst 23186 113 3446 22666 23188
subst 23144 23173 23145 23185 23189
subst 23144 23145 159 23172 23190
subst 23144 159 18 2385 23191
mp 23132 23142 23192
mp 114 23130 23193
intro 23194
mp 132 2385 23195
intro 23196
gen 23197
mp 162 2385 23198
intro 23199
dne 23200
intro 23201
gen 23202
gen 23203
gen 23204
mp 167 23129 23205
intro 23206
+ 11006 1
= 23208 146
imp 23209 89
all 23210
imp 23211 89
+ 11008 1
= 23213 11006
imp 23214 89
all 23215
imp 23216 89
+ 10504 11017
+ 11006 23218
= 23219 146
spec 23215 23218 2385
+ 10550 64
+ 11008 23222
= 23223 7784
= 1 17373
refl 698
law 23226
subst 23225 698 127 2385 23227
subst 5144 127 698 23228 5146
* 17373 5
+ 10550 23230
+ 11008 23231
* 17373 1
= 23232 23233
= 1 2526
refl 113
law 23236
subst 23235 113 17 2385 23237
subst 3594 17 113 23238 4433
= 23232 1
+ 10504 10506
+ 11046 23241
+ 64 23242
* 698 113
* 17373 2526
= 1 23245
= 23245 1
+ 5 241
* 23248 3446
+ 17 382
* 23250 3410
= 23251 1
+ 64 10504
+ 11046 10506
+ 23253 23254
+ 7750 10550
+ 8420 10523
+ 23256 23257
= 23258 1
+ 10504 23254
+ 64 23260
+ 10550 23257
+ 7750 23262
= 23263 11270
+ 10550 17447
+ 8420 19445
= 23265 23266
spec 20444 11046 20445
spec 23267 10506 23268
refl 23261
law 23270
subst 23264 23260 23242 23269 23271
+ 23256 1
= 23273 22688
spec 12178 10504 12179
spec 23274 23254 23275
subst 23259 23261 23243 23272 23276
* 5 3446
* 241 3446
+ 23278 23279
* 17 3410
* 382 3410
+ 23281 23282
= 23283 1
+ 23253 23279
+ 23256 23282
= 23286 23273
= 23282 1
+ 11054 11006
+ 8428 11008
= 23290 1
+ 11046 11006
+ 8420 11008
= 23293 17447
refl 23292
law 23295
subst 23294 11006 10506 11011 23296
+ 1 11008
= 23290 23298
refl 23289
law 23300
subst 23299 11054 11046 11059 23301
subst 23291 23292 23254 23297 23302
* 382 8
+ 8428 7734
= 23304 23305
spec 11134 1 11135
spec 23306 112 23307
subst 23288 23289 23254 23303 23308
refl 23285
law 23310
subst 23287 23279 23254 23309 23311
+ 1 23282
= 23283 23313
= 23281 1
+ 59 10504
+ 69 10550
= 23317 20264
refl 23316
law 23319
subst 23318 59 64 5157 23320
spec 72 112 11699
subst 23315 23316 23253 23321 23322
refl 23280
law 23324
subst 23314 23278 23253 23323 23325
subst 23284 23285 23255 23312 23326
* 23250 1
+ 70 7734
= 23328 23329
spec 11314 241 11315
spec 23330 3446 23331
subst 23252 23280 23255 23327 23332
subst 23252 23255 23243 23277 23333
* 23248 113
* 23250 2526
= 23336 23328
refl 23335
law 23338
subst 23337 113 3446 22666 23339
* 1 2526
= 23245 23341
spec 9684 5 9685
refl 23244
law 23344
subst 23342 698 23248 23343 23345
subst 23247 23335 23249 23340 23346
subst 23247 23249 23243 23334 23347
subst 23246 23244 23243 23348 23345
+ 11046 10504
+ 64 23350
+ 10506 23351
+ 8420 10550
+ 7750 23353
+ 10523 23354
= 23355 1
+ 10506 23350
+ 64 23357
+ 10523 23353
+ 7750 23359
= 23360 11270
= 23359 1
+ 10506 10504
+ 11046 23363
+ 10523 10550
+ 8420 23365
= 23366 17447
+ 10523 1
+ 1 10523
= 23368 23369
spec 15 10506 2385
spec 23370 10504 23371
refl 23364
law 23373
subst 23367 23363 23241 23372 23374
+ 10523 17447
+ 8420 23368
= 23376 23377
+ 10544 8
+ 10544 1
+ 5 23380
= 23379 23381
all 23382
spec 34 10506 2385
spec 23383 11046 23384
spec 23378 10504 23385
subst 23362 23364 23242 23375 23386
refl 23358
law 23388
subst 23361 23357 23242 23387 23389
+ 10523 11270
+ 7750 23368
= 23391 23392
spec 23383 64 23384
spec 23393 23350 23394
subst 23356 23358 23243 23390 23395
* 698 1
+ 10504 23397
+ 10506 23398
+ 10523 23231
= 23400 23368
= 23231 1
+ 64 11046
+ 10504 23403
+ 7750 8420
+ 10550 23405
= 23406 1
+ 10504 11046
+ 64 23408
+ 10550 8420
+ 7750 23410
= 23411 11270
spec 20265 11046 20266
refl 23409
law 23414
subst 23412 23408 23350 23413 23415
spec 22689 11046 22690
subst 23407 23409 23351 23416 23417
= 23231 19445
= 23230 1
* 23248 1
* 23250 5
= 23422 1
+ 59 11054
+ 69 8428
= 23425 1
+ 64 11054
+ 7750 8428
= 23428 11270
refl 23427
law 23430
subst 23429 11054 11046 11059 23431
= 23425 11713
refl 23424
law 23434
subst 23433 59 64 5157 23435
subst 23426 23427 23403 23432 23436
spec 23330 1 23331
subst 23423 23424 23403 23437 23438
= 23230 64
refl 23397
law 23441
subst 23440 698 23248 23343 23442
subst 23420 23421 23403 23439 23443
refl 23398
law 23445
subst 23419 23397 23403 23444 23446
subst 23402 23404 23351 23418 23447
refl 23399
law 23449
subst 23401 23398 23351 23448 23450
+ 1 23231
= 23232 23452
+ 11006 23398
refl 23454
law 23455
subst 23453 11006 10506 11011 23456
subst 23240 23399 23352 23451 23457
subst 23240 23352 23243 23396 23458
subst 23240 23243 23244 23349 23459
subst 23234 113 17 23239 23460
subst 23224 698 127 23229 23461
mp 23220 23221 23462
intro 23463
mp 23217 2385 23464
intro 23465
gen 23466
mp 116 2385 23467
intro 23468
dne 23469
mp 23212 2385 23470
intro 23471
gen 23472
mp 131 2385 23473
intro 23474
dne 23475
intro 23476
intro 23477
gen 23478
gen 23479
gen 23480
gen 23481
mp 158 23207 23482
intro 23483
+ 1033 1
= 23485 133
imp 23486 89
all 23487
imp 23488 89
+ 4735 1
= 23490 1033
imp 23491 89
all 23492
imp 23493 89
+ 1033 8
= 23495 133
spec 23492 8 2385
+ 4735 18
= 23498 3446
+ 17373 1
= 23498 23500
= 23498 1
+ 112 241
+ 5 23503
+ 1 23504
+ 698 113
+ 17373 2526
= 1 23507
= 23507 1
+ 23248 3446
+ 23250 3410
= 23511 1
+ 1 23503
+ 5 23513
spec 32 23503 17811
+ 241 3446
+ 5 23516
+ 382 3410
+ 17 23518
= 23519 25
= 23518 1
+ 1 1033
+ 5 4735
= 23523 8
spec 9684 112 9685
refl 23522
law 23526
subst 23524 1033 23503 23525 23527
+ 382 8
+ 5 1104
= 23529 23530
spec 9546 1 9547
spec 23531 112 23532
subst 23521 23522 23513 23528 23533
refl 23517
law 23535
subst 23520 23516 23513 23534 23536
+ 23250 1
+ 17 1104
= 23538 23539
spec 17475 241 17476
spec 23540 3446 23541
subst 23512 23517 23514 23537 23542
subst 23512 23514 23505 23515 23543
+ 23248 113
+ 23250 2526
= 23546 23538
refl 23545
law 23548
subst 23547 113 3446 22666 23549
+ 1 2526
= 23507 23551
refl 23506
law 23553
subst 23552 698 23248 23343 23554
subst 23509 23545 23510 23550 23555
subst 23509 23510 23505 23544 23556
subst 23508 23506 23505 23557 23554
+ 23503 13
+ 127 382
+ 23560 17525
= 23561 1
+ 1 23248
+ 112 23563
+ 5 23250
+ 127 23565
= 23566 1
+ 112 23248
+ 1 23568
+ 127 23250
+ 5 23570
= 23571 8
+ 127 25
= 23573 23160
spec 17950 5 17951
spec 23574 241 23575
refl 23569
law 23577
subst 23572 23568 23504 23576 23578
spec 17959 23248 17960
subst 23567 23569 23505 23579 23580
+ 241 13
+ 112 23582
+ 382 17525
+ 127 23584
= 23585 128
= 23584 1
+ 1 698
+ 5 17373
= 23589 8
refl 23588
law 23591
subst 23590 698 23248 23343 23592
spec 23531 5 23532
subst 23587 23588 23563 23593 23594
refl 23583
law 23596
subst 23586 23582 23563 23595 23597
+ 23560 1
+ 127 1104
= 23599 23600
+ 698 1
= 23602 17947
all 23603
spec 23 112 2385
spec 23604 241 23605
spec 23601 13 23606
subst 23562 23583 23564 23598 23607
subst 23562 23564 23505 23581 23608
+ 23503 8
+ 23560 18
= 23611 23599
refl 23610
law 23613
subst 23612 8 13 17753 23614
+ 1 18
= 23498 23616
refl 23495
law 23618
subst 23617 1033 23503 23525 23619
subst 23502 23610 23559 23615 23620
subst 23502 23559 23505 23609 23621
subst 23502 23505 23506 23558 23622
subst 23501 113 17 23239 23623
subst 23499 698 127 23229 23624
mp 23496 23497 23625
intro 23626
mp 23494 2385 23627
intro 23628
gen 23629
mp 116 2385 23630
intro 23631
dne 23632
mp 23489 2385 23633
intro 23634
gen 23635
mp 131 2385 23636
intro 23637
dne 23638
intro 23639
intro 23640
gen 23641
gen 23642
gen 23643
gen 23644
mp 145 23484 23645
intro 23646
= 10011 17
spec 2723 8 2385
+ 241 18
= 23650 1
= 23650 13
= 1 15115
subst 23653 2526 112 2385 15236
subst 6216 112 2526 23654 6218
+ 1 3410
+ 15115 5
= 1 23657
= 23657 1
+ 3420 5
= 23660 1
+ 5 3375
spec 32 127 17811
+ 17 698
= 23664 25
spec 12158 1 12159
refl 17958
law 23667
subst 23665 128 3375 23666 23668
+ 17 2721
= 3425 23670
spec 17475 127 17476
spec 23671 1 23672
subst 23661 17958 23662 23669 23673
subst 23661 23662 23656 23663 23674
= 23657 13
spec 12158 5 12159
refl 10010
law 23678
subst 23676 2526 3410 23677 23679
subst 23659 3411 23656 23675 23680
subst 23658 10010 23656 23681 23679
+ 127 13
+ 241 17525
= 23684 1
+ 5 15115
= 23686 8
refl 23551
law 23688
subst 23687 2526 3410 23677 23689
all 23531
spec 34 127 2385
spec 23691 1 23692
spec 17949 5 23693
subst 23685 23551 23656 23690 23694
= 23650 2721
refl 10011
law 23697
subst 23696 8 13 17753 23698
subst 23651 23683 23656 23695 23699
subst 23651 23656 10010 23682 23700
subst 23652 2526 112 23655 23701
subst 23651 113 17 23239 23702
mp 23648 23649 23703
intro 23704
mp 2725 2385 23705
intro 23706
gen 23707
mp 116 2385 23708
intro 23709
dne 23710
mp 2648 2385 23711
intro 23712
gen 23713
mp 116 2385 23714
intro 23715
dne 23716
intro 23717
intro 23718
gen 23719
gen 23720
gen 23721
mp 126 23647 23722
intro 23723
= 2448 1
spec 106 0 2385
= 2450 1
subst 23727 5 1 2385 2454
mp 23725 23726 23728
intro 23729
intro 23730
gen 23731
gen 23732
mp 111 23724 23733
intro 23734
= 20011 193
spec 100 51 2385
= 1 6
subst 23738 193 231 20030 22977
subst 20015 231 193 23739 20013
mp 23736 23737 23740
intro 23741
gen 23742
mp 103 23735 23743
intro 23744
spec 95 1 2385
spec 3 1 2385
mp 3 23746 23747
intro 23748
gen 23749
mp 98 23745 23750
intro 23751
= 20016 1
spec 90 0 2385
mp 23753 23754 20020
intro 23755
gen 23756
mp 93 23752 23757
intro 23758
* 69 193
* 17 221
= 23760 23761
imp 84 23762
all 23763
* 5 5153
= 411 23765
ind 84
* 5 0
* 17 0
= 23769 70
= 1 23768
mul0 1
law 23772
refl 5153
law 23774
subst 23771 5153 0 23773 23775
refl 23768
law 23777
subst 23770 0 5153 23776 23778
= 1 23769
mul0 5
law 23781
subst 23780 23768 0 23782 23778
subst 5099 23768 23765 23779 23783
mul0 59
law 23785
subst 5149 0 23765 23784 23786
mp 23766 23767 23787
* 572 6
= 23789 1
+ 82 69
* 572 5
+ 23792 572
= 23793 1
+ 83 69
+ 20685 572
= 23796 1
+ 59 5
* 17 23798
+ 69 17
* 112 23800
= 23801 480
= 1 22563
mulS 5 1
law 23804
refl 221
law 23806
subst 23803 221 23798 23805 23807
refl 23799
law 23809
subst 23802 23798 221 23808 23810
= 1 23801
+ 69 1
* 112 23813
+ 20685 480
= 23814 23815
spec 18349 59 18350
spec 23816 5 23817
subst 23812 23799 23795 23818 23810
subst 23797 23799 23761 23811 23819
= 23793 19791
refl 23791
law 23822
subst 23821 82 83 2385 23823
subst 23794 23795 23761 23820 23824
mulS 69 1
law 23826
subst 23790 23791 23761 23825 23827
intro 23828
gen 23829
mp 23764 23788 23830
gen 23831
gen 23832
mp 87 23759 23833
intro 23834
* 8667 5
= 23836 1
* 1 18
* 5 8667
= 23839 1
+ 2589 64
+ 10504 7750
= 23842 1
+ 70 64
+ 148 7750
+ 148 1
= 23845 23846
spec 66 1 2385
spec 65 5 23848
refl 23844
law 23850
subst 23847 64 59 23849 23851
= 23842 22642
spec 65 17 23848
refl 23841
law 23855
subst 23853 2589 70 23854 23856
subst 23843 23844 77 23852 23857
* 5 113
+ 10504 59
= 23859 23860
spec 73 17 17615
spec 23861 5 23862
subst 23840 23841 77 23858 23863
* 8667 1
* 1 8667
= 23865 23866
spec 66 18 2385
spec 23867 1 23868
subst 23837 23838 77 23864 23869
gen 23870
gen 23871
gen 23872
mp 81 23835 23873
intro 23874
* 17 22767
+ 69 220
= 23876 23877
imp 72 23878
all 23879
* 5 20016
+ 59 23768
= 23881 23882
ind 72
* 17 2448
= 23885 1
= 69 1
+ 59 0
+ 69 0
= 23889 23813
refl 23888
law 23891
subst 23890 0 23768 23783 23892
= 1 23889
add0 59
law 23895
subst 23894 23888 59 23896 23892
subst 23887 23888 23882 23893 23897
= 23885 70
refl 23881
law 23900
subst 23899 20016 1 20020 23901
subst 23886 59 23882 23898 23902
mp 23883 23884 23903
* 112 22782
= 23905 1
* 17 9
* 112 22780
= 23908 1
+ 68 17
* 112 18
+ 23911 112
= 23912 1
+ 71 17
+ 572 148
+ 23915 112
= 23916 1
+ 70 17
+ 69 23918
+ 148 112
+ 572 23920
+ 572 1
= 23921 23922
mulS 17 1
law 23924
subst 22483 220 23918 23925 22485
refl 23919
law 23927
subst 23923 23918 220 23926 23928
+ 23915 1
+ 572 23846
= 23930 23931
+ 12352 5
+ 23933 1
+ 12352 8
= 23934 23935
all 23936
spec 23 69 2385
spec 23937 70 23938
spec 23932 17 23939
subst 23917 23919 23877 23929 23940
= 23912 3446
refl 23910
law 23943
subst 23942 68 71 2385 23944
subst 23913 23914 23877 23941 23945
mulS 17 8
law 23947
subst 23909 23910 23877 23946 23948
= 23905 480
refl 23876
law 23951
subst 23950 22767 9 22785 23952
subst 23906 23907 23877 23949 23953
intro 23954
gen 23955
mp 23880 23904 23956
gen 23957
gen 23958
mp 75 23875 23959
intro 23960
= 221 21535
imp 65 23962
all 23963
= 5153 48
ind 65
= 23768 1
* 0 5
= 1 23968
spec 49 1 2385
refl 48
law 23971
subst 23969 48 0 23970 23972
subst 23967 0 48 23973 23773
mp 23965 23966 23974
= 22563 1
= 23800 1
+ 64 5
= 1 14593
spec 62 1 2385
spec 61 5 23980
refl 21535
law 23982
subst 23979 21535 23978 23981 23983
= 23800 42
refl 23798
law 23986
subst 23985 59 64 2385 23987
subst 23977 23978 21535 23984 23988
subst 23976 23798 21535 23989 23805
intro 23990
gen 23991
mp 23964 23975 23992
gen 23993
mp 67 23961 23994
intro 23995
* 6 193
+ 221 193
= 23997 23998
imp 61 23999
all 24000
+ 5153 0
= 21658 24002
ind 61
= 21662 1
+ 23768 0
= 1 24006
add0 5153
law 24008
refl 24002
law 24010
subst 24007 24002 5153 24009 24011
subst 5099 5153 24002 24012 23776
subst 24005 0 24002 24013 21666
mp 24003 24004 24014
* 168 6
= 24016 1
+ 280 168
= 24018 1
+ 60 6
+ 69 5
+ 24021 168
= 24022 1
+ 60 5
s 24024
+ 24021 17
s 24026
= 24027 1
+ 23798 1
s 24029
+ 23800 5
s 24031
= 24032 1
+ 23798 193
+ 23800 6
= 24035 23001
refl 24034
law 24037
subst 24036 23798 221 23808 24038
= 1 24035
addS 23798 1
law 24041
subst 24040 24034 24030 24042 24038
subst 24033 24034 23998 24039 24043
= 24027 193
+ 24021 1
+ 23813 5
= 24046 24047
+ 668 1
+ 23922 5
= 24049 24050
all 24051
spec 29 59 2385
spec 24052 1 24053
spec 24048 5 24054
refl 24025
law 24056
subst 24045 24024 24029 24055 24057
subst 24028 24030 23998 24044 24058
addS 60 5
law 24060
subst 24023 24025 23998 24059 24061
= 24018 23005
subst 24063 58 60 2385 21782
subst 24019 24020 23998 24062 24064
mulS 6 1
law 24066
subst 24017 21780 23998 24065 24067
intro 24068
gen 24069
mp 24001 24015 24070
gen 24071
mp 63 23996 24072
intro 24073
* 51 193
= 24075 193
imp 56 24076
all 24077
* 51 0
= 24079 0
ind 56
mul0 51
law 24082
mp 24080 24081 24083
* 51 6
= 24085 1
+ 55 51
+ 245 51
= 24088 1
+ 55 0
s 24090
+ 245 0
s 24092
= 24093 1
s 55
= 246 193
refl 24095
law 24097
subst 24096 55 1 2385 24098
= 24093 193
add0 55
law 24101
refl 24091
law 24103
subst 24100 24090 55 24102 24104
subst 24094 24095 193 24099 24105
addS 55 0
law 24107
subst 24089 24091 193 24106 24108
mulS 51 1
law 24110
subst 24086 24087 193 24109 24111
intro 24112
gen 24113
mp 24078 24084 24114
mp 57 24074 24115
intro 24116
= 7661 1
+ 5153 1
+ 23768 5
= 24120 1
= 24120 13
refl 24119
law 24123
subst 24122 5153 0 23773 24124
subst 24121 2 1 23747 24125
mulS 1 0
law 24127
subst 24118 24119 1 24126 24128
gen 24129
mp 54 24117 24130
intro 24131
* 0 193
= 24133 0
imp 49 24134
all 24135
* 0 0
= 24137 0
ind 49
mul0 0
law 24140
mp 24138 24139 24141
* 0 6
= 24143 1
+ 48 0
+ 23968 0
= 24146 1
add0 48
law 24148
subst 24147 48 0 2385 24149
mulS 0 1
law 24151
subst 24144 24145 0 24150 24152
intro 24153
gen 24154
mp 24136 24142 24155
mp 50 24132 24156
intro 24157
= 113 25
imp 24159 6520
= 128 8
imp 24161 22496
all 24162
spec 40 17 2385
spec 24163 5 24164
spec 24160 1 24165
= 135 1
= 23056 1
spec 14 5 20012
subst 24168 13 8 24169 2385
subst 24167 42 8 24170 23092
mp 36 24166 24171
intro 24172
gen 24173
gen 24174
gen 24175
mp 47 24158 24176
intro 24177
+ 17 193
= 24179 22767
imp 24180 37
imp 38 24181
all 24182
= 2448 20016
imp 24184 104
ind 38
subst 23727 20016 1 20020 2385
subst 7049 2448 1 24187 23017
intro 24188
mp 24185 24186 24189
= 23052 9
inj 25 8
law 24192
+ 112 6
= 24194 1
subst 24195 22767 9 22785 2385
= 1 24194
addS 17 1
law 24198
refl 24179
law 24200
subst 24197 24179 23052 24199 24201
subst 23054 24179 9 24196 24202
mp 24191 24193 24203
mp 36 2385 24204
intro 24205
intro 24206
gen 24207
mp 24183 24190 24208
gen 24209
gen 24210
mp 41 24178 24211
intro 24212
+ 112 18
= 24214 1
+ 8667 5
= 24216 1
+ 17525 1
+ 17 112
+ 24219 1
= 24220 18210
spec 17475 17 17476
spec 24221 1 24222
= 24216 13
spec 15411 5 15412
refl 19
law 24226
subst 24224 18 17525 24225 24227
subst 24217 24218 31 24223 24228
= 1 24216
+ 8667 1
= 24231 18209
spec 10013 5 10014
spec 24232 1 24233
subst 24230 19 20 24234 24227
subst 24215 19 31 24229 24235
gen 24236
gen 24237
gen 24238
mp 35 24213 24239
intro 24240
+ 17 13
+ 135 17
= 1 24243
spec 10013 1 10014
spec 17474 5 24245
refl 26
law 24247
subst 24244 26 24242 24246 24248
= 24214 113
refl 20
law 24251
subst 24250 8 13 17753 24252
subst 24215 24242 26 24249 24253
subst 24217 20 26 24254 24234
gen 24255
gen 24256
gen 24257
mp 30 24241 24258
intro 24259
+ 18 193
+ 17 22767
= 24261 24262
imp 21 24263
all 24264
+ 8 0
+ 5 20016
= 24266 24267
ind 21
+ 18 0
= 24270 1
= 18 25
= 1 2448
refl 20016
law 24274
subst 24273 20016 1 20020 24275
subst 24272 1 20016 24276 7225
add0 8
law 24278
subst 24271 8 24267 24277 24279
mp 24268 24269 24280
+ 8667 6
= 24282 1
s 19
s 24216
= 24285 1
s 20
s 24214
= 24288 1
+ 17 9
+ 112 22780
= 24291 113
refl 24290
law 24293
subst 24292 9 22767 22788 24294
= 1 24291
addS 17 8
law 24297
subst 24296 24290 24287 24298 24294
subst 24289 24290 24262 24295 24299
= 24285 193
refl 24284
law 24302
subst 24301 19 20 2385 24303
subst 24286 24287 24262 24300 24304
addS 18 1
law 24306
subst 24283 24284 24262 24305 24307
intro 24308
gen 24309
mp 24265 24281 24310
gen 24311
gen 24312
mp 24 24260 24313
intro 24314
= 22767 19977
imp 14 24316
all 24317
= 20016 2
ind 14
= 1 2428
refl 2
law 24322
subst 24321 2 1 23747 24323
subst 23725 1 2 24324 20020
mp 24319 24320 24325
s 13
= 1 19980
spec 11 1 2385
spec 10 5 24329
subst 24328 19977 24327 24330 20032
= 22780 193
refl 9
law 24333
subst 24332 8 13 2385 24334
subst 22781 24327 19977 24331 24335
subst 23013 9 19977 24336 22785
intro 24337
gen 24338
mp 24318 24326 24339
gen 24340
mp 16 24315 24341
intro 24342
+ 6 193
s 22767
= 24344 24345
imp 10 24346
all 24347
+ 193 0
= 24349 20017
ind 10
+ 6 0
= 24352 1
subst 22955 1 20016 24276 22977
add0 193
law 24355
subst 24353 193 20017 24354 24356
mp 24350 24351 24357
+ 168 6
= 24359 1
s 7
s 19983
= 24362 1
s 9
s 22780
= 24365 193
refl 24364
law 24367
subst 24366 9 22767 22788 24368
= 24362 193
refl 24361
law 24371
subst 24370 7 9 2385 24372
subst 24363 24364 24345 24369 24373
addS 6 1
law 24375
subst 24360 24361 24345 24374 24376
intro 24377
gen 24378
mp 24348 24358 24379
gen 24380
mp 12 24343 24381
intro 24382
+ 0 193
= 24384 193
imp 3 24385
all 24386
+ 0 0
= 24388 0
ind 3
mp 24389 24390 7309
+ 0 6
= 24392 1
s 2
= 2429 193
refl 24394
law 24396
subst 24395 2 1 2385 24397
addS 0 1
law 24399
subst 24393 24394 193 24398 24400
intro 24401
gen 24402
mp 24387 24391 24403
mp 4 24383 24404"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 2 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n2) = n0) → False)) → False) → (n1 = 0)) → ((((∀ n2 : Nat, (((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 * n5) * n1) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n2) = n0)) → (n1 = 0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) + n3)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (((n4 * n5) * n1) = n3))))))))))) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)))))) :=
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
