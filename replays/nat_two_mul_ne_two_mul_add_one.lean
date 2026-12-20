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
* 2 3
v n1
* 2 5
+ 6 1
= 4 7
bot
imp 8 9
all 10
all 11"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
* 113 17
+ 119 1
* 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
s 17
+ 132 1
= 133 6
imp 134 80
all 135
imp 136 80
imp 94 137
all 138
all 139
= 7 5
imp 141 80
all 142
imp 143 80
imp 144 80
all 145
= 1 0
imp 147 80
s 1
= 5 149
imp 150 80
all 151
imp 152 80
imp 148 153
all 154
imp 94 80
= 8 17
imp 157 80
all 158
imp 159 80
imp 156 160
all 161
all 162
imp 90 80
= 133 5
imp 165 80
all 166
imp 167 80
imp 164 168
imp 94 169
all 170
all 171
= 7 17
imp 173 80
all 174
imp 175 80
imp 156 176
all 177
all 178
imp 160 80
hyp
s 51
* 182 17
+ 183 51
s 184
+ 185 1
= 186 184
imp 187 80
all 188
imp 189 80
* 182 5
+ 191 51
spec 145 192 181
+ 184 1
= 194 184
imp 195 80
all 196
imp 197 80
* 182 98
+ 199 51
s 200
+ 201 1
= 202 200
imp 203 80
all 204
imp 205 80
+ 200 1
= 207 5
imp 208 80
all 209
imp 210 80
= 202 5
imp 212 80
all 213
imp 214 80
imp 211 215
imp 206 216
* 182 113
+ 218 51
s 219
+ 220 1
= 221 17
imp 222 80
all 223
imp 224 80
= 221 5
imp 226 80
all 227
imp 228 80
imp 94 229
imp 225 230
all 231
s 192
spec 111 233 181
spec 232 192 234
spec 217 192 235
* 182 132
+ 237 1
= 238 184
imp 239 80
all 240
imp 241 80
= 186 237
imp 243 80
all 244
imp 245 80
s 98
* 182 247
= 202 248
imp 249 80
all 250
imp 251 80
+ 248 1
= 253 5
imp 254 80
all 255
imp 256 80
imp 257 215
imp 252 258
* 182 6
spec 232 260 234
spec 259 192 261
= 233 260
= 185 1
imp 264 215
spec 96 233 181
spec 265 260 266
+ 5 5
+ 51 268
+ 51 269
= 1 237
= 237 1
+ 51 51
+ 51 5
* 273 274
+ 51 17
* 273 276
= 277 1
+ 274 274
+ 276 276
= 280 1
+ 5 274
+ 51 282
+ 17 276
+ 51 284
+ 51 1
= 285 286
+ 17 286
+ 51 25
= 288 289
+ 98 8
+ 5 99
= 291 292
all 293
spec 34 5 181
spec 294 51 295
spec 290 5 296
refl 283
law 298
subst 287 282 269 297 299
+ 276 1
= 301 289
+ 274 1
+ 51 8
= 303 304
all 305
spec 23 51 181
spec 306 5 307
spec 302 274 308
subst 281 283 270 300 309
* 51 274
+ 311 311
* 51 276
+ 313 313
= 314 1
+ 274 311
+ 276 313
= 317 301
= 313 1
* 51 51
* 51 5
+ 320 321
* 51 17
+ 320 323
= 324 1
+ 51 321
+ 51 323
= 327 286
spec 53 5 181
refl 326
law 330
subst 328 321 5 329 331
+ 1 323
= 324 333
spec 53 51 181
refl 322
law 336
subst 334 320 51 335 337
subst 325 326 274 332 338
* 51 286
+ 320 52
= 340 341
* 51 8
+ 321 52
= 343 344
all 345
spec 71 51 181
spec 346 51 347
spec 342 5 348
subst 319 322 274 339 349
refl 316
law 351
subst 318 311 274 350 352
+ 1 313
= 314 354
refl 312
law 356
subst 355 311 274 350 357
subst 315 316 279 353 358
* 273 1
+ 52 52
= 360 361
* 274 1
+ 52 56
= 363 364
all 365
spec 77 51 181
spec 366 51 367
spec 362 274 368
subst 278 312 279 359 369
subst 278 279 270 310 370
* 273 6
* 273 132
= 373 360
= 132 1
+ 5 51
= 25 42
spec 15 5 181
spec 377 51 378
+ 17 51
= 1 380
= 380 1
+ 5 0
s 383
+ 17 0
s 385
= 386 149
add0 5
law 388
refl 384
law 390
subst 387 383 5 389 391
addS 5 0
law 393
subst 382 384 6 392 394
refl 376
law 396
subst 381 376 6 395 397
subst 375 376 274 379 398
refl 372
law 400
subst 374 6 274 399 401
* 1 132
= 237 403
= 1 273
= 273 1
+ 51 0
s 407
= 408 149
add0 51
law 410
refl 408
law 412
subst 409 407 51 411 413
addS 51 0
law 415
subst 406 408 182 414 416
refl 273
law 418
subst 405 273 182 417 419
refl 260
law 421
subst 404 182 273 420 422
subst 272 372 275 402 423
subst 272 275 270 371 424
subst 271 260 270 425 422
+ 269 51
+ 17 17
+ 51 428
+ 429 51
= 430 1
+ 268 51
+ 51 432
+ 428 51
+ 51 434
= 435 286
= 434 1
+ 5 376
+ 17 380
= 439 25
refl 438
law 441
subst 440 376 274 379 442
+ 428 1
+ 17 25
= 444 445
+ 98 5
+ 447 1
= 448 291
all 449
spec 23 5 181
spec 450 5 451
spec 446 51 452
subst 437 438 282 443 453
subst 437 282 269 297 454
refl 433
law 456
subst 436 432 269 455 457
+ 429 1
+ 51 444
= 459 460
spec 306 268 307
spec 461 51 462
subst 431 433 270 458 463
s 269
= 1 430
+ 269 0
s 467
+ 429 0
s 469
= 470 149
add0 269
law 472
refl 468
law 474
subst 471 467 269 473 475
addS 269 0
law 477
subst 431 468 465 476 478
refl 427
law 480
subst 466 427 465 479 481
= 185 149
= 184 1
+ 1 51
= 184 485
= 183 1
* 273 5
* 273 17
= 489 1
+ 321 321
+ 323 323
= 492 1
+ 5 321
+ 17 323
= 495 25
refl 494
law 497
subst 496 321 5 329 498
= 492 333
refl 491
law 501
subst 500 321 5 329 502
subst 493 494 268 499 503
spec 362 5 368
subst 490 491 268 504 505
* 1 17
= 183 507
refl 191
law 509
subst 508 182 273 420 510
subst 487 488 268 506 511
refl 192
law 513
subst 486 191 268 512 514
subst 484 432 269 455 515
refl 233
law 517
subst 483 192 269 516 518
subst 264 465 427 482 519
subst 264 427 270 464 520
subst 264 270 260 426 521
mp 263 267 522
mp 246 262 523
+ 191 1
= 525 184
imp 526 80
all 527
imp 528 80
= 238 191
imp 530 80
all 531
imp 532 80
= 253 183
imp 534 80
all 535
imp 536 80
+ 183 1
= 538 5
imp 539 80
all 540
imp 541 80
imp 542 257
imp 537 543
s 113
* 182 545
+ 546 1
= 547 17
imp 548 80
all 549
imp 550 80
= 547 5
imp 552 80
all 553
imp 554 80
imp 94 555
imp 551 556
all 557
* 182 1
spec 111 260 181
spec 558 559 560
spec 544 192 561
+ 182 1
= 563 182
imp 564 80
all 565
imp 566 80
+ 247 1
= 568 5
imp 569 80
all 570
imp 571 80
= 253 191
imp 573 80
all 574
imp 575 80
imp 572 576
imp 567 577
= 538 191
imp 579 80
all 580
imp 581 80
imp 94 582
imp 567 583
all 584
= 563 98
imp 586 80
all 587
imp 588 80
= 538 121
imp 590 80
all 591
imp 592 80
imp 94 593
imp 589 594
all 595
all 596
spec 130 182 181
spec 597 182 598
spec 585 6 599
spec 578 1 600
spec 83 182 181
mp 567 601 602
spec 178 1 181
spec 177 5 604
mp 180 605 181
mp 168 603 606
mp 533 562 607
= 559 192
= 191 1
imp 610 542
spec 96 559 181
spec 611 192 612
mp 609 613 181
mp 529 608 614
mp 242 524 615
mp 190 236 616
spec 83 192 181
mp 198 617 618
mp 190 193 619
mp 80 181 620
intro 621
s 183
+ 623 1
= 624 183
imp 625 80
all 626
imp 627 80
spec 145 191 181
= 538 183
imp 630 80
all 631
imp 632 80
s 199
+ 634 1
= 635 199
imp 636 80
all 637
imp 638 80
+ 199 1
= 640 5
imp 641 80
all 642
imp 643 80
= 635 5
imp 645 80
all 646
imp 647 80
imp 644 648
imp 639 649
s 218
+ 651 1
= 652 17
imp 653 80
all 654
imp 655 80
= 652 5
imp 657 80
all 658
imp 659 80
imp 94 660
imp 656 661
all 662
s 191
spec 111 664 181
spec 663 191 665
spec 650 191 666
= 525 183
imp 668 80
all 669
imp 670 80
= 624 191
imp 672 80
all 673
imp 674 80
= 635 183
imp 676 80
all 677
imp 678 80
imp 542 648
imp 679 680
spec 663 559 665
spec 681 191 682
= 664 559
= 623 1
imp 685 648
spec 96 664 181
spec 686 559 687
= 1 191
refl 559
law 690
subst 689 559 192 181 691
= 1 184
subst 693 192 269 516 514
s 268
= 1 434
+ 268 0
s 697
+ 428 0
s 699
= 700 149
add0 268
law 702
refl 698
law 704
subst 701 697 268 703 705
addS 268 0
law 707
subst 437 698 695 706 708
refl 432
law 710
subst 696 432 695 709 711
= 623 149
refl 664
law 714
subst 713 191 268 512 715
subst 685 695 432 712 716
subst 685 432 269 455 717
subst 685 269 192 694 718
subst 685 192 559 692 719
mp 684 688 720
mp 675 683 721
spec 585 1 599
spec 584 5 723
mp 567 724 602
mp 160 725 181
mp 671 722 726
mp 628 667 727
spec 83 191 181
mp 633 728 729
mp 628 629 730
mp 80 181 731
intro 732
mp 180 622 733
intro 734
dne 735
intro 736
gen 737
gen 738
intro 739
= 1 5
imp 741 80
spec 171 1 181
spec 170 5 743
imp 107 80
= 8 98
imp 746 80
all 747
imp 748 80
imp 745 749
spec 162 5 181
spec 750 1 751
mp 156 752 181
mp 160 744 753
= 17 1
imp 755 107
spec 96 5 181
spec 756 1 757
refl 1
law 759
subst 741 1 5 181 760
mp 90 758 761
mp 94 181 762
intro 763
mp 742 754 764
intro 765
gen 766
gen 767
mp 179 740 768
intro 769
= 568 17
imp 771 80
all 772
imp 773 80
spec 154 1 181
mp 148 775 181
+ 545 1
= 777 98
imp 778 80
all 779
imp 780 80
spec 779 1 181
+ 545 5
= 783 1
= 1 98
+ 113 17
= 1 786
refl 447
law 788
subst 787 447 17 181 789
refl 17
law 791
subst 785 17 447 790 792
= 783 114
= 1 17
refl 5
law 796
subst 795 5 149 181 797
+ 1 98
+ 51 799
+ 98 149
+ 113 6
= 1 802
= 802 1
+ 98 286
+ 113 274
= 806 1
+ 51 99
+ 113 5
+ 51 809
= 810 286
+ 1 113
= 114 812
spec 15 98 181
spec 813 1 814
refl 808
law 816
subst 811 99 799 815 817
+ 113 286
+ 51 114
= 819 820
v n5
+ 822 8
+ 822 1
+ 5 824
= 823 825
all 826
spec 34 98 181
spec 827 51 828
spec 821 1 829
subst 807 808 800 818 830
= 802 114
= 6 1
spec 15 1 181
spec 14 51 834
= 1 376
= 376 1
+ 1 0
s 838
= 384 149
add0 1
law 841
refl 839
law 843
subst 840 838 1 842 844
addS 1 0
law 846
subst 837 839 149 845 847
refl 485
law 849
subst 836 485 149 848 850
subst 833 485 286 835 851
refl 801
law 853
subst 832 149 286 852 854
subst 804 805 800 831 855
subst 803 801 800 856 854
+ 51 98
+ 858 1
+ 51 113
+ 860 5
= 861 1
+ 860 1
= 863 820
spec 306 98 307
spec 864 1 865
subst 862 808 800 818 866
= 783 13
= 545 1
+ 98 51
spec 813 51 814
+ 113 51
= 1 872
= 872 1
+ 98 0
s 875
+ 113 0
s 877
= 878 149
add0 98
law 880
refl 876
law 882
subst 879 875 98 881 883
addS 98 0
law 885
subst 874 876 247 884 886
refl 870
law 888
subst 873 870 247 887 889
subst 869 870 858 871 890
refl 568
law 892
subst 868 247 858 891 893
subst 784 859 800 867 894
subst 784 800 801 857 895
subst 794 149 5 798 896
subst 784 447 17 793 897
mp 771 782 898
intro 899
mp 781 181 900
intro 901
gen 902
mp 152 776 903
intro 904
dne 905
mp 774 181 906
intro 907
= 98 1
= 98 99
subst 741 1 0 181 760
= 1 875
add0 17
law 913
refl 385
law 915
subst 912 385 17 914 916
subst 910 0 1 911 917
subst 909 25 5 181 918
mp 37 181 919
intro 920
dne 921
mp 774 181 922
intro 923
mp 148 908 924
intro 925
dne 926
mp 774 181 927
intro 928
gen 929
mp 93 181 930
intro 931
dne 932
intro 933
intro 934
gen 935
gen 936
mp 172 770 937
intro 938
imp 168 80
= 8 132
imp 941 80
all 942
imp 943 80
imp 940 944
all 945
imp 162 946
all 947
imp 88 80
= 8 0
imp 950 80
all 951
imp 952 80
imp 949 953
all 954
ind 162
spec 88 1 181
mp 88 181 957
intro 958
dne 959
intro 960
gen 961
mp 955 956 962
= 25 247
imp 964 80
all 965
imp 966 80
= 8 545
imp 968 80
all 969
imp 970 80
spec 139 1 181
spec 138 17 972
= 114 5
imp 974 80
all 975
imp 976 80
imp 977 80
= 8 113
imp 979 80
all 980
imp 981 80
imp 978 982
spec 983 1 181
= 777 5
imp 985 80
all 986
imp 987 80
= 777 6
imp 989 80
all 990
imp 991 80
imp 977 992
spec 139 17 181
spec 993 1 994
mp 107 995 181
subst 988 149 5 798 996
mp 774 181 997
intro 998
mp 745 984 999
mp 749 973 1000
subst 971 149 5 798 1001
mp 967 181 1002
intro 1003
gen 1004
mp 152 776 1005
intro 1006
dne 1007
mp 944 181 1008
intro 1009
= 8 247
imp 1011 80
all 1012
imp 1013 80
spec 88 6 181
subst 1014 0 1 911 1015
mp 944 181 1016
intro 1017
mp 148 1010 1018
intro 1019
dne 1020
intro 1021
gen 1022
intro 1023
gen 1024
mp 948 963 1025
mp 163 939 1026
intro 1027
= 149 0
imp 1029 80
= 6 149
imp 1031 80
all 1032
imp 1033 80
imp 1030 1034
imp 154 1035
all 1036
= 0 0
imp 1038 80
= 0 149
imp 1040 80
all 1041
imp 1042 80
imp 1039 1043
ind 154
refl 0
law 1046
mp 1038 181 1047
intro 1048
dne 1049
intro 1050
mp 1044 1045 1051
= 149 149
spec 1032 1 181
refl 149
law 1055
mp 1053 1054 1056
intro 1057
intro 1058
intro 1059
gen 1060
mp 1037 1052 1061
mp 155 1028 1062
intro 1063
nz 1
law 1065
+ 5 149
= 1067 383
+ 1 6
= 1069 838
= 6 0
imp 1070 1071
+ 1 132
= 1073 13
= 132 5
imp 1074 1075
all 1076
spec 46 149 181
spec 1077 0 1078
spec 1072 5 1079
+ 17 6
= 1081 1
+ 132 5
= 1083 1
= 1 385
refl 383
law 1086
subst 1085 383 5 389 1087
subst 1084 5 383 1088 181
+ 51 13
= 1 1083
+ 276 5
= 1092 1
+ 51 18
= 1094 286
spec 377 1 378
refl 304
law 1097
subst 1095 8 13 1096 1098
spec 302 1 308
subst 1093 304 1090 1099 1100
= 1083 13
refl 7
law 1103
subst 1102 6 274 399 1104
subst 1084 303 1090 1101 1105
subst 1091 7 1090 1106 1104
+ 5 286
+ 17 274
= 1109 1
spec 290 1 296
subst 1110 304 1090 1099 1111
= 1081 25
refl 1067
law 1114
subst 1113 149 286 852 1115
subst 1082 1108 1090 1112 1116
subst 1082 1090 7 1107 1117
subst 1082 7 383 1089 1118
mp 1068 1080 1119
mp 1029 1066 1120
mp 80 181 1121
intro 1122
gen 1123
mp 143 181 1124
intro 1125
dne 1126
intro 1127
gen 1128
mp 146 1064 1129
intro 1130
= 568 132
imp 1132 80
all 1133
imp 1134 80
spec 1133 1 181
+ 247 5
= 1137 149
= 1 447
refl 25
law 1140
subst 1139 25 5 181 1141
subst 795 5 25 1142 797
= 1137 1
+ 51 42
s 25
s 447
= 1 1147
= 1147 1
+ 42 51
+ 5 98
+ 1151 51
= 1152 1
+ 1 276
= 1108 304
spec 34 1 181
spec 33 51 1156
spec 1155 17 1157
+ 1 380
+ 5 870
= 1160 8
= 99 799
spec 15 17 181
spec 1162 51 1163
refl 1159
law 1165
subst 1161 380 276 1164 1166
+ 1151 1
= 1168 292
spec 23 1 181
spec 22 17 1170
spec 1169 51 1171
subst 1153 1159 1154 1167 1172
subst 1153 1154 1145 1158 1173
s 42
= 1 1152
+ 42 0
s 1177
+ 1151 0
s 1179
= 1180 149
add0 42
law 1182
refl 1178
law 1184
subst 1181 1177 42 1183 1185
addS 42 0
law 1187
subst 1153 1178 1175 1186 1188
refl 1150
law 1190
subst 1176 1150 1175 1189 1191
= 1147 149
spec 1162 1 1163
refl 1146
law 1195
subst 1193 25 42 1194 1196
subst 1149 1175 1150 1192 1197
subst 1149 1150 1145 1174 1198
subst 1148 1146 1145 1199 1196
+ 858 5
= 1201 1
+ 51 447
= 1203 286
refl 289
law 1205
subst 1204 25 42 1194 1206
= 859 808
spec 306 17 307
spec 1208 1 1209
subst 1202 289 1145 1207 1210
= 1137 13
= 247 1
= 1 870
= 870 1
= 876 149
refl 386
law 1217
subst 1216 385 17 914 1218
addS 17 0
law 1220
subst 1215 386 132 1219 1221
refl 380
law 1223
subst 1214 380 132 1222 1224
subst 1213 380 276 1164 1225
refl 133
law 1227
subst 1212 132 276 1226 1228
subst 1144 301 1145 1211 1229
subst 1144 1145 1146 1200 1230
subst 1138 25 5 1143 1231
mp 134 1136 1232
intro 1233
mp 1135 181 1234
intro 1235
gen 1236
mp 93 181 1237
intro 1238
dne 1239
intro 1240
gen 1241
gen 1242
mp 140 1131 1243
intro 1244
* 822 98
+ 1246 1
= 1247 119
imp 1248 80
all 1249
imp 1250 80
v n6
* 1252 113
+ 1253 1
= 1254 1246
imp 1255 80
all 1256
imp 1257 80
* 5 98
* 113 1
+ 1259 1260
+ 1246 1261
= 1262 119
spec 1256 1261 181
* 17 113
+ 1265 61
+ 1253 1266
* 1 98
= 1267 1268
+ 822 5
= 1 822
+ 1252 17
= 1 1272
refl 1270
law 1274
subst 1273 1270 113 181 1275
refl 113
law 1277
subst 1271 113 1270 1276 1278
* 1272 5
+ 1265 1280
+ 1253 1281
* 1272 1
= 1282 1283
= 1 809
refl 99
law 1286
subst 1285 99 17 181 1287
subst 785 17 99 1288 792
= 1282 1
* 1 822
* 98 822
+ 1259 1292
+ 1291 1293
+ 61 1294
* 1270 99
* 1272 809
= 1 1297
= 1297 1
+ 5 822
* 1300 799
+ 17 1252
+ 5 113
* 1302 1303
= 1304 1
+ 61 1259
+ 1291 1292
+ 1306 1307
* 5 17
+ 1309 1265
* 5 1252
* 113 1252
+ 1311 1312
+ 1310 1313
= 1314 1
+ 1259 1307
+ 61 1316
+ 1265 1313
+ 1309 1318
+ 1309 1
= 1319 1320
+ 1311 1
+ 1265 1322
+ 1265 1
+ 1311 1324
= 1323 1325
+ 1292 8
+ 1292 1
+ 5 1328
= 1327 1329
all 1330
spec 34 1259 181
spec 1331 1291 1332
spec 1326 1292 1333
refl 1317
law 1335
subst 1321 1316 1294 1334 1336
+ 1310 1
+ 1309 1324
= 1338 1339
* 17 98
+ 1341 5
+ 1342 1
+ 1341 8
= 1343 1344
all 1345
spec 23 61 181
spec 1346 1259 1347
spec 1340 1307 1348
subst 1315 1317 1295 1337 1349
* 5 799
* 822 799
+ 1351 1352
* 17 1303
* 1252 1303
+ 1354 1355
= 1356 1
+ 1306 1352
+ 1310 1355
= 1359 1338
= 1355 1
* 822 1
+ 1362 1246
* 1252 5
+ 1364 1253
= 1365 1
+ 1291 1246
+ 1311 1253
= 1368 1322
* 1252 1
* 1 1252
= 1370 1371
spec 63 822 181
spec 1372 98 1373
refl 1367
law 1375
subst 1369 1246 1292 1374 1376
+ 1 1253
= 1365 1378
spec 1372 1 1373
refl 1363
law 1381
subst 1379 1362 1291 1380 1382
subst 1366 1367 1307 1377 1383
* 1252 8
+ 1364 1370
= 1385 1386
v n7
* 1388 8
* 1388 5
* 1388 1
+ 1390 1391
= 1389 1392
all 1393
spec 71 822 181
spec 1394 1 1395
spec 1387 98 1396
subst 1361 1363 1307 1384 1397
refl 1358
law 1399
subst 1360 1352 1307 1398 1400
+ 1 1355
= 1356 1402
= 1354 1
+ 56 1259
+ 66 1265
+ 1 1265
= 1406 1407
= 67 507
spec 63 5 181
spec 1409 1 1410
refl 1405
law 1412
subst 1408 56 61 1411 1413
* 98 8
* 98 1
+ 121 1416
= 1415 1417
all 1418
spec 71 5 181
spec 1419 1 1420
spec 69 98 1421
subst 1404 1405 1306 1414 1422
refl 1353
law 1424
subst 1403 1351 1306 1423 1425
subst 1357 1358 1308 1401 1426
* 1302 1
+ 67 1370
= 1428 1429
* 447 1
+ 1416 56
= 1431 1432
all 1433
spec 77 5 181
spec 1434 822 1435
spec 1430 799 1436
subst 1305 1353 1308 1427 1437
subst 1305 1308 1295 1350 1438
* 1300 99
* 1302 809
= 1441 1428
refl 1440
law 1443
subst 1442 99 799 815 1444
* 1 809
= 1297 1446
+ 1252 1
+ 1 1252
= 1448 1449
spec 15 822 181
spec 1450 5 1451
refl 1296
law 1453
subst 1447 1270 1300 1452 1454
subst 1299 1440 1301 1445 1455
subst 1299 1301 1295 1439 1456
subst 1298 1296 1295 1457 1454
+ 1291 1259
+ 61 1459
+ 1292 1460
+ 1311 1265
+ 1309 1462
+ 1312 1463
= 1464 1
+ 1292 1459
+ 61 1466
+ 1312 1462
+ 1309 1468
= 1469 1320
= 1468 1
+ 1292 1259
+ 1291 1472
+ 1312 1265
+ 1311 1474
= 1475 1322
+ 1312 1
+ 1 1312
= 1477 1478
spec 15 1292 181
spec 1479 1259 1480
refl 1473
law 1482
subst 1476 1472 1293 1481 1483
+ 1312 1322
+ 1311 1477
= 1485 1486
* 822 1388
+ 1488 8
+ 1488 1
+ 5 1490
= 1489 1491
all 1492
spec 34 1292 181
spec 1493 1291 1494
spec 1487 1259 1495
subst 1471 1473 1294 1484 1496
refl 1467
law 1498
subst 1470 1466 1294 1497 1499
+ 1312 1320
+ 1309 1477
= 1501 1502
spec 1493 61 1494
spec 1503 1459 1504
subst 1465 1467 1295 1500 1505
* 1270 1
+ 1259 1507
+ 1292 1508
+ 1312 1281
= 1510 1477
= 1281 1
+ 61 1291
+ 1259 1513
+ 1309 1311
+ 1265 1515
= 1516 1
+ 1259 1291
+ 61 1518
+ 1265 1311
+ 1309 1520
= 1521 1320
= 1324 1407
spec 15 1259 181
spec 1523 1291 1524
refl 1519
law 1526
subst 1522 1518 1459 1525 1527
+ 1265 1320
= 1529 1339
spec 1331 61 1332
spec 1530 1291 1531
subst 1517 1519 1460 1528 1532
= 1281 1324
= 1280 1
* 1300 1
* 1302 5
= 1537 1
+ 56 1362
+ 66 1364
= 1540 1
+ 61 1362
+ 1309 1364
= 1543 1320
refl 1542
law 1545
subst 1544 1362 1291 1380 1546
+ 1 1364
= 1540 1548
refl 1539
law 1550
subst 1549 56 61 1411 1551
subst 1541 1542 1513 1547 1552
spec 1430 1 1436
subst 1538 1539 1513 1553 1554
= 1280 61
refl 1507
law 1557
subst 1556 1270 1300 1452 1558
subst 1535 1536 1513 1555 1559
refl 1508
law 1561
subst 1534 1507 1513 1560 1562
subst 1512 1514 1460 1533 1563
refl 1509
law 1565
subst 1511 1508 1460 1564 1566
+ 1 1281
= 1282 1568
+ 1246 1508
refl 1570
law 1571
subst 1569 1246 1292 1374 1572
subst 1290 1509 1461 1567 1573
subst 1290 1461 1295 1506 1574
subst 1290 1295 1296 1458 1575
subst 1284 99 17 1289 1576
subst 1269 1270 113 1279 1577
mp 1263 1264 1578
intro 1579
mp 1258 181 1580
intro 1581
gen 1582
mp 102 181 1583
intro 1584
dne 1585
mp 1251 181 1586
intro 1587
gen 1588
mp 117 181 1589
intro 1590
dne 1591
intro 1592
intro 1593
gen 1594
gen 1595
gen 1596
gen 1597
mp 131 1245 1598
intro 1599
= 114 17
imp 1601 80
all 1602
imp 1603 80
= 824 98
imp 1605 80
all 1606
imp 1607 80
+ 113 8
= 1609 17
spec 1606 8 181
+ 822 18
= 1612 1
= 1612 13
= 1 113
+ 822 17
= 1 1616
refl 809
law 1618
subst 1617 809 98 181 1619
refl 98
law 1621
subst 1615 98 809 1620 1622
+ 1 1303
+ 809 1
+ 1616 5
= 1 1626
= 1626 1
+ 1303 1
+ 17 822
+ 1630 5
= 1631 1
+ 5 812
spec 294 1 295
spec 32 113 1634
+ 5 114
+ 17 1270
= 1637 25
+ 1 822
= 824 1639
spec 15 113 181
spec 1640 1 1641
refl 1636
law 1643
subst 1638 114 812 1642 1644
+ 1630 1
+ 17 824
= 1646 1647
spec 450 113 451
spec 1648 1 1649
subst 1632 1636 1633 1645 1650
subst 1632 1633 1624 1635 1651
= 1626 13
spec 1640 5 1641
refl 1625
law 1655
subst 1653 809 1303 1654 1656
subst 1628 1629 1624 1652 1657
subst 1627 1625 1624 1658 1656
+ 113 13
+ 5 17
+ 822 1661
= 1662 1
+ 1 809
+ 5 1616
= 1665 8
refl 1664
law 1667
subst 1666 809 1303 1654 1668
+ 1252 8
+ 5 1448
= 1670 1671
all 1672
spec 34 113 181
spec 1673 1 1674
spec 826 5 1675
subst 1663 1664 1624 1669 1676
= 1612 824
refl 1609
law 1679
subst 1678 8 13 1096 1680
subst 1613 1660 1624 1677 1681
subst 1613 1624 1625 1659 1682
subst 1614 809 98 1623 1683
subst 1613 99 17 1289 1684
mp 1610 1611 1685
intro 1686
mp 1608 181 1687
intro 1688
gen 1689
mp 102 181 1690
intro 1691
dne 1692
mp 1604 181 1693
intro 1694
gen 1695
mp 102 181 1696
intro 1697
dne 1698
intro 1699
intro 1700
gen 1701
gen 1702
gen 1703
mp 112 1600 1704
intro 1705
= 383 1
spec 92 0 181
= 385 1
subst 1709 5 1 181 389
mp 1707 1708 1710
intro 1711
intro 1712
gen 1713
gen 1714
mp 97 1706 1715
intro 1716
spec 86 1 181
spec 3 1 181
mp 3 1718 1719
intro 1720
gen 1721
mp 89 1717 1722
intro 1723
= 838 1
spec 81 0 181
mp 1725 1726 842
intro 1727
gen 1728
mp 84 1724 1729
intro 1730
+ 98 17
* 1732 5
= 1733 1
* 1 18
* 5 1732
= 1736 1
+ 507 61
+ 1259 1309
= 1739 1
+ 67 61
+ 121 1309
+ 121 1
= 1742 1743
spec 63 1 181
spec 62 5 1745
refl 1741
law 1747
subst 1744 61 56 1746 1748
+ 1 1309
= 1739 1750
spec 62 17 1745
refl 1738
law 1753
subst 1751 507 67 1752 1754
subst 1740 1741 74 1749 1755
* 5 99
+ 1259 56
= 1757 1758
spec 71 1 181
spec 70 17 1760
spec 1759 5 1761
subst 1737 1738 74 1756 1762
* 1732 1
* 1 1732
= 1764 1765
spec 63 18 181
spec 1766 1 1767
subst 1734 1735 74 1763 1768
gen 1769
gen 1770
gen 1771
mp 78 1731 1772
intro 1773
* 17 1067
* 17 149
+ 66 1776
= 1775 1777
imp 69 1778
all 1779
* 5 838
* 5 0
+ 56 1782
= 1781 1783
ind 69
* 17 383
= 1786 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1790 1791
* 17 0
= 1 1793
mul0 5
law 1795
refl 1782
law 1797
subst 1794 1782 0 1796 1798
refl 1789
law 1800
subst 1792 0 1782 1799 1801
= 1 1790
add0 56
law 1804
subst 1803 1789 56 1805 1801
subst 1788 1789 1783 1802 1806
= 1786 67
refl 1781
law 1809
subst 1808 838 1 842 1810
subst 1787 56 1783 1807 1811
mp 1784 1785 1812
* 98 1081
= 1814 1
* 17 9
s 18
* 98 1817
= 1818 1
+ 65 17
* 98 18
+ 1821 98
= 1822 1
+ 68 17
* 98 17
+ 1825 121
+ 1826 98
= 1827 1
+ 67 17
+ 66 1829
+ 121 98
+ 1825 1831
+ 1825 1
= 1832 1833
* 98 6
= 1 1835
mulS 17 1
law 1837
refl 1776
law 1839
subst 1836 1776 1829 1838 1840
refl 1830
law 1842
subst 1834 1829 1776 1841 1843
+ 1826 1
+ 1825 1743
= 1845 1846
* 113 98
+ 1848 5
+ 1849 1
+ 1848 8
= 1850 1851
all 1852
spec 23 66 181
spec 1853 67 1854
spec 1847 17 1855
subst 1828 1830 1777 1844 1856
= 1822 799
refl 1820
law 1859
subst 1858 65 68 181 1860
subst 1823 1824 1777 1857 1861
mulS 17 8
law 1863
subst 1819 1820 1777 1862 1864
= 1814 1416
addS 5 1
law 1867
refl 1775
law 1869
subst 1866 1067 9 1868 1870
subst 1815 1816 1777 1865 1871
intro 1872
gen 1873
mp 1780 1813 1874
gen 1875
gen 1876
mp 72 1774 1877
intro 1878
* 5 149
* 149 5
= 1880 1881
imp 62 1882
all 1883
* 1 0
= 1885 48
ind 62
= 1782 1
* 0 5
= 1 1889
spec 49 1 181
refl 48
law 1892
subst 1890 48 0 1891 1893
mul0 1
law 1895
subst 1888 0 48 1894 1896
mp 1886 1887 1897
* 17 6
= 1899 1
+ 56 5
+ 66 17
= 1902 1
+ 61 5
* 6 17
= 1 1905
spec 59 1 181
spec 58 5 1907
refl 1881
law 1909
subst 1906 1881 1904 1908 1910
= 1902 42
refl 1901
law 1913
subst 1912 56 61 181 1914
subst 1903 1904 1881 1911 1915
mulS 5 1
law 1917
subst 1900 1901 1881 1916 1918
intro 1919
gen 1920
mp 1884 1898 1921
gen 1922
mp 64 1879 1923
intro 1924
* 6 149
+ 1880 149
= 1926 1927
imp 58 1928
all 1929
* 149 0
+ 1885 0
= 1931 1932
ind 58
* 6 0
= 1935 1
= 0 1
+ 1782 0
= 1 1938
add0 1885
law 1940
refl 1932
law 1942
subst 1939 1932 1885 1941 1943
= 1 1782
refl 1885
law 1946
subst 1945 1885 0 1896 1947
subst 1937 1885 1932 1944 1948
mul0 149
law 1950
subst 1936 0 1932 1949 1951
mp 1933 1934 1952
* 132 6
= 1954 1
+ 55 6
* 132 5
+ 1957 132
= 1958 1
+ 57 6
+ 66 5
+ 1961 132
= 1962 1
+ 57 5
s 1964
+ 1961 17
s 1966
= 1967 1
+ 1901 1
s 1969
+ 1902 5
s 1971
= 1972 1
+ 1901 149
+ 1902 6
= 1975 1069
= 1 1899
refl 1880
law 1978
subst 1977 1880 1901 1918 1979
refl 1974
law 1981
subst 1976 1901 1880 1980 1982
= 1 1975
addS 1901 1
law 1985
subst 1984 1974 1970 1986 1982
subst 1973 1974 1927 1983 1987
= 1967 149
+ 1961 1
+ 1791 5
= 1990 1991
+ 1825 5
+ 1993 1
+ 1833 5
= 1994 1995
all 1996
spec 29 56 181
spec 1997 1 1998
spec 1992 5 1999
refl 1965
law 2001
subst 1989 1964 1969 2000 2002
subst 1968 1970 1927 1988 2003
addS 57 5
law 2005
subst 1963 1965 1927 2004 2006
= 1958 1073
refl 1956
law 2009
subst 2008 55 57 181 2010
subst 1959 1960 1927 2007 2011
mulS 6 1
law 2013
subst 1955 1956 1927 2012 2014
intro 2015
gen 2016
mp 1930 1953 2017
gen 2018
mp 60 1925 2019
intro 2020
* 51 149
= 2022 149
imp 53 2023
all 2024
* 51 0
= 2026 0
ind 53
mul0 51
law 2029
mp 2027 2028 2030
* 51 6
= 2032 1
+ 52 51
+ 321 51
= 2035 1
+ 52 0
s 2037
+ 321 0
s 2039
= 2040 1
s 52
s 321
= 2043 149
refl 2042
law 2045
subst 2044 52 1 181 2046
= 2040 149
add0 52
law 2049
refl 2038
law 2051
subst 2048 2037 52 2050 2052
subst 2041 2042 149 2047 2053
addS 52 0
law 2055
subst 2036 2038 149 2054 2056
mulS 51 1
law 2058
subst 2033 2034 149 2057 2059
intro 2060
gen 2061
mp 2025 2031 2062
mp 54 2021 2063
intro 2064
* 0 149
= 2066 0
imp 49 2067
all 2068
* 0 0
= 2070 0
ind 49
mul0 0
law 2073
mp 2071 2072 2074
* 0 6
= 2076 1
+ 48 0
+ 1889 0
= 2079 1
add0 48
law 2081
subst 2080 48 0 181 2082
mulS 0 1
law 2084
subst 2077 2078 0 2083 2085
intro 2086
gen 2087
mp 2069 2075 2088
mp 50 2065 2089
intro 2090
= 99 25
= 98 17
imp 2092 2093
= 114 8
= 113 5
imp 2095 2096
all 2097
spec 40 17 181
spec 2098 5 2099
spec 2094 1 2100
= 447 1
= 1151 1
spec 14 5 834
subst 2103 13 8 2104 181
subst 2102 42 8 2105 1194
mp 36 2101 2106
intro 2107
gen 2108
gen 2109
gen 2110
mp 47 2091 2111
intro 2112
+ 17 149
= 2114 1067
imp 2115 37
imp 38 2116
all 2117
= 383 838
imp 2119 90
ind 38
subst 1709 838 1 842 181
subst 755 383 1 2122 1088
intro 2123
mp 2120 2121 2124
= 1146 9
inj 25 8
law 2127
+ 98 6
= 2129 1
subst 2130 1067 9 1868 181
= 1 2129
addS 17 1
law 2133
refl 2114
law 2135
subst 2132 2114 1146 2134 2136
subst 1149 2114 9 2131 2137
mp 2126 2128 2138
mp 36 181 2139
intro 2140
intro 2141
gen 2142
mp 2118 2125 2143
gen 2144
gen 2145
mp 41 2113 2146
intro 2147
+ 98 18
= 2149 1
+ 1732 5
= 2151 1
+ 1661 1
+ 17 98
+ 2154 1
+ 17 99
= 2155 2156
spec 450 17 451
spec 2157 1 2158
= 2151 13
spec 1162 5 1163
refl 19
law 2162
subst 2160 18 1661 2161 2163
subst 2152 2153 31 2159 2164
= 1 2151
+ 1732 1
+ 98 25
= 2167 2168
= 1625 1609
all 2170
spec 23 17 181
spec 2171 5 2172
spec 2169 1 2173
subst 2166 19 20 2174 2163
subst 2150 19 31 2165 2175
gen 2176
gen 2177
gen 2178
mp 35 2148 2179
intro 2180
+ 17 13
+ 447 17
= 1 2183
spec 2171 1 2172
spec 449 5 2185
refl 26
law 2187
subst 2184 26 2182 2186 2188
= 2149 99
refl 20
law 2191
subst 2190 8 13 1096 2192
subst 2150 2182 26 2189 2193
subst 2152 20 26 2194 2174
gen 2195
gen 2196
gen 2197
mp 30 2181 2198
intro 2199
+ 18 149
+ 17 1067
= 2201 2202
imp 21 2203
all 2204
+ 8 0
+ 5 838
= 2206 2207
ind 21
+ 18 0
= 2210 1
= 18 25
= 1 383
refl 838
law 2214
subst 2213 838 1 842 2215
refl 8
law 2217
subst 2212 1 838 2216 2218
add0 8
law 2220
subst 2211 8 2207 2219 2221
mp 2208 2209 2222
+ 1732 6
= 2224 1
s 19
s 2151
= 2227 1
s 20
s 2149
= 2230 1
+ 17 9
+ 98 1817
= 2233 99
= 1 1081
subst 2235 1067 9 1868 1115
refl 2232
law 2237
subst 2234 9 1067 2236 2238
= 1 2233
addS 17 8
law 2241
subst 2240 2232 2229 2242 2238
subst 2231 2232 2202 2239 2243
= 2227 149
refl 2226
law 2246
subst 2245 19 20 181 2247
subst 2228 2229 2202 2244 2248
addS 18 1
law 2250
subst 2225 2226 2202 2249 2251
intro 2252
gen 2253
mp 2205 2223 2254
gen 2255
gen 2256
mp 24 2200 2257
intro 2258
+ 149 5
= 1067 2260
imp 14 2261
all 2262
= 838 2
ind 14
+ 0 5
= 1 2266
refl 2
law 2268
subst 2267 2 1 1719 2269
subst 1707 1 2 2270 842
mp 2264 2265 2271
= 1817 1
s 13
+ 6 17
= 1 2275
spec 11 1 181
spec 10 5 2277
refl 2260
law 2279
subst 2276 2260 2274 2278 2280
= 1817 149
refl 9
law 2283
subst 2282 8 13 181 2284
subst 2273 2274 2260 2281 2285
subst 1082 9 2260 2286 1868
intro 2287
gen 2288
mp 2263 2272 2289
gen 2290
mp 16 2259 2291
intro 2292
+ 6 149
s 1067
= 2294 2295
imp 10 2296
all 2297
+ 149 0
= 2299 839
ind 10
+ 6 0
= 2302 1
subst 1031 1 838 2216 1056
add0 149
law 2305
subst 2303 149 839 2304 2306
mp 2300 2301 2307
+ 132 6
= 2309 1
s 7
s 1083
= 2312 1
s 9
s 1817
= 2315 149
refl 2314
law 2317
subst 2316 9 1067 2236 2318
= 2312 149
refl 2311
law 2321
subst 2320 7 9 181 2322
subst 2313 2314 2295 2319 2323
addS 6 1
law 2325
subst 2310 2311 2295 2324 2326
intro 2327
gen 2328
mp 2298 2308 2329
gen 2330
mp 12 2293 2331
intro 2332
+ 0 149
= 2334 149
imp 3 2335
all 2336
+ 0 0
= 2338 0
ind 3
add0 0
law 2341
mp 2339 2340 2342
+ 0 6
= 2344 1
s 2
s 2266
= 2347 149
refl 2346
law 2349
subst 2348 2 1 181 2350
addS 0 1
law 2352
subst 2345 2346 149 2351 2353
intro 2354
gen 2355
mp 2337 2343 2356
mp 4 2333 2357"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False))) :=
  exportedNegative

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
