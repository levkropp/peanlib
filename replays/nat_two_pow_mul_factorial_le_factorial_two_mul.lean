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
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n8
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 5 2
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
v n5
s 72
+ 73 3
v n6
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
* 23 5
s 104
+ 105 3
= 106 54
imp 107 9
all 108
imp 109 9
+ 59 104
= 39 111
imp 112 9
all 113
imp 114 9
imp 115 9
imp 110 116
imp 117 9
imp 48 118
imp 29 119
all 120
all 121
s 39
+ 123 3
= 124 78
imp 125 9
all 126
imp 127 9
+ 83 39
= 13 129
imp 130 9
all 131
imp 132 9
imp 133 9
imp 128 134
imp 135 9
imp 136 9
imp 122 137
imp 138 9
imp 139 9
imp 22 140
imp 141 9
imp 142 9
all 143
imp 144 9
imp 145 9
all 146
imp 147 9
* 2 25
= 24 149
imp 150 9
all 151
imp 152 9
imp 153 119
all 154
all 155
s 32
+ 157 3
* 2 75
s 159
* 160 5
s 161
= 158 162
imp 163 9
all 164
imp 165 9
* 3 162
+ 167 32
= 13 168
imp 169 9
all 170
imp 171 9
imp 172 9
imp 166 173
imp 174 9
imp 175 9
imp 156 176
imp 177 9
imp 178 9
imp 22 179
imp 180 9
imp 181 9
all 182
imp 183 9
imp 184 9
all 185
imp 186 9
* 32 13
+ 188 3
= 189 5
imp 190 9
all 191
imp 192 9
imp 187 193
imp 148 194
imp 103 195
all 196
all 197
all 198
all 199"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
s 51
+ 329 1
* 51 5
s 331
= 330 332
imp 333 89
all 334
imp 335 89
* 1 332
+ 337 51
= 17 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
= 160 0
imp 346 89
all 347
imp 348 89
v n6
* 5 350
s 351
+ 352 1
s 159
* 354 112
s 355
= 353 356
imp 357 89
all 358
imp 359 89
* 1 356
+ 361 351
= 127 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 280 369
imp 349 370
all 371
all 372
+ 234 1
= 374 332
imp 375 89
all 376
imp 377 89
+ 337 112
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 378 384
imp 385 89
imp 386 89
imp 373 387
imp 388 89
imp 389 89
imp 345 390
imp 391 89
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
= 1 51
imp 398 399
all 400
all 401
* 159 5
s 403
+ 404 1
= 405 356
imp 406 89
all 407
imp 408 89
+ 361 403
= 127 410
imp 411 89
all 412
imp 413 89
imp 414 89
imp 409 415
imp 416 89
imp 280 417
imp 349 418
all 419
all 420
imp 421 387
imp 422 89
imp 423 89
imp 345 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 429 89
all 430
imp 431 89
imp 432 399
all 433
+ 51 1
= 435 6
imp 436 89
all 437
imp 438 89
all 439
= 252 17
imp 441 89
all 442
imp 443 89
imp 444 89
imp 251 445
imp 446 89
imp 447 89
all 448
imp 449 89
all 450
all 451
imp 289 280
all 453
all 454
all 455
all 456
imp 280 89
all 458
imp 459 89
all 460
all 461
all 462
s 350
= 160 464
imp 465 89
all 466
imp 467 89
imp 468 418
all 469
all 470
s 211
* 472 5
s 473
= 374 474
imp 475 89
all 476
imp 477 89
* 1 474
+ 479 112
= 17 480
imp 481 89
all 482
imp 483 89
imp 484 89
imp 478 485
imp 486 89
imp 487 89
imp 471 488
imp 489 89
imp 490 89
imp 345 491
imp 492 89
imp 493 89
all 494
imp 495 89
imp 496 89
all 497
imp 498 89
v n7
= 160 500
imp 501 89
all 502
imp 503 89
imp 504 418
all 505
all 506
* 214 5
s 508
= 374 509
imp 510 89
all 511
imp 512 89
* 1 509
+ 514 112
= 17 515
imp 516 89
all 517
imp 518 89
imp 519 89
imp 513 520
imp 521 89
imp 522 89
imp 507 523
imp 524 89
imp 525 89
imp 345 526
imp 527 89
imp 528 89
all 529
imp 530 89
imp 531 89
all 532
imp 533 89
* 159 1
= 5 535
imp 536 89
imp 534 537
imp 538 89
imp 539 89
all 540
imp 541 89
imp 499 542
all 543
all 544
= 212 509
imp 546 89
all 547
imp 548 89
+ 514 127
= 17 550
imp 551 89
all 552
imp 553 89
imp 554 89
imp 549 555
imp 556 89
imp 557 89
imp 507 558
imp 559 89
imp 560 89
imp 345 561
imp 562 89
imp 563 89
all 564
imp 565 89
imp 566 89
all 567
imp 568 89
imp 534 104
imp 569 570
all 571
all 572
all 573
* 5 500
s 575
+ 576 1
= 577 356
imp 578 89
all 579
imp 580 89
+ 361 575
= 127 582
imp 583 89
all 584
imp 585 89
imp 586 89
imp 581 587
imp 588 89
imp 280 589
imp 468 590
all 591
all 592
imp 593 488
imp 594 89
imp 595 89
imp 345 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 601 89
all 602
imp 603 89
v n8
* 5 605
s 606
+ 607 1
= 608 356
imp 609 89
all 610
imp 611 89
+ 361 606
= 127 613
imp 614 89
all 615
imp 616 89
imp 617 89
imp 612 618
imp 619 89
imp 280 620
imp 504 621
all 622
all 623
imp 624 523
imp 625 89
imp 626 89
imp 345 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 632 89
all 633
imp 634 89
* 1 112
= 5 636
imp 637 89
imp 635 638
imp 639 89
imp 640 89
all 641
imp 642 89
imp 604 643
all 644
all 645
all 646
v n9
* 5 648
s 649
+ 650 1
= 651 356
imp 652 89
all 653
imp 654 89
+ 361 649
= 127 656
imp 657 89
all 658
imp 659 89
imp 660 89
imp 655 661
imp 662 89
imp 280 663
imp 504 664
all 665
all 666
imp 667 558
imp 668 89
imp 669 89
imp 345 670
imp 671 89
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
v n10
+ 679 500
= 160 680
imp 681 89
all 682
imp 683 89
imp 684 418
all 685
all 686
+ 605 213
s 688
* 689 5
s 690
= 374 691
imp 692 89
all 693
imp 694 89
* 1 691
+ 696 112
= 17 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 695 702
imp 703 89
imp 704 89
imp 687 705
imp 706 89
imp 707 89
imp 345 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 713 89
all 714
imp 715 89
+ 213 1
= 717 464
imp 718 89
all 719
imp 720 89
= 147 5
imp 722 89
all 723
imp 724 89
imp 721 725
imp 716 726
imp 678 727
all 728
all 729
all 730
imp 534 731
all 732
all 733
all 734
= 112 0
imp 736 89
* 112 17
+ 738 1
= 739 5
imp 740 89
all 741
imp 742 89
hyp
* 17 112
+ 745 1
= 746 5
imp 747 89
all 748
imp 749 89
= 739 745
imp 751 89
all 752
imp 753 89
* 127 112
+ 755 1
* 112 127
= 756 757
imp 758 89
all 759
imp 760 89
+ 757 1
= 762 5
imp 763 89
all 764
imp 765 89
= 756 5
imp 767 89
all 768
imp 769 89
imp 766 770
imp 761 771
* 213 127
+ 773 1
= 774 17
imp 775 89
all 776
imp 777 89
= 774 5
imp 779 89
all 780
imp 781 89
imp 108 782
imp 778 783
all 784
* 5 17
spec 125 69 744
spec 785 786 787
spec 772 1 788
= 69 786
= 738 1
imp 791 770
spec 110 69 744
spec 792 786 793
* 112 1
= 795 636
spec 66 17 744
spec 796 5 797
mp 790 794 798
mp 754 789 799
= 762 17
imp 801 89
all 802
imp 803 89
imp 108 766
imp 804 805
* 127 213
+ 807 1
= 808 17
imp 809 89
all 810
imp 811 89
= 808 5
imp 813 89
all 814
imp 815 89
imp 108 816
imp 812 817
all 818
spec 125 786 744
spec 819 1 820
spec 806 1 821
= 330 211
imp 823 89
all 824
imp 825 89
+ 605 605
= 160 827
imp 828 89
all 829
imp 830 89
imp 831 418
all 832
all 833
+ 350 350
s 835
* 836 5
s 837
= 374 838
imp 839 89
all 840
imp 841 89
* 1 838
+ 843 112
= 17 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 842 849
imp 850 89
imp 851 89
imp 834 852
imp 853 89
imp 854 89
imp 345 855
imp 856 89
imp 857 89
all 858
imp 859 89
imp 860 89
all 861
imp 862 89
= 160 605
imp 864 89
all 865
imp 866 89
* 5 329
s 868
+ 869 1
= 870 356
imp 871 89
all 872
imp 873 89
+ 361 868
= 127 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 874 880
imp 881 89
imp 280 882
imp 867 883
all 884
all 885
+ 214 1
* 464 5
s 888
= 887 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 213
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 886 903
imp 904 89
imp 905 89
imp 345 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
= 160 648
imp 915 89
all 916
imp 917 89
imp 918 883
all 919
all 920
+ 464 1
s 500
* 923 5
s 924
= 922 925
imp 926 89
all 927
imp 928 89
* 1 925
+ 930 350
= 17 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 929 936
imp 937 89
imp 938 89
imp 921 939
imp 940 89
imp 941 89
imp 345 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
+ 648 648
= 160 951
imp 952 89
all 953
imp 954 89
imp 955 418
all 956
all 957
+ 500 500
s 959
* 960 5
s 961
= 374 962
imp 963 89
all 964
imp 965 89
* 1 962
+ 967 112
= 17 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 966 973
imp 974 89
imp 975 89
imp 958 976
imp 977 89
imp 978 89
imp 345 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 330 214
imp 988 89
all 989
imp 990 89
imp 991 766
imp 987 992
imp 950 993
= 160 679
imp 995 89
all 996
imp 997 89
imp 998 883
all 999
all 1000
s 605
* 1002 5
s 1003
= 212 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 127
= 17 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
imp 1017 89
imp 1001 1018
imp 1019 89
imp 1020 89
imp 345 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
+ 679 679
= 160 1030
imp 1031 89
all 1032
imp 1033 89
imp 1034 418
all 1035
all 1036
s 827
* 1038 5
s 1039
= 374 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 112
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
imp 1053 89
imp 1037 1054
imp 1055 89
imp 1056 89
imp 345 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
= 330 464
imp 1066 89
all 1067
imp 1068 89
imp 1069 725
imp 1065 1070
imp 1029 1071
all 1072
imp 504 883
all 1074
all 1075
imp 1076 558
imp 1077 89
imp 1078 89
imp 345 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
v n11
+ 1088 500
= 160 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 418
all 1094
all 1095
+ 648 213
s 1097
* 1098 5
s 1099
= 374 1100
imp 1101 89
all 1102
imp 1103 89
* 1 1100
+ 1105 112
= 17 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1104 1111
imp 1112 89
imp 1113 89
imp 1096 1114
imp 1115 89
imp 1116 89
imp 345 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
= 330 923
imp 1126 89
all 1127
imp 1128 89
* 213 17
+ 1130 1
= 1131 5
imp 1132 89
all 1133
imp 1134 89
imp 1129 1135
imp 1125 1136
imp 1087 1137
all 1138
all 1139
imp 867 418
all 1141
all 1142
= 212 889
imp 1144 89
all 1145
imp 1146 89
+ 894 127
= 17 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1147 1153
imp 1154 89
imp 1155 89
imp 1143 1156
imp 1157 89
imp 1158 89
imp 345 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 918 418
all 1168
all 1169
= 374 925
imp 1171 89
all 1172
imp 1173 89
+ 930 112
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1174 1180
imp 1181 89
imp 1182 89
imp 1170 1183
imp 1184 89
imp 1185 89
imp 345 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
v n12
+ 1195 500
= 160 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 418
all 1201
all 1202
+ 679 213
s 1204
* 1205 5
s 1206
= 374 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 112
= 17 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
imp 1220 89
imp 1203 1221
imp 1222 89
imp 1223 89
imp 345 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
= 330 1002
imp 1233 89
all 1234
imp 1235 89
imp 1236 725
imp 1232 1237
imp 1087 1238
all 1239
all 1240
all 1241
imp 1194 1242
imp 998 418
all 1244
all 1245
= 374 1004
imp 1247 89
all 1248
imp 1249 89
+ 1009 112
= 17 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1250 1256
imp 1257 89
imp 1258 89
imp 1246 1259
imp 1260 89
imp 1261 89
imp 345 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
v n13
+ 1271 500
= 160 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 418
all 1277
all 1278
+ 1088 213
s 1280
* 1281 5
s 1282
= 374 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 112
= 17 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1279 1297
imp 1298 89
imp 1299 89
imp 345 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
s 648
= 717 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 725
imp 1308 1314
imp 678 1315
all 1316
all 1317
all 1318
imp 1270 1319
all 1320
spec 734 112 744
spec 1321 329 1322
spec 1243 5 1323
mp 1167 1324 744
spec 1140 112 1325
spec 1073 17 1326
spec 994 1 1327
mp 914 1328 744
= 160 213
imp 1330 89
all 1331
imp 1332 89
imp 1333 418
all 1334
all 1335
* 234 5
s 1337
= 212 1338
imp 1339 89
all 1340
imp 1341 89
* 1 1338
+ 1343 127
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1342 1349
imp 1350 89
imp 1351 89
imp 1336 1352
imp 1353 89
imp 1354 89
imp 345 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
* 329 112
+ 112 112
* 329 127
= 1366 1
+ 51 51
* 1368 112
* 1368 127
= 1370 1
* 51 112
+ 1372 1372
* 51 127
+ 1374 1374
= 1375 1
+ 112 1372
+ 127 1374
= 1378 128
spec 56 112 744
refl 1377
law 1381
subst 1379 1372 112 1380 1382
+ 1 1374
= 1375 1384
refl 1373
law 1386
subst 1385 1372 112 1380 1387
subst 1376 1377 1365 1383 1388
* 1368 1
+ 55 55
= 1390 1391
+ 51 5
* 1393 1
+ 55 59
= 1394 1395
all 1396
spec 80 51 744
spec 1397 51 1398
spec 1392 112 1399
subst 1371 1373 1365 1389 1400
* 1 127
= 1366 1402
= 1 1368
= 1368 1
+ 51 0
s 1406
= 1407 176
add0 51
law 1409
refl 1407
law 1411
subst 1408 1406 51 1410 1412
addS 51 0
law 1414
subst 1405 1407 329 1413 1415
refl 1368
law 1417
subst 1404 1368 329 1416 1418
refl 1364
law 1420
subst 1403 329 1368 1419 1421
subst 1367 1369 1365 1401 1422
subst 1363 1364 1365 1423 744
mp 863 1329 1424
= 435 127
imp 1426 89
all 1427
imp 1428 89
= 435 5
imp 1430 89
all 1431
imp 1432 89
= 330 6
imp 1434 89
all 1435
imp 1436 89
imp 1433 1437
spec 166 51 744
spec 1438 112 1439
= 0 112
imp 1441 89
= 2 127
imp 1443 89
all 1444
imp 1445 89
= 0 1
imp 1447 89
imp 1448 1433
imp 97 1449
spec 198 0 744
spec 1450 112 1451
spec 97 112 744
mp 1446 1452 1453
refl 0
law 1455
subst 174 0 112 744 1456
mp 736 744 1457
intro 1458
mp 1442 1454 1459
mp 1429 1440 1460
mp 826 1425 1461
mp 750 822 1462
= 1 1
spec 110 1 744
spec 109 1 1465
refl 1
law 1467
mp 1464 1466 1468
mp 92 1463 1469
mp 750 800 1470
mp 743 744 1471
intro 1472
= 69 1
spec 792 1 793
* 51 17
= 1476 1
= 374 889
imp 1478 89
all 1479
imp 1480 89
+ 894 112
= 17 1482
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1481 1487
imp 1488 89
imp 1489 89
imp 1143 1490
imp 1491 89
imp 1492 89
imp 345 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
= 887 925
imp 1502 89
all 1503
imp 1504 89
+ 930 213
= 17 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1505 1511
imp 1512 89
imp 1513 89
imp 1170 1514
imp 1515 89
imp 1516 89
imp 345 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
= 17 1
imp 1194 1526
imp 1525 1527
imp 1246 1018
imp 1529 89
imp 1530 89
imp 345 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1270 104
imp 1539 1540
all 1541
spec 573 112 744
spec 1542 5 1543
spec 1528 1 1544
mp 1167 1545 744
* 329 1
= 1547 1
= 1 127
refl 112
law 1550
subst 1549 112 0 744 1551
* 329 0
= 1553 1
* 1368 0
mul0 1368
law 1556
* 1 0
= 1553 1558
refl 1553
law 1560
subst 1559 329 1368 1419 1561
subst 1554 1555 0 1557 1562
subst 1548 0 112 1552 1563
subst 1363 1364 112 1564 744
mp 1501 1546 1565
spec 56 5 744
subst 1477 5 1 1566 1567
* 1 17
= 738 1569
imp 349 883
all 1571
all 1572
= 887 332
imp 1574 89
all 1575
imp 1576 89
+ 337 213
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1577 1583
imp 1584 89
imp 1585 89
imp 1573 1586
imp 1587 89
imp 1588 89
imp 345 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1573 387
imp 1598 89
imp 1599 89
imp 345 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 399
spec 401 329 744
spec 1609 17 1610
imp 1333 883
all 1612
all 1613
= 922 1338
imp 1615 89
all 1616
imp 1617 89
+ 1343 350
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1618 1624
imp 1625 89
imp 1626 89
imp 1614 1627
imp 1628 89
imp 1629 89
imp 345 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
subst 1638 112 0 744 744
mp 1597 1611 1639
refl 69
law 1641
subst 1570 17 51 1640 1642
subst 791 331 1 1568 1643
mp 1474 1475 1644
mp 743 744 1645
intro 1646
mp 737 1473 1647
intro 1648
dne 1649
intro 1650
intro 1651
intro 1652
gen 1653
gen 1654
gen 1655
gen 1656
intro 1657
= 160 923
imp 1659 89
all 1660
imp 1661 89
imp 1662 664
all 1663
all 1664
s 214
* 1666 5
s 1667
= 212 1668
imp 1669 89
all 1670
imp 1671 89
* 1 1668
+ 1673 127
= 17 1674
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
imp 1672 1679
imp 1680 89
imp 1681 89
imp 1665 1682
imp 1683 89
imp 1684 89
imp 345 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
+ 679 923
= 160 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 418
all 1699
all 1700
+ 605 214
s 1702
* 1703 5
s 1704
= 374 1705
imp 1706 89
all 1707
imp 1708 89
* 1 1705
+ 1710 112
= 17 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1709 1716
imp 1717 89
imp 1718 89
imp 1701 1719
imp 1720 89
imp 1721 89
imp 345 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 726
imp 1693 1731
all 1732
all 1733
imp 730 1734
all 1735
imp 349 621
all 1737
all 1738
= 212 332
imp 1740 89
all 1741
imp 1742 89
+ 337 127
= 17 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1743 1749
imp 1750 89
imp 1751 89
imp 1739 1752
imp 1753 89
imp 1754 89
imp 345 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
+ 648 0
= 160 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 418
all 1769
all 1770
+ 500 0
s 1772
* 1773 5
s 1774
= 374 1775
imp 1776 89
all 1777
imp 1778 89
* 1 1775
+ 1780 112
= 17 1781
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1779 1786
imp 1787 89
imp 1788 89
imp 1771 1789
imp 1790 89
imp 1791 89
imp 345 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
= 128 214
imp 1801 89
all 1802
imp 1803 89
imp 1804 743
imp 1800 1805
imp 1763 1806
all 1807
all 1808
ind 730
* 17 51
* 112 51
= 1812 1
= 922 1004
imp 1814 89
all 1815
imp 1816 89
+ 1009 350
= 17 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 1817 1823
imp 1824 89
imp 1825 89
imp 1246 1826
imp 1827 89
imp 1828 89
imp 345 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
= 112 1
imp 1270 1838
imp 1837 1839
= 160 1088
imp 1841 89
all 1842
imp 1843 89
imp 1844 418
all 1845
all 1846
* 1309 5
s 1848
= 212 1849
imp 1850 89
all 1851
imp 1852 89
* 1 1849
+ 1854 127
= 17 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1853 1860
imp 1861 89
imp 1862 89
imp 1847 1863
imp 1864 89
imp 1865 89
imp 345 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
= 374 1849
imp 1875 89
all 1876
imp 1877 89
+ 1854 112
= 17 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 1878 1884
imp 1885 89
imp 1886 89
imp 1847 1887
imp 1888 89
imp 1889 89
imp 345 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 104
imp 1874 1899
all 1900
spec 573 127 744
spec 1901 17 1902
spec 1840 1 1903
mp 1525 1904 744
+ 127 0
add0 127
law 1907
subst 1363 1906 127 1908 744
mp 1194 1905 1909
spec 53 17 744
subst 1813 17 1 1910 1911
= 738 795
imp 349 664
all 1914
all 1915
imp 1916 387
imp 1917 89
imp 1918 89
imp 345 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 399
spec 401 112 744
spec 1928 5 1929
mp 1763 1930 744
subst 1913 5 51 1931 1642
subst 791 1811 1 1912 1932
mp 1474 1475 1933
intro 1934
intro 1935
intro 1936
gen 1937
gen 1938
mp 1809 1810 1939
* 5 679
s 1941
+ 1942 1
= 1943 356
imp 1944 89
all 1945
imp 1946 89
+ 361 1941
= 127 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1947 1953
imp 1954 89
imp 280 1955
imp 867 1956
all 1957
all 1958
imp 1959 1490
imp 1960 89
imp 1961 89
imp 345 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
* 1 213
= 17 1971
imp 1972 89
imp 1970 1973
imp 1974 89
imp 1975 89
all 1976
= 160 1002
imp 1978 89
all 1979
imp 1980 89
imp 1981 1956
all 1982
all 1983
s 464
* 1985 5
s 1986
= 374 1987
imp 1988 89
all 1989
imp 1990 89
* 1 1987
+ 1992 112
= 17 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1991 1998
imp 1999 89
imp 2000 89
imp 1984 2001
imp 2002 89
imp 2003 89
imp 345 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
* 5 1088
s 2013
+ 2014 1
= 2015 356
imp 2016 89
all 2017
imp 2018 89
+ 361 2013
= 127 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2019 2025
imp 2026 89
imp 280 2027
imp 918 2028
all 2029
all 2030
imp 2031 1183
imp 2032 89
imp 2033 89
imp 345 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
* 1 350
= 5 2043
imp 2044 89
imp 2042 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2012 2050
imp 468 2028
all 2052
all 2053
imp 2054 488
imp 2055 89
imp 2056 89
imp 345 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
* 5 1195
s 2066
+ 2067 1
= 2068 356
imp 2069 89
all 2070
imp 2071 89
+ 361 2066
= 127 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 2072 2078
imp 2079 89
imp 280 2080
imp 504 2081
all 2082
all 2083
imp 2084 523
imp 2085 89
imp 2086 89
imp 345 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
* 1 500
= 5 2096
imp 2097 89
imp 2095 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2065 2103
all 2104
spec 646 127 744
spec 2105 17 2106
spec 2051 5 2107
mp 1693 2108 744
* 213 112
+ 2110 1
= 2111 17
imp 2112 89
all 2113
imp 2114 89
+ 1195 648
= 160 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 418
all 2121
all 2122
s 680
* 2124 5
s 2125
= 374 2126
imp 2127 89
all 2128
imp 2129 89
* 1 2126
+ 2131 112
= 17 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2130 2137
imp 2138 89
imp 2139 89
imp 2123 2140
imp 2141 89
imp 2142 89
imp 345 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
+ 500 127
s 2152
* 2153 1
= 17 2154
imp 2155 89
imp 2151 2156
imp 2157 89
imp 2158 89
all 2159
+ 1088 605
s 2161
= 160 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 418
all 2167
all 2168
+ 648 350
s 2170
s 2171
* 2172 5
s 2173
= 212 2174
imp 2175 89
all 2176
imp 2177 89
* 1 2174
+ 2179 127
= 17 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2178 2185
imp 2186 89
imp 2187 89
imp 2169 2188
imp 2189 89
imp 2190 89
imp 345 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
s 2116
= 160 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 418
all 2205
all 2206
s 2124
* 2208 5
s 2209
= 374 2210
imp 2211 89
all 2212
imp 2213 89
* 1 2210
+ 2215 112
= 17 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2214 2221
imp 2222 89
imp 2223 89
imp 2207 2224
imp 2225 89
imp 2226 89
imp 345 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
+ 1271 679
= 160 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 418
all 2241
all 2242
* 2162 5
s 2244
= 374 2245
imp 2246 89
all 2247
imp 2248 89
* 1 2245
+ 2250 112
= 17 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2249 2256
imp 2257 89
imp 2258 89
imp 2243 2259
imp 2260 89
imp 2261 89
imp 345 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
* 689 1
= 5 2271
imp 2272 89
imp 2270 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2235 2278
+ 350 112
spec 544 2280 744
spec 2279 5 2281
= 887 1338
imp 2283 89
all 2284
imp 2285 89
+ 1343 213
= 17 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2286 2292
imp 2293 89
imp 2294 89
imp 1336 2295
imp 2296 89
imp 2297 89
imp 345 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
+ 350 234
s 2280
+ 500 211
= 2309 1
+ 112 350
+ 51 2311
= 1 2153
= 2153 1
+ 2311 51
+ 127 500
+ 2316 51
= 2317 1
+ 51 350
+ 112 2319
+ 127 435
+ 51 128
= 2321 2322
+ 213 8
+ 5 717
= 2324 2325
all 2326
spec 34 112 744
spec 2327 51 2328
spec 2323 350 2329
+ 350 51
+ 112 2331
+ 500 51
+ 127 2333
= 2334 128
+ 500 1
+ 1 500
= 2336 2337
spec 15 350 744
spec 2338 51 2339
refl 2332
law 2341
subst 2335 2331 2319 2340 2342
+ 2316 1
+ 127 2336
= 2344 2345
+ 213 5
+ 2347 1
= 2348 2324
all 2349
spec 23 112 744
spec 2350 350 2351
spec 2346 51 2352
subst 2318 2332 2320 2343 2353
subst 2318 2320 2312 2330 2354
s 2311
= 1 2317
+ 2311 0
s 2358
+ 2316 0
s 2360
= 2361 176
add0 2311
law 2363
refl 2359
law 2365
subst 2362 2358 2311 2364 2366
addS 2311 0
law 2368
subst 2318 2359 2356 2367 2369
refl 2315
law 2371
subst 2357 2315 2356 2370 2372
= 2153 176
spec 2338 112 2339
refl 2308
law 2376
subst 2374 2280 2311 2375 2377
subst 2314 2356 2315 2373 2378
subst 2314 2315 2312 2355 2379
subst 2313 2308 2312 2380 2377
+ 51 112
+ 350 2382
+ 51 127
+ 500 2384
= 2385 1
+ 51 2280
+ 51 2152
= 2388 435
refl 2387
law 2390
subst 2389 2280 2311 2375 2391
+ 500 435
+ 51 2336
= 2393 2394
+ 605 8
+ 605 1
+ 5 2397
= 2396 2398
all 2399
spec 34 350 744
spec 2400 51 2401
spec 2395 112 2402
subst 2386 2387 2312 2392 2403
= 2309 2336
= 211 1
+ 112 51
+ 1 127
= 128 2408
spec 15 112 744
spec 2409 51 2410
+ 127 51
= 1 2412
= 2412 1
+ 112 0
s 2415
s 1906
= 2417 176
add0 112
law 2419
refl 2416
law 2421
subst 2418 2415 112 2420 2422
addS 112 0
law 2424
subst 2414 2416 234 2423 2425
refl 2407
law 2427
subst 2413 2407 234 2426 2428
subst 2406 2407 2382 2411 2429
refl 2307
law 2431
subst 2405 234 2382 2430 2432
subst 2310 2383 2312 2404 2433
subst 2310 2312 2308 2381 2434
subst 2306 2307 2308 2435 744
mp 2199 2282 2436
* 350 127
+ 2438 1
= 2439 112
imp 2440 89
all 2441
imp 2442 89
* 350 17
* 2444 500
+ 2445 1
= 2446 112
imp 2447 89
all 2448
imp 2449 89
= 2439 2445
imp 2451 89
all 2452
imp 2453 89
* 500 213
+ 2455 1
* 500 112
* 2457 605
= 2456 2458
imp 2459 89
all 2460
imp 2461 89
+ 2458 1
= 2463 5
imp 2464 89
all 2465
imp 2466 89
= 2456 5
imp 2468 89
all 2469
imp 2470 89
imp 2467 2471
imp 2462 2472
* 605 350
+ 2474 1
= 2475 17
imp 2476 89
all 2477
imp 2478 89
= 2475 5
imp 2480 89
all 2481
imp 2482 89
imp 108 2483
imp 2479 2484
all 2485
* 213 5
* 2487 350
spec 125 2110 744
spec 2486 2488 2489
spec 2473 17 2490
= 2110 2488
= 2438 1
imp 2493 2471
spec 110 2110 744
spec 2494 2488 2495
* 213 351
* 17 500
* 350 2498
= 2499 1
* 213 350
* 5 2501
= 1 2445
= 2445 1
* 5 213
* 2505 350
* 17 350
* 2507 1
* 350 1
* 17 2509
= 2508 2510
* 148 1
* 112 59
= 2512 2513
all 2514
spec 86 5 744
spec 2515 213 2516
spec 2511 350 2517
= 2445 2096
= 2509 2043
spec 66 213 744
spec 2520 5 2521
refl 2488
law 2523
subst 2519 2487 2505 2522 2524
subst 2504 2506 2502 2518 2525
subst 2503 2488 2502 2526 2524
* 2444 1
* 350 70
= 2528 2529
* 500 5
* 2531 1
* 500 59
= 2532 2533
all 2534
spec 86 213 744
spec 2535 5 2536
spec 2530 350 2537
subst 2503 2488 2497 2538 2524
subst 2500 2488 2506 2525 2539
subst 2500 2506 2502 2518 2540
subst 2500 2502 2488 2527 2541
= 2438 2509
refl 2110
law 2544
subst 2543 112 351 744 2545
subst 2493 2497 2488 2542 2546
mp 2492 2496 2547
mp 2454 2491 2548
* 5 689
+ 2550 1
= 2551 112
imp 2552 89
all 2553
imp 2554 89
= 2446 2550
imp 2556 89
all 2557
imp 2558 89
* 17 2171
= 2463 2560
imp 2561 89
all 2562
imp 2563 89
+ 2560 1
= 2565 5
imp 2566 89
all 2567
imp 2568 89
imp 2569 2467
imp 2564 2570
* 605 127
* 2572 648
+ 2573 1
= 2574 17
imp 2575 89
all 2576
imp 2577 89
= 2574 5
imp 2579 89
all 2580
imp 2581 89
imp 108 2582
imp 2578 2583
all 2584
* 1 2153
spec 125 2488 744
spec 2585 2586 2587
spec 2571 17 2588
= 2336 689
imp 2590 89
all 2591
imp 2592 89
+ 2444 1
= 2594 5
imp 2595 89
all 2596
imp 2597 89
+ 2457 1
= 2599 17
imp 2600 89
all 2601
imp 2602 89
= 2397 5
imp 2604 89
all 2605
imp 2606 89
= 2463 69
imp 2608 89
all 2609
imp 2610 89
imp 2607 2611
imp 2603 2612
+ 2572 1
= 2614 112
imp 2615 89
all 2616
imp 2617 89
* 2572 17
+ 2619 1
= 2620 148
imp 2621 89
all 2622
imp 2623 89
imp 108 2624
imp 2618 2625
all 2626
* 648 213
+ 2628 1
= 2629 112
imp 2630 89
all 2631
imp 2632 89
* 2628 17
+ 2634 1
= 2635 148
imp 2636 89
all 2637
imp 2638 89
imp 108 2639
imp 2633 2640
all 2641
all 2642
spec 157 2487 744
spec 2643 1 2644
spec 2627 350 2645
spec 2613 2153 2646
= 2336 1002
imp 2648 89
all 2649
imp 2650 89
= 212 925
imp 2652 89
all 2653
imp 2654 89
+ 930 127
= 17 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2655 2661
imp 2662 89
imp 2663 89
imp 2031 2664
imp 2665 89
imp 2666 89
imp 345 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 998 2081
all 2676
all 2677
= 887 1004
imp 2679 89
all 2680
imp 2681 89
+ 1009 213
= 17 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2682 2688
imp 2689 89
imp 2690 89
imp 2678 2691
imp 2692 89
imp 2693 89
imp 345 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
= 2397 1309
imp 2703 89
all 2704
imp 2705 89
= 2599 5
imp 2707 89
all 2708
imp 2709 89
imp 2706 2710
imp 2270 2711
imp 2702 2712
* 5 1271
s 2714
+ 2715 1
= 2716 356
imp 2717 89
all 2718
imp 2719 89
+ 361 2714
= 127 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2720 2726
imp 2727 89
imp 280 2728
imp 1844 2729
all 2730
all 2731
imp 2732 1863
imp 2733 89
imp 2734 89
imp 345 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
v n14
+ 2744 1088
= 160 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 418
all 2750
all 2751
* 2200 5
s 2753
= 374 2754
imp 2755 89
all 2756
imp 2757 89
* 1 2754
+ 2759 112
= 17 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2758 2765
imp 2766 89
imp 2767 89
imp 2752 2768
imp 2769 89
imp 2770 89
imp 345 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
+ 648 1
s 679
= 2780 2781
imp 2782 89
all 2783
imp 2784 89
* 605 17
+ 2786 1
= 2787 5
imp 2788 89
all 2789
imp 2790 89
imp 2785 2791
imp 2779 2792
imp 2743 2793
all 2794
spec 2795 5 744
spec 2713 1 2796
mp 2675 2797 744
mp 2151 2798 744
mp 2651 2799 744
mp 2598 2647 2800
+ 1002 1
= 2802 689
imp 2803 89
all 2804
imp 2805 89
+ 1309 1
= 2807 5
imp 2808 89
all 2809
imp 2810 89
imp 2811 2607
imp 2706 2812
= 2780 17
imp 2814 89
all 2815
imp 2816 89
= 2780 5
imp 2818 89
all 2819
imp 2820 89
imp 108 2821
imp 2817 2822
all 2823
spec 125 350 744
spec 2824 923 2825
spec 2813 2153 2826
mp 2651 2827 744
= 2397 688
imp 2829 89
all 2830
imp 2831 89
= 2807 6
imp 2833 89
all 2834
imp 2835 89
imp 2821 2836
spec 166 500 744
spec 2837 2152 2838
= 2152 2152
spec 2830 127 744
refl 2152
law 2842
mp 2840 2841 2843
intro 2844
mp 2832 2839 2845
mp 2806 2828 2846
mp 2593 2801 2847
mp 2559 2589 2848
= 2586 17
= 2550 1
imp 2851 2569
spec 110 2586 744
spec 2852 17 2853
= 1 112
= 690 1
+ 1402 2096
+ 1 2857
= 1 2550
+ 51 2316
* 1 2860
+ 213 605
+ 51 2862
* 5 2863
= 2864 1
* 1 2316
+ 52 2866
* 5 51
* 5 2862
+ 2868 2869
= 2870 1
+ 1 2866
+ 5 2869
= 2873 8
* 5 717
+ 2505 59
= 2875 2876
spec 74 1 744
spec 73 127 2878
spec 2877 500 2879
refl 2872
law 2881
subst 2874 2866 2857 2880 2882
+ 1 2869
= 2870 2884
spec 53 1 744
refl 2867
law 2887
subst 2885 52 1 2886 2888
subst 2871 2872 2858 2883 2889
* 5 435
+ 2868 59
= 2891 2892
spec 73 51 2878
spec 2893 2316 2894
subst 2865 2867 2858 2890 2895
= 2550 59
= 689 1
+ 2862 51
= 2899 1
+ 51 500
+ 127 2901
+ 213 435
+ 51 717
= 2903 2904
+ 350 8
+ 350 1
+ 5 2907
= 2906 2908
all 2909
spec 34 127 744
spec 2910 51 2911
spec 2905 500 2912
+ 605 51
+ 213 2914
= 2915 717
+ 1 605
= 2397 2917
spec 15 500 744
spec 2918 51 2919
refl 2334
law 2921
subst 2916 2333 2901 2920 2922
+ 2862 1
+ 213 2397
= 2924 2925
+ 350 5
+ 2927 1
= 2928 2906
all 2929
spec 23 127 744
spec 2930 500 2931
spec 2926 51 2932
subst 2900 2334 2902 2923 2933
subst 2900 2902 2860 2913 2934
s 2316
= 1 2899
+ 2862 0
s 2938
= 2939 176
add0 2316
law 2941
refl 2361
law 2943
subst 2940 2360 2316 2942 2944
addS 2316 0
law 2946
subst 2900 2361 2936 2945 2947
refl 2317
law 2949
subst 2937 2317 2936 2948 2950
= 689 176
spec 2918 127 2919
refl 2153
law 2954
subst 2952 2152 2316 2953 2955
subst 2898 2936 2317 2951 2956
subst 2898 2317 2860 2935 2957
refl 2586
law 2959
subst 2897 2153 2860 2958 2960
subst 2851 2861 2858 2896 2961
subst 2859 2586 2858 2962 2960
* 2860 1
* 2863 5
= 2965 1
* 2316 1
+ 55 2967
* 2862 5
+ 331 2969
= 2970 1
+ 1 2967
+ 5 2969
= 2973 8
= 2969 1
* 127 1
* 500 1
+ 2976 2977
* 605 5
+ 2487 2979
= 2980 1
+ 1402 2977
+ 2505 2979
+ 2505 1
= 2983 2984
* 605 1
* 1 605
= 2986 2987
spec 66 500 744
spec 2988 1 2989
refl 2982
law 2991
subst 2985 2977 2096 2990 2992
+ 1 2979
= 2980 2994
* 213 1
= 2996 1971
spec 66 127 744
spec 2997 1 2998
refl 2978
law 3000
subst 2995 2976 1402 2999 3001
subst 2981 2982 2857 2993 3002
* 2862 1
+ 2996 2986
= 3004 3005
* 2927 1
+ 2509 59
= 3007 3008
all 3009
spec 80 127 744
spec 3010 500 3011
spec 3006 1 3012
subst 2975 2978 2857 3003 3013
refl 2972
law 3015
subst 2974 2967 2857 3014 3016
+ 1 2969
= 2970 3018
spec 56 1 744
refl 2968
law 3021
subst 3019 55 1 3020 3022
subst 2971 2972 2858 3017 3023
* 2863 1
+ 55 3004
= 3025 3026
spec 1397 2316 1398
spec 3027 1 3028
subst 2966 2968 2858 3024 3029
= 690 64
refl 2154
law 3032
subst 3031 2153 2860 2958 3033
subst 2856 2964 2858 3030 3034
subst 2856 2858 2586 2963 3035
subst 1838 2154 2586 3036 744
refl 17
law 3038
subst 2855 17 2586 3037 3039
mp 2850 2854 3040
mp 2555 2849 3041
mp 2450 2549 3042
intro 3043
mp 2155 744 744
intro 3045
intro 3046
mp 2157 744 3047
intro 3048
dne 3049
mp 2155 3044 3050
intro 3051
mp 2151 744 744
intro 3053
intro 3054
mp 2157 744 3055
intro 3056
dne 3057
mp 2151 3052 3058
intro 3059
mp 2158 3060 744
mp 2443 744 3061
intro 3062
gen 3063
mp 2160 2437 3064
intro 3065
dne 3066
intro 3067
mp 1972 744 744
intro 3069
intro 3070
mp 1974 744 3071
intro 3072
dne 3073
mp 1972 3068 3074
intro 3075
mp 1970 744 744
intro 3077
intro 3078
mp 1974 744 3079
intro 3080
dne 3081
mp 1970 3076 3082
intro 3083
mp 1975 3084 744
mp 2115 744 3085
intro 3086
gen 3087
mp 1977 2109 3088
intro 3089
dne 3090
intro 3091
intro 3092
intro 3093
gen 3094
gen 3095
intro 3096
gen 3097
mp 1736 1940 3098
intro 3099
gen 3100
gen 3101
gen 3102
mp 735 1658 3103
intro 3104
imp 867 664
all 3106
all 3107
imp 3108 1490
imp 3109 89
imp 3110 89
imp 345 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
= 17 1402
imp 3120 89
imp 3119 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 918 1956
all 3127
all 3128
imp 3129 1183
imp 3130 89
imp 3131 89
imp 345 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
= 112 1971
imp 3141 89
imp 3140 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
* 214 17
s 3148
= 7 3149
imp 3150 89
all 3151
imp 3152 89
* 1 3149
+ 3154 5
= 112 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3153 3160
imp 3161 89
imp 3162 89
all 3163
= 213 273
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 271 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
all 3174
spec 462 5 744
spec 3175 1 3176
spec 460 112 3177
imp 998 2028
all 3179
all 3180
imp 3181 1259
imp 3182 89
imp 3183 89
imp 345 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
= 127 2043
imp 3193 89
imp 3192 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
spec 3197 1 744
= 127 338
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 336 3205
imp 3206 89
= 350 273
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 271 3212
imp 3213 89
= 350 656
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 655 3219
imp 3220 89
imp 3214 3221
imp 867 3222
all 3223
all 3224
= 160 889
imp 3226 89
all 3227
imp 3228 89
+ 894 17
= 127 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3229 3235
imp 3236 89
imp 3237 89
imp 3225 3238
imp 3239 89
imp 3240 89
imp 3207 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
spec 3138 17 744
s 1476
= 330 3248
imp 3249 89
all 3250
imp 3251 89
* 1 3248
+ 3253 51
= 112 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
imp 3252 3259
imp 3260 89
* 159 127
s 3262
= 7 3263
imp 3264 89
all 3265
imp 3266 89
* 1 3263
+ 3268 5
= 213 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3267 3274
imp 3275 89
* 354 127
s 3277
= 608 3278
imp 3279 89
all 3280
imp 3281 89
* 1 3278
+ 3283 606
= 213 3284
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 3282 3289
imp 3290 89
imp 3276 3291
imp 504 3292
all 3293
all 3294
imp 3295 3163
imp 3296 89
imp 3297 89
imp 3261 3298
imp 3299 89
spec 3244 5 744
mp 3261 744 744
= 374 1002
imp 3303 89
all 3304
imp 3305 89
* 234 213
s 3307
= 7 3308
imp 3309 89
all 3310
imp 3311 89
* 1 3308
+ 3313 5
= 350 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3312 3319
imp 3320 89
s 234
* 3322 213
s 3323
= 651 3324
imp 3325 89
all 3326
imp 3327 89
* 1 3324
+ 3329 649
= 350 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3328 3335
imp 3336 89
imp 3321 3337
imp 3306 3338
= 160 1309
imp 3340 89
all 3341
imp 3342 89
* 159 350
s 3344
= 7 3345
imp 3346 89
all 3347
imp 3348 89
* 1 3345
+ 3350 5
= 500 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3349 3356
imp 3357 89
* 354 350
s 3359
= 1943 3360
imp 3361 89
all 3362
imp 3363 89
* 1 3360
+ 3365 1941
= 500 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3364 3371
imp 3372 89
imp 3358 3373
imp 3343 3374
all 3375
spec 3376 5 744
spec 3339 1 3377
= 2336 923
imp 3379 89
all 3380
imp 3381 89
= 374 605
imp 3383 89
all 3384
imp 3385 89
= 374 5
imp 3387 89
all 3388
imp 3389 89
imp 2607 3390
imp 3386 3391
= 212 17
imp 3393 89
all 3394
imp 3395 89
= 212 5
imp 3397 89
all 3398
imp 3399 89
imp 108 3400
imp 3396 3401
all 3402
spec 125 6 744
spec 3403 350 3404
spec 3392 464 3405
mp 504 3406 744
spec 102 350 744
mp 3382 3407 3408
mp 1662 3378 3409
mp 3276 3410 744
intro 3411
intro 3412
gen 3413
gen 3414
mp 3295 744 3415
mp 3162 3416 744
intro 3417
mp 3297 3302 3418
intro 3419
mp 3300 3301 3420
intro 3421
mp 3246 3247 3422
intro 3423
mp 3140 744 3424
* 1666 17
s 3426
= 353 3427
imp 3428 89
all 3429
imp 3430 89
* 1 3427
+ 3432 351
= 112 3433
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 3431 3438
imp 3439 89
= 212 3427
imp 3441 89
all 3442
imp 3443 89
+ 3432 127
= 112 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3444 3450
imp 3451 89
* 1985 112
s 3453
= 887 3454
imp 3455 89
all 3456
imp 3457 89
* 1 3454
+ 3459 213
= 127 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3458 3465
imp 3466 89
= 7 3454
imp 3468 89
all 3469
imp 3470 89
+ 3459 5
= 127 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3471 3477
imp 3478 89
= 127 1
imp 3479 3480
imp 3467 3481
s 923
* 3483 127
s 3484
= 160 3485
imp 3486 89
all 3487
imp 3488 89
* 1 3485
+ 3490 17
= 213 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 3489 3496
imp 3497 89
= 7 3485
imp 3499 89
all 3500
imp 3501 89
+ 3490 5
= 213 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3502 3508
imp 3509 89
imp 3510 104
imp 3498 3511
all 3512
= 160 3308
imp 3514 89
all 3515
imp 3516 89
+ 3313 17
= 350 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3517 3523
imp 3524 89
imp 3321 104
imp 3525 3526
all 3527
all 3528
= 500 302
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 300 3534
imp 3535 89
= 500 314
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 313 3541
imp 3542 89
imp 3543 104
imp 3536 3544
all 3545
all 3546
all 3547
spec 327 17 744
spec 3548 5 3549
spec 3529 211 3550
spec 3513 112 3551
spec 3482 1971 3552
mp 3452 3553 744
= 887 214
imp 3555 89
all 3556
imp 3557 89
= 922 464
imp 3559 89
all 3560
imp 3561 89
* 464 112
s 3563
= 7 3564
imp 3565 89
all 3566
imp 3567 89
* 1 3564
+ 3569 5
= 127 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 3568 3575
imp 3576 89
= 577 3454
imp 3578 89
all 3579
imp 3580 89
+ 3459 575
= 127 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3581 3587
imp 3588 89
imp 3577 3589
imp 3562 3590
imp 1662 3292
all 3592
spec 3593 127 744
spec 3591 1 3594
spec 92 211 744
mp 3558 3595 3596
mp 3162 3597 744
mp 3440 3554 3598
mp 3141 3425 3599
intro 3600
mp 3144 3200 3601
intro 3602
mp 3199 744 3603
intro 3604
gen 3605
mp 3164 3178 3606
intro 3607
dne 3608
intro 3609
mp 487 744 744
intro 3611
intro 3612
mp 594 744 3613
intro 3614
dne 3615
mp 487 3610 3616
intro 3617
mp 593 744 744
intro 3619
intro 3620
mp 594 744 3621
intro 3622
dne 3623
mp 593 3618 3624
intro 3625
mp 595 744 744
intro 3627
intro 3628
mp 597 744 3629
intro 3630
dne 3631
mp 595 3626 3632
intro 3633
mp 345 744 744
intro 3635
intro 3636
mp 597 744 3637
intro 3638
dne 3639
mp 345 3634 3640
intro 3641
mp 598 3642 744
mp 3147 744 3643
intro 3644
gen 3645
mp 600 744 3646
intro 3647
dne 3648
mp 3126 744 3649
intro 3650
gen 3651
mp 603 744 3652
intro 3653
dne 3654
intro 3655
gen 3656
gen 3657
gen 3658
mp 647 3105 3659
intro 3660
imp 1662 418
all 3662
all 3663
imp 3664 1682
imp 3665 89
imp 3666 89
imp 345 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
= 374 1668
imp 3676 89
all 3677
imp 3678 89
+ 1673 112
= 17 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3679 3685
imp 3686 89
imp 3687 89
imp 3664 3688
imp 3689 89
imp 3690 89
imp 345 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 104
imp 3675 3700
all 3701
all 3702
imp 573 3703
all 3704
imp 421 1752
imp 3706 89
imp 3707 89
imp 345 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 432 104
imp 3716 3717
all 3718
all 3719
ind 573
= 1 5
spec 433 1 744
mp 432 3723 744
subst 3722 1 51 3724 1468
spec 433 5 744
mp 3716 3726 744
subst 1526 51 1 3725 3727
intro 3728
intro 3729
gen 3730
gen 3731
mp 3720 3721 3732
= 17 239
imp 3734 89
imp 1501 3735
imp 3736 89
imp 3737 89
all 3738
imp 1981 418
all 3740
all 3741
imp 3742 2001
imp 3743 89
imp 3744 89
imp 345 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
= 5 222
imp 3754 89
imp 1194 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3753 3760
spec 544 17 744
spec 3761 5 3762
mp 3675 3763 744
= 17 222
imp 3765 89
imp 1194 3766
imp 3767 89
imp 3768 89
all 3769
= 212 1987
imp 3771 89
all 3772
imp 3773 89
+ 1992 127
= 17 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3774 3780
imp 3781 89
imp 3782 89
imp 3742 3783
imp 3784 89
imp 3785 89
imp 345 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3343 418
all 3795
all 3796
* 3483 5
s 3798
= 374 3799
imp 3800 89
all 3801
imp 3802 89
* 1 3799
+ 3804 112
= 17 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3803 3810
imp 3811 89
imp 3812 89
imp 3797 3813
imp 3814 89
imp 3815 89
imp 345 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
* 214 1
= 5 3825
imp 3826 89
imp 1270 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3824 3832
spec 544 112 744
spec 3833 5 3834
mp 3794 3835 744
= 112 17
= 3148 1
mp 3765 744 744
intro 3839
intro 3840
mp 3767 744 3841
intro 3842
dne 3843
subst 2855 17 222 3844 3039
= 3148 3825
imp 1170 2664
imp 3847 89
imp 3848 89
imp 345 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 1246 2691
imp 3858 89
imp 3859 89
imp 345 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 1270 1526
imp 3868 3869
spec 1901 5 744
spec 3870 1 3871
= 112 219
imp 3873 89
imp 3857 3874
mp 3857 744 744
intro 3876
intro 3877
mp 3875 744 3878
intro 3879
dne 3880
mp 3857 3872 3881
mp 1194 744 744
intro 3883
intro 3884
mp 3767 744 3885
intro 3886
dne 3887
mp 1194 3882 3888
refl 219
law 3890
subst 3846 5 1 3889 3891
subst 3838 222 17 3845 3892
mp 3873 744 744
intro 3894
intro 3895
mp 3875 744 3896
intro 3897
dne 3898
subst 3480 219 17 3893 3899
mp 3837 744 3900
intro 3901
gen 3902
mp 3770 3836 3903
intro 3904
dne 3905
mp 37 744 3906
intro 3907
gen 3908
mp 3739 3764 3909
intro 3910
dne 3911
intro 3912
intro 3913
gen 3914
gen 3915
intro 3916
gen 3917
mp 3705 3733 3918
mp 574 3661 3919
intro 3920
imp 3739 89
= 112 222
imp 3923 89
imp 1194 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
= 127 3825
imp 3930 89
imp 1270 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
spec 3934 1 744
= 350 410
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 409 3942
imp 3943 89
imp 3214 3944
imp 867 3945
all 3946
all 3947
imp 3948 3238
imp 3949 89
imp 3950 89
imp 3207 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
spec 1192 17 744
= 405 3278
imp 3958 89
all 3959
imp 3960 89
+ 3283 403
= 213 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 3961 3967
imp 3968 89
imp 3276 3969
imp 504 3970
all 3971
all 3972
imp 3973 3163
imp 3974 89
imp 3975 89
imp 3261 3976
imp 3977 89
spec 3954 5 744
+ 1338 1
= 3980 3324
imp 3981 89
all 3982
imp 3983 89
+ 3329 1337
= 350 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 3984 3990
imp 3991 89
imp 3321 3992
imp 3306 3993
= 405 3360
imp 3995 89
all 3996
imp 3997 89
+ 3365 403
= 500 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 3998 4004
imp 4005 89
imp 3358 4006
imp 3343 4007
all 4008
spec 4009 5 744
spec 3994 1 4010
mp 1662 4011 3409
mp 3276 4012 744
intro 4013
intro 4014
gen 4015
gen 4016
mp 3973 744 4017
mp 3162 4018 744
intro 4019
mp 3975 3302 4020
intro 4021
mp 3978 3979 4022
intro 4023
mp 3956 3957 4024
intro 4025
mp 1194 744 4026
+ 509 1
= 4028 3427
imp 4029 89
all 4030
imp 4031 89
+ 3432 508
= 112 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4032 4038
imp 4039 89
spec 3482 222 3552
mp 3452 4041 744
+ 889 1
= 4043 3454
imp 4044 89
all 4045
imp 4046 89
+ 3459 888
= 127 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4047 4053
imp 4054 89
imp 3577 4055
imp 3562 4056
imp 1662 3970
all 4058
spec 4059 127 744
spec 4057 1 4060
mp 3558 4061 3596
mp 3162 4062 744
mp 4040 4042 4063
mp 3923 4027 4064
intro 4065
mp 3926 3937 4066
intro 4067
mp 3936 744 4068
intro 4069
gen 4070
mp 3164 3178 4071
intro 4072
dne 4073
intro 4074
mp 489 744 3613
intro 4076
dne 4077
mp 487 4075 4078
intro 4079
mp 471 744 744
intro 4081
intro 4082
mp 489 744 4083
intro 4084
dne 4085
mp 471 4080 4086
intro 4087
mp 490 744 744
intro 4089
intro 4090
mp 492 744 4091
intro 4092
dne 4093
mp 490 4088 4094
intro 4095
mp 492 744 3637
intro 4097
dne 4098
mp 345 4096 4099
intro 4100
mp 493 4101 744
mp 3929 744 4102
intro 4103
gen 4104
mp 495 744 4105
intro 4106
dne 4107
mp 3922 744 4108
intro 4109
gen 4110
mp 498 744 4111
intro 4112
dne 4113
intro 4114
gen 4115
gen 4116
mp 545 3921 4117
intro 4118
imp 289 89
all 4120
* 296 1
+ 4122 5
= 4123 17
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
imp 313 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
* 176 5
spec 451 4134 744
spec 4133 17 4135
imp 321 89
all 4137
imp 4138 89
spec 4137 1 744
= 4123 213
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 313 4145
imp 4146 89
imp 4147 321
* 159 213
s 4149
= 7 4150
imp 4151 89
all 4152
imp 4153 89
* 4150 1
+ 4155 5
= 4156 350
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4154 4161
imp 4162 89
* 1 4150
+ 4164 5
= 350 4165
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
imp 4154 4170
imp 4171 89
imp 4163 4172
all 4173
= 282 500
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 271 4179
imp 4180 89
= 500 273
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 271 4186
imp 4187 89
imp 4181 4188
all 4189
all 4190
spec 456 112 744
spec 4191 17 4192
spec 4174 5 4193
spec 4148 1 4194
mp 289 4195 744
mp 280 4140 4196
intro 4197
mp 4139 744 4198
intro 4199
gen 4200
mp 4121 4136 4201
intro 4202
dne 4203
gen 4204
gen 4205
gen 4206
mp 463 4119 4207
intro 4208
mp 271 744 744
intro 4210
intro 4211
mp 288 744 4212
intro 4213
dne 4214
mp 271 744 4215
mp 286 744 744
intro 4217
intro 4218
mp 288 744 4219
intro 4220
dne 4221
spec 304 1 744
= 213 1
* 296 5
+ 4225 17
= 4226 42
= 4122 301
spec 66 267 744
spec 4228 1 4229
refl 282
law 4231
subst 4227 281 272 4230 4232
= 1 4226
subst 4234 282 127 744 4232
subst 4224 282 273 4233 4235
mp 274 4223 4236
intro 4237
mp 306 744 4238
intro 4239
gen 4240
mp 285 4222 4241
intro 4242
dne 4243
mp 277 4216 4244
intro 4245
intro 4246
gen 4247
gen 4248
gen 4249
gen 4250
mp 457 4209 4251
intro 4252
= 252 159
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 251 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 450 4263
all 4264
= 7 159
imp 4266 89
all 4267
imp 4268 89
+ 535 5
= 4270 0
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 4269 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
ind 450
+ 58 0
= 4282 0
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 439 4287
imp 4288 89
spec 4278 0 744
spec 439 1 744
mp 439 744 4291
* 176 0
+ 4293 0
= 4294 0
spec 4284 0 744
* 6 0
+ 4297 0
= 4298 1
mul0 176
law 4300
add0 4293
law 4302
subst 4299 4293 0 4301 4303
mp 4295 4296 4304
intro 4305
mp 4286 4292 4306
intro 4307
mp 4289 4290 4308
intro 4309
mp 4280 4281 4310
= 7 211
imp 4312 89
all 4313
imp 4314 89
+ 222 5
= 4316 234
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 4315 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
mp 444 744 744
intro 4327
intro 4328
mp 446 744 4329
intro 4330
dne 4331
= 7 214
imp 4333 89
all 4334
imp 4335 89
+ 3825 5
= 4337 211
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4336 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
= 6 234
imp 4348 89
+ 354 1
= 4350 211
imp 4351 89
all 4352
imp 4353 89
+ 222 159
= 4355 234
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4354 4360
imp 4361 89
spec 4345 6 744
= 160 211
imp 4364 89
all 4365
imp 4366 89
= 159 1
imp 4368 89
+ 3322 1
= 4370 5
imp 4371 89
all 4372
imp 4373 89
imp 4369 4374
imp 3390 4375
spec 198 6 744
spec 4376 234 4377
mp 4367 4378 744
mp 4349 4379 744
mp 4354 744 4380
+ 239 6
= 4382 159
spec 4357 1 744
+ 219 159
= 4385 1
s 252
+ 219 17
s 4388
= 4389 176
refl 4387
law 4391
subst 4390 252 17 744 4392
addS 239 5
law 4394
subst 4386 4387 159 4393 4395
mp 4383 4384 4396
intro 4397
mp 4359 4381 4398
intro 4399
mp 4362 4363 4400
intro 4401
mp 4347 744 4402
intro 4403
= 435 211
imp 4405 89
all 4406
imp 4407 89
+ 222 0
= 4409 234
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
imp 4408 4414
imp 4415 89
spec 4345 0 744
spec 439 112 744
mp 4408 744 4418
* 234 176
+ 4420 0
= 4421 159
spec 4411 176 744
* 211 6
+ 4424 0
= 4425 1
+ 239 234
+ 219 211
= 4428 1
+ 64 1
+ 64 159
= 4430 4431
= 1 211
= 1 159
refl 6
law 4435
subst 4434 6 234 744 4436
refl 234
law 4438
subst 4433 234 6 4437 4439
+ 58 6
refl 4441
law 4442
subst 4432 6 234 4440 4443
subst 4429 4382 159 4396 4444
mulS 234 1
law 4446
add0 4420
law 4448
subst 4426 4420 4427 4447 4449
subst 4426 4427 159 4445 4450
mp 4422 4423 4451
intro 4452
mp 4413 4419 4453
intro 4454
mp 4416 4417 4455
intro 4456
mp 4347 744 4457
intro 4458
mp 4349 4404 4459
intro 4460
dne 4461
mp 4347 744 4462
intro 4463
gen 4464
mp 443 4332 4465
intro 4466
dne 4467
intro 4468
mp 251 744 744
intro 4470
intro 4471
mp 446 744 4472
intro 4473
dne 4474
mp 251 4469 4475
mp 4326 744 4476
intro 4477
gen 4478
mp 449 744 4479
intro 4480
dne 4481
intro 4482
gen 4483
mp 4265 4311 4484
gen 4485
mp 452 4253 4486
intro 4487
imp 97 439
spec 166 0 744
spec 4489 1 4490
spec 97 1 744
mp 97 4491 4492
gen 4493
mp 440 4488 4494
intro 4495
= 5 51
= 17 51
= 212 3248
imp 4499 89
all 4500
imp 4501 89
+ 3253 127
= 112 4503
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 4502 4508
imp 4509 89
= 7 3248
imp 4511 89
all 4512
imp 4513 89
+ 3253 5
= 112 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4514 4520
imp 4521 89
imp 4522 1838
imp 4510 4523
s 1372
= 160 4525
imp 4526 89
all 4527
imp 4528 89
* 1 4525
+ 4530 17
= 127 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4529 4536
imp 4537 89
= 7 4525
imp 4539 89
all 4540
imp 4541 89
+ 4530 5
= 127 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4542 4548
imp 4549 89
imp 4550 104
imp 4538 4551
all 4552
= 350 302
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 300 4558
imp 4559 89
= 350 314
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 313 4565
imp 4566 89
imp 4567 104
imp 4560 4568
all 4569
all 4570
all 4571
spec 327 5 744
spec 4572 1 4573
spec 325 0 4574
spec 4553 17 4575
spec 4524 51 4576
mp 386 4577 744
mp 345 4578 744
intro 4579
mp 386 744 744
intro 4581
intro 4582
mp 422 744 4583
intro 4584
dne 4585
mp 386 4580 4586
intro 4587
mp 421 744 744
intro 4589
intro 4590
mp 422 744 4591
intro 4592
dne 4593
mp 421 4588 4594
intro 4595
mp 423 744 744
intro 4597
intro 4598
mp 425 744 4599
intro 4600
dne 4601
mp 423 4596 4602
intro 4603
mp 425 744 3637
intro 4605
dne 4606
mp 345 4604 4607
intro 4608
mp 426 4609 744
mp 4498 744 4610
intro 4611
gen 4612
mp 428 744 4613
intro 4614
dne 4615
mp 4497 744 4616
intro 4617
gen 4618
mp 431 744 4619
intro 4620
dne 4621
intro 4622
gen 4623
mp 434 4496 4624
intro 4625
mp 388 744 4583
intro 4627
dne 4628
mp 386 4580 4629
intro 4630
mp 373 744 744
intro 4632
intro 4633
mp 388 744 4634
intro 4635
dne 4636
mp 373 4631 4637
intro 4638
mp 389 744 744
intro 4640
intro 4641
mp 391 744 4642
intro 4643
dne 4644
mp 389 4639 4645
intro 4646
mp 391 744 3637
intro 4648
dne 4649
mp 345 4647 4650
intro 4651
mp 392 4652 744
mp 4498 744 4653
intro 4654
gen 4655
mp 394 744 4656
intro 4657
dne 4658
mp 4497 744 4659
intro 4660
gen 4661
mp 397 744 4662
intro 4663
dne 4664
intro 4665
gen 4666
gen 4667
mp 402 4626 4668
intro 4669
+ 4122 17
= 4671 213
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 300 4676
imp 4677 89
* 211 213
s 4679
= 374 4680
imp 4681 89
all 4682
imp 4683 89
* 4680 1
+ 4685 112
= 4686 350
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 4684 4691
imp 4692 89
= 7 4680
imp 4694 89
all 4695
imp 4696 89
+ 4685 5
= 4698 350
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 4697 4703
imp 4704 89
imp 4705 1526
imp 4693 4706
* 214 350
s 4708
= 160 4709
imp 4710 89
all 4711
imp 4712 89
* 4709 1
+ 4714 17
= 4715 500
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4713 4720
imp 4721 89
= 7 4709
imp 4723 89
all 4724
imp 4725 89
+ 4714 5
= 4727 500
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 4726 4732
imp 4733 89
imp 4734 104
imp 4722 4735
all 4736
= 240 605
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 238 4742
imp 4743 89
= 252 605
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 251 4749
imp 4750 89
imp 4751 104
imp 4744 4752
all 4753
all 4754
spec 264 127 744
spec 4755 266 4756
spec 4737 5 4757
spec 4707 1 4758
* 1 4680
+ 4760 5
= 350 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4697 4766
imp 4767 89
imp 4768 4705
* 3345 1
+ 4770 5
= 4771 500
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 3349 4776
imp 4777 89
imp 3358 4778
all 4779
= 605 273
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 271 4785
imp 4786 89
= 282 605
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 271 4792
imp 4793 89
imp 4787 4794
all 4795
all 4796
spec 293 127 744
spec 4797 112 4798
spec 4780 17 4799
spec 4769 5 4800
mp 309 4801 744
mp 4678 4759 4802
spec 4769 1 4800
mp 321 4804 744
mp 4147 4803 4805
intro 4806
intro 4807
gen 4808
gen 4809
gen 4810
gen 4811
gen 4812
mp 328 4670 4813
intro 4814
mp 279 744 4212
intro 4816
dne 4817
mp 271 744 4818
mp 277 744 744
intro 4820
intro 4821
mp 279 744 4822
intro 4823
dne 4824
spec 4673 1 744
= 4226 1
= 1 213
refl 127
law 4829
subst 4828 127 273 744 4830
subst 4827 273 127 4831 4233
mp 283 4826 4832
intro 4833
mp 4675 744 4834
intro 4835
gen 4836
mp 276 4825 4837
intro 4838
dne 4839
mp 286 4819 4840
intro 4841
intro 4842
gen 4843
gen 4844
gen 4845
gen 4846
mp 294 4815 4847
intro 4848
imp 224 89
all 4850
= 220 4388
+ 1 112
= 2408 4853
= 127 112
imp 4854 4855
+ 1 213
= 4857 13
= 213 5
imp 4858 4859
all 4860
spec 46 112 744
spec 4861 17 4862
spec 4856 219 4863
+ 3148 127
= 4865 1
= 350 1
+ 3825 112
+ 3148 112
= 4868 4869
= 1 17
= 8 112
imp 4872 89
all 4873
imp 4874 89
imp 4875 1526
imp 121 4876
spec 202 5 744
spec 4877 1 4878
= 374 214
imp 4880 89
all 4881
imp 4882 89
= 212 464
imp 4884 89
all 4885
imp 4886 89
+ 508 112
= 4888 350
+ 3825 127
= 4890 350
imp 4891 187
imp 4889 4892
imp 4887 4893
= 887 923
imp 4895 89
all 4896
imp 4897 89
+ 888 127
= 4899 500
* 464 1
+ 4901 213
= 4902 500
imp 4903 187
imp 4900 4904
imp 4898 4905
all 4906
= 922 1002
imp 4908 89
all 4909
imp 4910 89
+ 924 213
= 4912 605
* 923 1
+ 4914 17
= 4915 605
imp 4916 187
imp 4913 4917
imp 4911 4918
all 4919
all 4920
= 212 1309
imp 4922 89
all 4923
imp 4924 89
+ 1003 112
= 4926 648
* 1002 1
+ 4928 17
= 4929 648
imp 4930 187
imp 4927 4931
imp 4925 4932
all 4933
all 4934
all 4935
= 220 679
= 223 679
imp 4938 187
imp 4937 4939
imp 218 4940
all 4941
all 4942
all 4943
all 4944
spec 232 213 744
spec 4945 127 4946
spec 4936 17 4947
spec 4921 112 4948
spec 4907 1 4949
spec 4894 5 4950
mp 4883 4951 744
mp 224 4952 744
mp 221 4953 744
mp 108 4879 4954
= 887 464
imp 4956 89
all 4957
imp 4958 89
= 4865 350
= 4868 350
imp 4961 4875
imp 4960 4962
imp 4959 4963
= 922 923
imp 4965 89
all 4966
imp 4967 89
+ 888 213
= 4969 500
+ 4901 127
= 4971 500
imp 4972 187
imp 4970 4973
imp 4968 4974
all 4975
+ 923 1
= 4977 1002
imp 4978 89
all 4979
imp 4980 89
+ 924 350
= 4982 605
imp 4983 4917
imp 4981 4984
all 4985
all 4986
spec 4936 112 4947
spec 4987 17 4988
spec 4976 5 4989
spec 4964 1 4990
mp 218 4991 744
mp 221 4992 744
mp 224 4993 744
mp 187 4955 4994
refl 5
law 4996
subst 4871 5 1 4995 4997
subst 3722 1 5 4998 1468
refl 4388
law 5000
subst 4870 5 1 4999 5001
= 1 4888
refl 223
law 5004
subst 5003 223 213 744 5005
subst 4867 223 4388 5002 5006
subst 4866 213 4388 5007 744
mp 4852 4864 5008
mp 3837 744 5009
intro 5010
gen 5011
mp 4851 744 5012
intro 5013
dne 5014
mp 37 744 5015
intro 5016
gen 5017
mp 243 744 5018
intro 5019
dne 5020
intro 5021
mp 256 744 744
intro 5023
intro 5024
mp 258 744 5025
intro 5026
dne 5027
mp 256 5022 5028
intro 5029
mp 258 744 4472
intro 5031
dne 5032
mp 251 5030 5033
intro 5034
mp 259 5035 744
intro 5036
mp 244 744 744
intro 5038
intro 5039
mp 246 744 5040
intro 5041
dne 5042
mp 244 5037 5043
intro 5044
mp 238 744 744
intro 5046
intro 5047
mp 246 744 5048
intro 5049
dne 5050
mp 238 5045 5051
intro 5052
mp 247 5053 744
intro 5054
intro 5055
gen 5056
gen 5057
gen 5058
gen 5059
mp 265 4849 5060
intro 5061
s 4865
+ 5063 1
= 5064 4865
imp 5065 89
all 5066
imp 5067 89
spec 172 220 744
+ 4888 1
= 5070 4865
imp 5071 89
all 5072
imp 5073 89
= 5064 4888
imp 5075 89
all 5076
imp 5077 89
+ 3563 213
s 5079
+ 5080 1
* 464 17
+ 5082 127
= 5081 5083
imp 5084 89
all 5085
imp 5086 89
+ 5083 1
= 5088 5
imp 5089 89
all 5090
imp 5091 89
= 5081 5
imp 5093 89
all 5094
imp 5095 89
imp 5092 5096
imp 5087 5097
* 923 127
+ 5099 350
s 5100
+ 5101 1
= 5102 17
imp 5103 89
all 5104
imp 5105 89
= 5102 5
imp 5107 89
all 5108
imp 5109 89
imp 108 5110
imp 5106 5111
all 5112
s 220
spec 125 5114 744
spec 5113 223 5115
spec 5098 220 5116
+ 3148 214
+ 5118 1
= 5119 4888
imp 5120 89
all 5121
imp 5122 89
= 5064 5118
imp 5124 89
all 5125
imp 5126 89
+ 3563 464
= 5081 5128
imp 5129 89
all 5130
imp 5131 89
+ 5128 1
= 5133 5
imp 5134 89
all 5135
imp 5136 89
imp 5137 5096
imp 5132 5138
spec 5113 4428 5115
spec 5139 223 5140
+ 3148 211
+ 5142 1
= 5143 5118
imp 5144 89
all 5145
imp 5146 89
= 5064 5142
imp 5148 89
all 5149
imp 5150 89
+ 3563 214
= 5081 5152
imp 5153 89
all 5154
imp 5155 89
+ 5152 1
= 5157 5
imp 5158 89
all 5159
imp 5160 89
imp 5161 5096
imp 5156 5162
+ 219 234
spec 5113 5164 5115
spec 5163 4428 5165
= 5114 5164
= 5063 1
imp 5168 5096
spec 110 5114 744
spec 5169 5164 5170
= 1 5142
addS 219 112
law 5173
refl 5164
law 5175
subst 5172 5164 5114 5174 5176
mp 5167 5171 5177
mp 5151 5166 5178
+ 3148 1
= 5180 3148
imp 5181 89
all 5182
imp 5183 89
+ 3563 1
= 5185 3563
imp 5186 89
all 5187
imp 5188 89
= 887 5
imp 5190 89
all 5191
imp 5192 89
+ 3563 5
= 5157 5194
imp 5195 89
all 5196
imp 5197 89
imp 5193 5198
imp 5189 5199
+ 5099 1
= 5201 5099
imp 5202 89
all 5203
imp 5204 89
+ 5099 17
+ 5206 1
+ 5099 5
= 5207 5208
imp 5209 89
all 5210
imp 5211 89
imp 108 5212
imp 5205 5213
all 5214
* 1002 213
+ 5216 1
= 5217 112
imp 5218 89
all 5219
imp 5220 89
+ 5216 17
+ 5222 1
= 5223 135
imp 5224 89
all 5225
imp 5226 89
imp 108 5227
imp 5221 5228
all 5229
all 5230
spec 144 219 744
spec 5231 219 5232
spec 5215 234 5233
spec 5200 211 5234
spec 92 219 744
mp 5184 5235 5236
mp 218 5237 744
mp 5147 5179 5238
mp 5127 5141 5239
+ 508 1
= 5241 4888
imp 5242 89
all 5243
imp 5244 89
= 5119 508
imp 5246 89
all 5247
imp 5248 89
= 5133 5082
imp 5250 89
all 5251
imp 5252 89
+ 5082 1
= 5254 5
imp 5255 89
all 5256
imp 5257 89
imp 5258 5137
imp 5253 5259
+ 5099 923
+ 5261 1
= 5262 17
imp 5263 89
all 5264
imp 5265 89
= 5262 5
imp 5267 89
all 5268
imp 5269 89
imp 108 5270
imp 5266 5271
all 5272
spec 125 4428 744
spec 5273 222 5274
spec 5260 223 5275
* 214 159
+ 5277 1
= 5278 508
imp 5279 89
all 5280
imp 5281 89
= 5119 5277
imp 5283 89
all 5284
imp 5285 89
* 464 234
= 5133 5287
imp 5288 89
all 5289
imp 5290 89
+ 5287 1
= 5292 5
imp 5293 89
all 5294
imp 5295 89
imp 5296 5137
imp 5291 5297
spec 5273 4424 5274
spec 5298 222 5299
= 4428 4424
= 5118 1
imp 5302 5137
spec 110 4428 744
spec 5303 4424 5304
= 1 5277
mulS 211 5
law 5307
refl 4424
law 5309
subst 5306 4424 4428 5308 5310
mp 5301 5305 5311
mp 5286 5300 5312
= 5292 888
imp 5314 89
all 5315
imp 5316 89
imp 3390 5317
imp 3562 5318
= 4977 923
imp 5320 89
all 5321
imp 5322 89
* 923 17
+ 5324 1
= 5325 924
imp 5326 89
all 5327
imp 5328 89
imp 108 5329
imp 5323 5330
all 5331
= 2802 112
imp 5333 89
all 5334
imp 5335 89
* 1002 17
+ 5337 1
= 5338 148
imp 5339 89
all 5340
imp 5341 89
imp 108 5342
imp 5336 5343
all 5344
all 5345
spec 157 211 744
spec 5346 211 5347
spec 5332 6 5348
spec 5319 1 5349
mp 3558 5350 3596
mp 195 5351 744
mp 5282 5313 5352
mp 5249 5276 5353
= 223 223
spec 5243 17 744
mp 5355 5356 5005
intro 5357
mp 5245 5354 5358
mp 5123 5240 5359
mp 5078 5117 5360
= 223 220
= 4888 1
imp 5363 5092
spec 110 223 744
spec 5364 220 5365
= 1 4865
refl 220
law 5368
subst 5367 220 213 744 5369
subst 5363 213 220 5370 744
mp 5362 5366 5371
mp 5074 5361 5372
mp 5068 5069 5373
intro 5374
imp 187 89
spec 209 1 744
spec 208 5 5377
mp 5376 5378 744
mp 195 5375 5379
intro 5380
dne 5381
intro 5382
intro 5383
intro 5384
gen 5385
gen 5386
gen 5387
gen 5388
gen 5389
gen 5390
mp 233 5062 5391
intro 5392
imp 3722 89
spec 198 1 744
spec 197 5 5395
imp 121 89
imp 5397 4875
spec 189 5 744
spec 5398 1 5399
mp 183 5400 744
mp 187 5396 5401
imp 1526 121
spec 110 5 744
spec 5403 1 5404
subst 3722 1 5 744 1468
mp 104 5405 5406
mp 108 744 5407
intro 5408
mp 5394 5402 5409
intro 5410
gen 5411
gen 5412
mp 210 5393 5413
intro 5414
= 160 17
imp 5416 89
all 5417
imp 5418 89
spec 172 5 744
= 374 17
imp 5421 89
all 5422
imp 5423 89
imp 108 3390
imp 5424 5425
spec 3403 1 3404
spec 5426 5 5427
imp 1526 89
imp 5429 3390
imp 121 5430
spec 198 5 744
spec 5431 1 5432
mp 108 5433 744
mp 191 5434 744
mp 195 5428 5435
mp 187 5436 744
mp 5419 5420 5437
intro 5438
dne 5439
intro 5440
intro 5441
gen 5442
gen 5443
mp 203 5415 5444
intro 5445
spec 181 1 744
mp 175 5447 744
= 212 112
imp 5449 89
all 5450
imp 5451 89
spec 5450 1 744
+ 211 5
= 5454 1
= 1 133
refl 135
law 5457
subst 5456 135 17 744 5458
subst 2855 17 135 5459 3039
= 5454 128
subst 4871 5 176 744 4997
+ 51 4853
+ 112 176
+ 127 6
= 1 5465
= 5465 1
+ 112 435
+ 127 1393
= 5469 1
+ 51 113
+ 127 5
+ 51 5472
= 5473 435
spec 2409 1 2410
refl 5471
law 5476
subst 5474 113 4853 5475 5477
spec 2323 1 2329
subst 5470 5471 5463 5478 5479
= 5465 128
= 6 1
+ 1 51
spec 15 1 744
spec 14 51 5484
+ 5 51
= 1 5486
= 5486 1
+ 1 0
s 5489
+ 5 0
s 5491
= 5492 176
add0 1
law 5494
refl 5490
law 5496
subst 5493 5489 1 5495 5497
addS 1 0
law 5499
subst 5488 5490 176 5498 5500
refl 5483
law 5502
subst 5487 5483 176 5501 5503
subst 5482 5483 435 5485 5504
refl 5464
law 5506
subst 5481 176 435 5505 5507
subst 5467 5468 5463 5480 5508
subst 5466 5464 5463 5509 5507
+ 2382 1
+ 2384 5
= 5512 1
+ 2384 1
= 5514 2322
+ 1393 1
+ 51 8
= 5516 5517
all 5518
spec 23 51 744
spec 5519 112 5520
spec 5515 1 5521
subst 5513 5471 5463 5478 5522
= 5454 13
refl 374
law 5525
subst 5524 234 2382 2430 5526
subst 5455 5511 5463 5523 5527
subst 5455 5463 5464 5510 5528
subst 5461 176 5 5462 5529
subst 5455 135 17 5460 5530
mp 5421 5453 5531
intro 5532
mp 5452 744 5533
intro 5534
gen 5535
mp 179 5448 5536
intro 5537
dne 5538
mp 5424 744 5539
intro 5540
= 112 113
subst 3722 1 0 744 1468
= 1 2415
+ 17 0
add0 17
law 5546
refl 5545
law 5548
subst 5544 5545 17 5547 5549
subst 5542 0 1 5543 5550
subst 1838 25 5 744 5551
mp 37 744 5552
intro 5553
dne 5554
mp 5424 744 5555
intro 5556
mp 175 5541 5557
intro 5558
dne 5559
mp 5424 744 5560
intro 5561
gen 5562
mp 107 744 5563
intro 5564
dne 5565
intro 5566
intro 5567
gen 5568
gen 5569
mp 199 5446 5570
intro 5571
imp 195 89
= 8 159
imp 5574 89
all 5575
imp 5576 89
imp 5573 5577
all 5578
imp 189 5579
all 5580
imp 97 89
= 8 0
imp 5583 89
all 5584
imp 5585 89
imp 5582 5586
all 5587
ind 189
mp 97 744 4492
intro 5590
dne 5591
intro 5592
gen 5593
mp 5588 5589 5594
= 25 234
imp 5596 89
all 5597
imp 5598 89
= 8 211
imp 5600 89
all 5601
imp 5602 89
spec 166 1 744
spec 165 17 5604
= 128 5
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
= 8 127
imp 5611 89
all 5612
imp 5613 89
imp 5610 5614
spec 5615 1 744
= 212 6
imp 5617 89
all 5618
imp 5619 89
imp 5609 5620
spec 166 17 744
spec 5621 1 5622
mp 121 5623 744
subst 3400 176 5 5462 5624
mp 5424 744 5625
intro 5626
mp 5397 5616 5627
mp 4875 5605 5628
subst 5603 176 5 5462 5629
mp 5599 744 5630
intro 5631
gen 5632
mp 179 5448 5633
intro 5634
dne 5635
mp 5577 744 5636
intro 5637
= 8 234
imp 5639 89
all 5640
imp 5641 89
spec 97 6 744
subst 5642 0 1 5543 5643
mp 5577 744 5644
intro 5645
mp 175 5638 5646
intro 5647
dne 5648
intro 5649
gen 5650
intro 5651
gen 5652
mp 5581 5595 5653
mp 190 5572 5654
intro 5655
= 176 0
imp 5657 89
= 6 176
imp 5659 89
all 5660
imp 5661 89
imp 5658 5662
imp 181 5663
all 5664
= 0 0
imp 5666 89
= 0 176
imp 5668 89
all 5669
imp 5670 89
imp 5667 5671
ind 181
mp 5666 744 1456
intro 5674
dne 5675
intro 5676
mp 5672 5673 5677
= 176 176
spec 5660 1 744
refl 176
law 5681
mp 5679 5680 5682
intro 5683
intro 5684
intro 5685
gen 5686
mp 5665 5678 5687
mp 182 5656 5688
intro 5689
nz 1
law 5691
+ 5 176
= 5693 5491
+ 1 6
= 5695 5489
= 6 0
imp 5696 5697
+ 1 159
= 5699 13
= 159 5
imp 5700 5701
all 5702
spec 46 176 744
spec 5703 0 5704
spec 5698 5 5705
+ 17 6
= 5707 1
+ 159 5
= 5709 1
= 1 5545
add0 5
law 5712
refl 5491
law 5714
subst 5711 5491 5 5713 5715
subst 5710 5 5491 5716 744
+ 51 13
= 1 5709
+ 51 17
+ 5720 5
= 5721 1
+ 51 18
= 5723 435
= 25 42
spec 15 5 744
spec 5725 1 5726
refl 5517
law 5728
subst 5724 8 13 5727 5729
+ 5720 1
+ 51 25
= 5731 5732
spec 5519 5 5520
spec 5733 1 5734
subst 5722 5517 5718 5730 5735
= 5709 13
spec 5725 51 5726
+ 17 51
= 1 5739
= 5739 1
s 5545
= 5742 176
refl 5492
law 5744
subst 5743 5491 5 5713 5745
addS 5 0
law 5747
subst 5741 5492 6 5746 5748
refl 5486
law 5750
subst 5740 5486 6 5749 5751
subst 4368 5486 1393 5738 5752
refl 7
law 5754
subst 5737 6 1393 5753 5755
subst 5710 5516 5718 5736 5756
subst 5719 7 5718 5757 5755
+ 5 435
+ 17 1393
= 5760 1
+ 17 435
= 5762 5732
+ 112 8
+ 5 113
= 5764 5765
all 5766
spec 34 5 744
spec 5767 51 5768
spec 5763 1 5769
subst 5761 5517 5718 5730 5770
= 5707 25
refl 5693
law 5773
subst 5772 176 435 5505 5774
subst 5708 5759 5718 5771 5775
subst 5708 5718 7 5758 5776
subst 5708 7 5491 5717 5777
mp 5694 5706 5778
mp 5657 5692 5779
mp 89 744 5780
intro 5781
gen 5782
mp 170 744 5783
intro 5784
dne 5785
intro 5786
gen 5787
mp 173 5690 5788
intro 5789
= 374 159
imp 5791 89
all 5792
imp 5793 89
spec 5792 1 744
+ 234 5
= 5796 176
= 1 135
refl 25
law 5799
subst 5798 25 5 744 5800
subst 4871 5 25 5801 4997
= 5796 1
+ 51 42
s 25
s 135
= 1 5806
= 5806 1
+ 42 51
+ 5 112
+ 5810 51
= 5811 1
+ 1 5720
= 5759 5517
spec 34 1 744
spec 33 51 5815
spec 5814 17 5816
+ 1 5739
+ 5 2407
= 5819 8
= 113 4853
spec 15 17 744
spec 5821 51 5822
refl 5818
law 5824
subst 5820 5739 5720 5823 5825
+ 5810 1
= 5827 5765
spec 23 1 744
spec 22 17 5829
spec 5828 51 5830
subst 5812 5818 5813 5826 5831
subst 5812 5813 5804 5817 5832
s 42
= 1 5811
+ 42 0
s 5836
+ 5810 0
s 5838
= 5839 176
add0 42
law 5841
refl 5837
law 5843
subst 5840 5836 42 5842 5844
addS 42 0
law 5846
subst 5812 5837 5834 5845 5847
refl 5809
law 5849
subst 5835 5809 5834 5848 5850
= 5806 176
spec 5821 1 5822
refl 5805
law 5854
subst 5852 25 42 5853 5855
subst 5808 5834 5809 5851 5856
subst 5808 5809 5804 5833 5857
subst 5807 5805 5804 5858 5855
+ 2382 5
= 5860 1
+ 51 135
= 5862 435
refl 5732
law 5864
subst 5863 25 42 5853 5865
= 5511 5471
spec 5519 17 5520
spec 5867 1 5868
subst 5861 5732 5804 5866 5869
= 5796 13
= 234 1
= 1 2407
= 2407 1
= 2416 176
refl 5742
law 5876
subst 5875 5545 17 5547 5877
addS 17 0
law 5879
subst 5874 5742 159 5878 5880
refl 5739
law 5882
subst 5873 5739 159 5881 5883
subst 5872 5739 5720 5823 5884
refl 160
law 5886
subst 5871 159 5720 5885 5887
subst 5803 5731 5804 5870 5888
subst 5803 5804 5805 5859 5889
subst 5797 25 5 5802 5890
mp 161 5795 5891
intro 5892
mp 5794 744 5893
intro 5894
gen 5895
mp 107 744 5896
intro 5897
dne 5898
intro 5899
gen 5900
gen 5901
mp 167 5790 5902
intro 5903
= 2111 146
imp 5905 89
all 5906
imp 5907 89
= 2439 2110
imp 5909 89
all 5910
imp 5911 89
* 5 112
+ 5913 2976
+ 2110 5914
= 5915 146
spec 5910 5914 744
* 17 127
+ 5918 64
+ 2438 5919
= 5920 636
+ 350 17
= 1 5922
refl 2347
law 5924
subst 5923 2347 127 744 5925
subst 4828 127 2347 5926 4830
* 5922 5
+ 5918 5928
+ 2438 5929
* 5922 1
= 5930 5931
= 1 5472
refl 113
law 5934
subst 5933 113 17 744 5935
subst 2855 17 113 5936 3039
= 5930 1
* 112 213
+ 5913 5939
+ 1971 5940
+ 64 5941
* 2347 113
* 5922 5472
= 1 5944
= 5944 1
+ 5 213
* 5947 4853
+ 17 350
+ 5 127
* 5949 5950
= 5951 1
+ 64 5913
+ 1971 5939
+ 5953 5954
+ 786 5918
* 127 350
+ 351 5957
+ 5956 5958
= 5959 1
+ 5913 5954
+ 64 5961
+ 5918 5958
+ 786 5963
+ 786 1
= 5964 5965
+ 351 1
+ 5918 5967
+ 5918 1
+ 351 5969
= 5968 5970
+ 5939 8
+ 5939 1
+ 5 5973
= 5972 5974
all 5975
spec 34 5913 744
spec 5976 1971 5977
spec 5971 5939 5978
refl 5962
law 5980
subst 5966 5961 5941 5979 5981
+ 5956 1
+ 786 5969
= 5983 5984
+ 745 5
+ 5986 1
+ 745 8
= 5987 5988
all 5989
spec 23 64 744
spec 5990 5913 5991
spec 5985 5954 5992
subst 5960 5962 5942 5982 5993
* 5 4853
* 213 4853
+ 5995 5996
* 17 5950
* 350 5950
+ 5998 5999
= 6000 1
+ 5953 5996
+ 5956 5999
= 6003 5983
= 5999 1
+ 2996 2110
* 350 5
+ 6007 2438
= 6008 1
+ 1971 2110
+ 351 2438
= 6011 5967
spec 2520 112 2521
refl 6010
law 6014
subst 6012 2110 5939 6013 6015
+ 1 2438
= 6008 6017
spec 2520 1 2521
refl 6006
law 6020
subst 6018 2996 1971 6019 6021
subst 6009 6010 5954 6016 6022
* 350 8
+ 6007 2509
= 6024 6025
* 500 8
+ 2531 2977
= 6027 6028
all 6029
spec 74 213 744
spec 6030 1 6031
spec 6026 112 6032
subst 6005 6006 5954 6023 6033
refl 6002
law 6035
subst 6004 5996 5954 6034 6036
+ 1 5999
= 6000 6038
= 5998 1
+ 59 5913
+ 69 5918
+ 1 5918
= 6042 6043
= 70 1569
spec 66 5 744
spec 6045 1 6046
refl 6041
law 6048
subst 6044 59 64 6047 6049
* 112 8
+ 148 795
= 6051 6052
all 6053
spec 74 5 744
spec 6054 1 6055
spec 72 112 6056
subst 6040 6041 5953 6050 6057
refl 5997
law 6059
subst 6039 5995 5953 6058 6060
subst 6001 6002 5955 6037 6061
* 5949 1
+ 70 2509
= 6063 6064
* 135 1
+ 795 59
= 6066 6067
all 6068
spec 80 5 744
spec 6069 213 6070
spec 6065 4853 6071
subst 5952 5997 5955 6062 6072
subst 5952 5955 5942 5994 6073
* 5947 113
* 5949 5472
= 6076 6063
refl 6075
law 6078
subst 6077 113 4853 5475 6079
* 1 5472
= 5944 6081
+ 1 350
= 2907 6083
spec 15 213 744
spec 6084 5 6085
refl 5943
law 6087
subst 6082 2347 5947 6086 6088
subst 5946 6075 5948 6080 6089
subst 5946 5948 5942 6074 6090
subst 5945 5943 5942 6091 6088
+ 1971 5913
+ 64 6093
+ 5939 6094
+ 351 5918
+ 786 6096
+ 5957 6097
= 6098 1
+ 5939 6093
+ 64 6100
+ 5957 6096
+ 786 6102
= 6103 5965
= 6102 1
+ 5939 5913
+ 1971 6106
+ 5957 5918
+ 351 6108
= 6109 5967
+ 5957 1
+ 1 5957
= 6111 6112
spec 15 5939 744
spec 6113 5913 6114
refl 6107
law 6116
subst 6110 6106 5940 6115 6117
+ 5957 5967
+ 351 6111
= 6119 6120
* 213 500
+ 6122 8
+ 6122 1
+ 5 6124
= 6123 6125
all 6126
spec 34 5939 744
spec 6127 1971 6128
spec 6121 5913 6129
subst 6105 6107 5941 6118 6130
refl 6101
law 6132
subst 6104 6100 5941 6131 6133
+ 5957 5965
+ 786 6111
= 6135 6136
spec 6127 64 6128
spec 6137 6093 6138
subst 6099 6101 5942 6134 6139
* 2347 1
+ 5913 6141
+ 5939 6142
+ 5957 5929
= 6144 6111
= 5929 1
+ 64 1971
+ 5913 6147
+ 786 351
+ 5918 6149
= 6150 1
+ 5913 1971
+ 64 6152
+ 5918 351
+ 786 6154
= 6155 5965
= 5969 6043
spec 15 5913 744
spec 6157 1971 6158
refl 6153
law 6160
subst 6156 6152 6093 6159 6161
+ 5918 5965
= 6163 5984
spec 5976 64 5977
spec 6164 1971 6165
subst 6151 6153 6094 6162 6166
= 5929 5969
= 5928 1
* 5947 1
* 5949 5
= 6171 1
+ 59 2996
+ 69 6007
= 6174 1
+ 64 2996
+ 786 6007
= 6177 5965
refl 6176
law 6179
subst 6178 2996 1971 6019 6180
+ 1 6007
= 6174 6182
refl 6173
law 6184
subst 6183 59 64 6047 6185
subst 6175 6176 6147 6181 6186
spec 6065 1 6071
subst 6172 6173 6147 6187 6188
= 5928 64
refl 6141
law 6191
subst 6190 2347 5947 6086 6192
subst 6169 6170 6147 6189 6193
refl 6142
law 6195
subst 6168 6141 6147 6194 6196
subst 6146 6148 6094 6167 6197
refl 6143
law 6199
subst 6145 6142 6094 6198 6200
+ 1 5929
= 5930 6202
+ 2110 6142
refl 6204
law 6205
subst 6203 2110 5939 6013 6206
subst 5938 6143 6095 6201 6207
subst 5938 6095 5942 6140 6208
subst 5938 5942 5943 6092 6209
subst 5932 113 17 5937 6210
subst 5921 2347 127 5927 6211
mp 5916 5917 6212
intro 6213
mp 5912 744 6214
intro 6215
gen 6216
mp 116 744 6217
intro 6218
dne 6219
mp 5908 744 6220
intro 6221
gen 6222
mp 131 744 6223
intro 6224
dne 6225
intro 6226
intro 6227
gen 6228
gen 6229
gen 6230
gen 6231
mp 158 5904 6232
intro 6233
+ 213 112
+ 6235 1
= 6236 133
imp 6237 89
all 6238
imp 6239 89
+ 350 127
+ 6241 1
= 6242 6235
imp 6243 89
all 6244
imp 6245 89
+ 6235 8
= 6247 133
spec 6244 8 744
+ 6241 18
= 6250 4853
+ 5922 1
= 6250 6252
= 6250 1
+ 112 213
+ 5 6255
+ 1 6256
+ 2347 113
+ 5922 5472
= 1 6259
= 6259 1
+ 5947 4853
+ 5949 5950
= 6263 1
+ 1 6255
+ 5 6265
spec 5767 1 5768
spec 32 6255 6267
+ 213 4853
+ 5 6269
+ 350 5950
+ 17 6271
= 6272 25
= 6271 1
+ 1 6235
+ 5 6241
= 6276 8
spec 6084 112 6085
refl 6275
law 6279
subst 6277 6235 6255 6278 6280
+ 500 8
+ 5 2336
= 6282 6283
all 6284
spec 34 213 744
spec 6285 1 6286
spec 2909 112 6287
subst 6274 6275 6265 6281 6288
refl 6270
law 6290
subst 6273 6269 6265 6289 6291
+ 5949 1
+ 17 2907
= 6293 6294
+ 135 1
= 6296 5764
all 6297
spec 23 5 744
spec 6298 213 6299
spec 6295 4853 6300
subst 6264 6270 6266 6292 6301
subst 6264 6266 6257 6268 6302
+ 5947 113
+ 5949 5472
= 6305 6293
refl 6304
law 6307
subst 6306 113 4853 5475 6308
+ 1 5472
= 6259 6310
refl 6258
law 6312
subst 6311 2347 5947 6086 6313
subst 6261 6304 6262 6309 6314
subst 6261 6262 6257 6303 6315
subst 6260 6258 6257 6316 6313
+ 6255 13
+ 127 350
+ 5 17
+ 6319 6320
= 6321 1
+ 1 5947
+ 112 6323
+ 5 5949
+ 127 6325
= 6326 1
+ 112 5947
+ 1 6328
+ 127 5949
+ 5 6330
= 6331 8
+ 127 25
+ 17 128
= 6333 6334
spec 2327 5 2328
spec 6335 213 6336
refl 6329
law 6338
subst 6332 6328 6256 6337 6339
+ 127 8
+ 5 128
= 6341 6342
spec 2327 1 2328
spec 6343 5947 6344
subst 6327 6329 6257 6340 6345
+ 213 13
+ 112 6347
+ 350 6320
+ 127 6349
= 6350 128
= 6349 1
+ 1 2347
+ 5 5922
= 6354 8
refl 6353
law 6356
subst 6355 2347 5947 6086 6357
spec 2909 5 6287
subst 6352 6353 6323 6358 6359
refl 6348
law 6361
subst 6351 6347 6323 6360 6362
+ 6319 1
+ 127 2907
= 6364 6365
spec 2350 213 2351
spec 6366 13 6367
subst 6322 6348 6324 6363 6368
subst 6322 6324 6257 6346 6369
+ 6255 8
+ 6319 18
= 6372 6364
refl 6371
law 6374
subst 6373 8 13 5727 6375
+ 1 18
= 6250 6377
refl 6247
law 6379
subst 6378 6235 6255 6278 6380
subst 6254 6371 6318 6376 6381
subst 6254 6318 6257 6370 6382
subst 6254 6257 6258 6317 6383
subst 6253 113 17 5937 6384
subst 6251 2347 127 5927 6385
mp 6248 6249 6386
intro 6387
mp 6246 744 6388
intro 6389
gen 6390
mp 116 744 6391
intro 6392
dne 6393
mp 6240 744 6394
intro 6395
gen 6396
mp 131 744 6397
intro 6398
dne 6399
intro 6400
intro 6401
gen 6402
gen 6403
gen 6404
gen 6405
mp 145 6234 6406
intro 6407
= 128 17
imp 6409 89
all 6410
imp 6411 89
= 717 112
imp 6413 89
all 6414
imp 6415 89
= 6341 17
spec 6414 8 744
+ 213 18
= 6419 1
= 6419 13
+ 213 17
= 1 6422
refl 5472
law 6424
subst 6423 5472 112 744 6425
subst 1549 112 5472 6426 1551
+ 1 5950
+ 5472 1
+ 6422 5
= 1 6430
= 6430 1
+ 5950 1
+ 17 213
+ 6434 5
= 6435 1
+ 5 2408
spec 32 127 6267
+ 17 2347
= 6439 25
= 717 4857
spec 15 127 744
spec 6441 1 6442
refl 6342
law 6444
subst 6440 128 2408 6443 6445
+ 6434 1
+ 17 717
= 6447 6448
spec 6298 127 6299
spec 6449 1 6450
subst 6436 6342 6437 6446 6451
subst 6436 6437 6428 6438 6452
= 6430 13
spec 6441 5 6442
refl 6429
law 6456
subst 6454 5472 5950 6455 6457
subst 6432 6433 6428 6453 6458
subst 6431 6429 6428 6459 6457
+ 127 13
+ 213 6320
= 6462 1
+ 5 6422
= 6464 8
refl 6310
law 6466
subst 6465 5472 5950 6455 6467
spec 2910 1 2911
spec 2326 5 6469
subst 6463 6310 6428 6468 6470
= 6419 717
refl 6341
law 6473
subst 6472 8 13 5727 6474
subst 6420 6461 6428 6471 6475
subst 6420 6428 6429 6460 6476
subst 6421 5472 112 6427 6477
subst 6420 113 17 5937 6478
mp 6417 6418 6479
intro 6480
mp 6416 744 6481
intro 6482
gen 6483
mp 116 744 6484
intro 6485
dne 6486
mp 6412 744 6487
intro 6488
gen 6489
mp 116 744 6490
intro 6491
dne 6492
intro 6493
intro 6494
gen 6495
gen 6496
gen 6497
mp 126 6408 6498
intro 6499
= 5491 1
spec 106 0 744
= 5545 1
subst 6503 5 1 744 5713
mp 6501 6502 6504
intro 6505
intro 6506
gen 6507
gen 6508
mp 111 6500 6509
intro 6510
= 5483 176
spec 100 51 744
= 1 6
subst 6514 176 435 5505 5682
subst 5488 435 176 6515 5485
mp 6512 6513 6516
intro 6517
gen 6518
mp 103 6511 6519
intro 6520
spec 95 1 744
spec 3 1 744
mp 3 6522 6523
intro 6524
gen 6525
mp 98 6521 6526
intro 6527
= 5489 1
spec 90 0 744
mp 6529 6530 5495
intro 6531
gen 6532
mp 93 6528 6533
intro 6534
* 69 176
* 5 176
* 17 6537
= 6536 6538
imp 84 6539
all 6540
* 59 0
* 5 1558
= 6542 6543
ind 84
* 69 0
= 6546 1
* 5 0
* 17 0
= 6549 70
= 1 6548
mul0 1
law 6552
refl 1558
law 6554
subst 6551 1558 0 6553 6555
refl 6548
law 6557
subst 6550 0 1558 6556 6558
= 1 6549
mul0 5
law 6561
subst 6560 6548 0 6562 6558
subst 1447 6548 6543 6559 6563
mul0 59
law 6565
subst 6547 0 6543 6564 6566
mp 6544 6545 6567
* 738 6
= 6569 1
+ 82 69
* 738 5
+ 6572 738
= 6573 1
+ 83 69
* 112 69
+ 6576 738
= 6577 1
+ 59 5
* 17 6579
+ 69 17
* 112 6581
= 6582 795
* 17 6
= 1 6584
mulS 5 1
law 6586
refl 6537
law 6588
subst 6585 6537 6579 6587 6589
refl 6580
law 6591
subst 6583 6579 6537 6590 6592
= 1 6582
+ 69 1
* 112 6595
+ 6576 795
= 6596 6597
* 127 8
* 127 5
+ 6600 2976
= 6599 6601
all 6602
spec 74 17 744
spec 6603 59 6604
spec 6598 5 6605
subst 6594 6580 6575 6606 6592
subst 6578 6580 6538 6593 6607
+ 1 738
= 6573 6609
refl 6571
law 6611
subst 6610 82 83 744 6612
subst 6574 6575 6538 6608 6613
mulS 69 1
law 6615
subst 6570 6571 6538 6614 6616
intro 6617
gen 6618
mp 6541 6568 6619
gen 6620
gen 6621
mp 87 6535 6622
intro 6623
+ 112 17
* 6625 5
= 6626 1
* 1 18
* 5 6625
= 6629 1
+ 1569 64
+ 5913 786
= 6632 1
+ 70 64
+ 148 786
+ 148 1
= 6635 6636
spec 66 1 744
spec 65 5 6638
refl 6634
law 6640
subst 6637 64 59 6639 6641
+ 1 786
= 6632 6643
spec 65 17 6638
refl 6631
law 6646
subst 6644 1569 70 6645 6647
subst 6633 6634 77 6642 6648
* 5 113
+ 5913 59
= 6650 6651
spec 73 17 2878
spec 6652 5 6653
subst 6630 6631 77 6649 6654
* 6625 1
* 1 6625
= 6656 6657
spec 66 18 744
spec 6658 1 6659
subst 6627 6628 77 6655 6660
gen 6661
gen 6662
gen 6663
mp 81 6624 6664
intro 6665
* 17 5693
* 17 176
+ 69 6668
= 6667 6669
imp 72 6670
all 6671
* 5 5489
+ 59 6548
= 6673 6674
ind 72
* 17 5491
= 6677 1
+ 59 0
+ 69 0
= 6680 6595
refl 6679
law 6682
subst 6681 0 6548 6563 6683
= 1 6680
add0 59
law 6686
subst 6685 6679 59 6687 6683
subst 1474 6679 6674 6684 6688
= 6677 70
refl 6673
law 6691
subst 6690 5489 1 5495 6692
subst 6678 59 6674 6689 6693
mp 6675 6676 6694
* 112 5707
= 6696 1
* 17 9
s 18
* 112 6699
= 6700 1
+ 68 17
* 112 18
+ 6703 112
= 6704 1
+ 71 17
+ 738 148
+ 6707 112
= 6708 1
+ 70 17
+ 69 6710
+ 148 112
+ 738 6712
= 6713 739
* 112 6
= 1 6715
mulS 17 1
law 6717
refl 6668
law 6719
subst 6716 6668 6710 6718 6720
refl 6711
law 6722
subst 6714 6710 6668 6721 6723
+ 6707 1
+ 738 6636
= 6725 6726
+ 755 5
+ 6728 1
+ 755 8
= 6729 6730
all 6731
spec 23 69 744
spec 6732 70 6733
spec 6727 17 6734
subst 6709 6711 6669 6724 6735
= 6704 4853
refl 6702
law 6738
subst 6737 68 71 744 6739
subst 6705 6706 6669 6736 6740
mulS 17 8
law 6742
subst 6701 6702 6669 6741 6743
= 6696 795
addS 5 1
law 6746
refl 6667
law 6748
subst 6745 5693 9 6747 6749
subst 6697 6698 6669 6744 6750
intro 6751
gen 6752
mp 6672 6695 6753
gen 6754
gen 6755
mp 75 6666 6756
intro 6757
= 6537 4134
imp 65 6759
all 6760
= 1558 48
ind 65
= 6548 1
* 0 5
= 1 6765
spec 49 1 744
refl 48
law 6768
subst 6766 48 0 6767 6769
subst 6764 0 48 6770 6553
mp 6762 6763 6771
= 6584 1
= 6581 1
+ 64 5
* 6 17
= 1 6776
spec 62 1 744
spec 61 5 6778
refl 4134
law 6780
subst 6777 4134 6775 6779 6781
= 6581 42
refl 6579
law 6784
subst 6783 59 64 744 6785
subst 6774 6775 4134 6782 6786
subst 6773 6579 4134 6787 6587
intro 6788
gen 6789
mp 6761 6772 6790
gen 6791
mp 67 6758 6792
intro 6793
* 6 176
+ 6537 176
= 6795 6796
imp 61 6797
all 6798
+ 1558 0
= 4293 6800
ind 61
= 4297 1
+ 6548 0
= 1 6804
add0 1558
law 6806
refl 6800
law 6808
subst 6805 6800 1558 6807 6809
subst 1447 1558 6800 6810 6556
subst 6803 0 6800 6811 4301
mp 6801 6802 6812
* 159 6
= 6814 1
+ 403 159
= 6816 1
+ 60 6
+ 69 5
+ 6819 159
= 6820 1
+ 60 5
s 6822
+ 6819 17
s 6824
= 6825 1
+ 6579 1
s 6827
+ 6581 5
s 6829
= 6830 1
+ 6579 176
+ 6581 6
= 6833 5695
refl 6832
law 6835
subst 6834 6579 6537 6590 6836
= 1 6833
addS 6579 1
law 6839
subst 6838 6832 6828 6840 6836
subst 6831 6832 6796 6837 6841
= 6825 176
+ 6819 1
+ 6595 5
= 6844 6845
+ 738 5
+ 6847 1
+ 739 5
= 6848 6849
all 6850
spec 29 59 744
spec 6851 1 6852
spec 6846 5 6853
refl 6823
law 6855
subst 6843 6822 6827 6854 6856
subst 6826 6828 6796 6842 6857
addS 60 5
law 6859
subst 6821 6823 6796 6858 6860
= 6816 5699
subst 6862 58 60 744 4443
subst 6817 6818 6796 6861 6863
mulS 6 1
law 6865
subst 6815 4441 6796 6864 6866
intro 6867
gen 6868
mp 6799 6813 6869
gen 6870
mp 63 6794 6871
intro 6872
* 51 176
= 6874 176
imp 56 6875
all 6876
* 51 0
= 6878 0
ind 56
mul0 51
law 6881
mp 6879 6880 6882
* 51 6
= 6884 1
+ 55 51
+ 331 51
= 6887 1
+ 55 0
s 6889
+ 331 0
s 6891
= 6892 1
s 55
= 332 176
refl 6894
law 6896
subst 6895 55 1 744 6897
= 6892 176
add0 55
law 6900
refl 6890
law 6902
subst 6899 6889 55 6901 6903
subst 6893 6894 176 6898 6904
addS 55 0
law 6906
subst 6888 6890 176 6905 6907
mulS 51 1
law 6909
subst 6885 6886 176 6908 6910
intro 6911
gen 6912
mp 6877 6883 6913
mp 57 6873 6914
intro 6915
= 2868 1
+ 1558 1
+ 6548 5
= 6919 1
= 6919 13
refl 6918
law 6922
subst 6921 1558 0 6553 6923
subst 6920 2 1 6523 6924
mulS 1 0
law 6926
subst 6917 6918 1 6925 6927
gen 6928
mp 54 6916 6929
intro 6930
* 0 176
= 6932 0
imp 49 6933
all 6934
* 0 0
= 6936 0
ind 49
mul0 0
law 6939
mp 6937 6938 6940
* 0 6
= 6942 1
+ 48 0
+ 6765 0
= 6945 1
add0 48
law 6947
subst 6946 48 0 744 6948
mulS 0 1
law 6950
subst 6943 6944 0 6949 6951
intro 6952
gen 6953
mp 6935 6941 6954
mp 50 6931 6955
intro 6956
= 113 25
imp 6958 3837
= 128 8
= 127 5
imp 6960 6961
all 6962
spec 40 17 744
spec 6963 5 6964
spec 6959 1 6965
= 135 1
= 5810 1
spec 14 5 5484
subst 6968 13 8 6969 744
subst 6967 42 8 6970 5853
mp 36 6966 6971
intro 6972
gen 6973
gen 6974
gen 6975
mp 47 6957 6976
intro 6977
+ 17 176
= 6979 5693
imp 6980 37
imp 38 6981
all 6982
= 5491 5489
imp 6984 104
ind 38
subst 6503 5489 1 5495 744
subst 1526 5491 1 6987 5716
intro 6988
mp 6985 6986 6989
= 5805 9
inj 25 8
law 6992
+ 112 6
= 6994 1
subst 6995 5693 9 6747 744
= 1 6994
addS 17 1
law 6998
refl 6979
law 7000
subst 6997 6979 5805 6999 7001
subst 5808 6979 9 6996 7002
mp 6991 6993 7003
mp 36 744 7004
intro 7005
intro 7006
gen 7007
mp 6983 6990 7008
gen 7009
gen 7010
mp 41 6978 7011
intro 7012
+ 112 18
= 7014 1
+ 6625 5
= 7016 1
+ 6320 1
+ 17 112
+ 7019 1
+ 17 113
= 7020 7021
spec 6298 17 6299
spec 7022 1 7023
= 7016 13
spec 5821 5 5822
refl 19
law 7027
subst 7025 18 6320 7026 7028
subst 7017 7018 31 7024 7029
= 1 7016
+ 6625 1
+ 112 25
= 7032 7033
= 6429 6341
all 7035
spec 23 17 744
spec 7036 5 7037
spec 7034 1 7038
subst 7031 19 20 7039 7028
subst 7015 19 31 7030 7040
gen 7041
gen 7042
gen 7043
mp 35 7013 7044
intro 7045
+ 17 13
+ 135 17
= 1 7048
spec 7036 1 7037
spec 6297 5 7050
refl 26
law 7052
subst 7049 26 7047 7051 7053
= 7014 113
refl 20
law 7056
subst 7055 8 13 5727 7057
subst 7015 7047 26 7054 7058
subst 7017 20 26 7059 7039
gen 7060
gen 7061
gen 7062
mp 30 7046 7063
intro 7064
+ 18 176
+ 17 5693
= 7066 7067
imp 21 7068
all 7069
+ 8 0
+ 5 5489
= 7071 7072
ind 21
+ 18 0
= 7075 1
= 18 25
= 1 5491
refl 5489
law 7079
subst 7078 5489 1 5495 7080
refl 8
law 7082
subst 7077 1 5489 7081 7083
add0 8
law 7085
subst 7076 8 7072 7084 7086
mp 7073 7074 7087
+ 6625 6
= 7089 1
s 19
s 7016
= 7092 1
s 20
s 7014
= 7095 1
+ 17 9
+ 112 6699
= 7098 113
= 1 5707
subst 7100 5693 9 6747 5774
refl 7097
law 7102
subst 7099 9 5693 7101 7103
= 1 7098
addS 17 8
law 7106
subst 7105 7097 7094 7107 7103
subst 7096 7097 7067 7104 7108
= 7092 176
refl 7091
law 7111
subst 7110 19 20 744 7112
subst 7093 7094 7067 7109 7113
addS 18 1
law 7115
subst 7090 7091 7067 7114 7116
intro 7117
gen 7118
mp 7070 7088 7119
gen 7120
gen 7121
mp 24 7065 7122
intro 7123
+ 176 5
= 5693 7125
imp 14 7126
all 7127
= 5489 2
ind 14
+ 0 5
= 1 7131
refl 2
law 7133
subst 7132 2 1 6523 7134
subst 6501 1 2 7135 5495
mp 7129 7130 7136
= 6699 1
s 13
+ 6 17
= 1 7140
spec 11 1 744
spec 10 5 7142
refl 7125
law 7144
subst 7141 7125 7139 7143 7145
= 6699 176
refl 9
law 7148
subst 7147 8 13 744 7149
subst 7138 7139 7125 7146 7150
subst 5708 9 7125 7151 6747
intro 7152
gen 7153
mp 7128 7137 7154
gen 7155
mp 16 7124 7156
intro 7157
+ 6 176
s 5693
= 7159 7160
imp 10 7161
all 7162
+ 176 0
= 7164 5490
ind 10
+ 6 0
= 7167 1
subst 5659 1 5489 7081 5682
add0 176
law 7170
subst 7168 176 5490 7169 7171
mp 7165 7166 7172
+ 159 6
= 7174 1
s 7
s 5709
= 7177 1
s 9
s 6699
= 7180 176
refl 7179
law 7182
subst 7181 9 5693 7101 7183
= 7177 176
refl 7176
law 7186
subst 7185 7 9 744 7187
subst 7178 7179 7160 7184 7188
addS 6 1
law 7190
subst 7175 7176 7160 7189 7191
intro 7192
gen 7193
mp 7163 7173 7194
gen 7195
mp 12 7158 7196
intro 7197
+ 0 176
= 7199 176
imp 3 7200
all 7201
+ 0 0
= 7203 0
ind 3
add0 0
law 7206
mp 7204 7205 7207
+ 0 6
= 7209 1
s 2
s 7131
= 7212 176
refl 7211
law 7214
subst 7213 2 1 744 7215
addS 0 1
law 7217
subst 7210 7211 176 7216 7218
intro 7219
gen 7220
mp 7202 7208 7221
mp 4 7198 7222"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((n1 * n2) + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5))) + n3)))))))) → (∃ n4 : Nat, (((n1 * n2) + n4) = n3))))))))) :=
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
