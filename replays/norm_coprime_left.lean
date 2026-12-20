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
  peanis_table% "v n2
v n0
* 0 1
v n3
v n1
* 3 4
z
s 6
+ 5 7
= 2 8
* 4 1
v n5
= 10 11
bot
imp 12 13
all 14
imp 15 13
v n4
= 10 17
imp 18 13
all 19
imp 20 13
v n6
= 10 22
imp 23 13
all 24
imp 25 13
= 10 0
imp 27 13
all 28
imp 29 13
imp 16 30
imp 26 31
all 32
imp 33 13
imp 21 34
imp 35 13
imp 36 13
imp 16 37
imp 38 13
= 1 7
imp 39 40
all 41
imp 9 42
all 43
all 44
all 45
all 46"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
* 132 17
+ 138 1
* 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
+ 117 5
+ 151 1
= 152 18
imp 153 89
all 154
imp 155 89
imp 156 122
all 157
all 158
all 159
s 17
+ 161 1
= 162 6
imp 163 89
all 164
imp 165 89
imp 113 166
all 167
all 168
= 7 5
imp 170 89
all 171
imp 172 89
imp 173 89
all 174
= 1 0
imp 176 89
s 1
= 5 178
imp 179 89
all 180
imp 181 89
imp 177 182
all 183
imp 113 89
= 8 17
imp 186 89
all 187
imp 188 89
imp 185 189
all 190
all 191
imp 109 89
= 162 5
imp 194 89
all 195
imp 196 89
imp 193 197
imp 113 198
all 199
all 200
imp 189 109
imp 113 202
all 203
all 204
+ 51 1
= 206 5
imp 207 89
all 208
imp 209 89
= 25 69
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
= 70 5
imp 218 89
all 219
imp 220 89
imp 177 113
imp 221 222
all 223
all 224
= 48 5
imp 226 89
all 227
imp 228 89
imp 229 176
all 230
= 59 17
imp 232 89
all 233
imp 234 89
imp 235 109
imp 221 236
all 237
all 238
= 70 132
imp 240 89
all 241
imp 242 89
= 70 117
imp 244 89
all 245
imp 246 89
v n5
= 59 248
imp 249 89
all 250
imp 251 89
= 59 132
imp 253 89
all 254
imp 255 89
= 59 117
imp 257 89
all 258
imp 259 89
imp 256 260
imp 252 261
all 262
imp 263 89
imp 247 264
imp 265 89
imp 266 89
imp 243 267
imp 268 89
imp 256 235
imp 252 270
all 271
imp 272 89
imp 260 273
imp 274 89
imp 275 89
imp 256 276
imp 277 89
imp 278 109
imp 269 279
all 280
all 281
all 282
all 283
= 8 0
imp 285 89
all 286
imp 287 89
imp 288 176
all 289
* 117 1
= 291 17
imp 292 89
all 293
imp 294 89
= 291 18
imp 296 89
all 297
imp 298 89
= 291 5
imp 300 89
all 301
imp 302 89
imp 299 303
imp 295 304
all 305
all 306
all 307
= 291 69
imp 309 89
all 310
imp 311 89
imp 295 312
all 313
all 314
all 315
* 248 1
= 317 132
imp 318 89
all 319
imp 320 89
= 317 117
imp 322 89
all 323
imp 324 89
+ 140 132
= 70 326
v n6
= 59 328
imp 329 89
all 330
imp 331 89
imp 256 332
imp 252 333
all 334
imp 335 89
imp 325 336
imp 337 89
imp 338 89
imp 321 339
imp 340 89
imp 327 341
imp 325 342
imp 321 343
all 344
all 345
all 346
all 347
all 348
= 55 248
imp 350 89
all 351
imp 352 89
= 55 132
imp 354 89
all 355
imp 356 89
= 59 51
imp 358 89
all 359
imp 360 89
imp 252 361
imp 332 362
all 363
imp 364 89
imp 357 365
imp 366 89
imp 367 89
imp 353 368
imp 369 89
imp 252 235
imp 332 371
all 372
imp 373 89
imp 256 374
imp 375 89
imp 376 89
imp 252 377
imp 378 89
= 70 328
imp 380 89
all 381
imp 382 89
= 70 248
imp 384 89
all 385
imp 386 89
v n7
= 59 388
imp 389 89
all 390
imp 391 89
imp 332 260
imp 392 393
all 394
imp 395 89
imp 387 396
imp 397 89
imp 398 89
imp 383 399
imp 400 89
imp 332 235
imp 392 402
all 403
imp 404 89
imp 252 405
imp 406 89
imp 407 89
imp 332 408
imp 409 89
imp 410 109
imp 401 411
= 70 388
imp 413 89
all 414
imp 415 89
v n8
= 59 417
imp 418 89
all 419
imp 420 89
imp 392 260
imp 421 422
all 423
imp 424 89
imp 383 425
imp 426 89
imp 427 89
imp 416 428
imp 429 89
imp 392 235
imp 421 431
all 432
imp 433 89
imp 332 434
imp 435 89
imp 436 89
imp 392 437
imp 438 89
imp 439 109
imp 430 440
all 441
= 70 417
imp 443 89
all 444
imp 445 89
v n9
= 59 447
imp 448 89
all 449
imp 450 89
imp 451 261
all 452
imp 453 89
imp 247 454
imp 455 89
imp 456 89
imp 446 457
imp 458 89
imp 451 270
all 460
imp 461 89
imp 260 462
imp 463 89
imp 464 89
imp 421 465
imp 466 89
imp 467 109
imp 459 468
all 469
all 470
hyp
spec 283 132 472
spec 471 117 473
spec 442 1 474
spec 412 51 475
mp 379 476 472
+ 138 51
= 140 478
= 55 328
imp 480 89
all 481
imp 482 89
* 132 1
* 248 117
+ 485 51
= 484 486
imp 332 361
imp 392 488
all 489
imp 490 89
imp 353 491
imp 492 89
imp 493 89
imp 483 494
imp 495 89
imp 487 496
imp 353 497
imp 483 498
= 55 388
imp 500 89
all 501
imp 502 89
* 328 5
+ 504 51
= 317 505
imp 392 361
imp 421 507
all 508
imp 509 89
imp 483 510
imp 511 89
imp 512 89
imp 503 513
imp 514 89
imp 506 515
imp 483 516
imp 503 517
all 518
= 55 417
imp 520 89
all 521
imp 522 89
= 55 117
imp 524 89
all 525
imp 526 89
* 388 5
+ 528 51
= 70 529
imp 256 361
imp 451 531
all 532
imp 533 89
imp 527 534
imp 535 89
imp 536 89
imp 523 537
imp 538 89
imp 530 539
imp 527 540
imp 523 541
all 542
all 543
+ 140 51
= 70 545
imp 252 531
all 547
imp 548 89
imp 527 549
imp 550 89
imp 551 89
imp 357 552
imp 553 89
imp 546 554
imp 527 555
imp 357 556
all 557
all 558
all 559
spec 348 51 472
spec 560 132 561
spec 544 117 562
spec 519 17 563
spec 499 5 564
spec 92 132 472
mp 353 565 566
spec 92 117 472
mp 357 567 568
mp 479 569 472
mp 370 477 570
intro 571
gen 572
intro 573
gen 574
gen 575
gen 576
gen 577
intro 578
mp 321 472 472
mp 325 472 472
+ 485 328
= 59 582
imp 583 89
all 584
imp 585 89
= 59 485
imp 587 89
all 588
imp 589 89
* 328 132
= 70 591
imp 592 89
all 593
imp 594 89
+ 591 5
= 70 596
imp 597 89
all 598
imp 599 89
imp 600 221
imp 595 601
spec 307 1 472
spec 306 138 603
spec 602 248 604
= 70 504
imp 606 89
all 607
imp 608 89
imp 383 609
spec 315 1 472
spec 314 132 611
spec 610 17 612
mp 252 613 472
mp 590 605 614
+ 138 248
* 248 5
= 70 617
imp 618 89
all 619
imp 620 89
imp 387 621
spec 314 117 611
spec 622 5 623
mp 256 624 472
subst 221 140 616 472 625
mp 586 615 626
intro 627
intro 628
gen 629
mp 335 581 630
intro 631
mp 338 580 632
intro 633
intro 634
intro 635
intro 636
gen 637
gen 638
gen 639
gen 640
gen 641
mp 349 579 642
intro 643
* 117 17
= 484 645
imp 646 89
all 647
imp 648 89
* 117 64
= 650 69
spec 647 64 472
* 5 17
* 132 653
= 654 1
* 291 5
* 132 5
* 657 17
* 1 17
= 658 659
refl 656
law 661
subst 660 291 17 472 662
= 1 658
* 657 1
* 132 59
= 665 666
* 617 1
* 248 59
= 668 669
all 670
spec 86 117 472
spec 671 1 672
spec 667 5 673
subst 664 656 650 674 662
subst 655 656 69 663 675
mp 651 652 676
intro 677
mp 649 472 678
intro 679
gen 680
mp 294 472 681
intro 682
dne 683
intro 684
gen 685
gen 686
gen 687
mp 316 644 688
intro 689
= 484 17
imp 691 89
all 692
imp 693 89
+ 117 17
= 484 695
imp 696 89
all 697
+ 132 117
+ 699 1
= 700 132
imp 701 89
all 702
imp 703 89
= 17 0
* 328 1
= 706 5
imp 707 89
all 708
imp 709 89
= 1 117
refl 17
law 712
subst 711 17 0 472 713
spec 97 132 472
subst 710 0 17 714 715
intro 716
= 118 0
imp 718 89
all 719
imp 720 89
spec 289 17 472
+ 117 132
+ 723 1
+ 0 132
= 724 725
imp 726 89
all 727
imp 728 89
+ 132 5
+ 730 1
+ 0 5
= 731 732
imp 733 89
all 734
imp 735 89
= 133 0
imp 737 89
all 738
imp 739 89
imp 736 740
+ 248 5
+ 742 1
= 743 18
imp 744 89
all 745
imp 746 89
+ 248 1
= 748 17
imp 749 89
all 750
imp 751 89
imp 747 752
all 753
spec 159 17 472
spec 754 0 755
spec 741 117 756
= 700 725
imp 758 89
all 759
imp 760 89
= 724 699
imp 762 89
all 763
imp 764 89
+ 132 248
+ 766 1
+ 248 132
= 767 768
imp 769 89
all 770
imp 771 89
+ 768 1
= 773 5
imp 774 89
all 775
imp 776 89
= 767 5
imp 778 89
all 779
imp 780 89
imp 777 781
imp 772 782
+ 0 117
+ 248 328
+ 785 1
= 786 17
imp 787 89
all 788
imp 789 89
= 786 5
imp 791 89
all 792
imp 793 89
imp 113 794
imp 790 795
all 796
+ 17 117
spec 130 798 472
spec 797 695 799
spec 783 784 800
= 798 695
= 723 1
imp 803 781
spec 115 798 472
spec 804 695 805
= 1 699
+ 1 132
= 133 808
spec 15 117 472
spec 809 17 810
refl 695
law 812
subst 807 695 798 811 813
mp 802 806 814
mp 765 801 815
= 133 725
imp 817 89
all 818
imp 819 89
= 773 248
imp 821 89
all 822
imp 823 89
= 748 5
imp 825 89
all 826
imp 827 89
imp 828 777
imp 824 829
+ 328 248
+ 831 1
= 832 17
imp 833 89
all 834
imp 835 89
= 832 5
imp 837 89
all 838
imp 839 89
imp 113 840
imp 836 841
all 842
spec 130 695 472
spec 843 117 844
spec 830 784 845
mp 704 846 472
= 117 784
= 132 1
imp 849 828
spec 115 117 472
spec 850 784 851
= 1 725
spec 3 117 472
refl 784
law 855
subst 853 784 117 854 856
mp 848 852 857
mp 820 847 858
mp 761 816 859
mp 729 757 860
mp 721 722 861
mp 705 717 862
intro 863
+ 617 1
= 865 132
imp 866 89
all 867
imp 868 89
= 700 617
imp 870 89
all 871
imp 872 89
* 328 17
= 773 874
imp 875 89
all 876
imp 877 89
+ 874 1
= 879 5
imp 880 89
all 881
imp 882 89
imp 883 777
imp 878 884
spec 843 484 844
spec 885 117 886
= 695 484
= 699 1
imp 889 777
spec 115 695 472
spec 890 484 891
= 1 617
refl 484
law 894
subst 893 484 695 472 895
mp 888 892 896
mp 873 887 897
* 248 17
+ 899 1
= 900 132
imp 901 89
all 902
imp 903 89
= 865 899
imp 905 89
all 906
imp 907 89
* 328 117
= 879 909
imp 910 89
all 911
imp 912 89
+ 909 1
= 914 5
imp 915 89
all 916
imp 917 89
imp 918 883
imp 913 919
* 388 117
+ 921 1
= 922 17
imp 923 89
all 924
imp 925 89
= 922 5
imp 927 89
all 928
imp 929 89
imp 113 930
imp 926 931
all 932
spec 130 484 472
spec 933 657 934
spec 920 117 935
= 748 248
imp 937 89
all 938
imp 939 89
+ 328 1
= 941 328
imp 942 89
all 943
imp 944 89
= 879 504
imp 946 89
all 947
imp 948 89
imp 113 949
imp 945 950
+ 388 1
= 952 388
imp 953 89
all 954
imp 955 89
* 388 17
+ 957 1
= 958 528
imp 959 89
all 960
imp 961 89
imp 113 962
imp 956 963
all 964
+ 417 1
= 966 117
imp 967 89
all 968
imp 969 89
* 417 17
+ 971 1
= 972 140
imp 973 89
all 974
imp 975 89
imp 113 976
imp 970 977
all 978
all 979
spec 149 132 472
spec 980 132 981
spec 965 1 982
spec 951 5 983
spec 102 132 472
mp 940 984 985
imp 126 89
= 8 117
imp 988 89
all 989
imp 990 89
imp 987 991
spec 191 5 472
spec 992 1 993
mp 185 994 472
mp 189 986 995
mp 908 936 996
= 657 117
= 899 1
imp 999 918
spec 115 657 472
spec 1000 117 1001
mp 998 1002 472
mp 904 997 1003
mp 869 898 1004
mp 704 864 1005
mp 325 472 1006
intro 1007
= 706 132
imp 1009 89
all 1010
imp 1011 89
spec 1010 1 472
+ 132 317
= 1014 699
+ 1 504
= 1016 808
= 504 132
imp 1017 1018
+ 1 957
= 1020 13
= 957 5
imp 1021 1022
all 1023
spec 46 317 472
spec 1024 117 1025
spec 1019 132 1026
+ 248 504
= 1028 1
+ 899 317
+ 909 504
= 1031 1
* 248 25
* 328 151
= 1034 1
= 1034 706
refl 1033
law 1037
subst 1036 25 5 472 1038
subst 1035 617 699 472 1039
= 1 1034
* 328 118
+ 909 706
= 1042 1043
* 388 8
* 388 1
+ 528 1046
= 1045 1047
all 1048
spec 74 248 472
spec 1049 17 1050
spec 1044 1 1051
subst 1041 1033 1030 1052 1038
subst 1032 1033 699 1040 1053
= 1028 1016
= 1 909
refl 899
law 1057
subst 1056 899 132 472 1058
refl 1014
law 1060
subst 1055 132 899 1059 1061
subst 1029 1030 699 1054 1062
mp 1015 1027 1063
mp 322 1013 1064
intro 1065
mp 1012 472 1066
intro 1067
gen 1068
mp 112 472 1069
intro 1070
dne 1071
mp 325 472 1072
intro 1073
mp 185 1008 1074
intro 1075
dne 1076
mp 325 472 1077
intro 1078
gen 1079
mp 698 472 1080
intro 1081
dne 1082
mp 694 472 1083
intro 1084
gen 1085
mp 294 472 1086
intro 1087
dne 1088
intro 1089
intro 1090
gen 1091
gen 1092
gen 1093
mp 308 690 1094
intro 1095
spec 204 1 472
spec 203 0 1097
mp 288 1098 472
spec 107 1 472
mp 107 1099 1100
intro 1101
gen 1102
mp 290 1096 1103
intro 1104
= 17 1
imp 260 1106
imp 303 1107
spec 238 5 472
spec 1108 1 1109
mp 275 472 472
intro 1111
intro 1112
mp 277 472 1113
intro 1114
dne 1115
mp 272 472 472
intro 1117
intro 1118
mp 274 1116 1119
intro 1120
dne 1121
spec 271 5 1122
mp 243 472 472
intro 1124
intro 1125
mp 268 472 1126
intro 1127
dne 1128
mp 243 1123 1129
mp 266 472 472
intro 1131
intro 1132
mp 268 472 1133
intro 1134
dne 1135
mp 247 472 472
intro 1137
intro 1138
mp 265 1136 1139
intro 1140
dne 1141
mp 247 1130 1142
mp 221 1110 1143
mp 263 472 472
intro 1145
intro 1146
mp 265 1136 1147
intro 1148
dne 1149
spec 262 1 1150
mp 256 472 472
intro 1152
intro 1153
mp 277 472 1154
intro 1155
dne 1156
mp 256 1151 1157
mp 260 472 472
intro 1159
intro 1160
mp 274 1116 1161
intro 1162
dne 1163
mp 260 1158 1164
mp 235 1144 1165
intro 1166
intro 1167
gen 1168
gen 1169
gen 1170
gen 1171
mp 284 1105 1172
intro 1173
= 5 0
imp 1175 89
imp 991 1106
imp 126 1177
spec 204 5 472
spec 1178 1 1179
imp 177 126
imp 303 1181
spec 224 5 472
spec 1182 1 1183
mp 221 1184 472
mp 177 1185 472
mp 113 1180 1186
spec 224 1 472
spec 223 5 1188
mp 235 1189 472
mp 1176 1190 472
mp 189 1187 1191
mp 109 472 1192
intro 1193
= 1 5
= 1 17
refl 5
law 1197
subst 1196 5 0 472 1198
subst 109 0 5 1199 472
intro 1200
= 48 17
imp 1202 89
all 1203
imp 1204 89
spec 230 5 472
subst 260 1 0 472 472
mp 1205 1206 1207
mp 1175 1201 1208
refl 1
law 1210
subst 1195 1 5 1209 1211
mp 109 472 1212
intro 1213
mp 177 1194 1214
intro 1215
dne 1216
mp 109 472 1217
intro 1218
subst 1195 1 0 472 1211
subst 1106 0 1 1220 472
intro 1221
spec 230 1 472
subst 235 5 0 472 472
mp 229 1223 1224
mp 176 1222 1225
mp 109 472 1226
intro 1227
mp 1176 1219 1228
intro 1229
dne 1230
intro 1231
intro 1232
gen 1233
gen 1234
mp 239 1174 1235
intro 1236
spec 49 1 472
* 0 5
= 1 1239
refl 48
law 1241
subst 1240 48 5 472 1242
subst 1106 48 0 1238 1243
mp 1175 472 1244
intro 1245
gen 1246
mp 228 472 1247
intro 1248
dne 1249
intro 1250
gen 1251
mp 231 1237 1252
intro 1253
+ 140 1
= 1255 17
imp 1256 89
all 1257
imp 1258 89
= 118 140
imp 1260 89
all 1261
imp 1262 89
= 133 138
imp 1264 89
all 1265
imp 1266 89
= 139 5
imp 1268 89
all 1269
imp 1270 89
= 133 5
imp 1272 89
all 1273
imp 1274 89
imp 1271 1275
imp 1267 1276
imp 113 828
imp 752 1278
all 1279
spec 130 17 472
spec 1280 70 1281
spec 1277 5 1282
= 133 657
imp 1284 89
all 1285
imp 1286 89
imp 210 1287
spec 216 17 472
spec 1288 1 1289
= 0 1
imp 1291 89
imp 1292 210
imp 107 1293
spec 200 0 472
spec 1294 1 1295
mp 107 1296 1100
refl 0
law 1298
subst 176 0 1 472 1299
mp 176 472 1300
intro 1301
mp 1292 1297 1302
mp 210 1290 1303
mp 1263 1283 1304
= 140 1
imp 1306 1271
spec 115 70 472
spec 1307 5 1308
mp 218 1309 472
mp 1259 1305 1310
intro 1311
* 17 0
mul0 17
law 1314
= 140 291
refl 70
law 1317
subst 1316 1 0 472 1318
subst 1306 1313 0 1315 1319
= 1 140
subst 1321 70 5 472 1318
subst 1106 70 0 1320 1322
mp 1175 472 1323
intro 1324
mp 177 1312 1325
mp 122 472 1326
intro 1327
gen 1328
mp 220 472 1329
intro 1330
dne 1331
intro 1332
intro 1333
gen 1334
gen 1335
mp 225 1254 1336
intro 1337
* 17 51
+ 1339 1
= 1340 69
imp 1341 89
all 1342
imp 1343 89
= 25 1339
imp 1345 89
all 1346
imp 1347 89
* 117 51
= 118 1349
imp 1350 89
all 1351
imp 1352 89
+ 1349 1
= 1354 5
imp 1355 89
all 1356
imp 1357 89
imp 1358 126
imp 1353 1359
= 133 17
imp 1361 89
all 1362
imp 1363 89
imp 113 1275
imp 1364 1365
all 1366
* 5 51
spec 130 5 472
spec 1367 1368 1369
spec 1360 59 1370
= 5 1368
imp 1106 126
spec 115 5 472
spec 1373 1368 1374
= 1 1339
spec 53 5 472
refl 1368
law 1378
subst 1376 1368 5 1377 1379
mp 1372 1375 1380
mp 1348 1371 1381
= 25 17
imp 1383 89
all 1384
imp 1385 89
= 118 117
imp 1387 89
all 1388
imp 1389 89
= 1354 140
imp 1391 89
all 1392
imp 1393 89
imp 210 1394
imp 1390 1395
= 133 132
imp 1397 89
all 1398
imp 1399 89
= 139 657
imp 1401 89
all 1402
imp 1403 89
imp 113 1404
imp 1400 1405
all 1406
= 748 117
imp 1408 89
all 1409
imp 1410 89
= 900 140
imp 1412 89
all 1413
imp 1414 89
imp 113 1415
imp 1411 1416
all 1417
all 1418
spec 149 5 472
spec 1419 5 1420
spec 1407 51 1421
spec 1396 1 1422
spec 102 5 472
mp 1386 1423 1424
mp 210 1425 472
mp 1344 1382 1426
intro 1427
gen 1428
gen 1429
mp 217 1338 1430
intro 1431
= 162 17
imp 1433 89
all 1434
imp 1435 89
spec 174 5 472
s 117
+ 1438 1
= 1439 17
imp 1440 89
all 1441
imp 1442 89
= 1439 5
imp 1444 89
all 1445
imp 1446 89
imp 113 1447
imp 1443 1448
s 132
+ 1450 1
= 1451 17
imp 1452 89
all 1453
imp 1454 89
= 1451 5
imp 1456 89
all 1457
imp 1458 89
imp 113 1459
imp 1455 1460
all 1461
spec 130 6 472
spec 1462 1 1463
spec 1449 5 1464
imp 1106 89
imp 1466 1447
imp 126 1467
spec 200 5 472
spec 1468 1 1469
mp 113 1470 472
mp 193 1471 472
mp 197 1465 1472
mp 189 1473 472
mp 1436 1437 1474
intro 1475
dne 1476
intro 1477
intro 1478
gen 1479
gen 1480
mp 205 1432 1481
intro 1482
spec 183 1 472
mp 177 1484 472
= 1451 117
imp 1486 89
all 1487
imp 1488 89
spec 1487 1 472
+ 1450 5
= 1491 1
+ 132 17
= 1 1493
refl 151
law 1495
subst 1494 151 17 472 1496
subst 711 17 151 1497 713
= 1491 133
subst 1196 5 178 472 1198
+ 1 117
+ 51 1501
+ 117 178
+ 132 6
= 1 1504
= 1504 1
+ 117 206
+ 51 5
+ 132 1508
= 1509 1
+ 51 118
+ 51 730
= 1512 206
spec 809 1 810
refl 1511
law 1515
subst 1513 118 1501 1514 1516
+ 132 206
+ 51 133
= 1518 1519
+ 248 8
+ 5 748
= 1521 1522
all 1523
spec 34 117 472
spec 1524 51 1525
spec 1520 1 1526
subst 1510 1511 1502 1517 1527
= 1504 133
= 6 1
+ 1 51
spec 15 1 472
spec 14 51 1532
+ 5 51
= 1 1534
= 1534 1
+ 1 0
s 1537
+ 5 0
s 1539
= 1540 178
add0 1
law 1542
refl 1538
law 1544
subst 1541 1537 1 1543 1545
addS 1 0
law 1547
subst 1536 1538 178 1546 1548
refl 1531
law 1550
subst 1535 1531 178 1549 1551
subst 1530 1531 206 1533 1552
refl 1503
law 1554
subst 1529 178 206 1553 1555
subst 1506 1507 1502 1528 1556
subst 1505 1503 1502 1557 1555
+ 51 117
+ 1559 1
+ 51 132
+ 1561 5
= 1562 1
+ 1561 1
= 1564 1519
+ 1508 1
+ 51 8
= 1566 1567
all 1568
spec 23 51 472
spec 1569 117 1570
spec 1565 1 1571
subst 1563 1511 1502 1517 1572
= 1491 13
= 1450 1
+ 117 51
spec 809 51 810
+ 132 51
= 1 1578
= 1578 1
+ 117 0
s 1581
+ 132 0
s 1583
= 1584 178
add0 117
law 1586
refl 1582
law 1588
subst 1585 1581 117 1587 1589
addS 117 0
law 1591
subst 1580 1582 1438 1590 1592
refl 1576
law 1594
subst 1579 1576 1438 1593 1595
subst 1575 1576 1559 1577 1596
refl 1439
law 1598
subst 1574 1438 1559 1597 1599
subst 1492 1560 1502 1573 1600
subst 1492 1502 1503 1558 1601
subst 1499 178 5 1500 1602
subst 1492 151 17 1498 1603
mp 1440 1490 1604
intro 1605
mp 1489 472 1606
intro 1607
gen 1608
mp 181 1485 1609
intro 1610
dne 1611
mp 1443 472 1612
intro 1613
= 117 1
= 117 118
= 1 1581
+ 17 0
add0 17
law 1619
refl 1618
law 1621
subst 1617 1618 17 1620 1622
subst 1616 0 1 1220 1623
subst 1615 25 5 472 1624
mp 37 472 1625
intro 1626
dne 1627
mp 1443 472 1628
intro 1629
mp 177 1614 1630
intro 1631
dne 1632
mp 1443 472 1633
intro 1634
gen 1635
mp 112 472 1636
intro 1637
dne 1638
intro 1639
intro 1640
gen 1641
gen 1642
mp 201 1483 1643
intro 1644
imp 197 89
= 8 161
imp 1647 89
all 1648
imp 1649 89
imp 1646 1650
all 1651
imp 191 1652
all 1653
imp 107 89
imp 1655 288
all 1656
ind 191
mp 107 472 1100
intro 1659
dne 1660
intro 1661
gen 1662
mp 1657 1658 1663
= 25 1438
imp 1665 89
all 1666
imp 1667 89
= 8 1450
imp 1669 89
all 1670
imp 1671 89
spec 168 1 472
spec 167 17 1673
imp 1275 89
= 8 132
imp 1676 89
all 1677
imp 1678 89
imp 1675 1679
spec 1680 1 472
= 1451 6
imp 1682 89
all 1683
imp 1684 89
imp 1275 1685
spec 168 17 472
spec 1686 1 1687
mp 126 1688 472
subst 1459 178 5 1500 1689
mp 1443 472 1690
intro 1691
mp 987 1681 1692
mp 991 1674 1693
subst 1672 178 5 1500 1694
mp 1668 472 1695
intro 1696
gen 1697
mp 181 1485 1698
intro 1699
dne 1700
mp 1650 472 1701
intro 1702
= 8 1438
imp 1704 89
all 1705
imp 1706 89
spec 107 6 472
subst 1707 0 1 1220 1708
mp 1650 472 1709
intro 1710
mp 177 1703 1711
intro 1712
dne 1713
intro 1714
gen 1715
intro 1716
gen 1717
mp 1654 1664 1718
mp 192 1645 1719
intro 1720
= 178 0
imp 1722 89
= 6 178
imp 1724 89
all 1725
imp 1726 89
imp 1723 1727
imp 183 1728
all 1729
= 0 0
imp 1731 89
= 0 178
imp 1733 89
all 1734
imp 1735 89
imp 1732 1736
ind 183
mp 1731 472 1299
intro 1739
dne 1740
intro 1741
mp 1737 1738 1742
= 178 178
spec 1725 1 472
refl 178
law 1746
mp 1744 1745 1747
intro 1748
intro 1749
intro 1750
gen 1751
mp 1730 1743 1752
mp 184 1721 1753
intro 1754
nz 1
law 1756
+ 5 178
= 1758 1539
+ 1 6
= 1760 1537
= 6 0
imp 1761 1762
+ 1 161
= 1764 13
= 161 5
imp 1765 1766
all 1767
spec 46 178 472
spec 1768 0 1769
spec 1763 5 1770
+ 17 6
= 1772 1
+ 161 5
= 1774 1
= 1 1618
add0 5
law 1777
refl 1539
law 1779
subst 1776 1539 5 1778 1780
subst 1775 5 1539 1781 472
+ 51 13
= 1 1774
+ 51 17
+ 1785 5
= 1786 1
+ 51 18
= 1788 206
= 25 42
spec 15 5 472
spec 1790 1 1791
refl 1567
law 1793
subst 1789 8 13 1792 1794
+ 1785 1
+ 51 25
= 1796 1797
spec 1569 5 1570
spec 1798 1 1799
subst 1787 1567 1783 1795 1800
= 1774 13
= 161 1
spec 1790 51 1791
+ 17 51
= 1 1805
= 1805 1
s 1618
= 1808 178
refl 1540
law 1810
subst 1809 1539 5 1778 1811
addS 5 0
law 1813
subst 1807 1540 6 1812 1814
refl 1534
law 1816
subst 1806 1534 6 1815 1817
subst 1803 1534 1508 1804 1818
refl 7
law 1820
subst 1802 6 1508 1819 1821
subst 1775 1566 1783 1801 1822
subst 1784 7 1783 1823 1821
+ 5 206
+ 17 1508
= 1826 1
+ 17 206
= 1828 1797
+ 117 8
+ 5 118
= 1830 1831
all 1832
spec 34 5 472
spec 1833 51 1834
spec 1829 1 1835
subst 1827 1567 1783 1795 1836
= 1772 25
refl 1758
law 1839
subst 1838 178 206 1553 1840
subst 1773 1825 1783 1837 1841
subst 1773 1783 7 1824 1842
subst 1773 7 1539 1782 1843
mp 1759 1771 1844
mp 1722 1757 1845
mp 89 472 1846
intro 1847
gen 1848
mp 172 472 1849
intro 1850
dne 1851
intro 1852
gen 1853
mp 175 1755 1854
intro 1855
= 1439 161
imp 1857 89
all 1858
imp 1859 89
spec 1858 1 472
+ 1438 5
= 1862 178
= 1 151
refl 25
law 1865
subst 1864 25 5 472 1866
subst 1196 5 25 1867 1198
= 1862 1
+ 51 42
s 25
s 151
= 1 1872
= 1872 1
+ 42 51
+ 5 117
+ 1876 51
= 1877 1
+ 1 1785
= 1825 1567
spec 34 1 472
spec 33 51 1881
spec 1880 17 1882
+ 1 1805
+ 5 1576
= 1885 8
= 118 1501
spec 15 17 472
spec 1887 51 1888
refl 1884
law 1890
subst 1886 1805 1785 1889 1891
+ 1876 1
= 1893 1831
spec 23 1 472
spec 22 17 1895
spec 1894 51 1896
subst 1878 1884 1879 1892 1897
subst 1878 1879 1870 1883 1898
s 42
= 1 1877
+ 42 0
s 1902
+ 1876 0
s 1904
= 1905 178
add0 42
law 1907
refl 1903
law 1909
subst 1906 1902 42 1908 1910
addS 42 0
law 1912
subst 1878 1903 1900 1911 1913
refl 1875
law 1915
subst 1901 1875 1900 1914 1916
= 1872 178
spec 1887 1 1888
refl 1871
law 1920
subst 1918 25 42 1919 1921
subst 1874 1900 1875 1917 1922
subst 1874 1875 1870 1899 1923
subst 1873 1871 1870 1924 1921
+ 1559 5
= 1926 1
+ 51 151
= 1928 206
refl 1797
law 1930
subst 1929 25 42 1919 1931
= 1560 1511
spec 1569 17 1570
spec 1933 1 1934
subst 1927 1797 1870 1932 1935
= 1862 13
= 1438 1
= 1 1576
= 1576 1
= 1582 178
refl 1808
law 1942
subst 1941 1618 17 1620 1943
addS 17 0
law 1945
subst 1940 1808 161 1944 1946
refl 1805
law 1948
subst 1939 1805 161 1947 1949
subst 1938 1805 1785 1889 1950
refl 162
law 1952
subst 1937 161 1785 1951 1953
subst 1869 1796 1870 1936 1954
subst 1869 1870 1871 1925 1955
subst 1863 25 5 1868 1956
mp 163 1861 1957
intro 1958
mp 1860 472 1959
intro 1960
gen 1961
mp 112 472 1962
intro 1963
dne 1964
intro 1965
gen 1966
gen 1967
mp 169 1856 1968
intro 1969
spec 135 1 472
+ 118 5
= 1972 18
= 731 118
= 730 117
imp 1974 1975
+ 248 17
+ 1977 1
= 1978 8
= 1977 5
imp 1979 1980
all 1981
spec 40 118 472
spec 1982 17 1983
spec 1976 5 1984
+ 730 17
= 1986 1
+ 1 1876
+ 1493 5
= 1 1989
= 1989 1
+ 17 132
+ 1992 5
= 1993 1
+ 5 1501
spec 1833 1 1834
spec 32 117 1996
+ 17 730
= 1998 25
refl 1831
law 2000
subst 1999 118 1501 1514 2001
+ 1992 1
+ 17 133
= 2003 2004
= 152 1830
all 2006
spec 23 5 472
spec 2007 117 2008
spec 2005 1 2009
subst 1994 1831 1995 2002 2010
subst 1994 1995 1988 1997 2011
= 1989 13
spec 809 5 810
refl 152
law 2015
subst 2013 151 1876 2014 2016
subst 1991 1893 1988 2012 2017
subst 1990 152 1988 2018 2016
+ 1501 5
+ 5 132
+ 2021 17
= 2022 1
+ 1 151
+ 5 1493
= 2025 8
refl 2024
law 2027
subst 2026 151 1876 2014 2028
+ 2021 1
+ 5 133
= 2030 2031
spec 22 117 1895
spec 2032 5 2033
subst 2023 2024 1988 2029 2034
= 1986 42
refl 1972
law 2037
subst 2036 118 1501 1514 2038
subst 1987 2020 1988 2035 2039
subst 1987 1988 152 2019 2040
subst 1987 152 18 472 2041
mp 1973 1985 2042
mp 119 1971 2043
intro 2044
mp 137 472 2045
intro 2046
gen 2047
mp 155 472 2048
intro 2049
dne 2050
intro 2051
gen 2052
gen 2053
gen 2054
mp 160 1970 2055
intro 2056
+ 485 1
= 2058 138
imp 2059 89
all 2060
imp 2061 89
+ 591 1
= 2063 485
imp 2064 89
all 2065
imp 2066 89
* 5 117
+ 2068 484
+ 485 2069
= 2070 138
spec 2065 2069 472
* 17 132
+ 2073 64
+ 591 2074
* 1 117
= 2075 2076
= 1 248
+ 328 17
= 1 2079
refl 742
law 2081
subst 2080 742 132 472 2082
refl 132
law 2084
subst 2078 132 742 2083 2085
* 2079 5
+ 2073 2087
+ 591 2088
* 2079 1
= 2089 2090
= 1 730
refl 118
law 2093
subst 2092 118 17 472 2094
subst 711 17 118 2095 713
= 2089 1
* 1 248
* 117 248
+ 2068 2099
+ 2098 2100
+ 64 2101
* 742 118
* 2079 730
= 1 2104
= 2104 1
+ 5 248
* 2107 1501
+ 17 328
* 2109 2021
= 2110 1
+ 64 2068
+ 2098 2099
+ 2112 2113
+ 653 2073
* 5 328
* 132 328
+ 2116 2117
+ 2115 2118
= 2119 1
+ 2068 2113
+ 64 2121
+ 2073 2118
+ 653 2123
+ 653 1
= 2124 2125
+ 2116 1
+ 2073 2127
+ 2073 1
+ 2116 2129
= 2128 2130
+ 2099 8
+ 2099 1
+ 5 2133
= 2132 2134
all 2135
spec 34 2068 472
spec 2136 2098 2137
spec 2131 2099 2138
refl 2122
law 2140
subst 2126 2121 2101 2139 2141
+ 2115 1
+ 653 2129
= 2143 2144
* 17 117
+ 2146 5
+ 2147 1
+ 2146 8
= 2148 2149
all 2150
spec 23 64 472
spec 2151 2068 2152
spec 2145 2113 2153
subst 2120 2122 2102 2142 2154
* 5 1501
* 248 1501
+ 2156 2157
* 17 2021
* 328 2021
+ 2159 2160
= 2161 1
+ 2112 2157
+ 2115 2160
= 2164 2143
= 2160 1
+ 317 485
+ 504 591
= 2168 1
+ 2098 485
+ 2116 591
= 2171 2127
* 1 328
= 706 2173
spec 66 248 472
spec 2174 117 2175
refl 2170
law 2177
subst 2172 485 2099 2176 2178
+ 1 591
= 2168 2180
spec 2174 1 2175
refl 2167
law 2183
subst 2181 317 2098 2182 2184
subst 2169 2170 2113 2179 2185
* 328 8
+ 504 706
= 2187 2188
spec 1049 1 1050
spec 2189 117 2190
subst 2166 2167 2113 2186 2191
refl 2163
law 2193
subst 2165 2157 2113 2192 2194
+ 1 2160
= 2161 2196
= 2159 1
+ 59 2068
+ 69 2073
+ 1 2073
= 2200 2201
= 70 659
spec 66 5 472
spec 2203 1 2204
refl 2199
law 2206
subst 2202 59 64 2205 2207
* 117 8
+ 140 291
= 2209 2210
all 2211
spec 74 5 472
spec 2212 1 2213
spec 72 117 2214
subst 2198 2199 2112 2208 2215
refl 2158
law 2217
subst 2197 2156 2112 2216 2218
subst 2162 2163 2114 2195 2219
* 2109 1
+ 70 706
= 2221 2222
* 151 1
+ 291 59
= 2224 2225
all 2226
spec 80 5 472
spec 2227 248 2228
spec 2223 1501 2229
subst 2111 2158 2114 2220 2230
subst 2111 2114 2102 2155 2231
* 2107 118
* 2109 730
= 2234 2221
refl 2233
law 2236
subst 2235 118 1501 1514 2237
* 1 730
= 2104 2239
+ 1 328
= 941 2241
spec 15 248 472
spec 2242 5 2243
refl 2103
law 2245
subst 2240 742 2107 2244 2246
subst 2106 2233 2108 2238 2247
subst 2106 2108 2102 2232 2248
subst 2105 2103 2102 2249 2246
+ 2098 2068
+ 64 2251
+ 2099 2252
+ 2116 2073
+ 653 2254
+ 2117 2255
= 2256 1
+ 2099 2251
+ 64 2258
+ 2117 2254
+ 653 2260
= 2261 2125
= 2260 1
+ 2099 2068
+ 2098 2264
+ 2117 2073
+ 2116 2266
= 2267 2127
+ 2117 1
+ 1 2117
= 2269 2270
spec 15 2099 472
spec 2271 2068 2272
refl 2265
law 2274
subst 2268 2264 2100 2273 2275
+ 2117 2127
+ 2116 2269
= 2277 2278
* 248 388
+ 2280 8
+ 2280 1
+ 5 2282
= 2281 2283
all 2284
spec 34 2099 472
spec 2285 2098 2286
spec 2279 2068 2287
subst 2263 2265 2101 2276 2288
refl 2259
law 2290
subst 2262 2258 2101 2289 2291
+ 2117 2125
+ 653 2269
= 2293 2294
spec 2285 64 2286
spec 2295 2251 2296
subst 2257 2259 2102 2292 2297
* 742 1
+ 2068 2299
+ 2099 2300
+ 2117 2088
= 2302 2269
= 2088 1
+ 64 2098
+ 2068 2305
+ 653 2116
+ 2073 2307
= 2308 1
+ 2068 2098
+ 64 2310
+ 2073 2116
+ 653 2312
= 2313 2125
= 2129 2201
spec 15 2068 472
spec 2315 2098 2316
refl 2311
law 2318
subst 2314 2310 2251 2317 2319
+ 2073 2125
= 2321 2144
spec 2136 64 2137
spec 2322 2098 2323
subst 2309 2311 2252 2320 2324
= 2088 2129
= 2087 1
* 2107 1
* 2109 5
= 2329 1
+ 59 317
+ 69 504
= 2332 1
+ 64 317
+ 653 504
= 2335 2125
refl 2334
law 2337
subst 2336 317 2098 2182 2338
= 2332 1016
refl 2331
law 2341
subst 2340 59 64 2205 2342
subst 2333 2334 2305 2339 2343
spec 2223 1 2229
subst 2330 2331 2305 2344 2345
= 2087 64
refl 2299
law 2348
subst 2347 742 2107 2244 2349
subst 2327 2328 2305 2346 2350
refl 2300
law 2352
subst 2326 2299 2305 2351 2353
subst 2304 2306 2252 2325 2354
refl 2301
law 2356
subst 2303 2300 2252 2355 2357
+ 1 2088
= 2089 2359
+ 485 2300
refl 2361
law 2362
subst 2360 485 2099 2176 2363
subst 2097 2301 2253 2358 2364
subst 2097 2253 2102 2298 2365
subst 2097 2102 2103 2250 2366
subst 2091 118 17 2096 2367
subst 2077 742 132 2086 2368
mp 2071 2072 2369
intro 2370
mp 2067 472 2371
intro 2372
gen 2373
mp 121 472 2374
intro 2375
dne 2376
mp 2062 472 2377
intro 2378
gen 2379
mp 136 472 2380
intro 2381
dne 2382
intro 2383
intro 2384
gen 2385
gen 2386
gen 2387
gen 2388
mp 150 2057 2389
intro 2390
+ 132 8
= 2392 17
spec 1409 8 472
+ 248 18
= 2395 1
= 2395 13
= 1 132
= 1 1977
refl 730
law 2400
subst 2399 730 117 472 2401
refl 117
law 2403
subst 2398 117 730 2402 2404
+ 1 2021
+ 1977 5
= 1 2407
= 2407 1
+ 17 248
+ 2410 5
= 2411 1
+ 5 808
spec 32 132 1996
+ 17 742
= 2415 25
+ 1 248
= 748 2417
spec 15 132 472
spec 2418 1 2419
refl 2031
law 2421
subst 2416 133 808 2420 2422
+ 2410 1
+ 17 748
= 2424 2425
spec 2007 132 2008
spec 2426 1 2427
subst 2412 2031 2413 2423 2428
subst 2412 2413 2406 2414 2429
= 2407 13
spec 2418 5 2419
refl 731
law 2433
subst 2431 730 2021 2432 2434
subst 2409 2030 2406 2430 2435
subst 2408 731 2406 2436 2434
+ 132 13
+ 5 17
+ 248 2439
= 2440 1
+ 1 730
+ 5 1977
= 2443 8
refl 2442
law 2445
subst 2444 730 2021 2432 2446
+ 328 8
+ 5 941
= 2448 2449
all 2450
spec 34 132 472
spec 2451 1 2452
spec 1523 5 2453
subst 2441 2442 2406 2447 2454
= 2395 748
refl 2392
law 2457
subst 2456 8 13 1792 2458
subst 2396 2438 2406 2455 2459
subst 2396 2406 731 2437 2460
subst 2397 730 117 2405 2461
subst 2396 118 17 2096 2462
mp 2393 2394 2463
intro 2464
mp 1411 472 2465
intro 2466
gen 2467
mp 121 472 2468
intro 2469
dne 2470
mp 1364 472 2471
intro 2472
gen 2473
mp 121 472 2474
intro 2475
dne 2476
intro 2477
intro 2478
gen 2479
gen 2480
gen 2481
mp 131 2391 2482
intro 2483
= 1539 1
spec 111 0 472
= 1618 1
subst 2487 5 1 472 1778
mp 2485 2486 2488
intro 2489
intro 2490
gen 2491
gen 2492
mp 116 2484 2493
intro 2494
spec 105 1 472
spec 3 1 472
mp 3 2496 2497
intro 2498
gen 2499
mp 108 2495 2500
intro 2501
= 1537 1
spec 100 0 472
mp 2503 2504 1543
intro 2505
gen 2506
mp 103 2502 2507
intro 2508
* 1 0
= 2510 0
spec 95 0 472
mul0 1
law 2513
mp 2511 2512 2514
intro 2515
gen 2516
mp 98 2509 2517
intro 2518
spec 90 1 472
spec 56 1 472
mp 56 2520 2521
intro 2522
gen 2523
mp 93 2519 2524
intro 2525
* 69 178
* 5 178
* 17 2528
= 2527 2529
imp 84 2530
all 2531
* 59 0
* 5 2510
= 2533 2534
ind 84
* 69 0
= 2537 1
* 5 0
= 1313 70
= 1 2539
refl 2510
law 2542
subst 2541 2510 0 2514 2543
refl 2539
law 2545
subst 2540 0 2510 2544 2546
= 1 1313
mul0 5
law 2549
subst 2548 2539 0 2550 2546
subst 1291 2539 2534 2547 2551
mul0 59
law 2553
subst 2538 0 2534 2552 2554
mp 2535 2536 2555
* 645 6
= 2557 1
+ 82 69
* 645 5
+ 2560 645
= 2561 1
+ 83 69
* 117 69
+ 2564 645
= 2565 1
+ 59 5
* 17 2567
+ 69 17
* 117 2569
= 2570 291
* 17 6
= 1 2572
mulS 5 1
law 2574
refl 2528
law 2576
subst 2573 2528 2567 2575 2577
refl 2568
law 2579
subst 2571 2567 2528 2578 2580
= 1 2570
+ 69 1
* 117 2583
+ 2564 291
= 2584 2585
* 132 8
+ 657 484
= 2587 2588
all 2589
spec 74 17 472
spec 2590 59 2591
spec 2586 5 2592
subst 2582 2568 2563 2593 2580
subst 2566 2568 2529 2581 2594
+ 1 645
= 2561 2596
refl 2559
law 2598
subst 2597 82 83 472 2599
subst 2562 2563 2529 2595 2600
mulS 69 1
law 2602
subst 2558 2559 2529 2601 2603
intro 2604
gen 2605
mp 2532 2556 2606
gen 2607
gen 2608
mp 87 2526 2609
intro 2610
* 695 5
= 2612 1
* 1 18
* 5 695
= 2615 1
+ 659 64
+ 2068 653
= 2618 1
+ 70 64
+ 140 653
= 2621 1255
spec 66 1 472
spec 65 5 2623
refl 2620
law 2625
subst 2622 64 59 2624 2626
+ 1 653
= 2618 2628
spec 65 17 2623
refl 2617
law 2631
subst 2629 659 70 2630 2632
subst 2619 2620 77 2627 2633
* 5 118
+ 2068 59
= 2635 2636
spec 74 1 472
spec 73 17 2638
spec 2637 5 2639
subst 2616 2617 77 2634 2640
* 695 1
* 1 695
= 2642 2643
spec 66 18 472
spec 2644 1 2645
subst 2613 2614 77 2641 2646
gen 2647
gen 2648
gen 2649
mp 81 2611 2650
intro 2651
* 17 1758
* 17 178
+ 69 2654
= 2653 2655
imp 72 2656
all 2657
* 5 1537
+ 59 2539
= 2659 2660
ind 72
* 17 1539
= 2663 1
= 69 1
+ 59 0
+ 69 0
= 2667 2583
refl 2666
law 2669
subst 2668 0 2539 2551 2670
= 1 2667
add0 59
law 2673
subst 2672 2666 59 2674 2670
subst 2665 2666 2660 2671 2675
= 2663 70
refl 2659
law 2678
subst 2677 1537 1 1543 2679
subst 2664 59 2660 2676 2680
mp 2661 2662 2681
* 117 1772
= 2683 1
* 17 9
s 18
* 117 2686
= 2687 1
+ 68 17
* 117 18
+ 2690 117
= 2691 1
+ 71 17
+ 645 140
+ 2694 117
= 2695 1
+ 70 17
+ 69 2697
+ 140 117
+ 645 2699
+ 645 1
= 2700 2701
* 117 6
= 1 2703
mulS 17 1
law 2705
refl 2654
law 2707
subst 2704 2654 2697 2706 2708
refl 2698
law 2710
subst 2702 2697 2654 2709 2711
+ 2694 1
+ 645 1255
= 2713 2714
* 132 117
+ 2716 5
+ 2717 1
+ 2716 8
= 2718 2719
all 2720
spec 23 69 472
spec 2721 70 2722
spec 2715 17 2723
subst 2696 2698 2655 2712 2724
= 2691 1501
refl 2689
law 2727
subst 2726 68 71 472 2728
subst 2692 2693 2655 2725 2729
mulS 17 8
law 2731
subst 2688 2689 2655 2730 2732
= 2683 291
addS 5 1
law 2735
refl 2653
law 2737
subst 2734 1758 9 2736 2738
subst 2684 2685 2655 2733 2739
intro 2740
gen 2741
mp 2658 2682 2742
gen 2743
gen 2744
mp 75 2652 2745
intro 2746
* 178 5
= 2528 2748
imp 65 2749
all 2750
= 2510 48
ind 65
= 2539 1
subst 1240 48 0 1238 1242
subst 2754 0 48 2755 2514
mp 2752 2753 2756
= 2572 1
= 2569 1
+ 64 5
* 6 17
= 1 2761
spec 62 1 472
spec 61 5 2763
refl 2748
law 2765
subst 2762 2748 2760 2764 2766
= 2569 42
refl 2567
law 2769
subst 2768 59 64 472 2770
subst 2759 2760 2748 2767 2771
subst 2758 2567 2748 2772 2575
intro 2773
gen 2774
mp 2751 2757 2775
gen 2776
mp 67 2747 2777
intro 2778
* 6 178
+ 2528 178
= 2780 2781
imp 61 2782
all 2783
* 178 0
+ 2510 0
= 2785 2786
ind 61
* 6 0
= 2789 1
+ 2539 0
= 1 2791
add0 2510
law 2793
refl 2786
law 2795
subst 2792 2786 2510 2794 2796
subst 1291 2510 2786 2797 2544
mul0 178
law 2799
subst 2790 0 2786 2798 2800
mp 2787 2788 2801
* 161 6
= 2803 1
+ 58 6
* 161 5
+ 2806 161
= 2807 1
+ 60 6
+ 69 5
+ 2810 161
= 2811 1
+ 60 5
s 2813
+ 2810 17
s 2815
= 2816 1
+ 2567 1
s 2818
+ 2569 5
s 2820
= 2821 1
+ 2567 178
+ 2569 6
= 2824 1760
refl 2823
law 2826
subst 2825 2567 2528 2578 2827
= 1 2824
addS 2567 1
law 2830
subst 2829 2823 2819 2831 2827
subst 2822 2823 2781 2828 2832
= 2816 178
+ 2810 1
+ 2583 5
= 2835 2836
+ 645 5
+ 2838 1
+ 2701 5
= 2839 2840
all 2841
spec 29 59 472
spec 2842 1 2843
spec 2837 5 2844
refl 2814
law 2846
subst 2834 2813 2818 2845 2847
subst 2817 2819 2781 2833 2848
addS 60 5
law 2850
subst 2812 2814 2781 2849 2851
= 2807 1764
refl 2805
law 2854
subst 2853 58 60 472 2855
subst 2808 2809 2781 2852 2856
mulS 6 1
law 2858
subst 2804 2805 2781 2857 2859
intro 2860
gen 2861
mp 2784 2802 2862
gen 2863
mp 63 2779 2864
intro 2865
* 51 178
= 2867 178
imp 56 2868
all 2869
* 51 0
= 2871 0
ind 56
mul0 51
law 2874
mp 2872 2873 2875
* 51 6
= 2877 1
+ 55 51
* 51 5
+ 2880 51
= 2881 1
+ 55 0
s 2883
+ 2880 0
s 2885
= 2886 1
s 55
s 2880
= 2889 178
refl 2888
law 2891
subst 2890 55 1 472 2892
= 2886 178
add0 55
law 2895
refl 2884
law 2897
subst 2894 2883 55 2896 2898
subst 2887 2888 178 2893 2899
addS 55 0
law 2901
subst 2882 2884 178 2900 2902
mulS 51 1
law 2904
subst 2878 2879 178 2903 2905
intro 2906
gen 2907
mp 2870 2876 2908
mp 57 2866 2909
intro 2910
= 1368 1
+ 2510 1
+ 2539 5
= 2914 1
= 2914 13
refl 2913
law 2917
subst 2916 2510 0 2514 2918
subst 2915 2 1 2497 2919
mulS 1 0
law 2921
subst 2912 2913 1 2920 2922
gen 2923
mp 54 2911 2924
intro 2925
* 0 178
= 2927 0
imp 49 2928
all 2929
* 0 0
= 2931 0
ind 49
mul0 0
law 2934
mp 2932 2933 2935
* 0 6
= 2937 1
+ 48 0
+ 1239 0
= 2940 1
add0 48
law 2942
subst 2941 48 0 472 2943
mulS 0 1
law 2945
subst 2938 2939 0 2944 2946
intro 2947
gen 2948
mp 2930 2936 2949
mp 50 2926 2950
intro 2951
= 118 25
= 117 17
imp 2953 2954
= 133 8
= 132 5
imp 2956 2957
all 2958
spec 40 17 472
spec 2959 5 2960
spec 2955 1 2961
= 151 1
= 1876 1
spec 14 5 1532
subst 2964 13 8 2965 472
subst 2963 42 8 2966 1919
mp 36 2962 2967
intro 2968
gen 2969
gen 2970
gen 2971
mp 47 2952 2972
intro 2973
+ 17 178
= 2975 1758
imp 2976 37
imp 38 2977
all 2978
= 1539 1537
imp 2980 109
ind 38
subst 2487 1537 1 1543 472
subst 1106 1539 1 2983 1781
intro 2984
mp 2981 2982 2985
= 1871 9
inj 25 8
law 2988
+ 117 6
= 2990 1
subst 2991 1758 9 2736 472
= 1 2990
addS 17 1
law 2994
refl 2975
law 2996
subst 2993 2975 1871 2995 2997
subst 1874 2975 9 2992 2998
mp 2987 2989 2999
mp 36 472 3000
intro 3001
intro 3002
gen 3003
mp 2979 2986 3004
gen 3005
gen 3006
mp 41 2974 3007
intro 3008
+ 117 18
= 3010 1
+ 695 5
= 3012 1
+ 2439 1
+ 798 1
+ 17 118
= 3015 3016
spec 2007 17 2008
spec 3017 1 3018
= 3012 13
spec 1887 5 1888
refl 19
law 3022
subst 3020 18 2439 3021 3023
subst 3013 3014 31 3019 3024
= 1 3012
+ 695 1
+ 117 25
= 3027 3028
= 731 2392
all 3030
spec 23 17 472
spec 3031 5 3032
spec 3029 1 3033
subst 3026 19 20 3034 3023
subst 3011 19 31 3025 3035
gen 3036
gen 3037
gen 3038
mp 35 3009 3039
intro 3040
+ 17 13
+ 151 17
= 1 3043
spec 3031 1 3032
spec 2006 5 3045
refl 26
law 3047
subst 3044 26 3042 3046 3048
= 3010 118
refl 20
law 3051
subst 3050 8 13 1792 3052
subst 3011 3042 26 3049 3053
subst 3013 20 26 3054 3034
gen 3055
gen 3056
gen 3057
mp 30 3041 3058
intro 3059
+ 18 178
+ 17 1758
= 3061 3062
imp 21 3063
all 3064
+ 8 0
+ 5 1537
= 3066 3067
ind 21
+ 18 0
= 3070 1
= 18 25
= 1 1539
refl 1537
law 3074
subst 3073 1537 1 1543 3075
refl 8
law 3077
subst 3072 1 1537 3076 3078
add0 8
law 3080
subst 3071 8 3067 3079 3081
mp 3068 3069 3082
+ 695 6
= 3084 1
s 19
s 3012
= 3087 1
s 20
s 3010
= 3090 1
+ 17 9
+ 117 2686
= 3093 118
= 1 1772
subst 3095 1758 9 2736 1840
refl 3092
law 3097
subst 3094 9 1758 3096 3098
= 1 3093
addS 17 8
law 3101
subst 3100 3092 3089 3102 3098
subst 3091 3092 3062 3099 3103
= 3087 178
refl 3086
law 3106
subst 3105 19 20 472 3107
subst 3088 3089 3062 3104 3108
addS 18 1
law 3110
subst 3085 3086 3062 3109 3111
intro 3112
gen 3113
mp 3065 3083 3114
gen 3115
gen 3116
mp 24 3060 3117
intro 3118
+ 178 5
= 1758 3120
imp 14 3121
all 3122
= 1537 2
ind 14
= 1 732
refl 2
law 3127
subst 3126 2 1 2497 3128
subst 2485 1 2 3129 1543
mp 3124 3125 3130
= 2686 1
s 13
+ 6 17
= 1 3134
spec 11 1 472
spec 10 5 3136
refl 3120
law 3138
subst 3135 3120 3133 3137 3139
= 2686 178
refl 9
law 3142
subst 3141 8 13 472 3143
subst 3132 3133 3120 3140 3144
subst 1773 9 3120 3145 2736
intro 3146
gen 3147
mp 3123 3131 3148
gen 3149
mp 16 3119 3150
intro 3151
+ 6 178
s 1758
= 3153 3154
imp 10 3155
all 3156
+ 178 0
= 3158 1538
ind 10
+ 6 0
= 3161 1
subst 1724 1 1537 3076 1747
add0 178
law 3164
subst 3162 178 1538 3163 3165
mp 3159 3160 3166
+ 161 6
= 3168 1
s 7
s 1774
= 3171 1
s 9
s 2686
= 3174 178
refl 3173
law 3176
subst 3175 9 1758 3096 3177
= 3171 178
refl 3170
law 3180
subst 3179 7 9 472 3181
subst 3172 3173 3154 3178 3182
addS 6 1
law 3184
subst 3169 3170 3154 3183 3185
intro 3186
gen 3187
mp 3157 3167 3188
gen 3189
mp 12 3152 3190
intro 3191
+ 0 178
= 3193 178
imp 3 3194
all 3195
+ 0 0
= 3197 0
ind 3
add0 0
law 3200
mp 3198 3199 3201
+ 0 6
= 3203 1
s 2
s 732
= 3206 178
refl 3205
law 3208
subst 3207 2 1 472 3209
addS 0 1
law 3211
subst 3204 3205 178 3210 3212
intro 3213
gen 3214
mp 3196 3202 3215
mp 4 3192 3216"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 2 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 * n3) = ((n0 * n2) + (Nat.succ 0))) → (∀ n4 : Nat, (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (n4 = (Nat.succ 0))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 * n3) = ((n0 * n2) + (Nat.succ 0))) → (∀ n4 : Nat, (((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → (n4 = (Nat.succ 0))))))))) :=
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
