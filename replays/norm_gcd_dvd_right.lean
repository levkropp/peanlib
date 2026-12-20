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
  peanis_table% "v n1
z
= 0 1
v n0
v n2
= 3 4
imp 2 5
s 1
+ 7 3
= 8 4
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 3
= 15 4
imp 16 10
all 17
imp 18 10
* 4 3
+ 20 0
v n3
= 21 22
imp 23 10
all 24
imp 25 10
imp 26 10
imp 19 27
imp 28 10
imp 13 29
imp 30 10
imp 6 31
imp 32 10
= 3 1
imp 33 34
all 35
* 0 3
= 37 22
imp 38 10
all 39
imp 40 10
= 37 4
imp 42 10
all 43
imp 44 10
v n4
= 37 46
imp 47 10
all 48
imp 49 10
imp 41 45
imp 50 51
all 52
imp 53 10
imp 45 54
imp 55 10
imp 56 10
imp 41 57
imp 58 10
= 3 0
imp 59 60
all 61
imp 36 62
all 63
all 64"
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
= 56 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 56 0
imp 85 80
all 86
imp 87 80
all 88
= 8 5
imp 90 80
all 91
imp 92 80
all 93
= 2 5
imp 95 80
all 96
imp 97 80
all 98
= 8 6
imp 100 80
all 101
imp 102 80
all 103
= 5 1
= 25 5
imp 106 80
all 107
imp 108 80
imp 105 109
all 110
all 111
v n3
+ 113 1
= 114 17
imp 115 80
all 116
imp 117 80
= 114 5
imp 119 80
all 120
imp 121 80
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 1
= 129 113
imp 130 80
all 131
imp 132 80
+ 128 17
+ 134 1
+ 113 5
= 135 136
imp 137 80
all 138
imp 139 80
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 17
+ 147 1
* 113 5
= 148 149
imp 150 80
all 151
imp 152 80
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
+ 136 1
= 160 18
imp 161 80
all 162
imp 163 80
imp 164 118
all 165
all 166
all 167
s 17
+ 169 1
= 170 6
imp 171 80
all 172
imp 173 80
imp 109 174
all 175
all 176
= 7 5
imp 178 80
all 179
imp 180 80
imp 181 80
all 182
= 170 5
imp 184 80
all 185
imp 186 80
imp 105 80
imp 187 188
all 189
all 190
= 1 0
imp 192 80
s 1
= 5 194
imp 195 80
all 196
imp 197 80
imp 193 198
all 199
imp 109 80
= 8 17
imp 202 80
all 203
imp 204 80
imp 201 205
all 206
all 207
imp 188 187
imp 109 209
all 210
all 211
imp 205 105
imp 109 213
all 214
all 215
+ 51 1
= 217 5
imp 218 80
all 219
imp 220 80
= 25 66
imp 222 80
all 223
imp 224 80
imp 221 225
all 226
all 227
= 67 5
imp 229 80
all 230
imp 231 80
imp 193 109
imp 232 233
all 234
all 235
= 48 5
imp 237 80
all 238
imp 239 80
imp 240 192
all 241
= 56 17
imp 243 80
all 244
imp 245 80
imp 246 105
imp 232 247
all 248
all 249
= 67 128
imp 251 80
all 252
imp 253 80
= 67 113
imp 255 80
all 256
imp 257 80
v n5
= 56 259
imp 260 80
all 261
imp 262 80
= 56 128
imp 264 80
all 265
imp 266 80
= 56 113
imp 268 80
all 269
imp 270 80
imp 267 271
imp 263 272
all 273
imp 274 80
imp 258 275
imp 276 80
imp 277 80
imp 254 278
imp 279 80
imp 267 246
imp 263 281
all 282
imp 283 80
imp 271 284
imp 285 80
imp 286 80
imp 267 287
imp 288 80
imp 289 105
imp 280 290
all 291
all 292
all 293
all 294
imp 271 246
imp 267 296
all 297
imp 298 80
imp 246 299
imp 300 80
imp 301 80
imp 271 302
imp 303 80
imp 271 281
all 305
imp 306 80
imp 271 307
imp 308 80
imp 309 80
imp 246 310
imp 311 80
imp 304 312
all 313
all 314
all 315
= 67 17
imp 317 80
all 318
imp 319 80
imp 246 271
imp 271 321
all 322
imp 323 80
imp 232 324
imp 325 80
imp 326 80
imp 320 327
imp 328 80
imp 232 329
all 330
all 331
imp 221 198
all 333
= 217 6
imp 335 80
all 336
imp 337 80
all 338
s 113
= 7 340
imp 341 80
all 342
imp 343 80
* 340 1
+ 345 5
= 346 17
imp 347 80
all 348
imp 349 80
imp 350 80
imp 344 351
imp 352 80
imp 353 80
all 354
imp 355 80
all 356
all 357
= 7 113
imp 359 80
all 360
imp 361 80
+ 66 1
= 363 113
imp 364 80
imp 362 365
imp 366 80
imp 367 80
all 368
imp 369 80
imp 370 80
all 371
imp 372 80
imp 221 373
all 374
all 375
= 17 0
= 1 113
imp 377 378
= 217 113
imp 380 80
all 381
imp 382 80
* 113 1
+ 384 5
= 385 128
imp 386 80
all 387
imp 388 80
imp 389 80
imp 362 390
imp 391 80
imp 383 392
imp 393 80
imp 379 394
imp 395 80
imp 367 396
all 397
all 398
all 399
all 400
= 5 0
= 1 17
imp 402 403
= 217 17
imp 405 80
all 406
imp 407 80
= 7 17
imp 409 80
all 410
imp 411 80
+ 67 5
= 413 113
imp 414 80
all 415
imp 416 80
imp 417 80
imp 412 418
imp 419 80
imp 408 420
imp 421 80
imp 404 422
imp 423 80
imp 424 80
all 425
imp 426 80
all 427
all 428
= 8 0
imp 430 80
all 431
imp 432 80
imp 433 192
all 434
= 384 17
imp 436 80
all 437
imp 438 80
= 384 18
imp 440 80
all 441
imp 442 80
= 384 5
imp 444 80
all 445
imp 446 80
imp 443 447
imp 439 448
all 449
all 450
all 451
imp 443 439
imp 447 453
all 454
all 455
all 456
+ 17 149
+ 0 384
= 458 459
imp 460 80
all 461
imp 462 80
imp 463 80
all 464
imp 465 80
imp 466 232
all 467
all 468
* 128 5
+ 113 470
* 128 1
+ 17 472
= 471 473
imp 474 80
all 475
imp 476 80
imp 477 80
all 478
imp 479 80
+ 17 470
+ 113 472
= 481 482
imp 483 80
all 484
imp 485 80
imp 486 80
all 487
imp 488 80
imp 480 489
all 490
all 491
all 492
imp 377 402
= 7 128
imp 495 80
all 496
imp 497 80
* 113 17
+ 499 1
= 500 128
imp 501 80
imp 498 502
imp 503 80
imp 504 80
all 505
imp 506 80
imp 383 507
imp 508 80
imp 494 509
imp 510 80
imp 367 511
all 512
all 513
all 514
all 515
imp 402 192
imp 408 370
imp 518 80
imp 517 519
imp 520 80
imp 521 80
all 522
imp 523 80
all 524
all 525
imp 201 412
all 527
all 528
s 128
+ 530 1
s 259
= 531 532
imp 533 80
all 534
imp 535 80
* 530 5
+ 537 113
= 538 259
* 530 1
+ 540 17
= 541 259
imp 542 205
imp 539 543
imp 536 544
all 545
all 546
all 547
all 548
all 549
all 550
+ 340 1
= 552 259
imp 553 80
all 554
imp 555 80
* 128 113
+ 557 17
= 558 259
imp 559 80
imp 556 560
imp 561 80
= 7 259
imp 563 80
all 564
imp 565 80
+ 470 1
= 567 259
imp 568 80
imp 566 569
imp 570 80
= 113 5
= 17 1
imp 573 80
imp 572 574
imp 575 80
imp 571 576
imp 562 577
all 578
all 579
all 580
all 581
all 582
all 583
imp 396 367
imp 511 585
imp 383 586
all 587
all 588
all 589
all 590
imp 396 364
imp 511 592
all 593
all 594
all 595
all 596
+ 128 384
= 458 598
imp 599 80
all 600
imp 601 80
imp 602 80
all 603
imp 604 80
imp 424 605
all 606
all 607
all 608
+ 17 128
* 259 5
+ 610 611
+ 17 113
* 259 1
+ 613 614
= 612 615
imp 616 80
all 617
imp 618 80
imp 619 80
all 620
imp 621 80
+ 128 611
+ 113 614
= 623 624
imp 625 80
all 626
imp 627 80
imp 628 80
all 629
imp 630 80
imp 622 631
all 632
all 633
all 634
all 635
imp 631 622
all 637
all 638
all 639
all 640
imp 232 466
all 642
all 643
+ 113 17
+ 645 472
= 471 646
imp 647 80
all 648
imp 649 80
imp 650 80
all 651
imp 652 80
imp 653 447
imp 447 653
imp 655 80
imp 654 656
imp 657 80
all 658
all 659
all 660
+ 613 1
= 662 5
imp 663 80
all 664
imp 665 80
imp 187 666
imp 480 667
all 668
all 669
all 670
+ 5 113
= 170 672
imp 673 80
all 674
imp 675 80
imp 676 109
imp 480 677
all 678
all 679
all 680
= 170 113
imp 682 80
all 683
imp 684 80
imp 362 105
imp 685 686
imp 480 687
all 688
all 689
all 690
+ 113 611
+ 17 614
= 692 693
imp 694 80
all 695
imp 696 80
imp 697 80
all 698
imp 699 80
= 623 693
imp 701 80
all 702
imp 703 80
imp 704 80
all 705
imp 706 80
imp 700 707
imp 631 708
all 709
all 710
all 711
all 712
+ 17 384
= 458 714
imp 715 80
all 716
imp 717 80
imp 718 80
all 719
imp 720 80
all 721
all 722
* 0 5
+ 113 724
+ 17 48
= 725 726
imp 727 80
all 728
imp 729 80
imp 730 80
all 731
imp 732 80
imp 733 105
imp 105 733
imp 735 80
imp 734 736
imp 737 80
all 738
all 739
= 128 0
= 5 113
imp 741 742
= 217 259
imp 744 80
all 745
imp 746 80
= 170 259
imp 748 80
all 749
imp 750 80
+ 614 17
= 752 128
imp 753 80
all 754
imp 755 80
imp 756 80
imp 751 757
imp 758 80
imp 747 759
imp 760 80
imp 743 761
imp 762 80
imp 741 403
+ 614 5
= 765 113
imp 766 80
all 767
imp 768 80
imp 769 80
imp 566 770
imp 771 80
imp 747 772
imp 773 80
imp 764 774
imp 775 80
v n6
* 777 5
+ 259 778
* 777 1
+ 128 780
= 779 781
imp 782 80
all 783
imp 784 80
imp 785 80
all 786
imp 787 80
imp 788 105
imp 105 788
imp 790 80
imp 789 791
imp 792 80
imp 776 793
imp 763 794
all 795
all 796
all 797
all 798
all 799
imp 377 742
+ 384 17
= 802 128
imp 803 80
all 804
imp 805 80
imp 806 80
imp 685 807
imp 808 80
imp 383 809
imp 810 80
imp 801 811
imp 812 80
imp 396 105
imp 813 814
all 815
all 816
all 817
all 818
= 413 0
imp 820 80
all 821
imp 822 80
imp 823 80
imp 412 824
imp 825 80
imp 408 826
imp 827 80
imp 517 828
imp 829 80
imp 830 192
all 831
all 832
imp 192 258
imp 258 192
imp 835 80
imp 834 836
imp 837 80
imp 424 838
all 839
all 840
all 841
= 1 5
imp 377 843
= 385 17
imp 845 80
all 846
imp 847 80
imp 848 80
imp 362 849
imp 850 80
imp 383 851
imp 852 80
imp 844 853
imp 854 80
imp 855 192
all 856
imp 857 232
all 858
all 859
imp 271 271
imp 267 861
all 862
imp 863 80
imp 320 864
imp 865 80
imp 866 80
imp 258 867
imp 868 80
= 67 259
imp 870 80
all 871
imp 872 80
= 56 777
imp 874 80
all 875
imp 876 80
imp 263 271
imp 877 878
all 879
imp 880 80
imp 254 881
imp 882 80
imp 883 80
imp 873 884
imp 885 80
imp 263 246
imp 877 887
all 888
imp 889 80
imp 267 890
imp 891 80
imp 892 80
imp 263 893
imp 894 80
imp 895 105
imp 886 896
all 897
= 67 777
imp 899 80
all 900
imp 901 80
v n7
= 56 903
imp 904 80
all 905
imp 906 80
imp 907 272
all 908
imp 909 80
imp 258 910
imp 911 80
imp 912 80
imp 902 913
imp 914 80
imp 907 281
all 916
imp 917 80
imp 271 918
imp 919 80
imp 920 80
imp 877 921
imp 922 80
imp 923 105
imp 915 924
all 925
all 926
hyp
spec 294 17 928
spec 927 5 929
spec 898 1 930
spec 291 5 931
mp 304 932 928
imp 271 272
all 934
imp 935 80
imp 258 936
imp 937 80
imp 938 80
imp 320 939
imp 940 80
imp 267 887
all 942
imp 943 80
imp 267 944
imp 945 80
imp 946 80
imp 271 947
imp 948 80
imp 949 289
imp 263 296
all 951
imp 952 80
imp 246 953
imp 954 80
imp 955 80
imp 267 956
imp 957 80
imp 271 887
all 959
imp 960 80
imp 267 961
imp 962 80
imp 963 80
imp 246 964
imp 965 80
imp 958 966
all 967
spec 315 5 928
spec 968 17 969
spec 950 5 970
= 384 113
imp 972 80
all 973
imp 974 80
imp 246 267
imp 267 976
all 977
imp 978 80
imp 447 979
imp 980 80
imp 981 80
imp 975 982
imp 983 80
imp 447 984
spec 331 5 928
spec 985 17 986
imp 396 192
all 988
= 113 0
imp 990 843
= 217 128
imp 992 80
all 993
imp 994 80
+ 472 5
= 996 17
imp 997 80
all 998
imp 999 80
imp 1000 80
imp 498 1001
imp 1002 80
imp 995 1003
imp 1004 80
imp 991 1005
imp 1006 80
imp 1007 192
all 1008
imp 1009 447
spec 859 5 928
spec 1010 17 1011
mp 989 1012 928
mp 258 987 1013
mp 941 971 1014
mp 869 933 1015
intro 1016
gen 1017
intro 1018
gen 1019
gen 1020
intro 1021
imp 855 80
all 1023
spec 428 1 928
spec 427 5 1025
imp 192 439
imp 439 192
imp 1028 80
imp 1027 1029
imp 990 403
= 996 113
imp 1032 80
all 1033
imp 1034 80
imp 1035 80
imp 498 1036
imp 1037 80
imp 995 1038
imp 1039 80
imp 1031 1040
imp 1041 80
= 472 113
imp 1043 80
all 1044
imp 1045 80
imp 192 1046
imp 1046 192
imp 1048 80
imp 1047 1049
imp 1050 80
imp 1042 1051
imp 402 378
= 413 128
imp 1054 80
all 1055
imp 1056 80
imp 1057 80
imp 412 1058
imp 1059 80
imp 408 1060
imp 1061 80
imp 1053 1062
imp 1063 80
imp 192 254
imp 254 192
imp 1066 80
imp 1065 1067
imp 1068 80
imp 1064 1069
all 1070
spec 841 5 928
spec 1071 17 1072
spec 1052 1 1073
mp 855 1074 928
mp 1027 928 928
intro 1076
intro 1077
mp 1030 1075 1078
intro 1079
dne 1080
imp 1042 192
spec 1082 1 928
mp 855 1083 928
mp 192 1081 1084
mp 439 928 1085
intro 1086
gen 1087
mp 1024 1026 1088
intro 1089
dne 1090
intro 1091
gen 1092
gen 1093
mp 860 1022 1094
intro 1095
+ 128 149
= 1097 459
imp 1098 80
all 1099
imp 1100 80
imp 1101 80
all 1102
imp 1103 80
+ 0 472
= 481 1105
imp 1106 80
all 1107
imp 1108 80
imp 1109 80
all 1110
imp 1111 80
imp 1112 447
spec 468 5 928
spec 1113 17 1114
+ 259 470
= 1116 473
imp 1117 80
all 1118
imp 1119 80
imp 1120 80
all 1121
imp 1122 80
+ 17 611
= 1124 624
imp 1125 80
all 1126
imp 1127 80
imp 1128 80
all 1129
imp 1130 80
imp 700 1131
all 1132
spec 492 5 928
spec 1133 1 1134
spec 490 17 1135
+ 259 472
= 481 1137
imp 1138 80
all 1139
imp 1140 80
imp 1141 80
all 1142
imp 1143 80
imp 396 1144
= 1 128
imp 402 1146
= 413 259
imp 1148 80
all 1149
imp 1150 80
imp 1151 80
imp 412 1152
imp 1153 80
imp 408 1154
imp 1155 80
imp 1147 1156
imp 1157 80
+ 777 384
= 458 1159
imp 1160 80
all 1161
imp 1162 80
imp 1163 80
all 1164
imp 1165 80
imp 1158 1166
all 1167
spec 608 17 928
spec 1168 5 1169
spec 1145 1 1170
mp 424 1171 928
mp 605 1136 1172
subst 1123 1 0 928 1173
mp 1104 1115 1174
intro 1175
mp 834 928 1176
imp 377 192
= 385 0
imp 1179 80
all 1180
imp 1181 80
imp 1182 80
imp 362 1183
imp 1184 80
imp 383 1185
imp 1186 80
imp 1178 1187
imp 1188 80
imp 1189 80
all 1190
imp 830 80
all 1192
imp 1193 80
spec 428 0 928
spec 1194 5 1195
imp 990 192
= 996 0
imp 1198 80
all 1199
imp 1200 80
imp 1201 80
imp 498 1202
imp 1203 80
imp 995 1204
imp 1205 80
imp 1197 1206
imp 1207 80
imp 1208 192
spec 832 17 928
spec 1209 1 1210
mp 1189 1211 928
= 1116 1105
imp 1213 80
all 1214
imp 1215 80
imp 1216 80
all 1217
imp 1218 80
imp 1219 105
imp 105 1219
imp 1221 80
imp 1220 1222
= 17 128
imp 990 1224
= 552 128
imp 1226 80
all 1227
imp 1228 80
+ 472 113
= 1230 259
imp 1231 80
all 1232
imp 1233 80
imp 1234 80
imp 1229 1235
imp 1236 80
imp 995 1237
imp 1238 80
imp 1225 1239
imp 1240 80
+ 777 611
+ 0 614
= 1242 1243
imp 1244 80
all 1245
imp 1246 80
imp 1247 80
all 1248
imp 1249 80
imp 1250 573
imp 573 1250
imp 1252 80
imp 1251 1253
imp 1254 80
imp 1208 1255
imp 1241 1256
= 5 259
imp 741 1258
= 752 777
imp 1260 80
all 1261
imp 1262 80
imp 1263 80
imp 751 1264
imp 1265 80
imp 747 1266
imp 1267 80
imp 1259 1268
imp 1269 80
imp 741 192
= 765 0
imp 1272 80
all 1273
imp 1274 80
imp 1275 80
imp 566 1276
imp 1277 80
imp 747 1278
imp 1279 80
imp 1271 1280
imp 1281 80
+ 903 778
+ 0 780
= 1283 1284
imp 1285 80
all 1286
imp 1287 80
imp 1288 80
all 1289
imp 1290 80
imp 1291 105
imp 105 1291
imp 1293 80
imp 1292 1294
imp 1295 80
imp 1282 1296
imp 1270 1297
all 1298
= 259 0
= 5 777
imp 1300 1301
= 217 777
imp 1303 80
all 1304
imp 1305 80
= 170 777
imp 1307 80
all 1308
imp 1309 80
+ 780 17
= 1311 903
imp 1312 80
all 1313
imp 1314 80
imp 1315 80
imp 1310 1316
imp 1317 80
imp 1306 1318
imp 1319 80
imp 1302 1320
imp 1321 80
imp 1300 403
= 7 777
imp 1324 80
all 1325
imp 1326 80
+ 780 5
= 1328 113
imp 1329 80
all 1330
imp 1331 80
imp 1332 80
imp 1327 1333
imp 1334 80
imp 1306 1335
imp 1336 80
imp 1323 1337
imp 1338 80
v n8
* 903 5
+ 1340 1341
* 903 1
+ 128 1343
= 1342 1344
imp 1345 80
all 1346
imp 1347 80
imp 1348 80
all 1349
imp 1350 80
imp 1351 105
imp 105 1351
imp 1353 80
imp 1352 1354
imp 1355 80
imp 1339 1356
imp 1322 1357
all 1358
all 1359
= 777 0
imp 1361 742
= 217 903
imp 1363 80
all 1364
imp 1365 80
= 170 903
imp 1367 80
all 1368
imp 1369 80
+ 1343 17
= 1371 128
imp 1372 80
all 1373
imp 1374 80
imp 1375 80
imp 1370 1376
imp 1377 80
imp 1366 1378
imp 1379 80
imp 1362 1380
imp 1381 80
imp 1361 403
= 7 903
imp 1384 80
all 1385
imp 1386 80
+ 1343 5
= 1388 113
imp 1389 80
all 1390
imp 1391 80
imp 1392 80
imp 1387 1393
imp 1394 80
imp 1366 1395
imp 1396 80
imp 1383 1397
imp 1398 80
* 1340 5
+ 259 1400
* 1340 1
+ 128 1402
= 1401 1403
imp 1404 80
all 1405
imp 1406 80
imp 1407 80
all 1408
imp 1409 80
imp 1410 105
imp 105 1410
imp 1412 80
imp 1411 1413
imp 1414 80
imp 1399 1415
imp 1382 1416
all 1417
all 1418
all 1419
spec 799 17 928
spec 1420 113 1421
spec 1360 0 1422
spec 1299 5 1423
spec 1257 1 1424
mp 813 1425 928
mp 1189 1426 928
mp 1220 928 928
intro 1428
intro 1429
mp 1223 1427 1430
intro 1431
dne 1432
= 384 128
imp 1434 80
all 1435
imp 1436 80
= 472 5
imp 1438 80
all 1439
imp 1440 80
= 1124 1243
imp 1442 80
all 1443
imp 1444 80
imp 1445 80
all 1446
imp 1447 80
imp 1441 1448
spec 643 17 928
spec 1449 113 1450
mp 1437 1451 928
mp 1219 1433 1452
subst 573 1 0 1212 1453
mp 402 928 1454
intro 1455
gen 1456
mp 1191 1196 1457
intro 1458
dne 1459
intro 1460
mp 835 1177 1461
intro 1462
intro 1463
gen 1464
gen 1465
gen 1466
mp 842 1096 1467
intro 1468
= 0 0
imp 402 1470
+ 67 0
= 1472 0
imp 1473 80
all 1474
imp 1475 80
imp 1476 80
imp 408 1477
imp 1478 80
imp 408 1479
imp 1480 80
imp 1471 1481
imp 1482 80
= 802 0
imp 1484 80
all 1485
imp 1486 80
imp 1487 80
imp 685 1488
imp 1489 80
imp 383 1490
imp 1491 80
imp 494 1492
imp 1493 80
imp 1189 105
imp 1494 1495
imp 990 402
= 170 128
imp 1498 80
all 1499
imp 1500 80
+ 472 17
= 1502 0
imp 1503 80
all 1504
imp 1505 80
imp 1506 80
imp 1501 1507
imp 1508 80
imp 995 1509
imp 1510 80
imp 1497 1511
imp 1512 80
imp 1208 105
imp 1513 1514
all 1515
all 1496
all 1517
spec 818 0 928
spec 1518 5 1519
spec 1516 1 1520
spec 1496 0 1521
mp 830 1522 928
refl 0
law 1524
intro 1525
mp 1471 928 1526
mp 408 928 928
* 5 0
+ 1529 0
= 1530 0
spec 1474 0 928
* 17 0
+ 1533 0
= 1534 1
+ 0 0
add0 0
law 1537
+ 1 0
= 1534 1539
mul0 5
law 1541
refl 1530
law 1543
subst 1540 1529 0 1542 1544
subst 1535 1536 0 1538 1545
mp 1531 1532 1546
intro 1547
mp 1476 1528 1548
intro 1549
intro 1550
mp 1480 1527 1551
intro 1552
mp 1483 1523 1553
intro 1554
gen 1555
gen 1556
mp 833 1469 1557
intro 1558
imp 377 80
imp 1229 804
imp 1561 80
= 1502 259
imp 1563 80
all 1564
imp 1565 80
imp 1566 80
imp 1501 1567
imp 1568 80
= 113 17
imp 556 1564
imp 1571 80
imp 1570 80
imp 105 1573
= 531 259
imp 1575 80
all 1576
imp 1577 80
+ 470 113
= 1579 259
imp 1580 80
imp 1578 1581
imp 1582 80
+ 532 1
= 1584 777
imp 1585 80
all 1586
imp 1587 80
* 259 17
+ 1589 128
= 1590 777
imp 1591 80
imp 1588 1592
imp 1593 80
+ 611 1
= 1595 777
imp 1596 80
imp 1327 1597
imp 1598 80
= 128 1
imp 1600 80
imp 37 1601
imp 1602 80
imp 1599 1603
imp 1594 1604
s 777
+ 1606 1
= 1607 903
imp 1608 80
all 1609
imp 1610 80
* 777 113
+ 1612 259
= 1613 903
imp 1614 80
imp 1611 1615
imp 1616 80
+ 778 1
= 1618 903
imp 1619 80
imp 1387 1620
imp 1621 80
= 259 1
imp 1623 80
imp 572 1624
imp 1625 80
imp 1622 1626
imp 1617 1627
all 1628
= 552 1340
imp 1630 80
all 1631
imp 1632 80
* 903 128
+ 1634 17
= 1635 1340
imp 1636 80
imp 1633 1637
imp 1638 80
= 7 1340
imp 1640 80
all 1641
imp 1642 80
+ 1341 1
= 1644 1340
imp 1645 80
imp 1643 1646
imp 1647 80
= 128 5
imp 1649 574
imp 1650 80
imp 1648 1651
imp 1639 1652
all 1653
all 1654
v n9
= 552 1656
imp 1657 80
all 1658
imp 1659 80
* 1340 113
+ 1661 17
= 1662 1656
imp 1663 80
imp 1660 1664
imp 1665 80
= 7 1656
imp 1667 80
all 1668
imp 1669 80
+ 1400 1
= 1671 1656
imp 1672 80
imp 1670 1673
imp 1674 80
imp 1675 576
imp 1666 1676
all 1677
all 1678
all 1679
v n10
= 558 1681
imp 1682 80
imp 556 1683
imp 1684 80
= 567 1681
imp 1686 80
imp 566 1687
imp 1688 80
imp 1689 576
imp 1685 1690
all 1691
all 1692
all 1693
all 1694
spec 583 259 928
spec 1695 128 1696
spec 1680 5 1697
spec 1655 113 1698
spec 1629 1 1699
spec 1605 17 1700
mp 1583 1701 928
mp 1572 1702 928
mp 1570 928 928
intro 1704
intro 1705
mp 1574 1703 1706
intro 1707
dne 1708
intro 1709
mp 556 928 928
mp 1563 1711 928
intro 1712
mp 1572 1710 1713
mp 1570 928 1714
intro 1715
gen 1716
mp 1565 928 1717
intro 1718
dne 1719
intro 1720
mp 1566 928 928
intro 1722
intro 1723
mp 1568 928 1724
intro 1725
dne 1726
mp 1566 1721 1727
intro 1728
mp 1501 928 928
intro 1730
intro 1731
mp 1568 928 1732
intro 1733
dne 1734
mp 1501 1729 1735
intro 1736
= 5 128
imp 990 1738
imp 995 1569
imp 1740 80
imp 1739 1741
mp 1740 928 928
intro 1743
intro 1744
mp 1742 928 1745
intro 1746
dne 1747
= 0 113
imp 1749 80
= 2 128
imp 1751 80
all 1752
imp 1753 80
= 0 1
imp 1755 80
imp 1756 221
imp 98 1757
spec 211 0 928
spec 1758 113 1759
spec 98 113 928
mp 1754 1760 1761
subst 192 0 113 928 1525
mp 990 928 1763
intro 1764
mp 1750 1762 1765
mp 995 1748 1766
mp 1569 1737 1767
intro 1768
mp 1229 928 928
mp 803 1770 928
intro 1771
mp 1562 1769 1772
mp 37 928 1773
intro 1774
gen 1775
mp 805 928 1776
intro 1777
dne 1778
intro 1779
mp 806 928 928
intro 1781
intro 1782
mp 808 928 1783
intro 1784
dne 1785
mp 806 1780 1786
intro 1787
mp 685 928 928
intro 1789
intro 1790
mp 808 928 1791
intro 1792
dne 1793
mp 685 1788 1794
intro 1795
mp 810 928 928
intro 1797
intro 1798
mp 812 928 1799
intro 1800
dne 1801
= 0 17
imp 1803 80
= 2 113
imp 1805 80
all 1806
imp 1807 80
spec 1758 17 1759
spec 98 17 928
mp 1808 1809 1810
subst 192 0 17 928 1525
mp 377 928 1812
intro 1813
mp 1804 1811 1814
mp 383 1802 1815
mp 809 1796 1816
mp 105 928 1817
intro 1818
mp 379 928 928
intro 1820
intro 1821
mp 395 928 1822
intro 1823
dne 1824
mp 377 1825 928
refl 1
law 1827
subst 843 1 113 1826 1828
mp 801 928 928
intro 1830
intro 1831
mp 812 928 1832
intro 1833
dne 1834
mp 377 1835 928
subst 573 113 1 1829 1836
mp 105 928 1837
intro 1838
mp 1560 1819 1839
intro 1840
dne 1841
intro 1842
intro 1843
gen 1844
gen 1845
gen 1846
gen 1847
mp 819 1559 1848
intro 1849
imp 741 80
+ 113 778
+ 17 780
= 1852 1853
imp 1854 80
all 1855
imp 1856 80
imp 1857 80
all 1858
imp 1859 80
+ 128 1341
+ 17 1343
= 1861 1862
imp 1863 80
all 1864
imp 1865 80
imp 1866 80
all 1867
imp 1868 80
= 552 777
imp 1870 80
all 1871
imp 1872 80
imp 1327 573
imp 1873 1874
imp 1869 1875
+ 113 1400
+ 17 1402
= 1877 1878
imp 1879 80
all 1880
imp 1881 80
imp 1882 80
all 1883
imp 1884 80
imp 1387 105
imp 1370 1886
imp 1885 1887
all 1888
spec 690 128 928
spec 1889 5 1890
spec 1876 1 1891
= 779 1853
imp 1893 80
all 1894
imp 1895 80
imp 1896 80
all 1897
imp 1898 80
+ 259 780
= 1852 1900
imp 1901 80
all 1902
imp 1903 80
imp 1904 80
all 1905
imp 1906 80
+ 777 1343
= 1861 1908
imp 1909 80
all 1910
imp 1911 80
imp 1912 80
all 1913
imp 1914 80
+ 777 1341
= 1916 1862
imp 1917 80
all 1918
imp 1919 80
imp 1920 80
all 1921
imp 1922 80
imp 1923 1869
imp 1915 1924
+ 113 1402
= 1401 1926
imp 1927 80
all 1928
imp 1929 80
imp 1930 80
all 1931
imp 1932 80
= 1401 1878
imp 1934 80
all 1935
imp 1936 80
imp 1937 80
all 1938
imp 1939 80
imp 1885 1940
imp 1933 1941
all 1942
* 1656 5
+ 128 1944
* 1656 1
+ 113 1946
= 1945 1947
imp 1948 80
all 1949
imp 1950 80
imp 1951 80
all 1952
imp 1953 80
+ 113 1944
+ 17 1946
= 1955 1956
imp 1957 80
all 1958
imp 1959 80
imp 1960 80
all 1961
imp 1962 80
= 1945 1956
imp 1964 80
all 1965
imp 1966 80
imp 1967 80
all 1968
imp 1969 80
imp 1963 1970
imp 1954 1971
all 1972
all 1973
spec 712 128 928
spec 1974 5 1975
spec 1943 113 1976
spec 1925 1 1977
imp 1300 1146
= 1328 259
imp 1980 80
all 1981
imp 1982 80
imp 1983 80
imp 1327 1984
imp 1985 80
imp 1306 1986
imp 1987 80
imp 1979 1988
imp 1989 80
+ 17 1341
= 1991 1908
imp 1992 80
all 1993
imp 1994 80
imp 1995 80
all 1996
imp 1997 80
imp 1990 1998
= 1 259
imp 402 2000
= 413 777
imp 2002 80
all 2003
imp 2004 80
imp 2005 80
imp 412 2006
imp 2007 80
imp 408 2008
imp 2009 80
imp 2001 2010
imp 2011 80
+ 903 384
= 458 2013
imp 2014 80
all 2015
imp 2016 80
imp 2017 80
all 2018
imp 2019 80
imp 2012 2020
all 2021
spec 608 113 928
spec 2022 128 2023
spec 1999 5 2024
mp 763 2025 928
mp 1907 1978 2026
+ 128 778
= 2028 1853
imp 2029 80
all 2030
imp 2031 80
imp 2032 80
all 2033
imp 2034 80
+ 259 1343
= 1916 2036
imp 2037 80
all 2038
imp 2039 80
imp 2040 80
all 2041
imp 2042 80
+ 259 1341
= 2044 1862
imp 2045 80
all 2046
imp 2047 80
imp 2048 80
all 2049
imp 2050 80
imp 2051 1923
imp 2043 2052
+ 903 1400
= 2054 1926
imp 2055 80
all 2056
imp 2057 80
imp 2058 80
all 2059
imp 2060 80
= 2054 1878
imp 2062 80
all 2063
imp 2064 80
imp 2065 80
all 2066
imp 2067 80
imp 1885 2068
imp 2061 2069
all 2070
spec 1974 113 1975
spec 2071 17 2072
spec 2053 1 2073
mp 788 2074 928
+ 17 778
= 2076 781
imp 2077 80
all 2078
imp 2079 80
imp 2080 80
all 2081
imp 2082 80
+ 113 1341
= 2084 1862
imp 2085 80
all 2086
imp 2087 80
imp 2088 80
all 2089
imp 2090 80
+ 113 1343
= 1991 2092
imp 2093 80
all 2094
imp 2095 80
imp 2096 80
all 2097
imp 2098 80
imp 2091 2099
+ 17 1400
= 2101 1926
imp 2102 80
all 2103
imp 2104 80
imp 2105 80
all 2106
imp 2107 80
imp 1885 2108
all 2109
spec 492 128 928
spec 2110 1 2111
spec 2100 17 2112
imp 1300 378
= 1328 128
imp 2115 80
all 2116
imp 2117 80
imp 2118 80
imp 1327 2119
imp 2120 80
imp 1306 2121
imp 2122 80
imp 2114 2123
imp 2124 80
= 1991 2036
imp 2126 80
all 2127
imp 2128 80
imp 2129 80
all 2130
imp 2131 80
imp 2125 2132
spec 1168 128 1169
spec 2133 1 2134
mp 776 2135 928
mp 2083 2113 2136
mp 2035 2075 2137
mp 1899 2027 2138
mp 1860 1892 2139
mp 760 928 928
intro 2141
intro 2142
mp 762 928 2143
intro 2144
dne 2145
= 0 128
imp 2147 80
= 2 259
imp 2149 80
all 2150
imp 2151 80
spec 1758 128 1759
spec 98 128 928
mp 2152 2153 2154
subst 192 0 128 928 1525
mp 741 928 2156
intro 2157
mp 2148 2155 2158
mp 747 2146 2159
mp 751 928 928
intro 2161
intro 2162
mp 758 2160 2163
intro 2164
dne 2165
mp 751 2140 2166
mp 773 928 928
intro 2168
intro 2169
mp 775 928 2170
intro 2171
dne 2172
mp 747 2173 2159
mp 566 928 928
intro 2175
intro 2176
mp 771 2174 2177
intro 2178
dne 2179
mp 566 2167 2180
mp 105 928 2181
intro 2182
mp 764 928 928
intro 2184
intro 2185
mp 775 928 2186
intro 2187
dne 2188
mp 741 2189 928
subst 843 1 17 2190 1828
+ 259 724
+ 128 48
= 2192 2193
imp 2194 80
all 2195
imp 2196 80
imp 2197 80
all 2198
imp 2199 80
imp 2200 1570
imp 1570 2200
imp 2202 80
imp 2201 2203
+ 777 724
= 2205 726
imp 2206 80
all 2207
imp 2208 80
imp 2209 80
all 2210
imp 2211 80
imp 2212 1600
imp 1600 2212
imp 2214 80
imp 2213 2215
imp 2216 80
spec 739 113 928
spec 2217 17 2218
mp 2201 928 928
intro 2220
intro 2221
mp 2204 2219 2222
intro 2223
dne 2224
+ 777 66
+ 259 67
= 2226 2227
imp 2228 80
all 2229
imp 2230 80
imp 2231 80
all 2232
imp 2233 80
subst 2234 128 0 928 928
mp 2200 2225 2235
subst 1600 17 1 2191 2236
mp 743 928 928
intro 2238
intro 2239
mp 762 928 2240
intro 2241
dne 2242
mp 741 2243 928
subst 573 113 1 2237 2244
mp 105 928 2245
intro 2246
mp 1851 2183 2247
intro 2248
dne 2249
intro 2250
mp 789 928 2251
= 1852 781
imp 2253 80
all 2254
imp 2255 80
imp 2256 80
all 2257
imp 2258 80
+ 113 780
= 779 2260
imp 2261 80
all 2262
imp 2263 80
imp 2264 80
all 2265
imp 2266 80
= 1916 1344
imp 2268 80
all 2269
imp 2270 80
imp 2271 80
all 2272
imp 2273 80
imp 1869 1923
imp 2274 2275
spec 2071 5 2072
spec 2276 17 2277
= 1991 1344
imp 2279 80
all 2280
imp 2281 80
imp 2282 80
all 2283
imp 2284 80
imp 1869 2285
spec 2110 5 2111
spec 2286 113 2287
mp 1907 2288 2026
mp 2267 2278 2289
refl 5
law 2291
subst 403 5 1 928 2292
subst 2132 1 5 2293 2136
mp 2259 2290 2294
intro 2295
mp 790 2252 2296
intro 2297
intro 2298
intro 2299
gen 2300
gen 2301
gen 2302
gen 2303
gen 2304
mp 800 1850 2305
intro 2306
* 0 17
+ 128 2308
= 2309 1
= 725 1
+ 17 0
add0 17
law 2313
= 725 114
spec 49 1 928
refl 726
law 2317
subst 2315 48 0 2316 2318
subst 2311 2312 17 2314 2319
subst 2310 726 17 2320 928
= 1 2309
+ 113 0
add0 113
law 2324
= 2309 129
spec 49 5 928
refl 725
law 2328
subst 2326 724 0 2327 2329
subst 2310 2323 113 2325 2330
subst 2322 725 113 2331 2329
subst 1600 725 17 2321 2332
mp 1570 928 2333
intro 2334
gen 2335
mp 729 928 2336
intro 2337
dne 2338
mp 37 928 2339
intro 2340
gen 2341
mp 732 928 2342
intro 2343
dne 2344
intro 2345
mp 734 928 2346
+ 128 724
= 2348 726
imp 2349 80
all 2350
imp 2351 80
imp 2352 80
all 2353
imp 2354 80
+ 17 724
= 2356 726
imp 2357 80
all 2358
imp 2359 80
imp 2360 80
all 2361
imp 2362 80
spec 722 0 928
spec 2363 5 2364
subst 2355 5 1 928 2365
intro 2366
mp 735 2347 2367
intro 2368
gen 2369
gen 2370
mp 740 2307 2371
intro 2372
+ 5 1533
+ 5 67
= 2374 2375
imp 2376 80
all 2377
imp 2378 80
spec 719 0 928
+ 1 1529
= 2381 2381
spec 2377 0 928
refl 2381
law 2384
mp 2382 2383 2385
intro 2386
mp 2379 2380 2387
intro 2388
gen 2389
gen 2390
mp 723 2373 2391
intro 2392
= 2044 1344
imp 2394 80
all 2395
imp 2396 80
imp 2397 80
all 2398
+ 259 1402
= 2054 2400
imp 2401 80
all 2402
imp 2403 80
imp 2404 80
all 2405
imp 2406 80
+ 1340 1944
+ 777 1946
= 2408 2409
imp 2410 80
all 2411
imp 2412 80
imp 2413 80
all 2414
imp 2415 80
* 1340 134
+ 903 2417
= 2418 2400
imp 2419 80
all 2420
imp 2421 80
spec 2414 136 928
* 903 136
+ 777 2424
* 903 25
+ 128 2426
= 2425 2427
spec 2420 25 928
= 2418 1
* 903 113
+ 777 2431
+ 2432 1341
* 1340 128
+ 903 2434
* 1340 17
+ 2435 2436
= 2437 1
* 903 17
+ 259 2439
+ 2440 1341
+ 777 1661
+ 2442 2436
= 2443 1
+ 2044 2439
+ 777 2436
+ 2446 1661
= 2447 1
+ 1344 2439
+ 1401 1661
= 2450 1
* 1 903
* 17 903
+ 2453 128
+ 2452 2454
* 1340 136
+ 259 2456
= 1 2457
= 2457 1
+ 2452 2453
+ 128 2460
* 5 1340
* 113 1340
+ 2462 2463
+ 259 2464
= 2465 1
+ 128 2453
+ 2452 2467
+ 259 2463
+ 2462 2469
+ 2462 1
= 2470 2471
+ 259 1
+ 1 259
= 2473 2474
spec 15 128 928
spec 2475 2453 2476
refl 2468
law 2478
subst 2472 2467 2454 2477 2479
+ 259 2471
+ 2462 2473
= 2481 2482
+ 777 8
+ 777 1
+ 5 2485
= 2484 2486
all 2487
spec 34 128 928
spec 2488 2452 2489
spec 2483 2453 2490
subst 2466 2468 2455 2480 2491
= 2457 2473
= 2456 1
* 903 42
* 1340 672
= 2496 1
+ 1343 2439
+ 1400 1661
= 2499 1
+ 2452 2439
+ 2462 1661
= 2502 2471
* 1 1340
= 1402 2504
spec 63 903 928
spec 2505 17 2506
refl 2501
law 2508
subst 2503 2439 2453 2507 2509
+ 1 1661
= 2499 2511
spec 2505 1 2506
refl 2498
law 2514
subst 2512 1343 2452 2513 2515
subst 2500 2501 2460 2510 2516
* 1340 8
+ 1400 1402
= 2518 2519
* 1656 8
+ 1944 1946
= 2521 2522
all 2523
spec 71 903 928
spec 2524 1 2525
spec 2520 17 2526
subst 2497 2498 2460 2517 2527
= 2456 1402
+ 1 113
= 114 2530
spec 15 17 928
spec 2531 1 2532
refl 2426
law 2534
subst 2529 25 42 2533 2535
subst 2494 2495 2460 2528 2536
refl 2427
law 2538
subst 2493 2426 2460 2537 2539
subst 2459 2461 2455 2492 2540
subst 2458 2427 2455 2541 2539
+ 2452 128
+ 2543 2453
+ 2462 259
+ 2545 2463
= 2546 1
+ 2545 1
= 2548 2482
* 17 1656
+ 2550 5
+ 2551 1
+ 2550 8
= 2552 2553
all 2554
spec 23 2452 928
spec 2555 128 2556
spec 2549 2453 2557
subst 2547 2468 2455 2480 2558
+ 2543 2439
+ 2545 1661
= 2561 2548
refl 2560
law 2563
subst 2562 2439 2453 2507 2564
= 2450 2511
= 1401 1
+ 128 2452
spec 2475 2452 2476
= 1401 2473
refl 1344
law 2571
subst 2570 1343 2452 2513 2572
subst 2567 2568 2543 2569 2573
refl 2449
law 2575
subst 2566 1344 2543 2574 2576
subst 2451 2560 2544 2565 2577
subst 2451 2544 2455 2559 2578
subst 2451 2455 2427 2542 2579
= 2447 2511
refl 2445
law 2582
subst 2581 2044 1344 928 2583
subst 2448 2449 2427 2580 2584
* 5 903
+ 2453 259
+ 2586 2587
= 1 2447
+ 2586 259
+ 2590 2453
* 17 1340
+ 2592 777
+ 2593 2463
= 2594 1
+ 259 2453
+ 2586 2596
+ 777 2463
+ 2592 2598
+ 2592 1
= 2599 2600
+ 1 777
= 2485 2602
spec 15 259 928
spec 2603 2453 2604
refl 2597
law 2606
subst 2601 2596 2587 2605 2607
+ 2593 1
+ 2592 2485
= 2609 2610
* 113 1656
+ 2612 5
+ 2613 1
+ 2612 8
= 2614 2615
all 2616
spec 23 2586 928
spec 2617 259 2618
spec 2611 2453 2619
subst 2595 2597 2588 2608 2620
+ 2590 2439
+ 2593 1661
= 2623 2609
refl 2622
law 2625
subst 2624 2439 2453 2507 2626
= 2446 1
+ 259 2586
spec 2603 2586 2604
= 2446 2485
spec 2505 5 2506
refl 2044
law 2633
subst 2631 1341 2586 2632 2634
subst 2628 2629 2590 2630 2635
subst 2581 2044 2590 2636 2583
subst 2448 2622 2591 2627 2637
subst 2448 2591 2588 2621 2638
subst 2589 2445 2588 2639 2583
+ 2587 2586
+ 2463 777
+ 2642 2592
= 2643 1
+ 2453 2590
+ 2463 2600
+ 2463 1
+ 2592 2647
= 2646 2648
* 128 1656
+ 2650 8
+ 2650 1
+ 5 2652
= 2651 2653
all 2654
spec 34 2453 928
spec 2655 2586 2656
spec 2649 259 2657
+ 2453 2629
+ 777 2592
+ 2463 2660
= 2661 2647
refl 2659
law 2663
subst 2662 2629 2590 2630 2664
+ 2642 1
+ 2463 2485
= 2666 2667
+ 2650 5
+ 2669 1
= 2670 2651
all 2671
spec 23 2453 928
spec 2672 259 2673
spec 2668 2586 2674
subst 2644 2659 2645 2665 2675
subst 2644 2645 2588 2658 2676
+ 2587 1341
+ 2642 2436
= 2679 2666
refl 2678
law 2681
subst 2680 1341 2586 2632 2682
+ 1 2436
= 2443 2684
= 2442 1
= 2442 2485
refl 2440
law 2688
subst 2687 2439 2453 2507 2689
subst 2686 2596 2587 2605 2690
refl 2441
law 2692
subst 2685 2440 2587 2691 2693
subst 2444 2678 2641 2683 2694
subst 2444 2641 2588 2677 2695
subst 2444 2588 2445 2640 2696
subst 2444 2445 2427 2585 2697
= 2437 2684
refl 2433
law 2700
subst 2699 2432 2440 928 2701
subst 2438 2441 2427 2698 2702
* 113 903
+ 2704 777
+ 2586 2705
= 1 2437
+ 2705 2586
* 128 1340
+ 2709 903
+ 2710 2592
= 2711 1
+ 2586 777
+ 2704 2713
+ 2709 2600
+ 2709 1
+ 2592 2716
= 2715 2717
* 259 1656
+ 2719 8
+ 2719 1
+ 5 2721
= 2720 2722
all 2723
spec 34 2704 928
spec 2724 2586 2725
spec 2718 777 2726
+ 777 2586
+ 2704 2728
+ 903 2592
+ 2709 2730
= 2731 2716
+ 903 1
+ 1 903
= 2733 2734
spec 15 777 928
spec 2735 2586 2736
refl 2729
law 2738
subst 2732 2728 2713 2737 2739
+ 2710 1
+ 2709 2733
= 2741 2742
+ 2719 5
+ 2744 1
= 2745 2720
all 2746
spec 23 2704 928
spec 2747 777 2748
spec 2743 2586 2749
subst 2712 2729 2714 2740 2750
subst 2712 2714 2706 2727 2751
+ 2705 1341
+ 2710 2436
= 2754 2741
refl 2753
law 2756
subst 2755 1341 2586 2632 2757
= 2435 1
+ 777 2704
spec 2735 2704 2736
= 2435 2733
spec 2505 113 2506
refl 2432
law 2764
subst 2762 2431 2704 2763 2765
subst 2759 2760 2705 2761 2766
subst 2699 2432 2705 2767 2701
subst 2438 2753 2708 2758 2768
subst 2438 2708 2706 2752 2769
subst 2707 2433 2706 2770 2701
+ 2586 2704
+ 777 2772
+ 2592 2709
+ 903 2774
= 2775 1
+ 2586 2760
+ 903 2709
+ 2592 2778
= 2779 2600
refl 2777
law 2781
subst 2780 2760 2705 2761 2782
+ 903 2600
+ 2592 2733
= 2784 2785
+ 1340 8
+ 1340 1
+ 5 2788
= 2787 2789
all 2790
spec 34 777 928
spec 2791 2586 2792
spec 2786 2704 2793
subst 2776 2777 2706 2783 2794
= 2418 2733
= 2417 1
* 903 672
* 1340 610
= 2799 1
+ 1341 2431
+ 2436 2434
= 2802 1
+ 2586 2431
+ 2592 2434
= 2805 2600
refl 2804
law 2807
subst 2806 2431 2704 2763 2808
+ 1 2434
= 2802 2810
refl 2801
law 2812
subst 2811 1341 2586 2632 2813
subst 2803 2804 2772 2809 2814
* 1340 25
+ 2436 1402
= 2816 2817
spec 2524 5 2525
spec 2818 113 2819
subst 2800 2801 2772 2815 2820
= 2417 1402
+ 1 128
= 129 2823
spec 15 113 928
spec 2824 5 2825
refl 2424
law 2827
subst 2822 136 672 2826 2828
subst 2797 2798 2772 2821 2829
refl 2425
law 2831
subst 2796 2424 2772 2830 2832
subst 2430 2773 2706 2795 2833
subst 2430 2706 2433 2771 2834
subst 2430 2433 2427 2703 2835
mp 2428 2429 2836
intro 2837
mp 2422 2423 2838
intro 2839
mp 2416 928 2840
intro 2841
gen 2842
mp 2396 928 2843
intro 2844
dne 2845
mp 2407 928 2846
intro 2847
gen 2848
mp 2399 928 2849
intro 2850
dne 2851
mp 2274 928 2852
intro 2853
gen 2854
mp 627 928 2855
intro 2856
dne 2857
mp 2267 928 2858
intro 2859
gen 2860
mp 630 928 2861
intro 2862
dne 2863
intro 2864
intro 2865
gen 2866
gen 2867
gen 2868
gen 2869
mp 713 2393 2870
intro 2871
= 8 113
imp 2873 80
all 2874
imp 2875 80
imp 2876 573
imp 122 2877
spec 215 5 928
spec 2878 1 2879
+ 5 128
= 552 2881
imp 2882 80
all 2883
imp 2884 80
imp 2885 122
imp 707 2886
+ 5 259
= 170 2888
imp 2889 80
all 2890
imp 2891 80
imp 2892 109
imp 1860 2893
all 2894
spec 680 17 928
spec 2895 5 2896
spec 2887 1 2897
mp 480 2898 928
= 114 672
imp 2900 80
all 2901
imp 2902 80
= 129 5
imp 2904 80
all 2905
imp 2906 80
= 552 5
imp 2908 80
all 2909
imp 2910 80
imp 2907 2911
imp 1229 2912
= 531 17
imp 2914 80
all 2915
imp 2916 80
= 531 5
imp 2918 80
all 2919
imp 2920 80
imp 109 2921
imp 2917 2922
all 2923
spec 126 6 928
spec 2924 17 2925
spec 2913 42 2926
mp 685 2927 928
= 25 42
spec 2901 1 928
mp 2929 2930 2533
intro 2931
mp 2903 2928 2932
mp 676 2899 2933
mp 109 2880 2934
= 7 613
imp 2936 80
all 2937
imp 2938 80
= 170 2881
imp 2940 80
all 2941
imp 2942 80
imp 2943 109
imp 700 2944
spec 2895 1 2896
spec 2945 5 2946
+ 128 614
= 1124 2948
imp 2949 80
all 2950
imp 2951 80
imp 2952 80
all 2953
imp 2954 80
imp 707 2955
= 2076 2260
imp 2957 80
all 2958
imp 2959 80
imp 2960 80
all 2961
imp 2962 80
imp 1860 2963
all 2964
spec 492 17 928
spec 2965 5 2966
spec 2956 1 2967
mp 480 2968 928
mp 489 2947 2969
= 114 613
imp 2971 80
all 2972
imp 2973 80
imp 2907 187
imp 1501 2975
+ 5 17
= 552 17
imp 2978 80
all 2979
imp 2980 80
imp 109 2911
imp 2981 2982
all 2983
spec 126 194 928
spec 2984 17 2985
spec 2976 2977 2986
mp 362 2987 928
= 18 2977
spec 2972 5 928
spec 2531 5 2532
mp 2989 2990 2991
intro 2992
mp 2974 2988 2993
mp 2939 2970 2994
mp 205 2935 2995
intro 2996
intro 2997
intro 2998
gen 2999
gen 3000
gen 3001
mp 691 2872 3002
intro 3003
= 170 17
imp 3005 80
all 3006
imp 3007 80
spec 182 5 928
+ 672 1
= 3010 17
imp 3011 80
all 3012
imp 3013 80
= 552 610
imp 3015 80
all 3016
imp 3017 80
+ 610 1
= 3019 5
imp 3020 80
all 3021
imp 3022 80
imp 3023 2911
imp 3018 3024
spec 2924 42 2925
spec 3025 5 3026
mp 676 3027 928
imp 187 3023
imp 700 3029
+ 17 259
+ 3031 1
= 3032 5
imp 3033 80
all 3034
imp 3035 80
imp 187 3036
imp 1860 3037
all 3038
spec 670 17 928
spec 3039 1 3040
spec 3030 5 3041
mp 489 3042 2969
imp 122 80
imp 3044 362
spec 528 5 928
spec 3045 1 3046
mp 201 3047 928
mp 412 3043 3048
mp 3014 3028 3049
mp 3008 3009 3050
intro 3051
dne 3052
intro 3053
intro 3054
gen 3055
gen 3056
gen 3057
mp 681 3004 3058
intro 3059
= 25 169
imp 3061 80
all 3062
imp 3063 80
= 114 340
imp 3065 80
all 3066
imp 3067 80
imp 2911 122
imp 3068 3069
= 129 17
imp 3071 80
all 3072
imp 3073 80
imp 109 2907
imp 3074 3075
all 3076
spec 126 5 928
spec 3077 6 3078
spec 3070 1 3079
spec 103 5 928
mp 3064 3080 3081
mp 187 3082 928
+ 113 128
+ 3084 1
= 3085 17
imp 3086 80
all 3087
imp 3088 80
= 160 17
imp 3090 80
all 3091
imp 3092 80
= 3085 136
imp 3094 80
all 3095
imp 3096 80
+ 128 259
+ 3098 1
= 3099 134
imp 3100 80
all 3101
imp 3102 80
= 135 5
imp 3104 80
all 3105
imp 3106 80
= 3099 5
imp 3108 80
all 3109
imp 3110 80
imp 3107 3111
imp 3103 3112
+ 259 777
+ 3114 1
= 3115 17
imp 3116 80
all 3117
imp 3118 80
= 3115 5
imp 3120 80
all 3121
imp 3122 80
imp 109 3123
imp 3119 3124
all 3125
spec 126 613 928
spec 3126 25 3127
spec 3113 5 3128
= 114 113
imp 3130 80
all 3131
imp 3132 80
= 129 128
imp 3134 80
all 3135
imp 3136 80
= 2473 5
imp 3138 80
all 3139
imp 3140 80
+ 128 5
= 3099 3142
imp 3143 80
all 3144
imp 3145 80
imp 3141 3146
imp 3137 3147
= 2473 259
imp 3149 80
all 3150
imp 3151 80
+ 259 17
+ 3153 1
+ 259 5
= 3154 3155
imp 3156 80
all 3157
imp 3158 80
imp 109 3159
imp 3152 3160
all 3161
= 2485 113
imp 3163 80
all 3164
imp 3165 80
+ 777 17
+ 3167 1
= 3168 136
imp 3169 80
all 3170
imp 3171 80
imp 109 3172
imp 3166 3173
all 3174
all 3175
spec 145 17 928
spec 3176 17 3177
spec 3162 113 3178
spec 3148 1 3179
spec 93 17 928
mp 3133 3180 3181
= 614 5
imp 3183 80
all 3184
imp 3185 80
imp 193 3141
imp 3186 3187
spec 235 113 928
spec 3188 1 3189
+ 134 614
= 623 3191
imp 3192 80
all 3193
imp 3194 80
imp 3195 80
all 3196
imp 3197 80
imp 3198 1441
imp 1441 3198
imp 3200 80
imp 3199 3201
+ 3153 780
= 779 3203
imp 3204 80
all 3205
imp 3206 80
imp 3207 80
all 3208
imp 3209 80
imp 3210 3186
imp 3186 3210
imp 3212 80
imp 3211 3213
imp 3214 80
+ 645 1343
= 2084 3216
imp 3217 80
all 3218
imp 3219 80
imp 3220 80
all 3221
imp 3222 80
= 780 5
imp 3224 80
all 3225
imp 3226 80
imp 3223 3227
imp 3227 3223
imp 3229 80
imp 3228 3230
imp 3231 80
all 3232
spec 660 113 928
spec 3233 17 3234
spec 3215 1 3235
mp 3199 928 928
intro 3237
intro 3238
mp 3202 3236 3239
intro 3240
dne 3241
= 1 136
refl 25
law 3244
subst 3243 25 5 928 3245
subst 1899 5 25 3246 928
mp 3198 3242 3247
mp 1441 3190 3248
mp 193 3249 928
mp 2907 3182 3250
mp 3097 3129 3251
= 136 1
imp 3253 3107
spec 111 25 928
spec 3254 5 3255
mp 106 3256 928
mp 3093 3252 3257
intro 3258
= 113 1
imp 3260 80
imp 2921 3261
spec 190 17 928
spec 3262 5 3263
mp 2981 3264 928
= 2323 1
= 2323 114
subst 843 1 0 928 1828
refl 2312
law 3269
subst 3267 0 1 3268 3270
subst 3266 25 5 928 3271
= 1 2323
subst 3273 2312 17 2314 3270
subst 3260 2312 5 3272 3274
mp 37 3265 3275
intro 3276
mp 193 3259 3277
mp 3089 928 3278
intro 3279
gen 3280
mp 108 3083 3281
intro 3282
dne 3283
intro 3284
intro 3285
gen 3286
gen 3287
gen 3288
mp 671 3060 3289
intro 3290
imp 1448 1441
spec 468 17 928
spec 3292 1 3293
+ 645 470
+ 2323 472
= 3295 3296
imp 3297 80
all 3298
imp 3299 80
imp 3300 80
all 3301
imp 3302 80
+ 613 611
+ 2312 614
= 3304 3305
imp 3306 80
all 3307
imp 3308 80
imp 3309 80
all 3310
imp 3311 80
= 692 1243
imp 3313 80
all 3314
imp 3315 80
imp 3316 80
all 3317
imp 3318 80
imp 3312 3319
+ 610 778
+ 613 780
= 3321 3322
imp 3323 80
all 3324
imp 3325 80
imp 3326 80
all 3327
imp 3328 80
= 2028 2260
imp 3330 80
all 3331
imp 3332 80
imp 3333 80
all 3334
imp 3335 80
imp 3329 3336
all 3337
+ 610 1341
+ 613 1343
= 3339 3340
imp 3341 80
all 3342
imp 3343 80
imp 3344 80
all 3345
imp 3346 80
= 1861 2092
imp 3348 80
all 3349
imp 3350 80
imp 3351 80
all 3352
imp 3353 80
imp 3347 3354
all 3355
all 3356
spec 635 17 928
spec 3357 1 3358
spec 3338 0 3359
spec 3320 5 3360
+ 128 113
+ 3362 611
= 3363 693
imp 3364 80
all 3365
imp 3366 80
imp 3367 80
all 3368
imp 3369 80
+ 5 0
= 1 2312
add0 5
law 3373
refl 3371
law 3375
subst 3372 3371 5 3374 3376
refl 8
law 3378
spec 2956 8 2967
mp 653 3380 928
subst 2955 8 8 3379 3381
subst 3370 5 3371 3377 3382
mp 3303 3361 3383
mp 1112 3294 3384
intro 3385
mp 654 928 3386
= 3295 482
imp 3388 80
all 3389
imp 3390 80
imp 3391 80
all 3392
imp 3393 80
+ 3362 614
= 1124 3395
imp 3396 80
all 3397
imp 3398 80
imp 3399 80
all 3400
imp 3401 80
imp 3370 3402
spec 2965 8 2966
spec 3403 5 3404
+ 128 0
+ 3406 614
= 1124 3407
imp 3408 80
all 3409
imp 3410 80
imp 3411 80
all 3412
imp 3413 80
imp 3319 3312
imp 3336 3329
all 3416
imp 3354 3347
all 3418
all 3419
spec 640 17 928
spec 3420 1 3421
spec 3417 0 3422
spec 3415 5 3423
spec 1449 1 1450
mp 447 3425 928
mp 1112 3424 3426
subst 3414 8 8 3379 3427
subst 3370 3371 5 3374 3428
mp 3394 3405 3429
intro 3430
mp 655 3387 3431
intro 3432
gen 3433
gen 3434
gen 3435
mp 661 3291 3436
intro 3437
= 471 1105
imp 3439 80
all 3440
imp 3441 80
imp 3442 80
all 3443
imp 3444 80
* 113 0
+ 17 3446
= 3447 459
imp 3448 80
all 3449
imp 3450 80
spec 3443 0 928
+ 0 67
= 2374 3453
spec 3449 1 928
= 3447 1
= 149 1
* 1 17
+ 0 149
= 1 3459
= 3459 1
+ 0 3458
spec 3 3458 928
= 3459 2
* 1 113
= 384 3465
spec 63 17 928
spec 3466 1 3467
refl 3453
law 3469
subst 3464 67 3458 3468 3470
subst 3461 3462 3458 3463 3471
subst 3460 3453 3458 3472 3470
subst 3457 3458 3453 3473 3468
= 1 149
refl 67
law 3476
subst 3475 67 5 928 3477
subst 573 67 3453 3474 3478
= 3447 25
mul0 17
law 3481
refl 2374
law 3483
subst 3480 1533 0 3482 3484
subst 3456 3371 5 3374 3485
subst 3456 5 3453 3479 3486
mp 3454 3455 3487
intro 3488
mp 3451 3452 3489
intro 3490
mp 3445 928 3491
intro 3492
gen 3493
mp 231 928 3494
intro 3495
dne 3496
intro 3497
gen 3498
gen 3499
mp 644 3438 3500
intro 3501
+ 113 259
+ 3503 778
+ 3084 780
= 3504 3505
imp 3506 80
all 3507
imp 3508 80
imp 3509 80
all 3510
imp 3511 80
+ 128 777
+ 3513 1341
+ 3098 1343
= 3514 3515
imp 3516 80
all 3517
imp 3518 80
imp 3519 80
all 3520
imp 3521 80
* 777 17
+ 3503 3523
= 3524 3505
imp 3525 80
all 3526
imp 3527 80
spec 3520 5 928
spec 3526 1 928
= 3524 1
+ 17 623
+ 259 3523
+ 113 3533
= 3534 1
+ 17 624
+ 113 2028
= 3537 1
* 1 259
+ 3539 613
+ 3084 778
= 1 3541
= 3541 1
+ 613 3539
* 5 777
+ 3084 3545
= 3546 1
+ 3539 113
+ 17 3548
+ 3545 1
+ 113 3550
+ 3545 114
= 3551 3552
+ 128 8
+ 5 129
= 3554 3555
all 3556
spec 34 17 928
spec 3557 3539 3558
spec 3553 113 3559
+ 113 3539
+ 17 3561
+ 128 3545
+ 113 3563
= 3564 114
spec 2824 3539 2825
refl 3562
law 3567
subst 3565 3561 3548 3566 3568
+ 113 129
= 3085 3570
+ 3142 1
= 3572 3554
all 3573
spec 23 17 928
spec 3574 113 3575
spec 3571 3539 3576
subst 3547 3562 3549 3569 3577
subst 3547 3549 3540 3560 3578
= 3541 3085
* 1 777
= 780 3581
spec 63 259 928
spec 3582 1 3583
refl 615
law 3585
subst 3580 614 3539 3584 3586
subst 3543 3544 3540 3579 3587
subst 3542 615 3540 3588 3586
= 3537 114
= 2028 1
= 2028 129
refl 624
law 3593
subst 3592 614 3539 3584 3594
subst 3591 3561 3548 3566 3595
refl 3536
law 3597
subst 3590 624 3548 3596 3598
subst 3538 3549 3540 3560 3599
subst 3538 3540 615 3589 3600
= 3534 114
refl 3532
law 3603
subst 3602 623 624 928 3604
subst 3535 3536 615 3601 3605
* 5 259
+ 3607 610
= 1 3534
+ 3607 128
+ 17 3610
* 17 777
+ 3612 1
+ 113 3613
+ 3612 114
= 3614 3615
spec 3557 3607 3558
spec 3616 128 3617
= 3533 1
+ 128 3607
spec 2475 3607 2476
= 3533 2473
spec 3582 5 3583
refl 623
law 3624
subst 3622 611 3607 3623 3625
subst 3619 3620 3610 3621 3626
subst 3602 623 3610 3627 3604
subst 3535 3611 3608 3618 3628
subst 3609 3532 3608 3629 3604
+ 610 3607
+ 3503 3612
= 3632 1
+ 17 3620
+ 259 3612
+ 113 3635
= 3636 114
refl 3634
law 3638
subst 3637 3620 3610 3621 3639
+ 3503 1
+ 113 2473
= 3641 3642
spec 3574 128 3575
spec 3643 3607 3644
subst 3633 3634 3611 3640 3645
subst 3633 3611 3608 3618 3646
= 3524 3641
refl 612
law 3649
subst 3648 611 3607 3623 3650
subst 3531 3631 3608 3647 3651
subst 3531 3608 3532 3630 3652
subst 3531 3532 615 3606 3653
mp 616 3530 3654
intro 3655
mp 3528 3529 3656
intro 3657
mp 3522 928 3658
intro 3659
gen 3660
mp 627 928 3661
intro 3662
dne 3663
mp 3512 928 3664
intro 3665
gen 3666
mp 630 928 3667
intro 3668
dne 3669
intro 3670
gen 3671
gen 3672
gen 3673
gen 3674
mp 641 3502 3675
intro 3676
= 3533 781
imp 3678 80
all 3679
imp 3680 80
spec 2041 5 928
spec 3679 1 928
= 3532 3536
+ 1 3533
+ 1 2028
= 3685 3686
= 3533 2028
imp 3687 3688
+ 1 2432
= 3690 13
= 2432 5
imp 3691 3692
all 3693
spec 46 623 928
spec 3694 624 3695
spec 3689 17 3696
= 1 3537
subst 3698 3536 3540 3600 3598
subst 3543 3540 3536 3699 3588
subst 3531 615 3536 3700 928
= 1 3524
subst 3702 612 3608 3652 3650
subst 3535 3608 612 3703 3629
subst 3535 612 3536 3701 3704
mp 3684 3697 3705
mp 625 3683 3706
intro 3707
mp 3681 3682 3708
intro 3709
mp 2043 928 3710
intro 3711
gen 3712
mp 618 928 3713
intro 3714
dne 3715
mp 788 928 3716
intro 3717
gen 3718
mp 621 928 3719
intro 3720
dne 3721
intro 3722
gen 3723
gen 3724
gen 3725
gen 3726
mp 636 3677 3727
intro 3728
+ 149 1
= 3730 128
imp 3731 80
imp 498 3732
imp 3733 80
imp 3734 80
all 3735
imp 3736 80
imp 383 3737
imp 3738 80
imp 1178 3739
imp 3740 80
imp 3741 80
all 3742
= 363 259
imp 3744 80
imp 362 3745
imp 3746 80
imp 3747 80
all 3748
imp 3749 80
imp 408 3750
imp 3751 80
imp 517 3752
imp 3753 80
imp 3754 80
all 3755
imp 3756 80
spec 525 17 928
spec 3757 5 3758
= 471 1137
imp 3760 80
all 3761
imp 3762 80
imp 3763 80
all 3764
imp 3765 80
spec 3764 1 928
+ 113 1533
= 2375 3768
spec 600 0 928
= 458 1
+ 149 17
= 3772 1
+ 128 3446
= 1 3774
= 3774 1
= 3774 129
refl 3768
law 3778
subst 3777 1533 0 3482 3779
subst 3776 2323 113 2325 3780
subst 3775 3768 113 3781 3779
= 148 259
imp 3783 80
imp 566 3784
imp 3785 80
imp 3786 80
all 3787
imp 3788 80
imp 995 3789
imp 3790 80
imp 1497 3791
imp 3792 80
imp 990 1146
= 996 259
imp 3795 80
all 3796
imp 3797 80
imp 3798 80
imp 498 3799
imp 3800 80
imp 995 3801
imp 3802 80
imp 3794 3803
imp 3804 80
imp 3805 3731
imp 3793 3806
imp 741 402
+ 1589 1
= 3809 777
imp 3810 80
imp 1327 3811
imp 3812 80
imp 3813 80
all 3814
imp 3815 80
imp 747 3816
imp 3817 80
imp 3808 3818
imp 3819 80
imp 741 2000
= 765 777
imp 3822 80
all 3823
imp 3824 80
imp 3825 80
imp 566 3826
imp 3827 80
imp 747 3828
imp 3829 80
imp 3821 3830
imp 3831 80
imp 3832 568
imp 3820 3833
all 3834
= 500 903
imp 3836 80
imp 498 3837
imp 3838 80
imp 3839 80
all 3840
imp 3841 80
imp 383 3842
imp 3843 80
imp 494 3844
imp 3845 80
= 1 777
imp 377 3847
= 385 903
imp 3849 80
all 3850
imp 3851 80
imp 3852 80
imp 362 3853
imp 3854 80
imp 383 3855
imp 3856 80
imp 3848 3857
imp 3858 80
= 363 777
imp 3859 3860
imp 3846 3861
all 3862
all 3863
spec 596 113 928
spec 3864 17 3865
spec 3835 1 3866
spec 3807 5 3867
mp 3741 3868 928
mp 813 3869 928
subst 3773 113 3768 3782 3870
+ 3458 5
= 1 3772
= 3772 42
refl 413
law 3875
subst 3874 67 3458 3468 3876
subst 3873 413 3872 3877 3876
+ 5 3458
spec 15 5 928
spec 2929 3458 3880
= 458 25
refl 2375
law 3883
subst 3882 67 3458 3468 3884
subst 3771 3879 3872 3881 3885
subst 3771 3872 413 3878 3886
subst 3771 413 3768 3871 3887
mp 3769 3770 3888
intro 3889
mp 602 3767 3890
intro 3891
mp 3766 928 3892
intro 3893
gen 3894
mp 3743 3759 3895
intro 3896
dne 3897
intro 3898
gen 3899
gen 3900
gen 3901
mp 609 3729 3902
intro 3903
imp 990 377
+ 557 1
= 3906 259
imp 3907 80
imp 566 3908
imp 3909 80
imp 3910 80
all 3911
imp 3912 80
imp 995 3913
imp 3914 80
imp 3905 3915
imp 3916 80
imp 3805 504
imp 3917 3918
imp 995 3919
imp 3832 571
imp 3820 3921
imp 747 3922
all 3923
imp 3860 80
imp 362 3925
imp 3926 80
imp 3859 3927
imp 3846 3928
imp 383 3929
all 3930
all 3931
spec 590 113 928
spec 3932 17 3933
spec 3924 5 3934
spec 3920 1 3935
mp 383 3936 1815
mp 511 3937 928
mp 396 3938 928
mp 364 928 928
intro 3940
intro 3941
mp 366 3939 3942
intro 3943
dne 3944
mp 364 928 3945
intro 3946
+ 499 5
= 3948 1
spec 3 1 928
= 3948 13
= 499 1
= 499 3458
refl 66
law 3954
subst 3953 17 0 928 3955
subst 3952 724 0 2327 3956
refl 363
law 3958
subst 3951 66 0 3957 3959
subst 3949 2 1 3950 3960
subst 3949 1 113 1826 3961
mp 364 928 3962
intro 3963
mp 1560 3947 3964
intro 3965
dne 3966
intro 3967
intro 3968
gen 3969
gen 3970
gen 3971
gen 3972
mp 597 3904 3973
intro 3974
mp 508 928 928
intro 3976
intro 3977
mp 510 928 3978
intro 3979
dne 3980
mp 383 3981 928
= 3948 128
imp 3983 80
imp 1501 3984
imp 3985 80
* 259 128
+ 3987 1
= 3988 777
imp 3989 80
imp 1327 3990
imp 3991 80
= 5 17
imp 3993 80
imp 3260 3994
+ 557 5
= 3996 259
imp 3997 80
imp 751 3998
imp 3999 80
+ 3987 17
= 4001 777
imp 4002 80
imp 1873 4003
imp 4004 80
imp 1599 1651
imp 4005 4006
= 531 903
imp 4008 80
all 4009
imp 4010 80
* 777 259
+ 4012 113
= 4013 903
imp 4014 80
imp 4011 4015
imp 4016 80
= 259 5
imp 4018 3261
imp 4019 80
imp 1622 4020
imp 4017 4021
all 4022
* 903 777
+ 4024 17
= 4025 1340
imp 4026 80
imp 1633 4027
imp 4028 80
= 777 5
imp 4030 574
imp 4031 80
imp 1648 4032
imp 4029 4033
all 4034
all 4035
spec 1680 113 1697
spec 4036 5 4037
spec 4023 1 4038
spec 4007 17 4039
mp 4000 4040 928
mp 1572 4041 928
mp 3993 928 928
intro 4043
intro 4044
mp 3995 4042 4045
intro 4046
dne 4047
subst 3992 5 17 4048 928
intro 4049
mp 1572 4050 1713
mp 562 928 4051
intro 4052
gen 4053
mp 1565 928 4054
intro 4055
dne 4056
intro 4057
mp 1566 4058 1727
intro 4059
mp 1501 4060 1735
intro 4061
mp 995 1748 928
mp 1569 4062 4063
intro 4064
mp 501 928 928
intro 4066
intro 4067
mp 503 928 4068
intro 4069
dne 4070
mp 501 4065 4071
intro 4072
mp 498 928 928
intro 4074
intro 4075
mp 503 928 4076
intro 4077
dne 4078
mp 498 4073 4079
intro 4080
mp 504 4081 928
mp 3986 928 4082
intro 4083
gen 4084
mp 506 3982 4085
intro 4086
dne 4087
intro 4088
intro 4089
intro 4090
gen 4091
gen 4092
gen 4093
gen 4094
mp 591 3975 4095
intro 4096
= 259 194
imp 4098 80
all 4099
spec 333 128 928
= 217 340
imp 4102 80
all 4103
imp 4104 80
= 217 530
imp 4106 80
all 4107
imp 4108 80
imp 2921 221
imp 4109 4110
imp 109 221
imp 408 4112
all 4113
spec 126 51 928
spec 4114 169 4115
spec 4111 128 4116
imp 98 338
spec 176 0 928
spec 4118 17 4119
mp 1808 4120 1810
mp 4105 4117 4121
intro 1711
intro 4123
mp 561 928 4124
intro 4125
dne 4126
mp 556 4122 4127
mp 747 4101 4128
= 128 17
imp 572 80
imp 4130 4131
imp 4132 80
= 531 6
imp 4134 80
all 4135
imp 4136 80
* 194 128
+ 4138 113
= 4139 777
imp 4140 80
imp 4137 4141
imp 4142 80
* 194 17
+ 4144 5
= 4145 777
imp 4146 80
imp 174 4147
imp 4148 80
= 114 259
imp 4150 80
all 4151
imp 4152 80
= 2473 113
imp 4154 80
all 4155
imp 4156 80
= 2485 5
imp 4158 80
all 4159
imp 4160 80
= 8 777
imp 4162 80
all 4163
imp 4164 80
imp 4165 1623
imp 4161 4166
spec 215 128 928
spec 4167 17 4168
= 552 169
imp 4170 80
all 4171
imp 4172 80
* 6 113
+ 4174 17
= 4175 903
+ 55 128
= 4177 903
= 8 128
imp 4179 80
all 4180
imp 4181 80
imp 4178 4182
imp 4176 4183
imp 4173 4184
= 531 340
imp 4186 80
all 4187
imp 4188 80
* 169 5
+ 4190 113
= 4191 1340
* 169 1
+ 4193 259
= 4194 1340
imp 4195 205
imp 4192 4196
imp 4189 4197
all 4198
= 1584 530
imp 4200 80
all 4201
imp 4202 80
* 340 5
+ 4204 128
= 4205 1656
+ 345 17
= 4207 1656
imp 4208 205
imp 4206 4209
imp 4203 4210
all 4211
all 4212
= 538 1681
= 541 1681
imp 4215 205
imp 4214 4216
imp 536 4217
all 4218
all 4219
all 4220
v n11
= 538 4222
= 541 4222
imp 4224 205
imp 4223 4225
imp 536 4226
all 4227
all 4228
all 4229
all 4230
spec 550 777 928
spec 4231 1 4232
spec 4221 5 4233
spec 4213 113 4234
spec 4199 17 4235
spec 4185 128 4236
mp 174 4237 928
mp 4146 4238 928
mp 4140 4239 928
mp 4157 4169 4240
= 1584 169
imp 4242 80
all 4243
imp 4244 80
* 6 259
+ 4246 128
= 4247 903
+ 55 17
= 4249 903
imp 4250 4165
imp 4248 4251
imp 4245 4252
= 1607 340
imp 4254 80
all 4255
imp 4256 80
+ 4190 259
= 4258 1340
+ 4193 113
= 4260 1340
imp 4261 205
imp 4259 4262
imp 4257 4263
all 4264
s 903
+ 4266 1
= 4267 530
imp 4268 80
all 4269
imp 4270 80
+ 4204 777
= 4272 1656
imp 4273 4209
imp 4271 4274
all 4275
all 4276
spec 4221 113 4233
spec 4277 5 4278
spec 4265 128 4279
spec 4253 17 4280
mp 4137 4281 928
mp 4140 4282 928
mp 4146 4283 928
mp 4153 4241 4284
mp 4130 928 4285
+ 4138 5
= 4139 4287
= 2823 42
imp 4289 4130
= 2474 13
imp 4291 4018
all 4292
spec 46 113 928
spec 4293 5 4294
spec 4290 4138 4295
= 4247 1
= 903 1
= 4175 4249
refl 128
law 4300
subst 2000 128 17 4285 4301
refl 4145
law 4303
subst 4299 17 128 4302 4304
= 1 4175
subst 4306 4145 777 928 4304
subst 4298 4145 4287 4305 4307
subst 4297 777 4287 4308 928
mp 4288 4296 4309
mp 572 4286 4310
intro 4311
intro 4312
mp 4146 928 928
intro 4314
intro 4315
mp 4148 928 4316
intro 4317
dne 4318
mp 4146 4313 4319
intro 4320
mp 174 928 928
intro 4322
intro 4323
mp 4148 928 4324
intro 4325
dne 4326
mp 174 4321 4327
intro 4328
+ 3465 17
= 4330 903
imp 4331 80
imp 2911 4332
imp 4333 80
subst 4334 259 194 928 928
mp 4149 4329 4335
intro 4336
mp 4140 928 928
intro 4338
intro 4339
mp 4142 928 4340
intro 4341
dne 4342
mp 4140 4337 4343
intro 4344
mp 4137 928 928
intro 4346
intro 4347
mp 4142 928 4348
intro 4349
dne 4350
mp 4137 4345 4351
intro 4352
= 1584 5
imp 4354 80
all 4355
imp 4356 80
+ 3539 128
= 4358 903
imp 4359 80
imp 4357 4360
imp 4361 80
subst 4362 259 194 928 928
mp 4143 4353 4363
mp 4133 928 4364
intro 4365
gen 4366
mp 4100 4129 4367
intro 4368
dne 4369
intro 4370
intro 4371
gen 4372
gen 4373
gen 4374
gen 4375
gen 4376
gen 4377
mp 584 4097 4378
intro 4379
* 532 17
+ 4381 128
s 4382
+ 4383 1
= 4384 4382
imp 4385 80
all 4386
imp 4387 80
spec 182 538 928
* 532 5
+ 4390 113
+ 4391 1
= 4392 4382
imp 4393 80
all 4394
imp 4395 80
= 4384 4391
imp 4397 80
all 4398
imp 4399 80
* 1606 113
+ 4401 259
s 4402
+ 4403 1
* 1606 17
+ 4405 128
= 4404 4406
imp 4407 80
all 4408
imp 4409 80
+ 4406 1
= 4411 5
imp 4412 80
all 4413
imp 4414 80
= 4404 5
imp 4416 80
all 4417
imp 4418 80
imp 4415 4419
imp 4410 4420
* 4266 128
+ 4422 777
s 4423
+ 4424 1
= 4425 17
imp 4426 80
all 4427
imp 4428 80
= 4425 5
imp 4430 80
all 4431
imp 4432 80
imp 109 4433
imp 4429 4434
all 4435
s 538
spec 126 4437 928
spec 4436 541 4438
spec 4421 538 4439
+ 4381 532
+ 4441 1
= 4442 4391
imp 4443 80
all 4444
imp 4445 80
= 4384 4441
imp 4447 80
all 4448
imp 4449 80
+ 4401 1606
= 4404 4451
imp 4452 80
all 4453
imp 4454 80
+ 4451 1
= 4456 5
imp 4457 80
all 4458
imp 4459 80
imp 4460 4419
imp 4455 4461
+ 537 530
spec 4436 4463 4438
spec 4462 541 4464
+ 4381 530
+ 4466 1
= 4467 4441
imp 4468 80
all 4469
imp 4470 80
= 4384 4466
imp 4472 80
all 4473
imp 4474 80
+ 4401 532
= 4404 4476
imp 4477 80
all 4478
imp 4479 80
+ 4476 1
= 4481 5
imp 4482 80
all 4483
imp 4484 80
imp 4485 4419
imp 4480 4486
+ 537 340
spec 4436 4488 4438
spec 4487 4463 4489
= 4437 4488
= 4383 1
imp 4492 4419
spec 111 4437 928
spec 4493 4488 4494
= 1 4466
addS 537 113
law 4497
refl 4488
law 4499
subst 4496 4488 4437 4498 4500
mp 4491 4495 4501
mp 4475 4490 4502
+ 4381 1
= 4504 4381
imp 4505 80
all 4506
imp 4507 80
+ 4401 1
= 4509 4401
imp 4510 80
all 4511
imp 4512 80
+ 4401 5
= 4481 4514
imp 4515 80
all 4516
imp 4517 80
imp 4357 4518
imp 4513 4519
+ 4422 1
= 4521 4422
imp 4522 80
all 4523
imp 4524 80
+ 4422 17
+ 4526 1
+ 4422 5
= 4527 4528
imp 4529 80
all 4530
imp 4531 80
imp 109 4532
imp 4525 4533
all 4534
s 1340
* 4536 259
+ 4537 1
= 4538 113
imp 4539 80
all 4540
imp 4541 80
+ 4537 17
+ 4543 1
= 4544 136
imp 4545 80
all 4546
imp 4547 80
imp 109 4548
imp 4542 4549
all 4550
all 4551
spec 145 537 928
spec 4552 537 4553
spec 4535 340 4554
spec 4520 530 4555
spec 93 537 928
mp 4508 4556 4557
mp 536 4558 928
mp 4471 4503 4559
mp 4450 4465 4560
+ 4390 1
= 4562 4391
imp 4563 80
all 4564
imp 4565 80
= 4442 4390
imp 4567 80
all 4568
imp 4569 80
= 4456 4405
imp 4571 80
all 4572
imp 4573 80
+ 4405 1
= 4575 5
imp 4576 80
all 4577
imp 4578 80
imp 4579 4460
imp 4574 4580
+ 4422 4266
+ 4582 1
= 4583 17
imp 4584 80
all 4585
imp 4586 80
= 4583 5
imp 4588 80
all 4589
imp 4590 80
imp 109 4591
imp 4587 4592
all 4593
spec 126 4463 928
spec 4594 540 4595
spec 4581 541 4596
* 532 169
+ 4598 1
= 4599 4390
imp 4600 80
all 4601
imp 4602 80
= 4442 4598
imp 4604 80
all 4605
imp 4606 80
* 1606 340
= 4456 4608
imp 4609 80
all 4610
imp 4611 80
+ 4608 1
= 4613 5
imp 4614 80
all 4615
imp 4616 80
imp 4617 4460
imp 4612 4618
* 530 6
spec 4594 4620 4595
spec 4619 540 4621
= 4463 4620
= 4441 1
imp 4624 4460
spec 111 4463 928
spec 4625 4620 4626
= 1 4598
mulS 530 5
law 4629
refl 4620
law 4631
subst 4628 4620 4463 4630 4632
mp 4623 4627 4633
mp 4607 4622 4634
= 1584 532
imp 4636 80
all 4637
imp 4638 80
= 1607 1606
imp 4640 80
all 4641
imp 4642 80
* 1606 5
= 4613 4644
imp 4645 80
all 4646
imp 4647 80
imp 2911 4648
imp 4643 4649
= 4267 4266
imp 4651 80
all 4652
imp 4653 80
* 4266 17
+ 4655 1
* 4266 5
= 4656 4657
imp 4658 80
all 4659
imp 4660 80
imp 109 4661
imp 4654 4662
all 4663
+ 4536 1
= 4665 113
imp 4666 80
all 4667
imp 4668 80
* 4536 17
+ 4670 1
= 4671 149
imp 4672 80
all 4673
imp 4674 80
imp 109 4675
imp 4669 4676
all 4677
all 4678
spec 158 530 928
spec 4679 530 4680
spec 4664 6 4681
spec 4650 1 4682
spec 93 530 928
mp 4639 4683 4684
mp 187 4685 928
mp 4603 4635 4686
mp 4570 4597 4687
= 541 541
spec 4564 17 928
refl 541
law 4691
mp 4689 4690 4692
intro 4693
mp 4566 4688 4694
mp 4446 4561 4695
mp 4400 4440 4696
= 541 538
= 4391 1
imp 4699 4415
spec 111 541 928
spec 4700 538 4701
= 1 4382
refl 538
law 4704
subst 4703 538 259 928 4705
subst 4699 259 538 4706 928
mp 4698 4702 4707
mp 4396 4697 4708
mp 4388 4389 4709
intro 4710
imp 205 80
spec 528 1 928
spec 527 5 4713
mp 4712 4714 928
mp 187 4711 4715
intro 4716
dne 4717
intro 4718
intro 4719
intro 4720
gen 4721
gen 4722
gen 4723
gen 4724
gen 4725
gen 4726
mp 551 4380 4727
intro 4728
imp 843 80
spec 211 1 928
spec 210 5 4731
imp 3044 2876
spec 207 5 928
spec 4733 1 4734
mp 201 4735 928
mp 205 4732 4736
imp 573 122
spec 111 5 928
spec 4738 1 4739
subst 843 1 5 928 1828
mp 105 4740 4741
mp 109 928 4742
intro 4743
mp 4730 4737 4744
intro 4745
gen 4746
gen 4747
mp 529 4729 4748
intro 4749
= 363 128
imp 4751 80
imp 362 4752
imp 4753 80
imp 4754 80
all 4755
imp 4756 80
imp 4757 80
all 4758
imp 4759 80
imp 221 4760
spec 375 5 928
spec 4761 1 4762
spec 1758 1 1759
spec 98 1 928
mp 98 4764 4765
subst 192 0 1 928 1525
mp 192 928 4767
intro 4768
mp 1756 4766 4769
mp 221 4763 4770
imp 3743 80
imp 571 80
all 4773
imp 4774 80
imp 995 4775
imp 4776 80
imp 1197 4777
imp 4778 80
imp 4779 80
all 4780
imp 4781 80
spec 4780 5 928
imp 504 3917
imp 571 3820
all 4785
imp 3927 3846
all 4787
all 4788
spec 515 113 928
spec 4789 17 4790
spec 4786 5 4791
spec 4784 1 4792
mp 367 4793 928
mp 511 4783 4794
intro 4795
mp 4782 928 4796
intro 4797
gen 4798
mp 369 928 4799
intro 4800
dne 4801
mp 4772 928 4802
intro 4803
gen 4804
mp 372 4771 4805
intro 4806
dne 4807
mp 524 928 4808
intro 4809
imp 192 1470
+ 1529 1
= 4812 17
imp 4813 80
imp 412 4814
imp 4815 80
imp 4816 80
all 4817
imp 4818 80
imp 221 4819
imp 4820 80
imp 4811 4821
imp 4822 80
spec 522 0 928
mp 4811 928 1526
imp 221 1756
spec 190 0 928
spec 4826 1 4827
mp 221 4828 928
mp 1755 4829 3268
intro 4830
dne 4831
intro 4832
mp 4820 4825 4833
intro 4834
mp 4823 4824 4835
intro 4836
mp 524 928 4837
intro 4838
mp 193 4810 4839
intro 4840
dne 4841
gen 4842
gen 4843
mp 526 4750 4844
intro 4845
spec 4826 17 4827
= 217 169
imp 4848 80
all 4849
imp 4850 80
imp 187 221
imp 4851 4852
spec 4114 194 4115
spec 4853 17 4854
spec 4118 1 4119
mp 98 4856 4765
mp 338 4855 4857
mp 362 928 928
intro 4859
intro 4860
mp 366 928 4861
intro 4862
dne 4863
mp 362 4858 4864
mp 383 4847 4865
refl 17
law 4867
subst 378 17 0 928 4868
mp 1803 4866 4869
intro 4870
dne 4871
intro 4872
mp 494 928 4873
spec 505 1 928
mp 367 4875 928
intro 4876
intro 4877
mp 508 4874 4878
intro 4879
intro 4880
gen 4881
gen 4882
gen 4883
gen 4884
mp 516 4846 4885
intro 4886
= 692 2948
imp 4888 80
all 4889
imp 4890 80
imp 4891 80
all 4892
imp 4893 80
= 2028 1900
imp 4895 80
all 4896
imp 4897 80
imp 4898 80
all 4899
imp 4900 80
spec 4899 1 928
= 473 471
spec 4889 5 928
+ 128 1589
= 1 4905
refl 471
law 4907
subst 4906 471 473 928 4908
mp 4903 4904 4909
intro 4910
mp 4891 4902 4911
intro 4912
mp 4901 928 4913
intro 4914
gen 4915
mp 476 928 4916
intro 4917
dne 4918
mp 4894 928 4919
intro 4920
gen 4921
mp 479 928 4922
intro 4923
dne 4924
intro 4925
gen 4926
gen 4927
gen 4928
mp 493 4887 4929
intro 4930
+ 113 147
= 472 4932
imp 4933 80
all 4934
imp 4935 80
= 472 147
imp 4937 80
all 4938
imp 4939 80
= 614 3142
imp 4941 80
all 4942
imp 4943 80
= 614 128
imp 4945 80
all 4946
imp 4947 80
imp 4944 4948
imp 3186 4949
= 780 18
imp 4951 80
all 4952
imp 4953 80
= 780 17
imp 4955 80
all 4956
imp 4957 80
imp 4954 4958
imp 3227 4959
all 4960
spec 456 113 928
spec 4961 17 4962
spec 4950 149 4963
= 149 149
spec 4938 5 928
refl 149
law 4967
mp 4965 4966 4968
intro 4969
mp 4940 4964 4970
= 384 458
spec 4934 1 928
= 470 1
= 1 4932
refl 458
law 4976
subst 4975 458 459 928 4977
+ 0 470
= 1 4979
= 4979 1
+ 0 3465
spec 3 3465 928
= 4979 2
* 1 128
= 472 4985
spec 63 113 928
spec 4986 1 4987
refl 459
law 4989
subst 4984 384 3465 4988 4990
subst 4981 4982 3465 4983 4991
subst 4980 459 3465 4992 4990
subst 4974 3465 459 4993 4988
subst 4974 459 458 4978 4994
mp 4972 4973 4995
intro 4996
mp 4936 4971 4997
mp 1046 928 4998
intro 4999
gen 5000
mp 462 928 5001
intro 5002
dne 5003
mp 439 928 5004
intro 5005
gen 5006
mp 465 928 5007
intro 5008
dne 5009
intro 5010
gen 5011
gen 5012
mp 469 4931 5013
intro 5014
= 384 2977
imp 5016 80
all 5017
imp 5018 80
= 472 17
imp 5020 80
all 5021
imp 5022 80
= 472 18
imp 5024 80
all 5025
imp 5026 80
imp 5027 1441
imp 5023 5028
= 614 17
imp 5030 80
all 5031
imp 5032 80
= 614 18
imp 5034 80
all 5035
imp 5036 80
imp 5037 3186
imp 5033 5038
all 5039
spec 451 17 928
spec 5040 1 5041
spec 5029 5 5042
mp 447 5043 928
spec 2929 1 3880
subst 1441 8 13 5045 928
mp 5019 5044 5046
intro 5047
intro 5048
gen 5049
gen 5050
gen 5051
mp 457 5015 5052
intro 5053
= 472 645
imp 5055 80
all 5056
= 614 113
imp 5058 80
all 5059
imp 5060 80
+ 3362 1
= 5062 128
imp 5063 80
all 5064
imp 5065 80
spec 88 128 928
subst 3227 0 17 4869 5067
intro 5068
= 114 0
imp 5070 80
all 5071
imp 5072 80
spec 434 17 928
+ 0 128
= 3085 5075
imp 5076 80
all 5077
imp 5078 80
+ 0 5
= 3572 5080
imp 5081 80
all 5082
imp 5083 80
= 129 0
imp 5085 80
all 5086
imp 5087 80
imp 5084 5088
+ 3155 1
= 5090 18
imp 5091 80
all 5092
imp 5093 80
= 2473 17
imp 5095 80
all 5096
imp 5097 80
imp 5094 5098
all 5099
spec 167 17 928
spec 5100 0 5101
spec 5089 113 5102
= 5062 5075
imp 5104 80
all 5105
imp 5106 80
= 3085 3362
imp 5108 80
all 5109
imp 5110 80
+ 259 128
= 3099 5112
imp 5113 80
all 5114
imp 5115 80
+ 5112 1
= 5117 5
imp 5118 80
all 5119
imp 5120 80
imp 5121 3111
imp 5116 5122
+ 0 113
spec 3126 645 3127
spec 5123 5124 5125
= 613 645
= 3084 1
imp 5128 3111
spec 111 613 928
spec 5129 645 5130
= 1 3362
spec 2824 17 2825
refl 645
law 5134
subst 5132 645 613 5133 5135
mp 5127 5131 5136
mp 5111 5126 5137
= 129 5075
imp 5139 80
all 5140
imp 5141 80
= 5117 259
imp 5143 80
all 5144
imp 5145 80
imp 3141 5121
imp 5146 5147
+ 777 259
+ 5149 1
= 5150 17
imp 5151 80
all 5152
imp 5153 80
= 5150 5
imp 5155 80
all 5156
imp 5157 80
imp 109 5158
imp 5154 5159
all 5160
spec 126 645 928
spec 5161 113 5162
spec 5148 5124 5163
mp 5066 5164 928
= 113 5124
imp 1600 3141
spec 111 113 928
spec 5167 5124 5168
= 1 5075
spec 3 113 928
refl 5124
law 5172
subst 5170 5124 113 5171 5173
mp 5166 5169 5174
mp 5142 5165 5175
mp 5107 5138 5176
mp 5079 5103 5177
mp 5073 5074 5178
mp 377 5069 5179
intro 5180
= 1595 128
imp 5182 80
all 5183
imp 5184 80
= 5062 611
imp 5186 80
all 5187
imp 5188 80
= 5117 3523
imp 5190 80
all 5191
imp 5192 80
+ 3523 1
= 5194 5
imp 5195 80
all 5196
imp 5197 80
imp 5198 5121
imp 5193 5199
spec 5161 472 5162
spec 5200 113 5201
= 645 472
= 3362 1
imp 5204 5121
spec 111 645 928
spec 5205 472 5206
= 1 611
refl 472
law 5209
subst 5208 472 645 928 5210
mp 5203 5207 5211
mp 5189 5202 5212
= 3809 128
imp 5214 80
all 5215
imp 5216 80
= 1595 1589
imp 5218 80
all 5219
imp 5220 80
= 5194 1612
imp 5222 80
all 5223
imp 5224 80
+ 1612 1
= 5226 5
imp 5227 80
all 5228
imp 5229 80
imp 5230 5198
imp 5225 5231
+ 2431 1
= 5233 17
imp 5234 80
all 5235
imp 5236 80
= 5233 5
imp 5238 80
all 5239
imp 5240 80
imp 109 5241
imp 5237 5242
all 5243
spec 126 472 928
spec 5244 470 5245
spec 5232 113 5246
= 2485 777
imp 5248 80
all 5249
imp 5250 80
= 5194 778
imp 5252 80
all 5253
imp 5254 80
imp 109 5255
imp 5251 5256
= 2733 903
imp 5258 80
all 5259
imp 5260 80
+ 2439 1
= 5262 1341
imp 5263 80
all 5264
imp 5265 80
imp 109 5266
imp 5261 5267
all 5268
= 2788 113
imp 5270 80
all 5271
imp 5272 80
+ 2436 1
= 5274 149
imp 5275 80
all 5276
imp 5277 80
imp 109 5278
imp 5273 5279
all 5280
all 5281
spec 158 128 928
spec 5282 128 5283
spec 5269 1 5284
spec 5257 5 5285
spec 93 128 928
mp 3152 5286 5287
mp 205 5288 4736
mp 5221 5247 5289
= 470 113
= 1589 1
imp 5292 5230
spec 111 470 928
spec 5293 113 5294
mp 5291 5295 928
mp 5217 5290 5296
mp 5185 5213 5297
mp 5066 5181 5298
mp 5061 928 5299
intro 5300
= 780 128
imp 5302 80
all 5303
imp 5304 80
spec 5303 1 928
= 2948 3362
+ 1 778
= 5308 2823
= 778 128
imp 5309 5310
+ 1 2439
= 5312 13
= 2439 5
imp 5313 5314
all 5315
spec 46 614 928
spec 5316 113 5317
spec 5311 128 5318
= 779 1
+ 1589 614
+ 1612 778
= 5322 1
* 259 25
* 777 136
= 5325 1
= 5325 780
refl 5324
law 5328
subst 5327 25 5 928 5329
subst 5326 611 3362 928 5330
= 1 5325
* 777 114
+ 1612 780
= 5333 5334
* 903 8
+ 1341 1343
= 5336 5337
all 5338
spec 71 259 928
spec 5339 17 5340
spec 5335 1 5341
subst 5332 5324 5321 5342 5329
subst 5323 5324 3362 5331 5343
= 779 5308
= 1 1612
refl 1589
law 5347
subst 5346 1589 128 928 5348
refl 2948
law 5350
subst 5345 128 1589 5349 5351
subst 5320 5321 3362 5344 5352
mp 5307 5319 5353
mp 5058 5306 5354
intro 5355
mp 5305 928 5356
intro 5357
gen 5358
mp 108 928 5359
intro 5360
dne 5361
mp 5061 928 5362
intro 5363
mp 201 5301 5364
intro 5365
dne 5366
mp 5061 928 5367
intro 5368
gen 5369
mp 5057 928 5370
intro 5371
dne 5372
mp 5023 928 5373
intro 5374
gen 5375
mp 438 928 5376
intro 5377
dne 5378
intro 5379
intro 5380
gen 5381
gen 5382
gen 5383
mp 452 5054 5384
intro 5385
spec 215 1 928
spec 214 0 5387
mp 433 5388 928
mp 98 5389 4765
intro 5390
gen 5391
mp 435 5386 5392
intro 5393
imp 396 80
all 5395
imp 5396 80
imp 3805 80
all 5398
imp 5399 80
spec 5398 1 928
imp 504 3805
imp 571 3832
all 5403
imp 3927 3859
all 5405
all 5406
spec 400 113 928
spec 5407 17 5408
spec 5404 5 5409
spec 5402 1 5410
mp 367 5411 928
mp 396 5401 5412
intro 5413
mp 5400 928 5414
intro 5415
gen 5416
mp 369 928 5417
intro 5418
dne 5419
mp 5397 928 5420
intro 5421
gen 5422
mp 372 4771 5423
intro 5424
dne 5425
mp 427 928 5426
intro 5427
= 5 5
imp 192 5429
+ 56 17
= 5431 17
imp 5432 80
all 5433
imp 5434 80
imp 5435 80
imp 187 5436
imp 5437 80
imp 221 5438
imp 5439 80
imp 5430 5440
imp 5441 80
spec 425 5 928
intro 2292
mp 5430 928 5444
mp 5439 5445 4833
intro 5446
mp 5442 5443 5447
intro 5448
mp 427 928 5449
intro 5450
mp 193 5428 5451
intro 5452
dne 5453
gen 5454
gen 5455
mp 429 5394 5456
intro 5457
mp 379 928 4873
mp 362 928 4864
spec 387 5 928
mp 366 928 3942
intro 5462
dne 5463
mp 364 5461 5464
intro 5465
mp 389 5460 5466
intro 5467
intro 5468
mp 393 5459 5469
intro 5470
intro 5471
gen 5472
gen 5473
gen 5474
gen 5475
mp 401 5458 5476
intro 5477
spec 333 1 928
mp 221 5479 928
imp 3737 80
all 5481
imp 5482 80
imp 3750 80
all 5484
imp 5485 80
subst 403 5 194 928 2292
= 7 169
imp 5488 80
all 5489
imp 5490 80
+ 4193 5
= 5492 128
imp 5493 80
all 5494
imp 5495 80
imp 5496 80
imp 5491 5497
imp 5498 80
imp 5499 80
all 5500
spec 357 1 928
spec 356 17 5502
= 7 530
imp 5504 80
all 5505
imp 5506 80
+ 4204 1
= 5508 259
imp 5509 80
imp 5507 5510
imp 5511 80
imp 5512 80
all 5513
imp 5514 80
imp 5515 80
all 5516
imp 5517 80
= 7 532
imp 5519 80
all 5520
imp 5521 80
+ 537 1
= 5523 777
imp 5524 80
imp 5522 5525
imp 5526 80
imp 5527 80
all 5528
imp 5529 80
imp 5530 80
all 5531
imp 5532 80
spec 5531 1 928
= 170 340
imp 5535 80
all 5536
imp 5537 80
imp 5538 5494
imp 5539 80
spec 5513 5 928
mp 5538 928 928
mp 5493 5542 928
intro 5543
mp 5540 5541 5544
intro 5545
mp 5515 5534 5546
intro 5547
mp 5533 928 5548
intro 5549
gen 5550
mp 5495 928 5551
intro 5552
dne 5553
intro 5554
mp 5496 928 928
intro 5556
intro 5557
mp 5498 928 5558
intro 5559
dne 5560
mp 5496 5555 5561
intro 5562
mp 5491 928 928
intro 5564
intro 5565
mp 5498 928 5566
intro 5567
dne 5568
mp 5491 5563 5569
intro 5570
mp 5499 5571 928
mp 5518 928 5572
intro 5573
gen 5574
mp 5501 5503 5575
intro 5576
dne 5577
subst 5486 194 5 5487 5578
mp 5483 928 5579
intro 5580
gen 5581
mp 197 5480 5582
intro 5583
dne 5584
intro 5585
gen 5586
gen 5587
mp 376 5478 5588
intro 5589
= 346 169
imp 5591 80
all 5592
imp 5593 80
imp 5594 80
imp 344 5595
imp 5596 80
imp 5597 80
all 5598
imp 5599 80
imp 356 5600
all 5601
= 5492 0
imp 5603 80
all 5604
imp 5605 80
imp 5606 80
imp 5491 5607
imp 5608 80
imp 5609 80
all 5610
imp 5611 80
ind 356
+ 55 0
= 5614 0
imp 5615 80
all 5616
imp 5617 80
imp 5618 80
imp 338 5619
imp 5620 80
spec 5610 0 928
spec 338 1 928
mp 338 928 5623
* 194 0
+ 5625 0
= 5626 0
spec 5616 0 928
* 6 0
+ 5629 0
= 5630 1
mul0 194
law 5632
add0 5625
law 5634
subst 5631 5625 0 5633 5635
mp 5627 5628 5636
intro 5637
mp 5618 5624 5638
intro 5639
mp 5621 5622 5640
intro 5641
mp 5612 5613 5642
+ 540 5
= 5644 340
imp 5645 80
all 5646
imp 5647 80
imp 5648 80
imp 5507 5649
imp 5650 80
imp 5651 80
all 5652
imp 5653 80
mp 350 928 928
intro 5655
intro 5656
mp 352 928 5657
intro 5658
dne 5659
* 532 1
+ 5661 5
= 5662 530
imp 5663 80
all 5664
imp 5665 80
imp 5666 80
imp 5522 5667
imp 5668 80
imp 5669 80
all 5670
imp 5671 80
= 6 340
imp 5673 80
s 169
+ 5675 1
= 5676 530
imp 5677 80
all 5678
imp 5679 80
+ 540 169
= 5681 340
imp 5682 80
all 5683
imp 5684 80
imp 5685 80
imp 5680 5686
imp 5687 80
spec 5670 6 928
= 170 530
imp 5690 80
all 5691
imp 5692 80
= 169 1
imp 5694 80
s 340
+ 5696 1
= 5697 5
imp 5698 80
all 5699
imp 5700 80
imp 5695 5701
imp 2911 5702
spec 211 6 928
spec 5703 340 5704
mp 5693 5705 928
mp 5674 5706 928
mp 5680 928 5707
+ 345 6
= 5709 169
spec 5683 1 928
+ 537 169
= 5712 1
s 346
+ 537 17
s 5715
= 5716 194
refl 5714
law 5718
subst 5717 346 17 928 5719
addS 345 5
law 5721
subst 5713 5714 169 5720 5722
mp 5710 5711 5723
intro 5724
mp 5685 5708 5725
intro 5726
mp 5688 5689 5727
intro 5728
mp 5672 928 5729
intro 5730
+ 540 0
= 5732 340
imp 5733 80
all 5734
imp 5735 80
imp 5736 80
imp 4109 5737
imp 5738 80
spec 5670 0 928
spec 338 113 928
mp 4109 928 5741
* 340 194
+ 5743 0
= 5744 169
spec 5734 194 928
+ 4620 0
= 5747 1
+ 345 340
= 4463 1
+ 61 1
+ 61 169
= 5751 5752
= 1 530
= 1 169
refl 6
law 5756
subst 5755 6 340 928 5757
refl 340
law 5759
subst 5754 340 6 5758 5760
+ 55 6
refl 5762
law 5763
subst 5753 6 340 5761 5764
subst 5750 5709 169 5723 5765
mulS 340 1
law 5767
add0 5743
law 5769
subst 5748 5743 5749 5768 5770
subst 5748 5749 169 5766 5771
mp 5745 5746 5772
intro 5773
mp 5736 5742 5774
intro 5775
mp 5739 5740 5776
intro 5777
mp 5672 928 5778
intro 5779
mp 5674 5731 5780
intro 5781
dne 5782
mp 5672 928 5783
intro 5784
gen 5785
mp 349 5660 5786
intro 5787
dne 5788
intro 5789
mp 344 928 928
intro 5791
intro 5792
mp 352 928 5793
intro 5794
dne 5795
mp 344 5790 5796
mp 5654 928 5797
intro 5798
gen 5799
mp 355 928 5800
intro 5801
dne 5802
intro 5803
gen 5804
mp 5602 5643 5805
gen 5806
mp 358 5590 5807
intro 5808
gen 4857
mp 339 5809 5810
intro 5811
spec 199 1 928
mp 193 5813 4831
intro 5814
gen 5815
mp 334 5812 5816
intro 5817
spec 83 5 928
mp 320 928 5819
mp 232 928 928
intro 928
intro 5822
gen 5823
mp 323 5821 5824
intro 5825
mp 326 5820 5826
intro 5827
intro 5828
gen 5829
gen 5830
mp 332 5818 5831
intro 5832
mp 301 928 928
intro 5834
intro 5835
mp 303 928 5836
intro 5837
dne 5838
mp 246 928 928
intro 5840
intro 5841
mp 300 5839 5842
intro 5843
dne 5844
mp 246 928 5845
mp 271 928 928
intro 5847
intro 5848
mp 303 928 5849
intro 5850
dne 5851
mp 271 928 5852
mp 277 928 928
intro 5854
intro 5855
mp 279 928 5856
intro 5857
dne 5858
mp 274 928 928
intro 5860
intro 5861
mp 276 5859 5862
intro 5863
dne 5864
spec 273 1 5865
mp 267 5866 928
mp 271 5867 928
intro 5868
intro 5869
gen 5870
mp 306 5853 5871
intro 5872
mp 309 5846 5873
intro 5874
intro 5875
gen 5876
gen 5877
gen 5878
mp 316 5833 5879
intro 5880
imp 271 573
imp 447 5882
spec 249 5 928
spec 5883 1 5884
mp 286 928 928
intro 5886
intro 5887
mp 288 928 5888
intro 5889
dne 5890
mp 283 928 928
intro 5892
intro 5893
mp 285 5891 5894
intro 5895
dne 5896
spec 282 5 5897
mp 254 928 928
intro 5899
intro 5900
mp 279 928 5901
intro 5902
dne 5903
mp 254 5898 5904
mp 258 928 928
intro 5906
intro 5907
mp 276 5859 5908
intro 5909
dne 5910
mp 258 5905 5911
mp 232 5885 5912
mp 267 928 928
intro 5914
intro 5915
mp 288 928 5916
intro 5917
dne 5918
mp 267 5866 5919
mp 285 5891 5849
intro 5921
dne 5922
mp 271 5920 5923
mp 246 5913 5924
intro 5925
intro 5926
gen 5927
gen 5928
gen 5929
gen 5930
mp 295 5881 5931
intro 5932
imp 402 80
imp 193 122
imp 447 5935
spec 235 5 928
spec 5936 1 5937
mp 232 5938 928
mp 193 5939 928
mp 109 2880 5940
spec 235 1 928
spec 234 5 5942
mp 246 5943 928
mp 5934 5944 928
mp 205 5941 5945
mp 105 928 5946
intro 5947
subst 403 5 0 928 2292
subst 105 0 5 5949 928
intro 5950
= 48 17
imp 5952 80
all 5953
imp 5954 80
spec 241 5 928
subst 271 1 0 928 928
mp 5955 5956 5957
mp 402 5951 5958
subst 843 1 5 5959 1828
mp 105 928 5960
intro 5961
mp 193 5948 5962
intro 5963
dne 5964
mp 105 928 5965
intro 5966
subst 573 0 1 3268 928
intro 5968
spec 241 1 928
subst 246 5 0 928 928
mp 240 5970 5971
mp 192 5969 5972
mp 105 928 5973
intro 5974
mp 5934 5967 5975
intro 5976
dne 5977
intro 5978
intro 5979
gen 5980
gen 5981
mp 250 5933 5982
intro 5983
= 1 724
refl 48
law 5986
subst 5985 48 5 928 5987
subst 573 48 0 2316 5988
mp 402 928 5989
intro 5990
gen 5991
mp 239 928 5992
intro 5993
dne 5994
intro 5995
gen 5996
mp 242 5984 5997
intro 5998
= 3730 17
imp 6000 80
all 6001
imp 6002 80
= 114 149
imp 6004 80
all 6005
imp 6006 80
= 129 147
imp 6008 80
all 6009
imp 6010 80
= 148 5
imp 6012 80
all 6013
imp 6014 80
imp 6015 2907
imp 6011 6016
imp 109 3141
imp 5098 6018
all 6019
spec 126 17 928
spec 6020 67 6021
spec 6017 5 6022
= 129 470
imp 6024 80
all 6025
imp 6026 80
imp 221 6027
spec 227 17 928
spec 6028 1 6029
mp 221 6030 4770
mp 6007 6023 6031
imp 3457 6015
spec 111 67 928
spec 6033 5 6034
mp 229 6035 928
mp 6003 6032 6036
intro 6037
= 149 384
subst 6039 1 0 928 3477
subst 3457 1533 0 3482 6040
subst 573 67 0 6041 3478
mp 402 928 6042
intro 6043
mp 193 6038 6044
mp 118 928 6045
intro 6046
gen 6047
mp 231 928 6048
intro 6049
dne 6050
intro 6051
intro 6052
gen 6053
gen 6054
mp 236 5999 6055
intro 6056
* 17 51
+ 6058 1
= 6059 66
imp 6060 80
all 6061
imp 6062 80
= 25 6058
imp 6064 80
all 6065
imp 6066 80
* 113 51
= 114 6068
imp 6069 80
all 6070
imp 6071 80
+ 6068 1
= 6073 5
imp 6074 80
all 6075
imp 6076 80
imp 6077 122
imp 6072 6078
* 5 51
spec 3077 6080 3078
spec 6079 56 6081
= 5 6080
spec 4738 6080 4739
= 1 6058
spec 53 5 928
refl 6080
law 6087
subst 6085 6080 5 6086 6088
mp 6083 6084 6089
mp 6067 6082 6090
= 25 17
imp 6092 80
all 6093
imp 6094 80
= 6073 149
imp 6096 80
all 6097
imp 6098 80
imp 221 6099
imp 3133 6100
= 148 470
imp 6102 80
all 6103
imp 6104 80
imp 109 6105
imp 3137 6106
all 6107
= 3809 149
imp 6109 80
all 6110
imp 6111 80
imp 109 6112
imp 4157 6113
all 6114
all 6115
spec 158 5 928
spec 6116 5 6117
spec 6108 51 6118
spec 6101 1 6119
spec 93 5 928
mp 6095 6120 6121
mp 221 6122 928
mp 6063 6091 6123
intro 6124
gen 6125
gen 6126
mp 228 6057 6127
intro 6128
spec 2924 1 2925
spec 2983 5 6130
imp 574 2911
imp 122 6132
spec 211 5 928
spec 6133 1 6134
mp 109 6135 928
mp 188 6136 928
mp 187 6131 6137
mp 205 6138 928
mp 3008 3009 6139
intro 6140
dne 6141
intro 6142
intro 6143
gen 6144
gen 6145
mp 216 6129 6146
intro 6147
mp 193 5813 928
= 531 113
imp 6150 80
all 6151
imp 6152 80
spec 6151 1 928
+ 530 5
= 6155 1
= 1 134
refl 136
law 6158
subst 6157 136 17 928 6159
subst 378 17 136 6160 4868
= 6155 129
+ 51 2530
+ 113 194
+ 128 6
= 1 6165
= 6165 1
+ 113 217
+ 51 5
+ 128 6169
= 6170 1
+ 51 114
+ 51 3142
= 6173 217
spec 2824 1 2825
refl 6172
law 6176
subst 6174 114 2530 6175 6177
+ 128 217
+ 51 129
= 6179 6180
+ 259 8
+ 5 2473
= 6182 6183
all 6184
spec 34 113 928
spec 6185 51 6186
spec 6181 1 6187
subst 6171 6172 6163 6178 6188
= 6165 129
= 6 1
+ 1 51
spec 15 1 928
spec 14 51 6193
+ 5 51
= 1 6195
= 6195 1
s 1539
s 3371
= 6199 194
add0 1
law 6201
refl 6198
law 6203
subst 6200 1539 1 6202 6204
addS 1 0
law 6206
subst 6197 6198 194 6205 6207
refl 6192
law 6209
subst 6196 6192 194 6208 6210
subst 6191 6192 217 6194 6211
refl 6164
law 6213
subst 6190 194 217 6212 6214
subst 6167 6168 6163 6189 6215
subst 6166 6164 6163 6216 6214
+ 51 113
+ 6218 1
+ 51 128
+ 6220 5
= 6221 1
+ 6220 1
= 6223 6180
+ 6169 1
+ 51 8
= 6225 6226
all 6227
spec 23 51 928
spec 6228 113 6229
spec 6224 1 6230
subst 6222 6172 6163 6178 6231
= 6155 13
= 530 1
+ 113 51
spec 2824 51 2825
+ 128 51
= 1 6237
= 6237 1
s 2323
s 3406
= 6241 194
refl 6240
law 6243
subst 6242 2323 113 2325 6244
addS 113 0
law 6246
subst 6239 6240 340 6245 6247
refl 6235
law 6249
subst 6238 6235 340 6248 6250
subst 6234 6235 6218 6236 6251
refl 552
law 6253
subst 6233 340 6218 6252 6254
subst 6156 6219 6163 6232 6255
subst 6156 6163 6164 6217 6256
subst 6162 194 5 5487 6257
subst 6156 136 17 6161 6258
mp 2978 6154 6259
intro 6260
mp 6153 928 6261
intro 6262
gen 6263
mp 197 6149 6264
intro 6265
dne 6266
mp 2981 928 6267
intro 6268
= 113 114
subst 6270 0 1 3268 3274
subst 3260 25 5 928 6271
mp 37 928 6272
intro 6273
dne 6274
mp 2981 928 6275
intro 6276
mp 193 6269 6277
intro 6278
dne 6279
mp 2981 928 6280
intro 6281
gen 6282
mp 108 928 6283
intro 6284
dne 6285
intro 6286
intro 6287
gen 6288
gen 6289
mp 212 6148 6290
intro 6291
imp 187 80
= 8 169
imp 6294 80
all 6295
imp 6296 80
imp 6293 6297
all 6298
imp 207 6299
all 6300
imp 98 80
imp 6302 433
all 6303
ind 207
mp 98 928 4765
intro 6306
dne 6307
intro 6308
gen 6309
mp 6304 6305 6310
= 25 340
imp 6312 80
all 6313
imp 6314 80
= 8 530
imp 6316 80
all 6317
imp 6318 80
spec 176 1 928
spec 175 17 6320
imp 2907 80
imp 6322 4182
spec 6323 1 928
imp 2907 4137
spec 176 17 928
spec 6325 1 6326
mp 122 6327 928
subst 2921 194 5 5487 6328
mp 2981 928 6329
intro 6330
mp 3044 6324 6331
mp 2876 6321 6332
subst 6319 194 5 5487 6333
mp 6315 928 6334
intro 6335
gen 6336
mp 197 6149 6337
intro 6338
dne 6339
mp 6297 928 6340
intro 6341
= 8 340
imp 6343 80
all 6344
imp 6345 80
spec 98 6 928
subst 6346 0 1 3268 6347
mp 6297 928 6348
intro 6349
mp 193 6342 6350
intro 6351
dne 6352
intro 6353
gen 6354
intro 6355
gen 6356
mp 6301 6311 6357
mp 208 6292 6358
intro 6359
= 194 0
imp 6361 80
= 6 194
imp 6363 80
all 6364
imp 6365 80
imp 6362 6366
imp 199 6367
all 6368
imp 1470 80
= 0 194
imp 6371 80
all 6372
imp 6373 80
imp 6370 6374
ind 199
mp 1470 928 1525
intro 6377
dne 6378
intro 6379
mp 6375 6376 6380
= 194 194
spec 6364 1 928
refl 194
law 6384
mp 6382 6383 6385
intro 6386
intro 6387
intro 6388
gen 6389
mp 6369 6381 6390
mp 200 6360 6391
intro 6392
mp 187 6131 928
spec 111 1 928
spec 110 5 6395
mp 843 6396 2293
mp 205 6394 6397
mp 3008 3009 6398
intro 6399
intro 6400
gen 6401
gen 6402
mp 191 6393 6403
intro 6404
nz 1
law 6406
+ 5 194
= 6408 3371
+ 1 6
= 6410 1539
= 6 0
imp 6411 6412
+ 1 169
= 6414 13
= 169 5
imp 6415 6416
all 6417
spec 46 194 928
spec 6418 0 6419
spec 6413 5 6420
+ 17 6
= 6422 1
+ 169 5
= 6424 1
subst 6425 5 3371 3377 928
+ 51 13
= 1 6424
+ 51 17
+ 6429 5
= 6430 1
+ 51 18
= 6432 217
refl 6226
law 6434
subst 6433 8 13 5045 6435
+ 6429 1
+ 51 25
= 6437 6438
spec 6228 5 6229
spec 6439 1 6440
subst 6431 6226 6427 6436 6441
= 6424 13
spec 2929 51 3880
+ 17 51
= 1 6445
= 6445 1
s 2312
= 6448 194
refl 6199
law 6450
subst 6449 3371 5 3374 6451
addS 5 0
law 6453
subst 6447 6199 6 6452 6454
refl 6195
law 6456
subst 6446 6195 6 6455 6457
subst 5694 6195 6169 6444 6458
refl 7
law 6460
subst 6443 6 6169 6459 6461
subst 6425 6225 6427 6442 6462
subst 6428 7 6427 6463 6461
+ 5 217
+ 17 6169
= 6466 1
+ 17 217
= 6468 6438
+ 113 8
+ 5 114
= 6470 6471
all 6472
spec 34 5 928
spec 6473 51 6474
spec 6469 1 6475
subst 6467 6226 6427 6436 6476
= 6422 25
refl 6408
law 6479
subst 6478 194 217 6212 6480
subst 6423 6465 6427 6477 6481
subst 6423 6427 7 6464 6482
subst 6423 7 3371 6426 6483
mp 6409 6421 6484
mp 6361 6407 6485
mp 80 928 6486
intro 6487
gen 6488
mp 180 928 6489
intro 6490
dne 6491
intro 6492
gen 6493
mp 183 6405 6494
intro 6495
spec 4171 1 928
+ 340 5
= 6498 194
subst 403 5 25 3246 2292
= 6498 1
+ 51 42
s 25
s 136
= 1 6504
= 6504 1
+ 42 51
+ 672 51
= 6508 1
+ 1 6429
= 6465 6226
spec 34 1 928
spec 33 51 6512
spec 6511 17 6513
+ 1 6445
+ 5 6235
= 6516 8
spec 2531 51 2532
refl 6515
law 6519
subst 6517 6445 6429 6518 6520
= 3010 6471
spec 23 1 928
spec 22 17 6523
spec 6522 51 6524
subst 6509 6515 6510 6521 6525
subst 6509 6510 6502 6514 6526
s 42
= 1 6508
+ 42 0
s 6530
+ 672 0
s 6532
= 6533 194
add0 42
law 6535
refl 6531
law 6537
subst 6534 6530 42 6536 6538
addS 42 0
law 6540
subst 6509 6531 6528 6539 6541
refl 6507
law 6543
subst 6529 6507 6528 6542 6544
= 6504 194
refl 6503
law 6547
subst 6546 25 42 2533 6548
subst 6506 6528 6507 6545 6549
subst 6506 6507 6502 6527 6550
subst 6505 6503 6502 6551 6548
+ 6218 5
= 6553 1
+ 51 136
= 6555 217
refl 6438
law 6557
subst 6556 25 42 2533 6558
= 6219 6172
spec 6228 17 6229
spec 6560 1 6561
subst 6554 6438 6502 6559 6562
= 6498 13
= 340 1
= 1 6235
= 6235 1
= 6240 194
refl 6448
law 6569
subst 6568 2312 17 2314 6570
addS 17 0
law 6572
subst 6567 6448 169 6571 6573
refl 6445
law 6575
subst 6566 6445 169 6574 6576
subst 6565 6445 6429 6518 6577
refl 170
law 6579
subst 6564 169 6429 6578 6580
subst 6501 6437 6502 6563 6581
subst 6501 6502 6503 6552 6582
subst 6499 25 5 6500 6583
mp 171 6497 6584
intro 6585
mp 4173 928 6586
intro 6587
gen 6588
mp 108 928 6589
intro 6590
dne 6591
intro 6592
gen 6593
gen 6594
mp 177 6496 6595
intro 6596
spec 131 1 928
+ 114 5
= 6599 18
= 3572 114
= 3142 113
imp 6601 6602
= 3154 8
= 3153 5
imp 6604 6605
all 6606
spec 40 114 928
spec 6607 17 6608
spec 6603 5 6609
+ 3142 17
= 6611 1
+ 1 672
+ 134 5
= 1 6614
= 6614 1
+ 610 5
= 6617 1
+ 5 2530
spec 6473 1 6474
spec 32 113 6620
+ 17 3142
= 6622 25
refl 6471
law 6624
subst 6623 114 2530 6175 6625
+ 17 129
= 3019 6627
= 160 6470
all 6629
spec 23 5 928
spec 6630 113 6631
spec 6628 1 6632
subst 6618 6471 6619 6626 6633
subst 6618 6619 6613 6621 6634
= 6614 13
refl 160
law 6637
subst 6636 136 672 2826 6638
subst 6616 3010 6613 6635 6639
subst 6615 160 6613 6640 6638
+ 2530 5
+ 2881 17
= 6643 1
+ 1 136
+ 5 134
= 6646 8
refl 6645
law 6648
subst 6647 136 672 2826 6649
+ 2881 1
= 6651 3555
spec 22 113 6523
spec 6652 5 6653
subst 6644 6645 6613 6650 6654
= 6611 42
refl 6599
law 6657
subst 6656 114 2530 6175 6658
subst 6612 6642 6613 6655 6659
subst 6612 6613 160 6641 6660
subst 6612 160 18 928 6661
mp 6600 6610 6662
mp 115 6598 6663
intro 6664
mp 133 928 6665
intro 6666
gen 6667
mp 163 928 6668
intro 6669
dne 6670
intro 6671
gen 6672
gen 6673
gen 6674
mp 168 6597 6675
intro 6676
* 259 113
+ 6678 1
= 6679 147
imp 6680 80
all 6681
imp 6682 80
* 777 128
+ 6684 1
= 6685 6678
imp 6686 80
all 6687
imp 6688 80
* 5 113
+ 6690 472
+ 6678 6691
= 6692 147
spec 6687 6691 928
* 17 128
+ 6695 61
+ 6684 6696
= 6697 3465
= 1 3167
refl 3155
law 6700
subst 6699 3155 128 928 6701
subst 2000 128 3155 6702 4301
* 3167 5
+ 6695 6704
+ 6684 6705
* 3167 1
= 6706 6707
= 1 3142
refl 114
law 6710
subst 6709 114 17 928 6711
subst 378 17 114 6712 4868
= 6706 1
* 113 259
+ 6690 6715
+ 3539 6716
+ 61 6717
* 3155 114
* 3167 3142
= 1 6720
= 6720 1
* 2888 2530
+ 17 777
* 6724 2881
= 6725 1
+ 61 6690
+ 3539 6715
+ 6727 6728
* 5 17
+ 6730 6695
* 128 777
+ 3545 6732
+ 6731 6733
= 6734 1
+ 6690 6728
+ 61 6736
+ 6695 6733
+ 6730 6738
+ 6730 1
= 6739 6740
+ 6695 3550
+ 6695 1
+ 3545 6743
= 6742 6744
+ 6715 8
+ 6715 1
+ 5 6747
= 6746 6748
all 6749
spec 34 6690 928
spec 6750 3539 6751
spec 6745 6715 6752
refl 6737
law 6754
subst 6741 6736 6717 6753 6755
+ 6731 1
+ 6730 6743
= 6757 6758
* 17 113
+ 6760 5
+ 6761 1
+ 6760 8
= 6762 6763
all 6764
spec 23 61 928
spec 6765 6690 6766
spec 6759 6728 6767
subst 6735 6737 6718 6756 6768
* 5 2530
* 259 2530
+ 6770 6771
* 17 2881
* 777 2881
+ 6773 6774
= 6775 1
+ 6727 6771
+ 6731 6774
= 6778 6757
= 6774 1
+ 614 6678
+ 778 6684
= 6782 1
+ 3539 6678
+ 3545 6684
= 6785 3550
spec 3582 113 3583
refl 6784
law 6788
subst 6786 6678 6715 6787 6789
+ 1 6684
= 6782 6791
refl 6781
law 6793
subst 6792 614 3539 3584 6794
subst 6783 6784 6728 6790 6795
* 777 8
+ 778 780
= 6797 6798
spec 5339 1 5340
spec 6799 113 6800
subst 6780 6781 6728 6796 6801
refl 6777
law 6803
subst 6779 6771 6728 6802 6804
+ 1 6774
= 6775 6806
= 6773 1
+ 56 6690
+ 66 6695
+ 1 6695
= 6810 6811
= 67 3458
spec 63 5 928
spec 6813 1 6814
refl 6809
law 6816
subst 6812 56 61 6815 6817
* 113 8
+ 149 384
= 6819 6820
all 6821
spec 71 5 928
spec 6822 1 6823
spec 69 113 6824
subst 6808 6809 6727 6818 6825
refl 6772
law 6827
subst 6807 6770 6727 6826 6828
subst 6776 6777 6729 6805 6829
* 6724 1
+ 67 780
= 6831 6832
* 136 1
+ 384 56
= 6834 6835
all 6836
spec 77 5 928
spec 6837 259 6838
spec 6833 2530 6839
subst 6726 6772 6729 6830 6840
subst 6726 6729 6718 6769 6841
* 2888 114
* 6724 3142
= 6844 6831
refl 6843
law 6846
subst 6845 114 2530 6175 6847
* 1 3142
= 6720 6849
spec 2603 5 2604
refl 6719
law 6852
subst 6850 3155 2888 6851 6853
subst 6722 6843 6723 6848 6854
subst 6722 6723 6718 6842 6855
subst 6721 6719 6718 6856 6853
+ 3539 6690
+ 61 6858
+ 6715 6859
+ 3545 6695
+ 6730 6861
+ 6732 6862
= 6863 1
+ 6715 6858
+ 61 6865
+ 6732 6861
+ 6730 6867
= 6868 6740
= 6867 1
+ 6715 6690
+ 3539 6871
+ 6732 6695
+ 3545 6873
= 6874 3550
+ 6732 1
+ 1 6732
= 6876 6877
spec 15 6715 928
spec 6878 6690 6879
refl 6872
law 6881
subst 6875 6871 6716 6880 6882
+ 6732 3550
+ 3545 6876
= 6884 6885
* 259 903
+ 6887 8
+ 6887 1
+ 5 6889
= 6888 6890
all 6891
spec 34 6715 928
spec 6892 3539 6893
spec 6886 6690 6894
subst 6870 6872 6717 6883 6895
refl 6866
law 6897
subst 6869 6865 6717 6896 6898
+ 6732 6740
+ 6730 6876
= 6900 6901
spec 6892 61 6893
spec 6902 6858 6903
subst 6864 6866 6718 6899 6904
* 3155 1
+ 6690 6906
+ 6715 6907
+ 6732 6705
= 6909 6876
= 6705 1
+ 61 3539
+ 6690 6912
+ 6730 3545
+ 6695 6914
= 6915 1
+ 6690 3539
+ 61 6917
+ 6695 3545
+ 6730 6919
= 6920 6740
= 6743 6811
spec 15 6690 928
spec 6922 3539 6923
refl 6918
law 6925
subst 6921 6917 6858 6924 6926
+ 6695 6740
= 6928 6758
spec 6750 61 6751
spec 6929 3539 6930
subst 6916 6918 6859 6927 6931
= 6705 6743
= 6704 1
* 2888 1
* 6724 5
= 6936 1
+ 56 614
+ 66 778
= 6939 1
+ 61 614
+ 6730 778
= 6942 6740
refl 6941
law 6944
subst 6943 614 3539 3584 6945
= 6939 5308
refl 6938
law 6948
subst 6947 56 61 6815 6949
subst 6940 6941 6912 6946 6950
spec 6833 1 6839
subst 6937 6938 6912 6951 6952
= 6704 61
refl 6906
law 6955
subst 6954 3155 2888 6851 6956
subst 6934 6935 6912 6953 6957
refl 6907
law 6959
subst 6933 6906 6912 6958 6960
subst 6911 6913 6859 6932 6961
refl 6908
law 6963
subst 6910 6907 6859 6962 6964
+ 1 6705
= 6706 6966
+ 6678 6907
refl 6968
law 6969
subst 6967 6678 6715 6787 6970
subst 6714 6908 6860 6965 6971
subst 6714 6860 6718 6905 6972
subst 6714 6718 6719 6857 6973
subst 6708 114 17 6713 6974
subst 6698 3155 128 6703 6975
mp 6693 6694 6976
intro 6977
mp 6689 928 6978
intro 6979
gen 6980
mp 117 928 6981
intro 6982
dne 6983
mp 6683 928 6984
intro 6985
gen 6986
mp 132 928 6987
intro 6988
dne 6989
intro 6990
intro 6991
gen 6992
gen 6993
gen 6994
gen 6995
mp 159 6677 6996
intro 6997
+ 259 113
+ 6999 1
= 7000 134
imp 7001 80
all 7002
imp 7003 80
+ 777 128
+ 7005 1
= 7006 6999
imp 7007 80
all 7008
imp 7009 80
+ 6999 8
= 7011 134
spec 7008 8 928
+ 7005 18
= 7014 2530
= 7014 3168
= 7014 1
+ 5 3503
+ 1 7018
+ 3155 114
+ 3167 3142
= 1 7021
= 7021 1
+ 2888 2530
+ 6724 2881
= 7025 1
+ 1 3503
+ 5 7027
spec 32 3503 6620
+ 259 2530
+ 5 7030
+ 777 2881
+ 17 7032
= 7033 25
= 7032 1
+ 1 6999
+ 5 7005
= 7037 8
spec 2603 113 2604
refl 7036
law 7040
subst 7038 6999 3503 7039 7041
+ 903 8
+ 5 2733
= 7043 7044
all 7045
spec 34 259 928
spec 7046 1 7047
spec 2487 113 7048
subst 7035 7036 7027 7042 7049
refl 7031
law 7051
subst 7034 7030 7027 7050 7052
+ 6724 1
+ 17 2485
= 7054 7055
spec 6630 259 6631
spec 7056 2530 7057
subst 7026 7031 7028 7053 7058
subst 7026 7028 7019 7029 7059
+ 2888 114
+ 6724 3142
= 7062 7054
refl 7061
law 7064
subst 7063 114 2530 6175 7065
+ 1 3142
= 7021 7067
refl 7020
law 7069
subst 7068 3155 2888 6851 7070
subst 7023 7061 7024 7066 7071
subst 7023 7024 7019 7060 7072
subst 7022 7020 7019 7073 7070
+ 3503 13
+ 3513 2977
= 7076 1
+ 1 2888
+ 113 7078
+ 5 6724
+ 128 7080
= 7081 1
+ 113 2888
+ 1 7083
+ 128 6724
+ 5 7085
= 7086 8
+ 128 25
= 7088 6627
spec 6185 5 6186
spec 7089 259 7090
refl 7084
law 7092
subst 7087 7083 7018 7091 7093
spec 6185 1 6186
spec 3556 2888 7095
subst 7082 7084 7019 7094 7096
+ 259 13
+ 113 7098
+ 777 2977
+ 128 7100
= 7101 129
= 7100 1
+ 1 3155
+ 5 3167
= 7105 8
refl 7104
law 7107
subst 7106 3155 2888 6851 7108
spec 2487 5 7048
subst 7103 7104 7078 7109 7110
refl 7099
law 7112
subst 7102 7098 7078 7111 7113
+ 3513 1
+ 128 2485
= 7115 7116
= 5090 6182
all 7118
spec 23 113 928
spec 7119 259 7120
spec 7117 13 7121
subst 7077 7099 7079 7114 7122
subst 7077 7079 7019 7097 7123
+ 3503 8
+ 3513 18
= 7126 7115
refl 7125
law 7128
subst 7127 8 13 5045 7129
+ 1 18
= 7014 7131
refl 7011
law 7133
subst 7132 6999 3503 7039 7134
subst 7017 7125 7075 7130 7135
subst 7017 7075 7019 7124 7136
subst 7017 7019 7020 7074 7137
subst 7016 114 17 6713 7138
subst 7015 3155 128 6703 7139
mp 7012 7013 7140
intro 7141
mp 7010 928 7142
intro 7143
gen 7144
mp 117 928 7145
intro 7146
dne 7147
mp 7004 928 7148
intro 7149
gen 7150
mp 132 928 7151
intro 7152
dne 7153
intro 7154
intro 7155
gen 7156
gen 7157
gen 7158
gen 7159
mp 146 6998 7160
intro 7161
= 3554 17
spec 4155 8 928
+ 259 18
= 7165 1
= 7165 13
= 1 3153
refl 3142
law 7169
subst 7168 3142 113 928 7170
refl 113
law 7172
subst 1146 113 3142 7171 7173
+ 1 2881
+ 3153 5
= 1 7176
= 7176 1
+ 3031 5
= 7179 1
+ 5 2823
spec 32 128 6620
+ 17 3155
= 7183 25
spec 2475 1 2476
refl 3555
law 7186
subst 7184 129 2823 7185 7187
+ 17 2473
= 3032 7189
spec 6630 128 6631
spec 7190 1 7191
subst 7180 3555 7181 7188 7192
subst 7180 7181 7175 7182 7193
= 7176 13
spec 2475 5 2476
refl 3572
law 7197
subst 7195 3142 2881 7196 7198
subst 7178 6651 7175 7194 7199
subst 7177 3572 7175 7200 7198
+ 128 13
+ 259 2977
= 7203 1
+ 5 3153
= 7205 8
refl 7067
law 7207
subst 7206 3142 2881 7196 7208
spec 2488 1 2489
spec 6184 5 7210
subst 7204 7067 7175 7209 7211
= 7165 2473
refl 3554
law 7214
subst 7213 8 13 5045 7215
subst 7166 7202 7175 7212 7216
subst 7166 7175 3572 7201 7217
subst 7167 3142 113 7174 7218
subst 7166 114 17 6713 7219
mp 7163 7164 7220
intro 7221
mp 4157 928 7222
intro 7223
gen 7224
mp 117 928 7225
intro 7226
dne 7227
mp 3074 928 7228
intro 7229
gen 7230
mp 117 928 7231
intro 7232
dne 7233
intro 7234
intro 7235
gen 7236
gen 7237
gen 7238
mp 127 7162 7239
intro 7240
= 3371 1
spec 107 0 928
= 2312 1
subst 7244 5 1 928 3374
mp 7242 7243 7245
intro 7246
intro 7247
gen 7248
gen 7249
mp 112 7241 7250
intro 7251
= 6192 194
spec 101 51 928
= 1 6
subst 7255 194 217 6212 6385
subst 6197 217 194 7256 6194
mp 7253 7254 7257
intro 7258
gen 7259
mp 104 7252 7260
intro 7261
spec 96 1 928
mp 3 7263 3950
intro 7264
gen 7265
mp 99 7262 7266
intro 7267
= 1539 1
spec 91 0 928
mp 7269 7270 6202
intro 7271
gen 7272
mp 94 7268 7273
intro 7274
* 1 0
= 7276 0
spec 86 0 928
mul0 1
law 7279
mp 7277 7278 7280
intro 7281
gen 7282
mp 89 7275 7283
intro 7284
spec 81 51 928
spec 53 1 928
mp 53 7286 7287
intro 7288
gen 7289
mp 84 7285 7290
intro 7291
* 645 5
= 7293 1
* 1 18
* 5 645
= 7296 1
+ 3458 61
+ 6690 6730
= 7299 1
+ 67 61
+ 149 6730
= 7302 3730
spec 63 1 928
spec 62 5 7304
refl 7301
law 7306
subst 7303 61 56 7305 7307
+ 1 6730
= 7299 7309
spec 62 17 7304
refl 7298
law 7312
subst 7310 3458 67 7311 7313
subst 7300 7301 74 7308 7314
* 5 114
+ 6690 56
= 7316 7317
spec 71 1 928
spec 70 17 7319
spec 7318 5 7320
subst 7297 7298 74 7315 7321
* 645 1
* 1 645
= 7323 7324
spec 63 18 928
spec 7325 1 7326
subst 7294 7295 74 7322 7327
gen 7328
gen 7329
gen 7330
mp 78 7292 7331
intro 7332
* 17 6408
* 17 194
+ 66 7335
= 7334 7336
imp 69 7337
all 7338
* 5 1539
+ 56 1529
= 7340 7341
ind 69
* 17 3371
= 7344 1
= 66 1
+ 56 0
+ 66 0
= 7348 363
= 1 1533
refl 1529
law 7351
subst 7350 1529 0 1542 7352
refl 7347
law 7354
subst 7349 0 1529 7353 7355
= 1 7348
add0 56
law 7358
subst 7357 7347 56 7359 7355
subst 7346 7347 7341 7356 7360
= 7344 67
refl 7340
law 7363
subst 7362 1539 1 6202 7364
subst 7345 56 7341 7361 7365
mp 7342 7343 7366
* 113 6422
= 7368 1
* 17 9
s 18
* 113 7371
= 7372 1
+ 65 17
* 113 18
+ 7375 113
= 7376 1
+ 68 17
+ 499 149
+ 7379 113
= 7380 1
+ 67 17
+ 66 7382
+ 149 113
+ 499 7384
= 7385 500
* 113 6
= 1 7387
mulS 17 1
law 7389
refl 7335
law 7391
subst 7388 7335 7382 7390 7392
refl 7383
law 7394
subst 7386 7382 7335 7393 7395
+ 7379 1
+ 499 3730
= 7397 7398
+ 3996 1
+ 557 8
= 7400 7401
all 7402
spec 23 66 928
spec 7403 67 7404
spec 7399 17 7405
subst 7381 7383 7336 7396 7406
= 7376 2530
refl 7374
law 7409
subst 7408 65 68 928 7410
subst 7377 7378 7336 7407 7411
mulS 17 8
law 7413
subst 7373 7374 7336 7412 7414
= 7368 384
addS 5 1
law 7417
refl 7334
law 7419
subst 7416 6408 9 7418 7420
subst 7369 7370 7336 7415 7421
intro 7422
gen 7423
mp 7339 7367 7424
gen 7425
gen 7426
mp 72 7333 7427
intro 7428
* 5 194
* 194 5
= 7430 7431
imp 62 7432
all 7433
= 7276 48
ind 62
= 1529 1
subst 5985 48 0 2316 5987
subst 7437 0 48 7438 7280
mp 7435 7436 7439
* 17 6
= 7441 1
+ 56 5
+ 66 17
= 7444 1
+ 61 5
* 6 17
= 1 7447
spec 59 1 928
spec 58 5 7449
refl 7431
law 7451
subst 7448 7431 7446 7450 7452
= 7444 42
refl 7443
law 7455
subst 7454 56 61 928 7456
subst 7445 7446 7431 7453 7457
mulS 5 1
law 7459
subst 7442 7443 7431 7458 7460
intro 7461
gen 7462
mp 7434 7440 7463
gen 7464
mp 64 7429 7465
intro 7466
* 6 194
+ 7430 194
= 7468 7469
imp 58 7470
all 7471
+ 7276 0
= 5625 7473
ind 58
= 5629 1
= 1 1530
add0 7276
law 7478
refl 7473
law 7480
subst 7477 7473 7276 7479 7481
= 1 1529
refl 7276
law 7484
subst 7483 7276 0 7280 7485
subst 1755 7276 7473 7482 7486
subst 7476 0 7473 7487 5633
mp 7474 7475 7488
* 169 6
= 7490 1
+ 4190 169
= 7492 1
+ 57 6
+ 66 5
+ 7495 169
= 7496 1
+ 57 5
s 7498
+ 7495 17
s 7500
= 7501 1
+ 7443 1
s 7503
+ 7444 5
s 7505
= 7506 1
+ 7443 194
+ 7444 6
= 7509 6410
= 1 7441
refl 7430
law 7512
subst 7511 7430 7443 7460 7513
refl 7508
law 7515
subst 7510 7443 7430 7514 7516
= 1 7509
addS 7443 1
law 7519
subst 7518 7508 7504 7520 7516
subst 7507 7508 7469 7517 7521
= 7501 194
+ 7495 1
+ 363 5
= 7524 7525
+ 3948 1
+ 500 5
= 7527 7528
all 7529
spec 29 56 928
spec 7530 1 7531
spec 7526 5 7532
refl 7499
law 7534
subst 7523 7498 7503 7533 7535
subst 7502 7504 7469 7522 7536
addS 57 5
law 7538
subst 7497 7499 7469 7537 7539
= 7492 6414
subst 7541 55 57 928 5764
subst 7493 7494 7469 7540 7542
mulS 6 1
law 7544
subst 7491 5762 7469 7543 7545
intro 7546
gen 7547
mp 7472 7489 7548
gen 7549
mp 60 7467 7550
intro 7551
= 6080 1
+ 7276 1
+ 1529 5
= 7555 1
= 7555 13
refl 7554
law 7558
subst 7557 7276 0 7280 7559
subst 7556 2 1 3950 7560
mulS 1 0
law 7562
subst 7553 7554 1 7561 7563
gen 7564
mp 54 7552 7565
intro 7566
* 0 194
= 7568 0
imp 49 7569
all 7570
* 0 0
= 7572 0
ind 49
mul0 0
law 7575
mp 7573 7574 7576
* 0 6
= 7578 1
+ 48 0
+ 724 0
= 7581 1
add0 48
law 7583
subst 7582 48 0 928 7584
mulS 0 1
law 7586
subst 7579 7580 0 7585 7587
intro 7588
gen 7589
mp 7571 7577 7590
mp 50 7567 7591
intro 7592
= 114 25
imp 7594 1570
= 129 8
imp 7596 1649
all 7597
spec 40 17 928
spec 7598 5 7599
spec 7595 1 7600
= 672 1
spec 14 5 6193
subst 7602 13 8 7603 928
subst 3253 42 8 7604 2533
mp 36 7601 7605
intro 7606
gen 7607
gen 7608
gen 7609
mp 47 7593 7610
intro 7611
+ 17 194
= 7613 6408
imp 7614 37
imp 38 7615
all 7616
= 3371 1539
imp 7618 105
ind 38
subst 7244 1539 1 6202 928
subst 573 3371 1 7621 3377
intro 7622
mp 7619 7620 7623
= 6503 9
inj 25 8
law 7626
+ 113 6
= 7628 1
subst 7629 6408 9 7418 928
= 1 7628
addS 17 1
law 7632
refl 7613
law 7634
subst 7631 7613 6503 7633 7635
subst 6506 7613 9 7630 7636
mp 7625 7627 7637
mp 36 928 7638
intro 7639
intro 7640
gen 7641
mp 7617 7624 7642
gen 7643
gen 7644
mp 41 7612 7645
intro 7646
+ 113 18
= 7648 1
+ 645 5
= 7650 1
+ 2977 1
+ 17 114
= 662 7653
spec 6630 17 6631
spec 7654 1 7655
= 7650 13
refl 19
law 7658
subst 7657 18 2977 2991 7659
subst 7651 7652 31 7656 7660
= 1 7650
+ 645 1
+ 113 25
= 7663 7664
spec 3574 5 3575
spec 7665 1 7666
subst 7662 19 20 7667 7659
subst 7649 19 31 7661 7668
gen 7669
gen 7670
gen 7671
mp 35 7647 7672
intro 7673
+ 17 13
+ 136 17
= 1 7676
spec 3574 1 3575
spec 6629 5 7678
refl 26
law 7680
subst 7677 26 7675 7679 7681
= 7648 114
refl 20
law 7684
subst 7683 8 13 5045 7685
subst 7649 7675 26 7682 7686
subst 7651 20 26 7687 7667
gen 7688
gen 7689
gen 7690
mp 30 7674 7691
intro 7692
+ 18 194
+ 17 6408
= 7694 7695
imp 21 7696
all 7697
+ 8 0
+ 5 1539
= 7699 7700
ind 21
+ 18 0
= 7703 1
= 18 25
= 1 3371
refl 1539
law 7707
subst 7706 1539 1 6202 7708
subst 7705 1 1539 7709 3379
add0 8
law 7711
subst 7704 8 7700 7710 7712
mp 7701 7702 7713
+ 645 6
= 7715 1
s 19
s 7650
= 7718 1
s 20
s 7648
= 7721 1
+ 17 9
+ 113 7371
= 7724 114
= 1 6422
subst 7726 6408 9 7418 6480
refl 7723
law 7728
subst 7725 9 6408 7727 7729
= 1 7724
addS 17 8
law 7732
subst 7731 7723 7720 7733 7729
subst 7722 7723 7695 7730 7734
= 7718 194
refl 7717
law 7737
subst 7736 19 20 928 7738
subst 7719 7720 7695 7735 7739
addS 18 1
law 7741
subst 7716 7717 7695 7740 7742
intro 7743
gen 7744
mp 7698 7714 7745
gen 7746
gen 7747
mp 24 7693 7748
intro 7749
+ 194 5
= 6408 7751
imp 14 7752
all 7753
= 1539 2
ind 14
= 1 5080
refl 2
law 7758
subst 7757 2 1 3950 7759
subst 7242 1 2 7760 6202
mp 7755 7756 7761
= 7371 1
s 13
+ 6 17
= 1 7765
spec 11 1 928
spec 10 5 7767
refl 7751
law 7769
subst 7766 7751 7764 7768 7770
= 7371 194
refl 9
law 7773
subst 7772 8 13 928 7774
subst 7763 7764 7751 7771 7775
subst 6423 9 7751 7776 7418
intro 7777
gen 7778
mp 7754 7762 7779
gen 7780
mp 16 7750 7781
intro 7782
+ 6 194
s 6408
= 7784 7785
imp 10 7786
all 7787
+ 194 0
= 7789 6198
ind 10
+ 6 0
= 7792 1
subst 6363 1 1539 7709 6385
add0 194
law 7795
subst 7793 194 6198 7794 7796
mp 7790 7791 7797
+ 169 6
= 7799 1
s 7
s 6424
= 7802 1
s 9
s 7371
= 7805 194
refl 7804
law 7807
subst 7806 9 6408 7727 7808
= 7802 194
refl 7801
law 7811
subst 7810 7 9 928 7812
subst 7803 7804 7785 7809 7813
addS 6 1
law 7815
subst 7800 7801 7785 7814 7816
intro 7817
gen 7818
mp 7788 7798 7819
gen 7820
mp 12 7783 7821
intro 7822
+ 0 194
= 7824 194
imp 3 7825
all 7826
= 1536 0
ind 3
mp 7828 7829 1538
+ 0 6
= 7831 1
s 2
s 5080
= 7834 194
refl 7833
law 7836
subst 7835 2 1 928 7837
addS 0 1
law 7839
subst 7832 7833 194 7838 7840
intro 7841
gen 7842
mp 7827 7830 7843
mp 4 7823 7844"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 4
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 4 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0))) → (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → (n2 = 0))) → (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → (n2 = n1)))))) :=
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
