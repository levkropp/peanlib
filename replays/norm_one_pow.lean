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
v n6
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
* 5 1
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
s 32
+ 72 3
s 39
* 74 5
s 75
= 73 76
imp 77 9
all 78
imp 79 9
* 3 76
+ 81 32
= 13 82
imp 83 9
all 84
imp 85 9
imp 86 9
imp 80 87
imp 88 9
imp 89 9
imp 71 90
imp 91 9
imp 92 9
imp 22 93
imp 94 9
imp 95 9
all 96
imp 97 9
imp 98 9
all 99
imp 100 9
= 3 1
imp 101 102
all 103
all 104"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
+ 51 1
= 415 6
imp 416 89
all 417
imp 418 89
all 419
= 264 17
imp 421 89
all 422
imp 423 89
imp 424 89
imp 263 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
all 431
imp 301 292
all 433
all 434
all 435
all 436
imp 292 89
all 438
imp 439 89
all 440
all 441
all 442
s 362
= 169 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
= 452 368
imp 453 89
all 454
imp 455 89
+ 373 450
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 292 464
imp 448 465
all 466
all 467
s 223
* 469 5
s 470
= 386 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 357 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 449
imp 497 89
all 498
imp 499 89
v n8
* 5 501
s 502
+ 503 1
= 504 368
imp 505 89
all 506
imp 507 89
+ 373 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 292 516
imp 500 517
all 518
all 519
* 226 5
s 521
= 386 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 112
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
imp 520 536
imp 537 89
imp 538 89
imp 357 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 1 112
= 5 548
imp 549 89
imp 547 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 496 555
all 556
all 557
all 558
= 224 522
imp 560 89
all 561
imp 562 89
+ 527 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 520 572
imp 573 89
imp 574 89
imp 357 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 547 104
imp 583 584
all 585
all 586
all 587
all 588
* 5 225
s 590
+ 591 1
= 592 368
imp 593 89
all 594
imp 595 89
+ 373 590
= 127 597
imp 598 89
all 599
imp 600 89
imp 601 89
imp 596 602
imp 603 89
imp 292 604
imp 361 605
all 606
all 607
imp 357 89
imp 608 609
imp 610 89
imp 611 89
imp 357 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
all 620
= 415 17
imp 622 89
all 623
imp 624 89
= 415 5
imp 626 89
all 627
imp 628 89
= 415 69
imp 630 89
all 631
imp 632 89
imp 629 633
imp 625 634
all 635
all 636
* 112 1
= 638 17
imp 639 89
all 640
imp 641 89
= 638 69
imp 643 89
all 644
imp 645 89
imp 642 646
all 647
all 648
all 649
imp 173 108
all 651
all 652
= 25 69
imp 654 89
all 655
imp 656 89
imp 629 657
all 658
all 659
= 8 112
imp 661 89
all 662
imp 663 89
= 59 17
imp 665 89
all 666
imp 667 89
imp 664 668
imp 629 669
all 670
imp 121 89
imp 671 672
imp 673 89
imp 674 89
imp 629 675
imp 676 89
imp 677 89
all 678
imp 679 89
all 680
all 681
imp 629 197
all 683
* 5 5
* 5 685
s 686
= 58 687
imp 688 89
all 689
imp 690 89
imp 629 691
all 692
* 112 17
* 694 59
* 148 70
= 695 696
all 697
all 698
all 699
all 700
= 415 127
imp 702 89
all 703
imp 704 89
= 8 127
imp 706 89
all 707
imp 708 89
= 59 225
imp 710 89
all 711
imp 712 89
imp 709 713
imp 629 714
all 715
= 25 112
imp 717 89
all 718
imp 719 89
* 168 225
s 721
* 722 5
* 246 225
s 724
* 725 1
s 726
= 723 727
imp 728 89
all 729
imp 730 89
imp 731 89
all 732
imp 733 89
imp 219 734
imp 720 735
imp 716 736
imp 705 737
all 738
all 739
all 740
all 741
s 70
* 5 743
+ 744 1
* 17 745
s 746
s 69
* 748 743
= 747 749
all 750
all 751
all 752
= 59 112
imp 754 89
all 755
imp 756 89
imp 204 757
imp 629 758
all 759
= 7 112
imp 761 89
all 762
imp 763 89
* 6 127
s 765
* 766 1
* 308 17
s 768
= 767 769
imp 770 89
all 771
imp 772 89
imp 764 773
all 774
imp 775 89
all 776
imp 777 89
imp 760 778
imp 625 779
all 780
all 781
s 251
+ 694 5
* 783 784
+ 17 785
* 1 784
+ 787 17
* 788 246
+ 789 5
= 786 790
all 791
all 792
all 793
all 794
* 308 1
= 796 5
imp 797 89
all 798
imp 799 89
+ 225 5
= 801 314
imp 802 89
all 803
imp 804 89
imp 805 89
imp 312 806
imp 807 89
imp 800 808
imp 321 809
all 810
all 811
all 812
all 813
all 814
= 415 112
imp 816 89
all 817
imp 818 89
= 59 127
imp 820 89
all 821
imp 822 89
imp 664 823
imp 629 824
all 825
= 5 314
imp 827 89
all 828
imp 829 89
imp 830 89
imp 312 831
imp 832 89
= 169 225
imp 834 89
all 835
imp 836 89
* 168 362
s 838
= 7 839
imp 840 89
all 841
imp 842 89
* 1 839
+ 844 5
= 449 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 843 850
imp 851 89
= 112 845
imp 853 89
all 854
imp 855 89
imp 856 89
imp 843 857
imp 858 89
imp 852 859
imp 837 860
all 861
all 862
imp 863 89
imp 833 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 664 869
imp 826 870
imp 819 871
all 872
all 873
all 874
all 875
imp 292 709
all 877
all 878
all 879
all 880
= 128 5
imp 882 89
all 883
imp 884 89
* 168 127
s 886
= 7 887
imp 888 89
all 889
imp 890 89
* 1 887
+ 892 5
= 112 893
imp 894 89
all 895
imp 896 89
imp 897 89
imp 891 898
imp 899 89
imp 852 900
imp 837 901
all 902
all 903
imp 904 89
all 905
imp 906 89
imp 885 907
imp 671 908
imp 629 909
all 910
all 911
all 912
all 913
s 231
= 386 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 112
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
= 169 362
imp 929 89
all 930
imp 931 89
* 168 449
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 501 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 292
imp 932 948
all 949
all 950
imp 951 89
imp 928 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
all 960
all 961
all 962
all 963
* 168 501
s 965
= 7 966
imp 967 89
all 968
imp 969 89
v n9
* 1 966
+ 972 5
= 971 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 970 978
imp 979 89
imp 980 852
imp 837 981
all 982
all 983
= 169 112
imp 985 89
all 986
imp 987 89
= 225 893
imp 989 89
all 990
imp 991 89
imp 992 89
imp 891 993
imp 994 89
imp 995 852
imp 988 996
imp 984 997
all 998
all 999
all 1000
all 1001
all 1002
all 1003
all 1004
imp 932 465
all 1006
all 1007
imp 928 89
imp 1008 1009
imp 1010 89
imp 1011 89
imp 357 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
* 112 225
s 1021
+ 1022 1
= 1023 471
imp 1024 89
all 1025
imp 1026 89
+ 476 1021
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1027 1033
imp 1034 89
imp 1035 89
imp 468 1036
imp 1037 89
imp 1038 89
imp 357 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1020 1047
all 1048
all 1049
all 1050
* 5 51
s 1052
+ 1053 1
= 1054 368
imp 1055 89
all 1056
imp 1057 89
+ 373 1052
= 127 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1058 1064
imp 1065 89
imp 292 1066
imp 837 1067
all 1068
all 1069
* 246 5
s 1071
= 342 1072
imp 1073 89
all 1074
imp 1075 89
* 1 1072
+ 1077 51
= 17 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1076 1083
imp 1084 89
imp 1085 89
imp 1070 1086
imp 1087 89
imp 1088 89
imp 357 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
all 1097
imp 932 1067
all 1099
all 1100
= 342 915
imp 1102 89
all 1103
imp 1104 89
+ 920 51
= 17 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1105 1111
imp 1112 89
imp 1113 89
imp 1101 1114
imp 1115 89
imp 1116 89
imp 357 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1101 1009
imp 1126 89
imp 1127 89
imp 357 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 500 1067
all 1137
all 1138
imp 1139 572
imp 1140 89
imp 1141 89
imp 357 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1139 536
imp 1151 89
imp 1152 89
imp 357 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 104
imp 1150 1162
= 169 501
imp 1164 89
all 1165
imp 1166 89
imp 1167 1067
all 1168
all 1169
* 444 5
s 1171
= 224 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 127
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1170 1186
imp 1187 89
imp 1188 89
imp 357 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
= 386 1172
imp 1198 89
all 1199
imp 1200 89
+ 1177 112
= 17 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1201 1207
imp 1208 89
imp 1209 89
imp 1170 1210
imp 1211 89
imp 1212 89
imp 357 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 104
imp 1197 1222
all 1223
all 1163
all 1225
hyp
spec 588 51 1227
spec 1226 5 1228
spec 1224 1 1229
spec 1163 51 1230
mp 1136 1231 1227
spec 1097 5 1227
mp 1125 1232 1233
intro 1234
gen 1235
gen 1236
intro 1237
= 169 226
imp 1239 89
all 1240
imp 1241 89
imp 1242 1067
all 1243
all 1244
s 246
* 1246 5
s 1247
= 342 1248
imp 1249 89
all 1250
imp 1251 89
* 1 1248
+ 1253 51
= 17 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1252 1259
imp 1260 89
imp 1261 89
imp 1245 1262
imp 1263 89
imp 1264 89
imp 357 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1097 1273
all 1274
imp 361 1067
all 1276
all 1277
imp 1278 609
imp 1279 89
imp 1280 89
imp 357 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
ind 1097
spec 620 51 1227
mp 1289 1290 1291
imp 448 1067
all 1293
all 1294
imp 1295 485
imp 1296 89
imp 1297 89
imp 357 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
* 51 51
spec 56 51 1227
* 112 51
s 1309
+ 1310 1
= 1311 471
imp 1312 89
all 1313
imp 1314 89
+ 476 1309
= 17 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1315 1321
imp 1322 89
imp 1323 89
imp 1295 1324
imp 1325 89
imp 1326 89
imp 357 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1136 1335
all 1336
spec 1050 51 1227
spec 1337 1 1338
spec 1336 51 1339
mp 1097 1340 1227
subst 1306 1307 51 1308 1341
intro 1342
gen 1343
mp 1275 1292 1344
mp 1098 1238 1345
intro 1346
s 449
= 169 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 517
all 1353
all 1354
* 127 362
s 1356
+ 1357 1
s 226
* 1359 5
s 1360
= 1358 1361
imp 1362 89
all 1363
imp 1364 89
* 1 1361
+ 1366 1356
= 17 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1365 1372
imp 1373 89
imp 1374 89
imp 1355 1375
imp 1376 89
imp 1377 89
imp 357 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
s 501
= 169 1387
imp 1388 89
all 1389
imp 1390 89
* 5 971
s 1392
+ 1393 1
= 1394 368
imp 1395 89
all 1396
imp 1397 89
+ 373 1392
= 127 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1398 1404
imp 1405 89
imp 292 1406
imp 1391 1407
all 1408
all 1409
* 225 449
s 1411
+ 1412 1
s 444
* 1414 5
s 1415
= 1413 1416
imp 1417 89
all 1418
imp 1419 89
* 1 1416
+ 1421 1411
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1420 1427
imp 1428 89
imp 1429 89
imp 1410 1430
imp 1431 89
imp 1432 89
imp 357 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
= 7 722
imp 1442 89
all 1443
imp 1444 89
* 1 722
+ 1446 5
= 362 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 1445 1452
imp 1453 89
imp 1454 292
imp 1391 1455
all 1456
all 1457
imp 1458 89
imp 1429 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
s 1348
* 1467 5
s 1468
= 386 1469
imp 1470 89
all 1471
imp 1472 89
* 1 1469
+ 1474 112
= 17 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1473 1480
imp 1481 89
s 971
= 169 1483
imp 1484 89
all 1485
imp 1486 89
imp 852 292
imp 1487 1488
all 1489
all 1490
imp 1491 89
imp 1482 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
* 17 127
= 971 940
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 938 1506
imp 1507 89
imp 1508 292
imp 932 1509
all 1510
all 1511
imp 1512 89
imp 928 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
all 1521
all 1522
spec 963 5 1227
spec 1523 1 1524
spec 961 246 1525
spec 1500 1501 1526
v n10
* 5 1528
s 1529
+ 1530 1
= 1531 368
imp 1532 89
all 1533
imp 1534 89
+ 373 1529
= 127 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1535 1541
imp 1542 89
imp 292 1543
imp 1487 1544
all 1545
all 1546
* 362 501
s 1548
+ 1549 1
= 1550 1469
imp 1551 89
all 1552
imp 1553 89
+ 1474 1548
= 17 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1554 1560
imp 1561 89
imp 1562 89
imp 1547 1563
imp 1564 89
imp 1565 89
imp 357 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
s 1528
= 169 1575
imp 1576 89
all 1577
imp 1578 89
v n11
* 5 1580
s 1581
+ 1582 1
= 1583 368
imp 1584 89
all 1585
imp 1586 89
+ 373 1581
= 127 1588
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
imp 1587 1593
imp 1594 89
imp 292 1595
imp 1579 1596
all 1597
all 1598
* 449 971
s 1600
+ 1601 1
s 1387
* 1603 5
s 1604
= 1602 1605
imp 1606 89
all 1607
imp 1608 89
* 1 1605
+ 1610 1600
= 17 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1609 1616
imp 1617 89
imp 1618 89
imp 1599 1619
imp 1620 89
imp 1621 89
imp 357 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
= 112 350
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 348 1635
imp 1636 89
= 225 285
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 283 1642
imp 1643 89
= 225 1536
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1535 1649
imp 1650 89
imp 1644 1651
imp 1487 1652
all 1653
all 1654
= 112 1555
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1554 1660
imp 1661 89
imp 1662 89
imp 1655 1663
imp 1664 89
imp 1665 89
imp 1637 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
spec 1628 5 1227
spec 1669 1 1227
* 51 112
s 1674
= 342 1675
imp 1676 89
all 1677
imp 1678 89
* 1 1675
+ 1680 51
= 127 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1679 1686
imp 1687 89
= 415 444
imp 1689 89
all 1690
imp 1691 89
= 415 1348
imp 1693 89
all 1694
imp 1695 89
* 51 127
s 1697
= 7 1698
imp 1699 89
all 1700
imp 1701 89
* 1 1698
+ 1703 5
= 225 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1702 1709
imp 1710 89
* 51 17
s 1712
= 7 1713
imp 1714 89
all 1715
imp 1716 89
* 1 1713
+ 1718 5
= 112 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1717 1724
imp 1725 89
imp 1711 1726
imp 1696 1727
spec 1457 0 1227
spec 1728 51 1729
spec 419 225 1227
mp 1692 1730 1731
mp 1688 1732 1227
mp 357 1227 1733
= 5 449
imp 1735 89
* 366 225
s 1737
= 1394 1738
imp 1739 89
all 1740
imp 1741 89
* 1 1738
+ 1743 1392
= 362 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1742 1749
imp 1750 89
+ 366 1
= 1752 1387
imp 1753 89
all 1754
imp 1755 89
+ 1246 1
= 1757 1483
imp 1758 89
all 1759
imp 1760 89
* 1246 362
s 1762
= 7 1763
imp 1764 89
all 1765
imp 1766 89
* 1 1763
+ 1768 5
= 449 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 1767 1774
imp 1775 89
* 1246 127
s 1777
= 7 1778
imp 1779 89
all 1780
imp 1781 89
* 1 1778
+ 1783 5
= 225 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1782 1789
imp 1790 89
imp 1776 1791
imp 1761 1792
* 1 501
imp 947 1454
imp 1579 1795
all 1796
spec 1797 6 1227
spec 1793 1794 1798
= 386 5
imp 1800 89
all 1801
imp 1802 89
= 1757 6
imp 1804 89
all 1805
imp 1806 89
imp 1803 1807
spec 175 6 1227
spec 1808 449 1809
mp 1167 1810 1227
mp 1756 1799 1811
= 386 971
imp 1813 89
all 1814
imp 1815 89
* 246 362
s 1817
= 7 1818
imp 1819 89
all 1820
imp 1821 89
* 1 1818
+ 1823 5
= 449 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1822 1829
imp 1830 89
= 1531 1763
imp 1832 89
all 1833
imp 1834 89
+ 1768 1529
= 449 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1835 1841
imp 1842 89
imp 1831 1843
imp 1816 1844
= 169 1528
imp 1846 89
all 1847
imp 1848 89
* 366 449
s 1850
= 1583 1851
imp 1852 89
all 1853
imp 1854 89
* 1 1851
+ 1856 1581
= 501 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1855 1862
imp 1863 89
imp 947 1864
imp 1849 1865
all 1866
spec 1867 5 1227
spec 1845 1 1868
mp 1167 1869 1227
all 1797
s 1580
= 169 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 981
all 1877
all 1878
= 386 1483
imp 1880 89
all 1881
imp 1882 89
imp 333 1831
imp 1883 1884
imp 1879 1885
v n12
s 1887
= 169 1888
imp 1889 89
all 1890
imp 1891 89
* 168 971
s 1893
= 7 1894
imp 1895 89
all 1896
imp 1897 89
* 1 1894
+ 1899 5
= 1528 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1898 1905
imp 1906 89
imp 1907 947
imp 1892 1908
all 1909
all 1910
imp 1454 947
imp 1579 1912
imp 1911 1913
all 1914
* 168 1528
s 1916
= 7 1917
imp 1918 89
all 1919
imp 1920 89
* 1 1917
+ 1922 5
= 1580 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1921 1928
imp 1929 89
imp 1930 980
imp 837 1931
all 1932
all 1933
imp 852 980
imp 988 1935
imp 1934 1936
all 1937
all 1938
* 168 1580
s 1940
= 7 1941
imp 1942 89
all 1943
imp 1944 89
* 1 1941
+ 1946 5
= 1887 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1945 1952
imp 1953 89
= 1528 845
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 843 1959
imp 1960 89
imp 1954 1961
imp 837 1962
all 1963
all 1964
= 501 893
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 891 1970
imp 1971 89
imp 1972 1907
imp 988 1973
imp 1965 1974
all 1975
all 1976
all 1977
* 168 1887
s 1979
= 7 1980
imp 1981 89
all 1982
imp 1983 89
v n13
* 1 1980
+ 1986 5
= 1985 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 1984 1992
imp 1993 89
imp 1994 852
imp 837 1995
all 1996
all 1997
imp 995 1930
imp 988 1999
imp 1998 2000
all 2001
all 2002
all 2003
all 2004
v n14
= 2006 973
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 970 2011
imp 2012 89
imp 2013 852
imp 837 2014
all 2015
all 2016
= 1887 845
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 843 2022
imp 2023 89
imp 995 2024
imp 988 2025
imp 2017 2026
all 2027
all 2028
all 2029
all 2030
all 2031
spec 1004 225 1227
spec 2032 127 2033
spec 2005 112 2034
spec 1978 17 2035
spec 1939 1348 2036
spec 1915 5 2037
spec 1886 1 2038
mp 1871 2039 1227
mp 1391 2040 1227
mp 292 2041 1227
mp 1454 1870 2042
mp 1751 1812 2043
intro 2044
= 25 501
imp 2046 89
all 2047
imp 2048 89
= 17 1
imp 2050 89
imp 2051 1803
imp 121 2052
spec 210 5 1227
spec 2053 449 2054
= 386 6
imp 2056 89
all 2057
imp 2058 89
imp 2059 121
spec 652 5 1227
spec 2060 449 2061
mp 1391 2062 1227
mp 2049 2055 2063
mp 1736 2064 1227
mp 1167 2045 2065
mp 1406 1227 2066
intro 2067
* 17 1528
s 2069
+ 2070 1
s 6
* 2072 127
s 2073
= 2071 2074
imp 2075 89
all 2076
imp 2077 89
* 1 2074
+ 2079 2069
= 225 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2078 2085
imp 2086 89
= 1 17
refl 5
law 2089
subst 2088 5 449 1227 2090
s 1483
* 2092 127
s 2093
= 1531 2094
imp 2095 89
all 2096
imp 2097 89
* 1 2094
+ 2099 1529
= 225 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2098 2105
imp 2106 89
* 1387 112
s 2108
= 7 2109
imp 2110 89
all 2111
imp 2112 89
* 1 2109
+ 2114 5
= 127 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2113 2120
imp 2121 89
+ 1348 1
= 2123 2109
imp 2124 89
all 2125
imp 2126 89
+ 2114 449
= 127 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2127 2133
imp 2134 89
+ 1387 1
* 1483 127
s 2137
= 2136 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 501
= 225 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
= 7 2138
imp 2152 89
all 2153
imp 2154 89
+ 2143 5
= 225 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
= 449 1
imp 2163 2164
imp 2151 2165
* 1575 225
s 2167
= 169 2168
imp 2169 89
all 2170
imp 2171 89
* 1 2168
+ 2173 17
= 362 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2172 2179
imp 2180 89
= 7 2168
imp 2182 89
all 2183
imp 2184 89
+ 2173 5
= 362 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2185 2191
imp 2192 89
imp 2193 104
imp 2181 2194
all 2195
= 169 1818
imp 2197 89
all 2198
imp 2199 89
+ 1823 17
= 449 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2200 2206
imp 2207 89
imp 1831 104
imp 2208 2209
all 2210
all 2211
= 501 314
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 312 2217
imp 2218 89
= 501 326
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 325 2224
imp 2225 89
imp 2226 104
imp 2219 2227
all 2228
all 2229
all 2230
spec 339 112 1227
spec 2231 17 2232
spec 2212 449 2233
spec 2196 362 2234
spec 2166 1 2235
* 1387 225
s 2237
= 2123 2238
imp 2239 89
all 2240
imp 2241 89
* 1 2238
+ 2243 449
= 362 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2242 2249
imp 2250 89
= 2136 1387
imp 2252 89
all 2253
imp 2254 89
+ 1483 1
= 2256 1483
imp 2257 89
all 2258
imp 2259 89
* 1483 362
s 2261
= 7 2262
imp 2263 89
all 2264
imp 2265 89
* 1 2262
+ 2267 5
= 449 2268
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 2266 2273
imp 2274 89
imp 2275 2163
imp 2260 2276
spec 1797 449 1227
spec 2277 362 2278
spec 92 1348 1227
mp 2255 2279 2280
mp 2251 2281 1227
mp 2135 2236 2282
= 169 766
imp 2284 89
all 2285
imp 2286 89
* 1 766
+ 2288 17
= 225 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2287 2294
imp 2295 89
subst 2296 5 449 1227 1227
mp 2122 2283 2297
subst 2107 362 1 2298 1227
subst 2087 449 5 2091 2299
mp 1406 1227 2300
intro 2301
mp 1736 2068 2302
intro 2303
dne 2304
intro 2305
intro 2306
gen 2307
gen 2308
mp 1410 1227 2309
mp 1429 2310 1227
intro 2311
mp 1432 1734 2312
intro 2313
mp 1435 1673 2314
intro 2315
mp 1671 1672 2316
intro 2317
intro 2318
mp 1458 1227 1227
intro 2320
intro 2321
mp 1460 1227 2322
intro 2323
dne 2324
mp 1458 2319 2325
intro 2326
mp 1429 1227 1227
intro 2328
intro 2329
mp 1460 1227 2330
intro 2331
dne 2332
mp 1429 2327 2333
intro 2334
mp 1461 2335 1227
mp 1630 1227 2336
intro 2337
gen 2338
mp 1463 1227 2339
intro 2340
dne 2341
mp 1574 1227 2342
intro 2343
gen 2344
mp 1466 1527 2345
intro 2346
dne 2347
intro 2348
mp 928 1227 1227
intro 2350
intro 2351
mp 1010 1227 2352
intro 2353
dne 2354
mp 928 2349 2355
intro 2356
mp 1008 1227 1227
intro 2358
intro 2359
mp 1010 1227 2360
intro 2361
dne 2362
mp 1008 2357 2363
intro 2364
mp 1011 1227 1227
intro 2366
intro 2367
mp 1013 1227 2368
intro 2369
dne 2370
mp 1011 2365 2371
intro 2372
mp 357 1227 1227
intro 2374
intro 2375
mp 1013 1227 2376
intro 2377
dne 2378
mp 357 2373 2379
intro 2380
mp 1014 2381 1227
mp 1441 1227 2382
intro 2383
gen 2384
mp 1016 1227 2385
intro 2386
dne 2387
mp 1386 1227 2388
intro 2389
gen 2390
mp 1019 1227 2391
intro 2392
dne 2393
intro 2394
gen 2395
gen 2396
gen 2397
mp 1051 1347 2398
intro 2399
* 246 449
s 2401
= 7 2402
imp 2403 89
all 2404
imp 2405 89
* 1 2402
+ 2407 5
= 501 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2406 2413
imp 2414 89
imp 2415 89
all 2416
imp 980 89
all 2418
imp 2419 89
= 1528 285
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 283 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
all 2430
spec 442 362 1227
spec 2431 225 2432
spec 2420 5 2433
= 169 2402
imp 2435 89
all 2436
imp 2437 89
+ 2407 17
= 501 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2438 2444
imp 2445 89
* 223 501
s 2447
= 7 2448
imp 2449 89
all 2450
imp 2451 89
* 1 2448
+ 2453 5
= 971 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2452 2459
imp 2460 89
= 169 725
imp 2462 89
all 2463
imp 2464 89
* 1 725
+ 2466 17
= 362 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2465 2472
imp 2473 89
= 7 725
imp 2475 89
all 2476
imp 2477 89
+ 2466 5
= 362 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2478 2484
imp 2485 89
* 223 362
s 2487
= 169 2488
imp 2489 89
all 2490
imp 2491 89
* 1 2488
+ 2493 17
= 449 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2492 2499
imp 2500 89
= 7 2488
imp 2502 89
all 2503
imp 2504 89
+ 2493 5
= 449 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2505 2511
imp 2512 89
imp 2513 104
imp 2501 2514
* 226 449
s 2516
= 169 2517
imp 2518 89
all 2519
imp 2520 89
* 1 2517
+ 2522 17
= 501 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
= 7 2517
imp 2531 89
all 2532
imp 2533 89
+ 2522 5
= 501 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2534 2540
imp 2541 89
imp 2542 104
imp 2530 2543
all 2544
* 246 501
s 2546
= 169 2547
imp 2548 89
all 2549
imp 2550 89
* 1 2547
+ 2552 17
= 971 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2551 2558
imp 2559 89
= 7 2547
imp 2561 89
all 2562
imp 2563 89
+ 2552 5
= 971 2565
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 2564 2570
imp 2571 89
imp 2572 104
imp 2560 2573
all 2574
all 2575
= 1528 314
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 312 2581
imp 2582 89
= 1528 326
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 325 2588
imp 2589 89
imp 2590 104
imp 2583 2591
all 2592
all 2593
all 2594
spec 339 225 1227
spec 2595 127 2596
spec 2576 17 2597
spec 2545 1 2598
spec 2515 5 2599
= 386 127
imp 2601 89
all 2602
imp 2603 89
= 224 225
imp 2605 89
all 2606
imp 2607 89
imp 2461 2513
imp 2608 2609
imp 932 1908
all 2611
spec 2612 17 1227
spec 2610 1 2613
mp 2604 2614 1227
mp 2415 2615 1227
mp 2486 2600 2616
mp 2474 2617 1227
subst 2461 1 5 2618 1227
mp 2446 1227 2619
intro 2620
gen 2621
mp 2417 2434 2622
intro 2623
dne 2624
intro 2625
intro 2626
intro 2627
gen 2628
gen 2629
gen 2630
gen 2631
gen 2632
gen 2633
gen 2634
mp 1005 2400 2635
intro 2636
imp 709 668
imp 629 2638
all 2639
+ 225 17
+ 2641 1
= 2642 5
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
imp 2649 89
imp 629 2650
imp 2651 89
imp 2652 89
all 2653
+ 362 112
+ 2655 1
= 2656 5
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 671 2661
imp 2662 89
imp 2663 89
imp 629 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
spec 681 113 1227
spec 2669 5 2670
imp 980 292
imp 500 2672
all 2673
all 2674
imp 2675 89
imp 571 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 947 900
imp 932 2685
all 2686
all 2687
imp 2688 89
all 2689
+ 225 1
= 2691 5
imp 2692 89
all 2693
imp 2694 89
= 8 225
imp 2696 89
all 2697
imp 2698 89
imp 2699 668
imp 629 2700
all 2701
+ 362 1
= 2703 5
imp 2704 89
all 2705
imp 2706 89
imp 980 900
imp 500 2708
all 2709
all 2710
imp 2711 89
all 2712
imp 2713 89
imp 2707 2714
imp 2702 2715
imp 629 2716
+ 449 1
= 2718 5
imp 2719 89
all 2720
imp 2721 89
imp 1907 900
imp 837 2723
all 2724
all 2725
imp 2726 89
all 2727
imp 2728 89
imp 2722 2729
imp 671 2730
imp 629 2731
all 2732
+ 501 1
= 2734 5
imp 2735 89
all 2736
imp 2737 89
= 1580 845
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 843 2743
imp 2744 89
imp 2745 900
imp 837 2746
all 2747
all 2748
imp 2749 89
all 2750
imp 2751 89
imp 2738 2752
imp 671 2753
imp 629 2754
all 2755
all 2756
spec 913 127 1227
spec 2757 112 2758
spec 2733 17 2759
spec 2717 1 2760
mp 629 2761 1227
mp 2640 2762 1227
= 2691 2641
imp 2764 89
all 2765
imp 2766 89
= 2703 2655
imp 2768 89
all 2769
imp 2770 89
imp 2660 2707
imp 2771 2772
= 2718 17
imp 2774 89
all 2775
imp 2776 89
imp 108 2722
imp 2777 2778
all 2779
+ 127 5
spec 125 127 1227
spec 2780 2781 2782
spec 2773 1 2783
= 2781 2781
spec 2765 5 1227
refl 2781
law 2787
mp 2785 2786 2788
intro 2789
mp 2767 2784 2790
mp 2646 2791 1227
mp 2695 2763 2792
+ 226 1
= 2794 1172
imp 2795 89
all 2796
imp 2797 89
+ 1177 225
= 17 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 2798 2804
imp 2805 89
imp 1907 292
imp 1167 2807
all 2808
all 2809
imp 2810 89
imp 2806 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
* 226 112
s 2820
= 224 2821
imp 2822 89
all 2823
imp 2824 89
* 1 2821
+ 2826 127
= 5 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2825 2832
imp 2833 89
= 127 1447
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 1445 2839
imp 2840 89
= 112 1447
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 1445 2846
imp 2847 89
imp 2841 2848
imp 500 2849
all 2850
all 2851
imp 2852 89
imp 2834 2853
imp 2854 89
imp 2855 89
all 2856
imp 2699 757
imp 629 2858
all 2859
= 8 362
imp 2861 89
all 2862
imp 2863 89
imp 2864 823
imp 629 2865
all 2866
* 444 127
s 2868
= 169 2869
imp 2870 89
all 2871
imp 2872 89
* 1 2869
+ 2874 17
= 5 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
imp 2873 2880
imp 2881 89
= 225 845
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 843 2887
imp 2888 89
imp 2889 859
imp 1167 2890
all 2891
all 2892
imp 2893 89
imp 2882 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 664 2899
imp 2867 2900
imp 819 2901
imp 664 713
imp 629 2903
all 2904
= 5 2467
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2465 2910
imp 2911 89
= 362 940
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 938 2917
imp 2918 89
= 112 940
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 938 2924
imp 2925 89
imp 2919 2926
imp 837 2927
all 2928
all 2929
imp 2930 89
imp 2912 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 709 2936
imp 2905 2937
imp 705 2938
all 2939
spec 875 1 1227
spec 874 5 2941
spec 2940 112 2942
spec 2902 17 2943
mp 625 2944 1227
mp 2860 2945 1227
= 2656 17
imp 2947 89
all 2948
imp 2949 89
= 113 2655
imp 2951 89
all 2952
imp 2953 89
+ 449 127
= 128 2955
imp 2956 89
all 2957
imp 2958 89
+ 2955 1
= 2960 5
imp 2961 89
all 2962
imp 2963 89
imp 2964 885
imp 2959 2965
= 2691 17
imp 2967 89
all 2968
imp 2969 89
imp 108 2695
imp 2970 2971
all 2972
spec 125 17 1227
spec 2973 2641 2974
spec 2966 5 2975
+ 17 225
= 2977 2641
spec 2952 225 1227
+ 1 112
= 113 2980
spec 15 17 1227
spec 2981 225 2982
mp 2978 2979 2983
intro 2984
mp 2954 2976 2985
mp 2950 2986 1227
mp 117 2946 2987
+ 444 1
* 1348 5
s 2990
= 2989 2991
imp 2992 89
all 2993
imp 2994 89
* 1 2991
+ 2996 362
= 17 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2995 3002
imp 3003 89
= 169 971
imp 3005 89
all 3006
imp 3007 89
imp 1930 292
imp 3008 3009
all 3010
all 3011
imp 3012 89
imp 3004 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
spec 3019 1 1227
imp 980 2848
imp 500 3023
all 3024
all 3025
imp 3026 89
imp 2834 3027
imp 3028 89
spec 2814 17 1227
mp 2834 1227 1227
= 386 501
imp 3032 89
all 3033
imp 3034 89
= 225 1824
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 1822 3040
imp 3041 89
= 127 1824
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 1822 3047
imp 3048 89
imp 3042 3049
imp 3035 3050
= 225 940
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 938 3056
imp 3057 89
imp 2919 3058
imp 3008 3059
all 3060
spec 3061 5 1227
spec 3051 1 3062
mp 500 3063 1227
* 246 971
s 3065
= 7 3066
imp 3067 89
all 3068
imp 3069 89
* 1 3066
+ 3071 5
= 1528 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3070 3077
imp 3078 89
imp 3079 3042
imp 3035 3080
imp 1930 2919
imp 3008 3082
all 3083
spec 3084 5 1227
spec 3081 1 3085
mp 500 3086 1227
mp 980 3087 1227
mp 2841 3064 3088
intro 3089
intro 3090
gen 3091
gen 3092
mp 3026 3031 3093
intro 3094
mp 3029 3030 3095
intro 3096
mp 2816 3022 3097
intro 3098
intro 3099
mp 2852 1227 1227
intro 3101
intro 3102
mp 2854 1227 3103
intro 3104
dne 3105
mp 2852 3100 3106
intro 3107
intro 3031
intro 3109
mp 2854 1227 3110
intro 3111
dne 3112
mp 2834 3108 3113
intro 3114
mp 2855 3115 1227
mp 3021 1227 3116
intro 3117
gen 3118
mp 2857 2988 3119
intro 3120
dne 3121
mp 2819 1227 3122
intro 3123
gen 3124
mp 2690 2793 3125
intro 3126
dne 3127
intro 3128
mp 2646 1227 1227
intro 3130
intro 3131
mp 2648 1227 3132
intro 3133
dne 3134
mp 2646 3129 3135
intro 3136
mp 2640 1227 1227
intro 3138
intro 3139
mp 2648 1227 3140
intro 3141
dne 3142
mp 2640 3137 3143
intro 3144
mp 2649 1227 1227
intro 3146
intro 3147
mp 2651 1227 3148
intro 3149
dne 3150
mp 2649 3145 3151
intro 3152
mp 629 1227 1227
intro 3154
intro 3155
mp 2651 1227 3156
intro 3157
dne 3158
mp 629 3153 3159
intro 3160
mp 2652 3161 1227
mp 2684 1227 3162
intro 3163
gen 3164
mp 2654 2671 3165
intro 3166
dne 3167
gen 3168
gen 3169
gen 3170
gen 3171
mp 964 2637 3172
intro 3173
= 169 127
imp 3175 89
all 3176
imp 3177 89
imp 947 2848
imp 3178 3179
all 3180
all 3181
imp 3182 89
all 3183
imp 3184 89
imp 664 3185
all 3186
= 25 17
imp 3188 89
all 3189
imp 3190 89
spec 3186 5 1227
spec 92 5 1227
mp 3191 3192 3193
intro 3194
= 169 223
imp 3196 89
all 3197
imp 3198 89
imp 3199 3179
all 3200
all 3201
imp 3202 89
all 3203
imp 3204 89
imp 764 3205
imp 3186 3206
all 3207
= 2 17
imp 3209 89
all 3210
imp 3211 89
imp 361 901
all 3213
all 3214
imp 3215 89
all 3216
imp 3217 89
imp 3212 3218
ind 3186
= 0 285
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 283 3225
imp 3226 89
imp 1454 3227
imp 361 3228
all 3229
all 3230
spec 3216 0 1227
= 169 17
imp 3233 89
all 3234
imp 3235 89
spec 181 5 1227
= 386 0
imp 3238 89
all 3239
imp 3240 89
imp 97 1803
imp 3241 3242
= 224 17
imp 3244 89
all 3245
imp 3246 89
= 224 5
imp 3248 89
all 3249
imp 3250 89
imp 108 3251
imp 3247 3252
all 3253
spec 125 6 1227
spec 3254 0 3255
spec 3243 5 3256
mp 361 3257 1227
spec 97 5 1227
mp 3212 3258 3259
mp 3236 3237 3260
intro 3261
dne 3262
intro 3263
intro 3264
gen 3265
gen 3266
mp 3231 3232 3267
intro 3268
intro 3269
mp 3219 3220 3270
mp 664 1227 1227
imp 980 859
imp 1242 3273
all 3274
all 3275
imp 3276 89
all 3277
imp 3278 89
imp 1831 89
all 3280
imp 947 89
all 3282
imp 3283 89
= 971 285
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 283 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
all 3294
spec 442 225 1227
spec 3295 127 3296
spec 3284 5 3297
imp 1907 2926
imp 448 3299
all 3300
all 3301
imp 3302 89
all 3303
imp 3304 89
* 223 225
s 3306
= 169 3307
imp 3308 89
all 3309
imp 3310 89
* 1 3307
+ 3312 17
= 5 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3311 3318
imp 3319 89
imp 3058 2926
imp 932 3321
all 3322
all 3323
imp 3324 89
imp 3320 3325
imp 3326 89
imp 3327 89
all 3328
= 415 225
imp 3330 89
all 3331
imp 3332 89
= 59 362
imp 3334 89
all 3335
imp 3336 89
imp 2699 3337
imp 629 3338
all 3339
* 226 362
s 3341
= 169 3342
imp 3343 89
all 3344
imp 3345 89
* 1 3342
+ 3347 17
= 5 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3346 3353
imp 3354 89
= 362 973
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 970 3360
imp 3361 89
= 112 973
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 970 3367
imp 3368 89
imp 3362 3369
imp 500 3370
all 3371
all 3372
imp 3373 89
imp 3355 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 2699 3379
imp 3340 3380
imp 3333 3381
= 415 362
imp 3383 89
all 3384
imp 3385 89
= 59 449
imp 3387 89
all 3388
imp 3389 89
imp 664 3390
imp 629 3391
all 3392
= 5 2439
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 2438 3398
imp 3399 89
= 449 1900
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 1898 3405
imp 3406 89
= 112 1900
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 1898 3412
imp 3413 89
imp 3407 3414
imp 837 3415
all 3416
all 3417
imp 3418 89
imp 3400 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 2864 3424
imp 3393 3425
imp 3386 3426
all 3427
= 501 845
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 843 3433
imp 3434 89
imp 3435 859
imp 837 3436
all 3437
all 3438
imp 3439 89
imp 833 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 664 3445
imp 826 3446
imp 819 3447
all 3448
all 3449
spec 875 5 1227
spec 3450 112 3451
spec 3428 17 3452
spec 3382 1 3453
mp 705 3454 1227
= 8 449
imp 3456 89
all 3457
imp 3458 89
imp 3459 3337
imp 629 3460
spec 3461 1 1227
mp 629 3462 1227
= 128 362
imp 3464 89
all 3465
imp 3466 89
= 25 225
imp 3468 89
all 3469
imp 3470 89
imp 2695 108
imp 3471 3472
spec 125 1 1227
spec 124 112 3474
spec 3473 225 3475
mp 709 3476 1227
mp 3467 3477 1227
mp 2864 3463 3478
intro 3479
intro 3480
gen 3481
mp 716 3455 3482
= 2718 127
imp 3484 89
all 3485
imp 3486 89
imp 2738 108
imp 2049 3488
spec 124 362 3474
spec 3489 112 3490
* 223 449
s 3492
= 7 3493
imp 3494 89
all 3495
imp 3496 89
* 1 3493
+ 3498 5
= 501 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3497 3504
imp 3505 89
= 8 501
imp 3507 89
all 3508
imp 3509 89
imp 3506 3510
= 8 971
imp 3512 89
all 3513
imp 3514 89
imp 980 3515
all 3516
= 8 1528
imp 3518 89
all 3519
imp 3520 89
imp 2427 3521
all 3522
all 3523
spec 880 362 1227
spec 3524 225 3525
spec 3517 17 3526
spec 3511 1 3527
mp 1831 3528 1227
mp 3459 3491 3529
mp 3487 3530 1227
mp 709 3483 3531
imp 1930 3369
imp 1352 3533
all 3534
all 3535
imp 3536 89
all 3537
imp 3538 89
spec 3537 1 1227
= 5 225
imp 3541 89
= 386 449
imp 3543 89
all 3544
imp 3545 89
= 362 2565
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 2564 3551
imp 3552 89
= 127 2565
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 2564 3558
imp 3559 89
imp 3553 3560
imp 3546 3561
= 225 1900
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 1898 3567
imp 3568 89
imp 3407 3569
imp 1167 3570
all 3571
spec 3572 5 1227
spec 3562 1 3573
mp 932 3574 1227
* 246 1528
s 3576
= 7 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 5
= 1580 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
imp 3590 3553
imp 3546 3591
imp 1954 3407
imp 1167 3593
all 3594
spec 3595 5 1227
spec 3592 1 3596
mp 932 3597 1227
mp 1907 3598 1227
mp 3058 3575 3599
intro 3600
= 25 362
imp 3602 89
all 3603
imp 3604 89
spec 2053 225 2054
spec 2060 225 2061
mp 448 3607 1227
mp 3605 3606 3608
mp 3542 3609 1227
mp 932 3601 3610
mp 2926 1227 3611
intro 3612
* 6 501
s 3614
= 169 3615
imp 3616 89
all 3617
imp 3618 89
* 1 3615
+ 3620 17
= 127 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3619 3626
imp 3627 89
subst 2088 5 225 1227 2090
* 444 971
s 3630
= 7 3631
imp 3632 89
all 3633
imp 3634 89
* 1 3631
+ 3636 5
= 1528 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3635 3642
imp 3643 89
* 1348 501
s 3645
= 7 3646
imp 3647 89
all 3648
imp 3649 89
* 1 3646
+ 3651 5
= 127 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3650 3657
imp 3658 89
= 224 3631
imp 3660 89
all 3661
imp 3662 89
+ 3636 127
= 1528 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 3663 3669
imp 3670 89
* 1348 1528
s 3672
= 2794 3673
imp 3674 89
all 3675
imp 3676 89
* 1 3673
+ 3678 225
= 1580 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3677 3684
imp 3685 89
= 7 3673
imp 3687 89
all 3688
imp 3689 89
+ 3678 5
= 1580 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3690 3696
imp 3697 89
= 127 1
imp 3698 3699
imp 3686 3700
* 1387 1580
s 3702
= 169 3703
imp 3704 89
all 3705
imp 3706 89
* 1 3703
+ 3708 17
= 1887 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 3707 3714
imp 3715 89
= 7 3703
imp 3717 89
all 3718
imp 3719 89
+ 3708 5
= 1887 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3720 3726
imp 3727 89
imp 3728 104
imp 3716 3729
all 3730
* 246 1887
s 3732
= 169 3733
imp 3734 89
all 3735
imp 3736 89
* 1 3733
+ 3738 17
= 1985 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3737 3744
imp 3745 89
= 7 3733
imp 3747 89
all 3748
imp 3749 89
+ 3738 5
= 1985 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3750 3756
imp 3757 89
imp 3758 104
imp 3746 3759
all 3760
all 3761
= 2006 314
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 312 3767
imp 3768 89
= 2006 326
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 325 3774
imp 3775 89
imp 3776 104
imp 3769 3777
all 3778
all 3779
all 3780
spec 339 971 1227
spec 3781 501 3782
spec 3762 225 3783
spec 3731 112 3784
spec 3701 1 3785
mp 3671 3786 1227
mp 3644 3787 1227
subst 3659 112 1 3788 1227
intro 3789
* 6 1528
s 3791
= 169 3792
imp 3793 89
all 3794
imp 3795 89
* 1 3792
+ 3797 17
= 1580 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3796 3803
imp 3804 89
= 1 362
refl 225
law 3807
subst 3806 225 5 3629 3808
subst 3805 5 225 3809 1227
mp 3644 3790 3810
subst 3628 225 5 3629 3811
mp 2926 1227 3812
intro 3813
mp 3542 3613 3814
intro 3815
dne 3816
intro 3817
intro 3818
gen 3819
gen 3820
mp 3302 3540 3821
intro 3822
intro 3823
mp 3324 1227 1227
intro 3825
intro 3826
mp 3326 1227 3827
intro 3828
dne 3829
mp 3324 3824 3830
intro 3831
mp 3320 1227 1227
intro 3833
intro 3834
mp 3326 1227 3835
intro 3836
dne 3837
mp 3320 3832 3838
intro 3839
mp 3327 3840 1227
mp 3539 1227 3841
intro 3842
gen 3843
mp 3329 3532 3844
intro 3845
dne 3846
mp 3305 1227 3847
intro 3848
gen 3849
mp 3281 3298 3850
intro 3851
dne 3852
mp 3279 1227 3853
intro 3854
gen 3855
mp 3184 3272 3856
intro 3857
dne 3858
intro 3859
= 25 168
imp 3861 89
all 3862
imp 3863 89
imp 186 108
imp 3864 3865
spec 124 193 3474
spec 3866 17 3867
spec 102 1 1227
mp 102 3868 3869
mp 764 3870 1227
mp 664 3860 3871
intro 3872
intro 3873
gen 3874
mp 3208 3271 3875
mp 3187 3195 3876
intro 3877
intro 3878
intro 3879
gen 3880
gen 3881
gen 3882
gen 3883
mp 914 3174 3884
intro 3885
mp 289 1227 1227
intro 3887
intro 3888
mp 291 1227 3889
intro 3890
dne 3891
+ 5 284
= 3893 127
spec 3469 284 1227
* 5 308
+ 17 3896
= 3897 1
= 1 225
refl 127
law 3900
subst 3899 127 285 1227 3901
= 25 42
spec 15 5 1227
spec 3903 284 3904
subst 3898 285 127 3902 3905
mp 3894 3895 3906
intro 3907
mp 3471 1227 3908
intro 3909
gen 3910
mp 288 3892 3911
intro 3912
dne 3913
intro 3914
gen 3915
gen 3916
gen 3917
gen 3918
mp 881 3886 3919
intro 3920
= 7 127
imp 3922 89
all 3923
imp 3924 89
* 6 225
s 3926
* 3927 1
* 3307 17
s 3929
= 3928 3930
imp 3931 89
all 3932
imp 3933 89
imp 3925 3934
all 3935
imp 3936 89
all 3937
imp 204 713
imp 629 3939
all 3940
* 6 362
s 3942
* 3943 1
* 1818 17
s 3945
= 3944 3946
imp 3947 89
all 3948
imp 3949 89
imp 764 3950
all 3951
imp 3952 89
all 3953
imp 3954 89
imp 3941 3955
imp 705 3956
spec 781 17 1227
spec 3957 5 3958
mp 819 3959 1227
mp 826 3960 1227
= 386 3307
imp 3962 89
all 3963
imp 3964 89
+ 3312 112
= 5 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3965 3971
imp 3972 89
imp 947 2926
imp 932 3974
all 3975
all 3976
imp 3977 89
imp 3973 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
* 308 5
s 3984
* 307 225
+ 3986 17
* 3985 3987
+ 225 3988
= 3989 314
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 312 3994
imp 3995 89
* 3342 112
s 3997
* 3341 449
+ 3999 127
* 3998 4000
+ 449 4001
= 4002 845
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 843 4007
imp 4008 89
imp 852 4009
imp 837 4010
all 4011
all 4012
imp 4013 89
imp 3996 4014
imp 4015 89
s 293
* 278 127
+ 4018 5
* 4017 4019
+ 127 4020
spec 3981 4021 1227
= 25 307
imp 4023 89
all 4024
imp 4025 89
imp 121 2059
spec 175 5 1227
spec 4027 278 4028
= 128 307
imp 4030 89
all 4031
imp 4032 89
= 25 127
imp 4034 89
all 4035
imp 4036 89
= 113 225
imp 4038 89
all 4039
imp 4040 89
imp 2695 121
imp 4041 4042
= 128 17
imp 4044 89
all 4045
imp 4046 89
imp 108 885
imp 4047 4048
all 4049
spec 125 5 1227
spec 4050 112 4051
spec 4043 278 4052
mp 4037 4053 1227
+ 1697 1
= 4055 307
imp 4056 89
all 4057
imp 4058 89
= 128 1697
imp 4060 89
all 4061
imp 4062 89
* 51 225
= 2691 4064
imp 4065 89
all 4066
imp 4067 89
+ 4064 1
= 4069 5
imp 4070 89
all 4071
imp 4072 89
imp 4073 2695
imp 4068 4074
= 2703 17
imp 4076 89
all 4077
imp 4078 89
imp 108 2707
imp 4079 4080
all 4081
spec 125 112 1227
spec 4082 1674 4083
spec 4075 278 4084
= 112 1674
imp 3699 2695
spec 110 112 1227
spec 4087 1674 4088
= 1 1697
spec 56 112 1227
refl 1674
law 4092
subst 4090 1674 112 4091 4093
mp 4086 4089 4094
mp 4063 4085 4095
= 128 127
imp 4097 89
all 4098
imp 4099 89
= 415 246
imp 4101 89
all 4102
imp 4103 89
= 415 223
imp 4105 89
all 4106
imp 4107 89
= 4069 231
imp 4109 89
all 4110
imp 4111 89
imp 2695 4112
imp 4108 4113
= 415 226
imp 4115 89
all 4116
imp 4117 89
+ 1712 1
= 4119 521
imp 4120 89
all 4121
imp 4122 89
imp 108 4123
imp 4118 4124
all 4125
= 4119 148
imp 4127 89
all 4128
imp 4129 89
imp 108 4130
imp 819 4131
all 4132
all 4133
spec 157 51 1227
spec 4134 168 4135
spec 4126 112 4136
spec 4114 112 4137
spec 419 17 1227
mp 4104 4138 4139
spec 92 112 1227
mp 4100 4140 4141
mp 4059 4096 4142
mp 4033 4054 4143
mp 4026 4029 4144
mp 312 1227 4145
* 1 4019
+ 4147 127
* 4148 279
+ 4149 5
= 4021 4150
spec 3991 4148 1227
s 796
* 4153 3987
+ 225 4154
* 1 3987
+ 4156 225
* 4157 308
+ 4158 17
= 4155 4159
* 3307 1
s 4161
* 3306 362
+ 4163 5
* 4162 4164
+ 362 4165
* 1 4164
+ 4167 362
* 4168 3307
+ 4169 5
= 4166 4170
all 4171
* 3342 1
s 4173
* 3341 17
+ 4175 5
* 4174 4176
+ 17 4177
* 1 4176
+ 4179 17
* 4180 3342
+ 4181 5
= 4178 4182
all 4183
all 4184
spec 794 278 1227
spec 4185 127 4186
spec 4172 5 4187
spec 4160 1 4188
mp 4151 4152 4189
intro 4190
mp 3993 4146 4191
intro 4192
mp 3996 1227 4193
* 839 1
= 4195 4001
imp 4196 89
all 4197
imp 4198 89
* 2402 1
= 4200 5
imp 4201 89
all 4202
imp 4203 89
+ 501 5
= 4205 2439
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 2438 4210
imp 4211 89
imp 4204 4212
imp 2446 4213
+ 4163 112
* 3930 4215
= 169 2448
imp 4217 89
all 4218
imp 4219 89
+ 2453 17
= 971 4221
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 4220 4226
imp 4227 89
* 2448 1
= 4229 5
imp 4230 89
all 4231
imp 4232 89
+ 971 5
= 4234 4221
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4220 4239
imp 4240 89
imp 4233 4241
imp 4228 4242
all 4243
= 169 3066
imp 4245 89
all 4246
imp 4247 89
+ 3071 17
= 1528 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4248 4254
imp 4255 89
* 3066 1
= 4257 5
imp 4258 89
all 4259
imp 4260 89
+ 1528 5
= 4262 4249
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4248 4267
imp 4268 89
imp 4261 4269
imp 4256 4270
all 4271
all 4272
= 1580 314
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 312 4278
imp 4279 89
+ 1580 5
= 4281 314
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 312 4286
imp 4287 89
imp 800 4288
imp 4280 4289
all 4290
all 4291
all 4292
spec 814 362 1227
spec 4293 225 4294
spec 4273 5 4295
spec 4244 1 4296
spec 4214 4216 4297
mp 852 4298 1227
= 4195 3998
imp 4300 89
all 4301
imp 4302 89
* 444 449
s 4304
* 4305 127
s 4306
= 4200 4307
imp 4308 89
all 4309
imp 4310 89
* 4307 5
= 4200 4312
imp 4313 89
all 4314
imp 4315 89
imp 4311 4316
= 4229 17
imp 4318 89
all 4319
imp 4320 89
= 4229 69
imp 4322 89
all 4323
imp 4324 89
imp 4321 4325
all 4326
spec 649 3927 1227
spec 4327 3930 4328
spec 4317 4215 4329
= 7 362
imp 4331 89
all 4332
imp 4333 89
* 6 449
s 4335
* 4336 1
= 4337 4307
imp 4338 89
all 4339
imp 4340 89
imp 4334 4341
spec 4342 5 1227
mp 837 4343 1227
mp 4303 4330 4344
mp 4199 4299 4345
intro 4346
intro 4347
gen 4348
gen 4349
mp 4013 4194 4350
intro 4351
mp 4016 4022 4352
intro 4353
mp 3983 1227 4354
intro 4355
gen 4356
mp 3938 3961 4357
intro 4358
dne 4359
intro 4360
intro 4361
intro 4362
gen 4363
gen 4364
gen 4365
gen 4366
mp 876 3921 4367
intro 4368
mp 312 1227 1227
intro 4370
intro 4371
mp 320 1227 4372
intro 4373
dne 4374
mp 312 1227 4375
mp 318 1227 1227
intro 4377
intro 4378
mp 320 1227 4379
intro 4380
dne 4381
+ 362 17
= 4383 3966
imp 4384 89
all 4385
imp 4386 89
= 4161 17
imp 4388 89
all 4389
+ 449 112
+ 3347 127
= 4391 4392
imp 4393 89
all 4394
imp 4395 89
* 8 3307
+ 4397 112
= 4383 4398
spec 4394 8 1227
* 18 3342
+ 4401 127
= 2980 4402
* 5 3307
+ 4404 112
= 1 449
refl 362
law 4407
subst 4406 362 4405 1227 4408
* 17 3342
+ 4410 127
+ 4411 1
= 4412 4402
= 1 112
* 3342 5
= 1 4415
refl 4161
law 4417
subst 4416 4161 17 1227 4418
refl 17
law 4420
subst 4414 17 4161 4419 4421
+ 4411 4415
= 4423 1
* 127 225
* 1 4425
* 1 225
* 5 4425
+ 590 112
+ 4428 4429
+ 5 4430
+ 4427 4431
+ 4426 4432
+ 1 4433
= 1 4402
= 4402 1
+ 4428 590
+ 5 4437
+ 4427 4438
+ 4426 4439
+ 1 4440
+ 4441 112
* 225 362
* 5 4443
* 17 4443
* 17 362
+ 4445 4446
+ 17 4447
+ 363 4448
+ 4444 4449
+ 5 4450
+ 4451 127
= 4452 1
+ 4440 112
+ 1 4454
+ 4450 127
+ 5 4456
= 4457 8
= 4456 1
+ 4439 112
+ 4426 4460
+ 4449 127
+ 4444 4462
+ 4444 1
= 4463 4464
= 4462 1
+ 4438 112
+ 4427 4467
+ 4448 127
+ 363 4469
+ 363 1
= 4470 4471
= 4469 1
+ 4437 112
+ 5 4474
+ 4447 127
+ 17 4476
= 4477 25
+ 4447 1
+ 4446 1
+ 4445 4480
= 4479 4481
* 362 449
* 112 4483
+ 4484 5
+ 4485 1
+ 4484 8
= 4486 4487
all 4488
spec 23 4428 1227
spec 4489 590 4490
spec 4482 112 4491
refl 4475
law 4493
subst 4478 4474 4430 4492 4494
+ 4448 1
+ 17 4479
= 4496 4497
+ 112 8
= 159 4499
all 4500
spec 23 5 1227
spec 4501 4437 4502
spec 4498 112 4503
subst 4473 4475 4431 4495 4504
refl 4468
law 4506
subst 4472 4467 4431 4505 4507
+ 4449 1
+ 363 4496
= 4509 4510
* 17 449
+ 4512 5
+ 4513 1
+ 4512 8
= 4514 4515
all 4516
spec 23 4427 1227
spec 4517 4438 4518
spec 4511 112 4519
subst 4466 4468 4432 4508 4520
refl 4461
law 4522
subst 4465 4460 4432 4521 4523
+ 4450 1
+ 4444 4509
= 4525 4526
* 17 4483
+ 4528 5
+ 4529 1
+ 4528 8
= 4530 4531
all 4532
spec 23 4426 1227
spec 4533 4439 4534
spec 4527 112 4535
subst 4459 4461 4433 4524 4536
refl 4455
law 4538
subst 4458 4454 4433 4537 4539
+ 4451 1
+ 5 4525
= 4541 4542
spec 23 1 1227
spec 22 4440 4544
spec 4543 112 4545
subst 4453 4455 4434 4540 4546
+ 1 127
= 4402 4548
= 4401 1
+ 4425 225
+ 51 4551
* 13 4552
+ 5 17
+ 4443 362
+ 51 4555
* 4554 4556
= 4557 1
+ 4426 4427
+ 1 4559
+ 4560 4438
+ 4444 363
+ 5 4562
+ 4563 4448
= 4564 1
+ 4559 4438
+ 1 4566
+ 4562 4448
+ 5 4568
= 4569 8
+ 4562 1
+ 4444 4471
= 4571 4572
spec 4533 4427 4534
spec 4573 4438 4574
refl 4567
law 4576
subst 4570 4566 4440 4575 4577
+ 4563 1
+ 5 4571
= 4579 4580
spec 22 4559 4544
spec 4581 4438 4582
subst 4565 4567 4441 4578 4583
* 1 4552
* 5 4552
+ 4585 4586
* 5 4556
* 17 4556
+ 4588 4589
= 4590 1
+ 4560 4586
+ 4563 4589
= 4593 4579
= 4589 1
* 5 4551
+ 1052 4596
* 17 51
* 17 4555
+ 4598 4599
= 4600 1
+ 5 4596
+ 17 4599
= 4603 25
+ 4443 1
* 17 4605
+ 4445 70
= 4606 4607
* 112 8
+ 148 638
= 4609 4610
all 4611
spec 74 5 1227
spec 4612 4425 4613
spec 4608 225 4614
refl 4602
law 4616
subst 4604 4596 4437 4615 4617
+ 1 4599
= 4600 4619
spec 53 5 1227
refl 4597
law 4622
subst 4620 1052 5 4621 4623
subst 4601 4602 4438 4618 4624
* 17 415
+ 4598 70
= 4626 4627
spec 4612 51 4613
spec 4628 4551 4629
subst 4595 4597 4438 4625 4630
refl 4592
law 4632
subst 4594 4586 4438 4631 4633
+ 1 4589
= 4590 4635
= 4588 1
* 1 4551
+ 52 4638
* 5 4555
+ 1052 4640
= 4641 1
+ 1 4638
+ 5 4640
= 4644 8
* 5 4605
+ 4444 59
= 4646 4647
spec 74 1 1227
spec 73 4425 4649
spec 4648 225 4650
refl 4643
law 4652
subst 4645 4638 4559 4651 4653
+ 1 4640
= 4641 4655
spec 53 1 1227
refl 4639
law 4658
subst 4656 52 1 4657 4659
subst 4642 4643 4560 4654 4660
* 5 415
+ 1052 59
= 4662 4663
spec 73 51 4649
spec 4664 4551 4665
subst 4637 4639 4560 4661 4666
refl 4587
law 4668
subst 4636 4585 4560 4667 4669
subst 4591 4592 4561 4634 4670
* 4554 1
+ 59 70
= 4672 4673
spec 80 1 1227
spec 79 5 4675
spec 4674 4552 4676
subst 4558 4587 4561 4671 4677
subst 4558 4561 4441 4584 4678
* 13 3307
* 4554 3342
= 4681 4672
= 3342 1
+ 4551 51
+ 4555 51
= 4685 1
+ 51 225
+ 4425 4687
+ 4443 415
+ 51 4605
= 4689 4690
+ 4483 8
+ 4483 1
+ 5 4693
= 4692 4694
all 4695
spec 34 4425 1227
spec 4696 51 4697
spec 4691 225 4698
+ 225 51
+ 4425 4700
+ 362 51
+ 4443 4702
= 4703 4605
+ 1 362
= 2703 4705
spec 15 225 1227
spec 4706 51 4707
refl 4701
law 4709
subst 4704 4700 4687 4708 4710
+ 4555 1
+ 4443 2703
= 4712 4713
+ 4483 5
+ 4715 1
= 4716 4692
all 4717
spec 23 4425 1227
spec 4718 225 4719
spec 4714 51 4720
subst 4686 4701 4688 4711 4721
subst 4686 4688 4552 4699 4722
s 4551
= 1 4685
+ 4551 0
s 4726
+ 4555 0
s 4728
= 4729 193
add0 4551
law 4731
refl 4727
law 4733
subst 4730 4726 4551 4732 4734
addS 4551 0
law 4736
subst 4686 4727 4724 4735 4737
refl 4684
law 4739
subst 4725 4684 4724 4738 4740
= 3342 193
= 3341 1
+ 51 127
* 4744 225
* 4687 362
= 4746 1
+ 225 4425
spec 4706 4425 4707
+ 4064 4425
* 51 362
+ 4751 4443
+ 1 4443
= 4752 4753
spec 56 225 1227
refl 4750
law 4756
subst 4754 4064 225 4755 4757
* 4687 1
* 225 1
+ 55 4760
= 4759 4761
+ 51 5
* 4763 1
+ 55 59
= 4764 4765
all 4766
spec 80 51 1227
spec 4767 127 4768
spec 4762 225 4769
subst 4747 4750 4748 4758 4770
subst 4747 4748 4551 4749 4771
* 1 362
= 3341 4773
= 226 1
+ 127 51
+ 1 225
= 2691 4777
spec 15 127 1227
spec 4778 51 4779
= 1 4700
= 4700 1
+ 127 0
s 4783
+ 225 0
s 4785
= 4786 193
add0 127
law 4788
refl 4784
law 4790
subst 4787 4783 127 4789 4791
addS 127 0
law 4793
subst 4782 4784 223 4792 4794
refl 4776
law 4796
subst 4781 4776 223 4795 4797
subst 4775 4776 4744 4780 4798
refl 3306
law 4800
subst 4774 223 4744 4799 4801
subst 4743 4745 4551 4772 4802
refl 3307
law 4804
subst 4742 3306 4551 4803 4805
subst 4683 4724 4684 4741 4806
subst 4683 4684 4552 4723 4807
refl 4680
law 4809
subst 4682 3307 4552 4808 4810
= 4401 3347
spec 3903 1 3904
refl 4397
law 4814
subst 4812 8 13 4813 4815
subst 4550 4680 4553 4811 4816
subst 4550 4553 4441 4679 4817
refl 4398
law 4819
subst 4549 4397 4441 4818 4820
subst 4436 4442 4434 4547 4821
subst 4435 4398 4434 4822 4820
+ 4431 4560
+ 4446 127
+ 4445 4825
+ 17 4826
+ 4827 4563
= 4828 1
+ 4427 4430
+ 4426 4830
+ 1 4831
+ 5 4832
+ 363 4826
+ 4444 4834
+ 5 4835
+ 17 4836
= 4837 1
+ 5 4831
+ 1 4839
+ 17 4835
+ 5 4841
= 4842 8
= 4841 1
+ 5 4830
+ 4426 4845
+ 17 4834
+ 4444 4847
= 4848 4464
+ 17 4471
+ 363 25
= 4850 4851
+ 5 113
= 4499 4853
all 4854
spec 34 5 1227
spec 4855 4427 4856
spec 4852 4430 4857
refl 4846
law 4859
subst 4849 4845 4432 4858 4860
+ 17 4464
+ 4444 25
= 4862 4863
spec 4855 4426 4856
spec 4864 4830 4865
subst 4844 4846 4433 4861 4866
refl 4840
law 4868
subst 4843 4839 4433 4867 4869
spec 4855 1 4856
spec 32 4831 4871
subst 4838 4840 4434 4870 4872
+ 4430 4560
+ 5 4874
+ 4826 4563
+ 17 4876
= 4877 25
= 4876 1
+ 4427 4429
+ 4426 4880
+ 1 4881
+ 4428 4882
+ 363 4825
+ 4444 4884
+ 5 4885
+ 4445 4886
= 4887 1
+ 4428 4881
+ 1 4889
+ 4445 4885
+ 5 4891
= 4892 8
= 4891 1
+ 4428 4880
+ 4426 4895
+ 4445 4884
+ 4444 4897
= 4898 4464
+ 4445 4471
+ 4445 1
+ 363 4901
= 4900 4902
+ 4484 1
+ 5 4904
= 4487 4905
all 4906
spec 34 4428 1227
spec 4907 4427 4908
spec 4903 4429 4909
refl 4896
law 4911
subst 4899 4895 4830 4910 4912
+ 4445 4464
+ 4444 4901
= 4914 4915
spec 4907 4426 4908
spec 4916 4880 4917
subst 4894 4896 4831 4913 4918
refl 4890
law 4920
subst 4893 4889 4831 4919 4921
+ 4445 8
+ 5 4901
= 4923 4924
spec 4907 1 4908
spec 4925 4881 4926
subst 4888 4890 4832 4922 4927
+ 4429 4560
+ 4428 4929
+ 4825 4563
+ 4445 4931
= 4932 4901
= 4931 1
+ 4427 112
+ 4426 4935
+ 1 4936
+ 590 4937
+ 363 127
+ 4444 4939
+ 5 4940
+ 4446 4941
= 4942 1
+ 590 4936
+ 1 4944
+ 4446 4940
+ 5 4946
= 4947 8
= 4946 1
+ 590 4935
+ 4426 4950
+ 4446 4939
+ 4444 4952
= 4953 4464
+ 4446 4471
+ 363 4480
= 4955 4956
* 112 449
+ 4958 8
+ 4958 1
+ 5 4960
= 4959 4961
all 4962
spec 34 590 1227
spec 4963 4427 4964
spec 4957 112 4965
refl 4951
law 4967
subst 4954 4950 4880 4966 4968
+ 4446 4464
+ 4444 4480
= 4970 4971
spec 4963 4426 4964
spec 4972 4935 4973
subst 4949 4951 4881 4969 4974
refl 4945
law 4976
subst 4948 4944 4881 4975 4977
+ 4446 8
+ 5 4480
= 4979 4980
spec 4963 1 4964
spec 4981 4936 4982
subst 4943 4945 4882 4978 4983
+ 112 4560
+ 590 4985
+ 127 4563
+ 4446 4987
= 4988 4480
= 4987 1
+ 112 4559
+ 1 4991
+ 127 4562
+ 5 4993
= 4994 8
= 4993 1
+ 112 4427
+ 4426 4997
+ 127 363
+ 4444 4999
= 5000 4464
= 128 4548
spec 15 112 1227
spec 5002 4427 5003
refl 4998
law 5005
subst 5001 4997 4935 5004 5006
+ 127 4464
+ 4444 128
= 5008 5009
+ 225 8
+ 5 2691
= 5011 5012
all 5013
spec 34 112 1227
spec 5014 4426 5015
spec 5010 4427 5016
subst 4996 4998 4936 5007 5017
refl 4992
law 5019
subst 4995 4991 4936 5018 5020
+ 127 8
+ 5 128
= 5022 5023
spec 5014 1 5015
spec 5024 4559 5025
subst 4990 4992 4937 5021 5026
refl 4986
law 5028
subst 4989 4985 4937 5027 5029
+ 4825 1
+ 4446 128
= 5031 5032
+ 4958 5
+ 5034 1
= 5035 4959
all 5036
spec 23 590 1227
spec 5037 112 5038
spec 5033 4560 5039
subst 4934 4986 4938 5030 5040
subst 4934 4938 4882 4984 5041
refl 4930
law 5043
subst 4933 4929 4882 5042 5044
+ 4826 1
+ 4445 5031
= 5046 5047
spec 4489 4429 4490
spec 5048 4560 5049
subst 4879 4930 4883 5045 5050
subst 4879 4883 4832 4928 5051
refl 4875
law 5053
subst 4878 4874 4832 5052 5054
+ 4827 1
+ 17 5046
= 5056 5057
spec 4501 4430 4502
spec 5058 4560 5059
subst 4829 4875 4833 5055 5060
subst 4829 4833 4434 4873 5061
+ 4431 4161
+ 4827 4415
= 5064 5056
= 4415 1
* 4552 1
* 4556 5
= 5068 1
* 4551 1
+ 55 5070
* 4555 5
+ 343 5072
= 5073 1
+ 1 5070
+ 5 5072
= 5076 8
= 5072 1
* 4425 1
+ 5079 4760
* 4443 5
* 362 5
+ 5081 5082
= 5083 1
+ 4426 4760
+ 4444 5082
= 5086 4464
* 362 1
= 5088 4773
spec 66 225 1227
spec 5089 1 5090
refl 5085
law 5092
subst 5087 4760 4427 5091 5093
+ 1 5082
= 5083 5095
= 5081 1
* 127 4427
* 225 363
= 5099 1
* 1 127
* 5101 225
* 590 1
* 5 4760
= 5103 5104
spec 86 1 1227
spec 85 127 5106
spec 5105 225 5107
* 127 1
* 5109 225
* 225 5
* 5111 362
= 5112 4773
= 4760 4427
spec 66 127 1227
spec 5114 1 5115
refl 5110
law 5117
subst 5113 5109 5101 5116 5118
= 1 5112
* 5111 1
* 225 59
= 5121 5122
* 5082 1
* 362 59
= 5124 5125
all 5126
spec 86 127 1227
spec 5127 1 5128
spec 5123 225 5129
subst 5120 5110 5098 5130 5118
subst 5100 5110 5102 5119 5131
subst 5100 5102 4426 5108 5132
* 127 4760
* 225 5082
= 5135 4760
refl 5134
law 5137
subst 5136 4760 4427 5091 5138
* 4443 1
* 225 5088
= 5140 5141
spec 5127 225 5128
spec 5142 1 5143
subst 5097 5134 5098 5139 5144
subst 5097 5098 4426 5133 5145
refl 5080
law 5147
subst 5096 5079 4426 5146 5148
subst 5084 5085 4559 5094 5149
* 4555 1
+ 5140 5088
= 5151 5152
* 4715 1
* 4483 1
+ 5155 59
= 5154 5156
all 5157
spec 80 4425 1227
spec 5158 225 5159
spec 5153 1 5160
subst 5078 5080 4559 5150 5161
refl 5075
law 5163
subst 5077 5070 4559 5162 5164
+ 1 5072
= 5073 5166
spec 56 1 1227
refl 5071
law 5169
subst 5167 55 1 5168 5170
subst 5074 5075 4560 5165 5171
* 4556 1
+ 55 5151
= 5173 5174
spec 4767 4551 4768
spec 5175 1 5176
subst 5069 5071 4560 5172 5177
= 4415 64
subst 5179 3307 4552 4808 4418
subst 5066 5067 4560 5178 5180
refl 5063
law 5182
subst 5065 4161 4560 5181 5183
+ 1 4415
= 4423 5185
= 4411 1
= 4411 4548
= 4410 1
= 4410 70
refl 4404
law 5191
subst 5190 3307 4552 4808 5192
subst 5189 4586 4438 4631 5193
refl 4405
law 5195
subst 5188 4404 4438 5194 5196
subst 5187 4467 4431 4505 5197
+ 4405 4161
refl 5199
law 5200
subst 5186 4405 4431 5198 5201
subst 4424 5063 4824 5184 5202
subst 4424 4824 4434 5062 5203
subst 4424 4434 4398 4823 5204
subst 4413 4161 17 4422 5205
subst 4403 4405 362 4409 5206
mp 4399 4400 5207
intro 5208
mp 4396 1227 5209
intro 5210
gen 5211
mp 4390 1227 5212
intro 5213
dne 5214
mp 4387 1227 5215
intro 5216
gen 5217
mp 317 4382 5218
intro 5219
dne 5220
mp 805 4376 5221
intro 5222
intro 5223
intro 5224
gen 5225
gen 5226
gen 5227
gen 5228
gen 5229
mp 815 4369 5230
intro 5231
* 127 112
+ 5233 17
* 915 5234
+ 112 5235
= 5236 1
* 5 112
* 1 5238
* 17 112
* 1 5240
* 112 112
* 17 5242
* 1 5243
+ 17 5240
+ 5 5245
+ 5244 5246
+ 5241 5247
+ 5239 5248
+ 64 5249
* 5 5234
+ 5251 112
* 5252 223
+ 5253 17
= 1 5254
= 5254 1
+ 5244 5245
+ 5241 5257
+ 5239 5258
+ 64 5259
+ 5260 5
* 5 17
* 5 1501
* 112 127
* 5 5264
* 127 127
* 112 5266
* 5 5267
+ 112 5264
+ 5268 5269
+ 5265 5270
+ 5263 5271
+ 5262 5272
+ 5273 17
= 5274 1
+ 5259 5
+ 64 5276
+ 5272 17
+ 5262 5278
+ 5262 1
= 5279 5280
= 5278 1
+ 5258 5
+ 5239 5283
+ 5271 17
+ 5263 5285
+ 5263 1
= 5286 5287
= 5285 1
+ 5257 5
+ 5241 5290
+ 5270 17
+ 5265 5292
+ 5265 1
= 5293 5294
= 5292 1
+ 5245 5
+ 5244 5297
+ 5269 17
+ 5268 5299
+ 5268 1
= 5300 5301
= 5299 1
+ 5 5240
+ 17 5304
+ 112 25
+ 17 113
= 5306 5307
all 5024
spec 34 17 1227
spec 5309 5 5310
spec 5308 5240 5311
+ 5240 5
+ 17 5313
+ 5264 17
+ 112 5315
= 5316 113
+ 5264 1
+ 1 5264
= 5318 5319
spec 15 5240 1227
spec 5320 5 5321
refl 5314
law 5323
subst 5317 5313 5304 5322 5324
+ 5269 1
+ 112 5318
= 5326 5327
+ 2781 1
= 5329 5022
all 5330
spec 23 17 1227
spec 5331 5240 5332
spec 5328 5 5333
subst 5303 5314 5305 5325 5334
subst 5303 5305 5246 5312 5335
refl 5298
law 5337
subst 5302 5297 5246 5336 5338
+ 5270 1
+ 5268 5326
= 5340 5341
* 225 225
* 127 5343
* 17 5344
+ 5345 5
+ 5346 1
+ 5345 8
= 5347 5348
all 5349
spec 23 5244 1227
spec 5350 5245 5351
spec 5342 5 5352
subst 5296 5298 5247 5339 5353
refl 5291
law 5355
subst 5295 5290 5247 5354 5356
+ 5271 1
+ 5265 5340
= 5358 5359
* 17 4425
+ 5361 5
+ 5362 1
+ 5361 8
= 5363 5364
all 5365
spec 23 5241 1227
spec 5366 5257 5367
spec 5360 5 5368
subst 5289 5291 5248 5357 5369
refl 5284
law 5371
subst 5288 5283 5248 5370 5372
+ 5272 1
+ 5263 5358
= 5374 5375
* 17 1021
+ 5377 5
+ 5378 1
+ 5377 8
= 5379 5380
all 5381
spec 23 5239 1227
spec 5382 5258 5383
spec 5376 5 5384
subst 5282 5284 5249 5373 5385
refl 5277
law 5387
subst 5281 5276 5249 5386 5388
+ 5273 1
+ 5262 5374
= 5390 5391
+ 5313 1
+ 5240 8
= 5393 5394
all 5395
spec 23 64 1227
spec 5396 5259 5397
spec 5392 5 5398
subst 5275 5277 5250 5389 5399
= 5254 42
= 5253 1
+ 5241 17
+ 64 5403
+ 51 112
* 5404 5405
+ 5265 112
+ 5262 5407
* 5408 4744
= 5409 1
+ 64 5239
+ 5411 5258
+ 5262 5263
+ 5413 1
+ 5262 5287
= 5414 5415
spec 5396 5239 5397
spec 5416 5258 5417
* 64 5405
* 5403 5405
+ 5419 5420
* 5262 4744
* 5407 4744
+ 5422 5423
= 5424 1
+ 5411 5420
+ 5413 5423
= 5427 5414
= 5423 1
+ 5241 5244
+ 5430 5245
+ 5265 5268
+ 5432 1
+ 5265 5301
= 5433 5434
spec 5366 5244 5367
spec 5435 5245 5436
* 5241 5405
* 17 5405
+ 5438 5439
* 5265 4744
* 112 4744
+ 5441 5442
= 5443 1
+ 5430 5439
+ 5432 5442
= 5446 5433
= 5442 1
+ 4598 5240
+ 1309 5264
= 5450 5319
spec 53 17 1227
refl 5449
law 5453
subst 5451 4598 17 5452 5454
* 112 415
+ 1309 638
= 5456 5457
* 127 8
* 127 5
+ 5460 5109
= 5459 5461
all 5462
spec 74 17 1227
spec 5463 51 5464
spec 5458 112 5465
subst 5448 5449 5245 5455 5466
refl 5445
law 5468
subst 5447 5439 5245 5467 5469
+ 1 5442
= 5443 5471
= 5441 1
* 5241 51
* 5241 112
+ 5474 5475
* 5265 51
* 5265 127
+ 5477 5478
= 5479 1
+ 5241 5475
+ 5265 5478
= 5482 5294
= 5478 1
* 5240 112
* 1 5485
* 5264 127
* 5 5487
= 5488 59
* 5264 1
* 112 5109
= 5490 5491
* 5460 1
* 127 59
= 5493 5494
all 5495
spec 86 17 1227
spec 5496 112 5497
spec 5492 112 5498
refl 5486
law 5500
subst 5489 5485 5243 5499 5501
* 5265 1
* 5 5490
= 5503 5504
spec 85 5240 5106
spec 5505 112 5506
subst 5484 5486 5244 5502 5507
refl 5481
law 5509
subst 5483 5475 5244 5508 5510
+ 1 5478
= 5479 5512
spec 53 5241 1227
refl 5476
law 5515
subst 5513 5474 5241 5514 5516
subst 5480 5481 5430 5511 5517
* 5265 415
+ 5477 5503
= 5519 5520
* 5361 8
* 5361 5
* 5361 1
+ 5523 5524
= 5522 5525
all 5526
spec 74 5241 1227
spec 5527 51 5528
spec 5521 112 5529
subst 5473 5476 5430 5518 5530
refl 5440
law 5532
subst 5472 5438 5430 5531 5533
subst 5444 5445 5431 5470 5534
* 5407 1
+ 5503 638
= 5536 5537
* 5362 1
+ 5524 59
= 5539 5540
all 5541
spec 80 5241 1227
spec 5542 17 5543
spec 5538 5405 5544
subst 5429 5440 5431 5535 5545
subst 5429 5431 5258 5437 5546
refl 5426
law 5548
subst 5428 5420 5258 5547 5549
+ 1 5423
= 5424 5551
= 5422 1
* 64 51
* 64 112
+ 5554 5555
* 5262 51
* 5262 127
+ 5557 5558
= 5559 1
+ 64 5555
+ 5262 5558
= 5562 5280
* 5262 1
* 5 70
= 5564 5565
spec 85 5 5106
spec 5566 112 5567
refl 5561
law 5569
subst 5563 5555 5239 5568 5570
+ 1 5558
= 5559 5572
spec 53 64 1227
refl 5556
law 5575
subst 5573 5554 64 5574 5576
subst 5560 5561 5411 5571 5577
* 5262 415
+ 5557 5564
= 5579 5580
* 5240 8
* 5240 5
* 5240 1
+ 5583 5584
= 5582 5585
all 5586
spec 74 64 1227
spec 5587 51 5588
spec 5581 112 5589
subst 5553 5556 5411 5578 5590
refl 5421
law 5592
subst 5552 5419 5411 5591 5593
subst 5425 5426 5412 5550 5594
* 5408 1
+ 5564 5536
= 5596 5597
* 5313 1
+ 5584 59
= 5599 5600
all 5601
spec 80 64 1227
spec 5602 5403 5603
spec 5598 5405 5604
subst 5410 5421 5412 5595 5605
subst 5410 5412 5260 5418 5606
* 5404 246
* 5408 223
= 5609 5596
= 223 1
+ 112 51
spec 5002 51 5003
= 1 4776
= 4776 1
+ 112 0
s 5616
= 4784 193
add0 112
law 5619
refl 5617
law 5621
subst 5618 5616 112 5620 5622
addS 112 0
law 5624
subst 5615 5617 246 5623 5625
refl 5612
law 5627
subst 5614 5612 246 5626 5628
subst 5611 5612 5405 5613 5629
refl 5608
law 5631
subst 5610 246 5405 5630 5632
* 1 223
= 5253 5634
= 5252 1
+ 64 5241
+ 5637 17
+ 5262 5265
+ 5639 1
+ 5262 5294
= 5640 5641
spec 5396 5241 5397
spec 5642 17 5643
= 5252 2980
= 5251 1
* 1 5304
* 5 25
+ 5262 59
= 5648 5649
spec 73 5 4649
spec 5650 5240 5651
= 5251 59
= 5234 1
= 5234 42
= 5109 5101
spec 66 112 1227
spec 5656 17 5657
refl 784
law 5659
subst 5655 694 5240 5658 5660
subst 5654 5313 5304 5322 5661
refl 787
law 5663
subst 5653 784 5304 5662 5664
subst 5646 5647 5637 5652 5665
refl 788
law 5667
subst 5645 787 5637 5666 5668
subst 5636 5638 5404 5644 5669
refl 789
law 5671
subst 5635 788 5404 5670 5672
subst 5402 5608 5406 5633 5673
subst 5402 5406 5260 5607 5674
refl 790
law 5676
subst 5401 789 5260 5675 5677
subst 5256 5261 5250 5400 5678
subst 5255 790 5250 5679 5677
+ 5244 5304
+ 5241 5681
+ 5239 5682
+ 64 5683
+ 17 5684
+ 17 5264
+ 5268 5686
+ 5265 5687
+ 5263 5688
+ 5262 5689
+ 112 5690
= 5691 1
+ 17 5683
+ 64 5693
+ 112 5689
+ 5262 5695
= 5696 5280
= 5695 1
+ 17 5682
+ 5239 5699
+ 112 5688
+ 5263 5701
= 5702 5287
= 5701 1
+ 17 5681
+ 5241 5705
+ 112 5687
+ 5265 5707
= 5708 5294
= 5707 1
+ 5244 5305
+ 112 5686
+ 5268 5712
= 5713 5301
refl 5711
law 5715
subst 5714 5305 5246 5312 5716
+ 112 5301
+ 5268 113
= 5718 5719
spec 5309 5244 5310
spec 5720 5304 5721
subst 5710 5711 5247 5717 5722
refl 5706
law 5724
subst 5709 5705 5247 5723 5725
+ 112 5294
+ 5265 113
= 5727 5728
spec 5309 5241 5310
spec 5729 5681 5730
subst 5704 5706 5248 5726 5731
refl 5700
law 5733
subst 5703 5699 5248 5732 5734
+ 112 5287
+ 5263 113
= 5736 5737
spec 5309 5239 5310
spec 5738 5682 5739
subst 5698 5700 5249 5735 5740
refl 5694
law 5742
subst 5697 5693 5249 5741 5743
+ 112 5280
+ 5262 113
= 5745 5746
spec 5309 64 5310
spec 5747 5683 5748
subst 5692 5694 5250 5744 5749
= 5236 113
= 5235 1
+ 1 548
+ 51 5753
* 5754 5304
* 5 127
+ 5 5756
+ 51 5757
* 5758 5686
= 5759 1
+ 5239 5430
+ 64 5761
+ 5304 5762
+ 5263 5432
+ 5262 5764
+ 5686 5765
= 5766 1
+ 5244 5240
+ 5241 5768
+ 5239 5769
+ 64 5770
+ 5 5771
+ 5268 5264
+ 5265 5773
+ 5263 5774
+ 5262 5775
+ 17 5776
= 5777 1
+ 5 5770
+ 64 5779
+ 17 5775
+ 5262 5781
= 5782 5280
= 5781 1
+ 5 5769
+ 5239 5785
+ 17 5774
+ 5263 5787
= 5788 5287
= 5787 1
+ 5 5768
+ 5241 5791
+ 17 5773
+ 5265 5793
= 5794 5294
+ 17 5301
+ 5268 25
= 5796 5797
spec 4855 5244 4856
spec 5798 5240 5799
refl 5792
law 5801
subst 5795 5791 5681 5800 5802
+ 17 5294
+ 5265 25
= 5804 5805
spec 4855 5241 4856
spec 5806 5768 5807
subst 5790 5792 5682 5803 5808
refl 5786
law 5810
subst 5789 5785 5682 5809 5811
+ 17 5287
+ 5263 25
= 5813 5814
spec 4855 5239 4856
spec 5815 5769 5816
subst 5784 5786 5683 5812 5817
refl 5780
law 5819
subst 5783 5779 5683 5818 5820
+ 17 5280
+ 5262 25
= 5822 5823
spec 4855 64 4856
spec 5824 5770 5825
subst 5778 5780 5684 5821 5826
+ 5240 5762
+ 5 5828
+ 5264 5765
+ 17 5830
= 5831 25
= 5830 1
+ 5240 5761
+ 64 5834
+ 5264 5764
+ 5262 5836
= 5837 5280
= 5836 1
+ 5240 5430
+ 5239 5840
+ 5264 5432
+ 5263 5842
= 5843 5287
= 5842 1
+ 5240 5244
+ 5241 5846
+ 5264 5268
+ 5265 5848
= 5849 5294
spec 5320 5244 5321
refl 5847
law 5852
subst 5850 5846 5768 5851 5853
+ 5264 5294
+ 5265 5318
= 5855 5856
+ 4425 8
+ 4425 1
+ 5 5859
= 5858 5860
all 5861
spec 34 5240 1227
spec 5862 5241 5863
spec 5857 5244 5864
subst 5845 5847 5769 5854 5865
refl 5841
law 5867
subst 5844 5840 5769 5866 5868
+ 5264 5287
+ 5263 5318
= 5870 5871
spec 5862 5239 5863
spec 5872 5430 5873
subst 5839 5841 5770 5869 5874
refl 5835
law 5876
subst 5838 5834 5770 5875 5877
+ 5264 5280
+ 5262 5318
= 5879 5880
spec 5862 64 5863
spec 5881 5761 5882
subst 5833 5835 5771 5878 5883
refl 5829
law 5885
subst 5832 5828 5771 5884 5886
+ 5686 1
+ 17 5318
= 5888 5889
spec 4501 5240 4502
spec 5890 5762 5891
subst 5767 5829 5772 5887 5892
subst 5767 5772 5684 5827 5893
* 51 5304
* 5753 5304
+ 5895 5896
* 51 5686
* 5757 5686
+ 5898 5899
= 5900 1
+ 5304 5896
+ 5686 5899
= 5903 5888
= 5899 1
+ 5239 5244
+ 5637 5906
+ 5263 5268
+ 5639 5908
= 5909 1
+ 5241 5906
+ 64 5911
+ 5265 5908
+ 5262 5913
= 5914 5280
+ 5265 5287
+ 5263 5294
= 5916 5917
+ 5361 1
+ 5 5919
= 5364 5920
all 5921
spec 34 5241 1227
spec 5922 5239 5923
spec 5918 5244 5924
refl 5912
law 5926
subst 5915 5911 5761 5925 5927
spec 5642 5906 5643
subst 5910 5912 5762 5928 5929
* 548 5304
+ 5647 5931
* 5 5686
* 5756 5686
+ 5933 5934
= 5935 1
+ 5637 5931
+ 5639 5934
= 5938 5640
= 5934 1
* 548 5
* 548 5240
+ 5941 5942
* 5756 17
* 5756 5264
+ 5944 5945
= 5946 1
+ 5239 5942
+ 5263 5945
= 5949 5287
= 5945 1
* 112 5240
* 1 5952
* 127 5264
* 5 5954
= 5955 59
= 5954 1
* 694 112
* 5233 127
= 5959 5101
refl 5958
law 5961
subst 5960 694 5240 5658 5962
= 1 5959
* 5233 1
* 127 638
= 5965 5966
all 5123
spec 86 112 1227
spec 5968 17 5969
spec 5967 112 5970
subst 5964 5958 5952 5971 5962
subst 5957 5958 5485 5963 5972
subst 5957 5485 5243 5499 5973
refl 5953
law 5975
subst 5956 5952 5243 5974 5976
* 5756 1
* 5 5109
= 5978 5979
spec 85 112 5106
spec 5980 5240 5981
subst 5951 5953 5244 5977 5982
refl 5948
law 5984
subst 5950 5942 5244 5983 5985
+ 1 5945
= 5946 5987
= 5944 1
* 1 148
* 5 146
= 5991 59
spec 5656 5 5657
refl 5990
law 5994
subst 5992 148 5238 5993 5995
spec 5980 5 5981
subst 5989 5990 5239 5996 5997
refl 5943
law 5999
subst 5988 5941 5239 5998 6000
subst 5947 5948 5906 5986 6001
* 5756 25
+ 5944 5978
= 6003 6004
* 17 225
* 6006 8
* 6006 5
* 6006 1
+ 6008 6009
= 6007 6010
all 6011
spec 74 548 1227
spec 6012 5 6013
spec 6005 5240 6014
subst 5940 5943 5906 6002 6015
refl 5937
law 6017
subst 5939 5931 5906 6016 6018
+ 1 5934
= 5935 6020
refl 5932
law 6022
subst 6021 5647 5637 5652 6023
subst 5936 5937 5907 6019 6024
* 5757 1
+ 59 5978
= 6026 6027
spec 79 548 4675
spec 6028 5304 6029
subst 5905 5932 5907 6025 6030
subst 5905 5907 5762 5930 6031
refl 5902
law 6033
subst 5904 5896 5762 6032 6034
+ 1 5899
= 5900 6036
= 5898 1
* 51 5240
+ 343 6039
* 51 5264
+ 1712 6041
= 6042 1
+ 5 6039
+ 17 6041
= 6045 25
spec 56 5240 1227
refl 6044
law 6048
subst 6046 6039 5240 6047 6049
+ 1 6041
= 6042 6051
spec 56 5 1227
refl 6040
law 6054
subst 6052 343 5 6053 6055
subst 6043 6044 5304 6050 6056
* 51 25
+ 1712 55
= 6058 6059
* 51 8
+ 343 55
= 6061 6062
all 6063
spec 74 51 1227
spec 6064 5 6065
spec 6060 5240 6066
subst 6038 6040 5304 6057 6067
refl 5897
law 6069
subst 6037 5895 5304 6068 6070
subst 5901 5902 5763 6035 6071
* 5758 1
+ 55 6026
= 6073 6074
spec 4767 5753 4768
spec 6075 5304 6076
subst 5760 5897 5763 6072 6077
subst 5760 5763 5684 5894 6078
* 5754 784
* 5758 5234
= 6081 6073
refl 6080
law 6083
subst 6082 784 5304 5662 6084
* 1 5234
= 5235 6086
= 915 1
+ 5753 51
+ 5757 51
= 6090 1
+ 51 548
+ 1 6092
+ 5 415
+ 51 8
= 6094 6095
spec 34 1 1227
spec 33 51 6097
spec 6096 548 6098
+ 548 51
+ 1 6100
+ 5756 51
+ 5 6102
= 6103 8
+ 5756 1
+ 1 5756
= 6105 6106
spec 15 548 1227
spec 6107 51 6108
refl 6101
law 6110
subst 6104 6100 6092 6109 6111
+ 5757 1
+ 5 6105
= 6113 6114
spec 22 548 4544
spec 6115 51 6116
subst 6091 6101 6093 6112 6117
subst 6091 6093 5754 6099 6118
s 5753
= 1 6090
+ 5753 0
s 6122
+ 5757 0
s 6124
= 6125 193
add0 5753
law 6127
refl 6123
law 6129
subst 6126 6122 5753 6128 6130
addS 5753 0
law 6132
subst 6091 6123 6120 6131 6133
refl 6089
law 6135
subst 6121 6089 6120 6134 6136
= 915 193
= 231 1
* 5405 1
* 4744 5
= 6141 1
+ 55 638
+ 343 5460
= 6144 1
+ 1 638
+ 5 5460
= 6147 8
spec 5656 1 5657
refl 6146
law 6150
subst 6148 638 548 6149 6151
+ 1 5460
= 6144 6153
refl 6143
law 6155
subst 6154 55 1 5168 6156
subst 6145 6146 5753 6152 6157
* 4744 1
+ 55 5109
= 6159 6160
spec 4767 112 4768
spec 6161 1 6162
subst 6142 6143 5753 6158 6163
= 231 64
refl 251
law 6166
subst 6165 246 5405 5630 6167
subst 6139 6140 5753 6164 6168
refl 783
law 6170
subst 6138 251 5753 6169 6171
subst 6088 6120 6089 6137 6172
subst 6088 6089 5754 6119 6173
refl 785
law 6175
subst 6087 783 5754 6174 6176
subst 5752 6080 5755 6085 6177
subst 5752 5755 5684 6079 6178
refl 786
law 6180
subst 5751 785 5684 6179 6181
subst 5237 5685 5250 5750 6182
subst 5237 5250 790 5680 6183
gen 6184
gen 6185
gen 6186
gen 6187
mp 795 5232 6188
intro 6189
imp 764 3934
all 6191
imp 6192 89
all 6193
imp 6194 89
imp 204 6195
all 6196
spec 6196 1 1227
spec 92 1 1227
mp 92 6198 6199
intro 6200
imp 263 3934
all 6202
imp 6203 89
all 6204
imp 6205 89
imp 219 6206
imp 6196 6207
all 6208
= 7 0
imp 6210 89
all 6211
imp 6212 89
imp 6213 773
all 6214
imp 6215 89
all 6216
imp 6217 89
imp 97 6218
ind 6196
* 6 112
s 6221
* 6222 1
* 279 0
s 6224
= 6223 6225
imp 6226 89
all 6227
imp 6228 89
imp 6213 6229
all 6230
spec 6216 0 1227
spec 181 1 1227
imp 97 186
imp 361 6234
= 386 17
imp 6236 89
all 6237
imp 6238 89
imp 108 1803
imp 6239 6240
all 6241
spec 125 193 1227
spec 6242 0 6243
spec 6235 1 6244
mp 6213 6245 1227
spec 97 1 1227
mp 97 6246 6247
mp 180 6233 6248
intro 6249
dne 6250
intro 6251
gen 6252
mp 6231 6232 6253
intro 6254
intro 6255
mp 6219 6220 6256
spec 3866 5 3867
mp 102 6258 3869
mp 219 6259 1227
mp 204 1227 6260
= 7 223
imp 6262 89
all 6263
imp 6264 89
* 3342 17
s 6266
= 3944 6267
imp 6268 89
all 6269
imp 6270 89
imp 6265 6271
all 6272
imp 6273 89
all 6274
imp 6275 89
* 725 5
= 6277 4162
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
= 113 112
imp 6284 89
all 6285
imp 6286 89
* 839 5
= 6288 4174
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 3925 6295
imp 4100 6296
imp 3340 6297
imp 3333 6298
imp 2864 3390
imp 629 6300
all 6301
* 934 5
s 4200
= 6303 6304
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 219 6311
imp 3471 6312
imp 6302 6313
imp 3386 6314
all 6315
= 415 449
imp 6317 89
all 6318
imp 6319 89
= 59 501
imp 6321 89
all 6322
imp 6323 89
imp 709 6324
imp 629 6325
all 6326
* 966 5
* 2547 1
s 6329
= 6328 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 219 6337
imp 720 6338
imp 6327 6339
imp 6320 6340
all 6341
all 6342
spec 741 112 1227
spec 6343 17 6344
spec 6316 17 6345
spec 6299 5 6346
mp 705 6347 1227
mp 716 6348 1227
spec 92 17 1227
mp 6287 6349 6350
mp 988 6351 1227
= 7 226
imp 6353 89
all 6354
imp 6355 89
* 4305 17
s 6357
= 4337 6358
imp 6359 89
all 6360
imp 6361 89
imp 6356 6362
all 6363
imp 6364 89
all 6365
imp 6366 89
= 7 444
imp 6368 89
all 6369
imp 6370 89
* 3615 1
* 3646 17
s 6373
= 6372 6374
imp 6375 89
all 6376
imp 6377 89
imp 6371 6378
all 6379
imp 6380 89
all 6381
imp 6382 89
* 127 6358
+ 6384 17
* 4305 6385
s 6386
= 4337 6387
imp 6388 89
all 6389
imp 6390 89
imp 6356 6391
all 6392
* 17 4162
+ 6394 1
spec 6381 6395 1227
* 966 1
= 6397 5
imp 6398 89
all 6399
imp 6400 89
s 4415
* 3998 6402
* 112 6402
+ 6404 5
* 3342 6405
s 6406
= 1 6387
* 4305 1
s 6409
* 127 6410
+ 6411 1
* 4305 6412
s 6413
* 4307 6410
= 6414 6415
* 3646 1
s 6417
* 5 6418
+ 6419 1
* 3646 6420
s 6421
* 3646 5
s 6423
* 6424 6418
= 6422 6425
all 6426
spec 752 3342 1227
spec 6427 112 6428
spec 6416 5 6429
refl 6407
law 6431
subst 6408 6407 6403 6430 6432
= 1 127
imp 6434 89
* 4307 6358
= 4337 6436
imp 6437 89
all 6438
imp 6439 89
* 3646 225
s 6441
= 6397 6442
imp 6443 89
all 6444
imp 6445 89
* 6442 5
= 6397 6447
imp 6448 89
all 6449
imp 6450 89
imp 6446 6451
= 4257 17
imp 6453 89
all 6454
imp 6455 89
= 4257 69
imp 6457 89
all 6458
imp 6459 89
imp 6456 6460
all 6461
* 193 362
s 6463
spec 649 6464 1227
spec 6462 3998 6465
spec 6452 6402 6466
= 7 225
imp 6468 89
all 6469
imp 6470 89
= 6372 6442
imp 6472 89
all 6473
imp 6474 89
imp 4334 6475
spec 6476 1 1227
spec 210 1 1227
spec 209 127 6478
spec 652 1 1227
spec 651 127 6480
mp 6356 6481 1227
mp 2699 6479 6482
mp 6435 6483 1227
mp 6471 6477 6484
mp 4341 6467 6485
mp 6440 1227 6486
intro 6487
* 3646 112
s 6489
* 6442 6490
= 6372 6491
imp 6492 89
all 6493
imp 6494 89
= 1 5
refl 1
law 6497
subst 6496 1 127 1227 6498
* 444 501
s 6500
* 6501 1
= 6502 5
imp 6503 89
all 6504
imp 6505 89
* 6402 3998
= 1 6436
* 4307 1
* 1 4307
= 6509 6510
spec 66 3998 1227
spec 6511 6402 6512
refl 6403
law 6514
subst 6508 6403 6507 6513 6515
* 2517 1
= 6517 6358
imp 6518 89
all 6519
imp 6520 89
= 6502 6490
imp 6522 89
all 6523
imp 6524 89
* 6490 5
= 6502 6526
imp 6527 89
all 6528
imp 6529 89
imp 6525 6530
* 1348 971
s 6532
* 6533 1
= 6534 17
imp 6535 89
all 6536
imp 6537 89
= 6534 69
imp 6539 89
all 6540
imp 6541 89
imp 6538 6542
all 6543
spec 649 2488 1227
spec 6544 6402 6545
spec 6531 3998 6546
* 2488 17
= 6548 6402
spec 6519 17 1227
mp 6549 6550 1227
intro 6551
mp 6521 6547 6552
subst 6506 6507 6403 6516 6553
subst 6495 127 1 6499 6554
mp 6440 1227 6555
intro 6556
mp 6435 6488 6557
intro 6558
dne 6559
subst 6401 6403 6407 6433 6560
intro 6561
gen 6562
mp 6393 6396 6563
intro 6564
mp 6383 1227 6565
intro 6566
gen 6567
mp 6280 1227 6568
intro 6569
dne 6570
mp 6367 1227 6571
intro 6572
gen 6573
mp 6283 6352 6574
intro 6575
dne 6576
mp 6276 1227 6577
intro 6578
gen 6579
mp 6194 6261 6580
intro 6581
dne 6582
intro 6583
intro 6584
gen 6585
mp 6209 6257 6586
mp 6197 6201 6587
intro 6588
intro 6589
gen 6590
gen 6591
mp 782 6190 6592
intro 6593
s 148
* 17 6595
+ 6596 5
* 112 6597
s 6598
= 6599 1
* 17 17
* 5 6601
* 1 6602
* 1 17
+ 6604 5262
+ 6603 6605
+ 51 6606
s 694
* 6608 6595
= 1 6609
= 6609 1
+ 51 5262
+ 51 6604
* 6612 6613
+ 51 5240
+ 51 5238
* 6615 6616
= 6617 1
+ 6603 5262
+ 6613 6619
* 5 5243
+ 6621 5240
+ 6616 6622
= 6623 1
+ 6604 6619
+ 51 6625
+ 5238 6622
+ 51 6627
= 6628 415
+ 6621 1
+ 5238 6630
+ 5238 1
+ 6621 6632
= 6631 6633
+ 1501 8
+ 1501 1
+ 5 6636
= 6635 6637
all 6638
spec 34 6604 1227
spec 6639 6603 6640
spec 6634 5262 6641
refl 6626
law 6643
subst 6629 6625 6606 6642 6644
+ 6616 1
+ 51 6632
= 6646 6647
+ 4763 1
= 6649 6095
all 6650
spec 23 51 1227
spec 6651 6604 6652
spec 6648 6619 6653
subst 6624 6626 6607 6645 6654
* 51 6613
* 5262 6613
+ 6656 6657
* 51 6616
* 5240 6616
+ 6659 6660
= 6661 1
+ 6613 6657
+ 6616 6660
= 6664 6646
= 6660 1
+ 5262 6603
+ 5240 1
+ 1 5240
= 6668 6669
spec 15 5262 1227
spec 6670 6603 6671
* 5262 6604
+ 5557 6673
* 5240 51
* 5240 5238
+ 6675 6676
= 6677 1
+ 5262 6673
+ 5240 6676
= 6680 6668
= 6676 1
* 1 6601
* 5 6683
* 5 5242
* 17 6685
= 6686 1
* 64 6601
spec 5566 6601 5567
* 59 6601
* 69 5242
* 1 5242
= 6691 6692
= 70 6604
spec 66 5 1227
spec 6694 1 6695
refl 6690
law 6697
subst 6693 59 64 6696 6698
= 1 6691
* 148 1
* 112 59
= 6701 6702
all 6703
spec 86 5 1227
spec 6704 1 6705
spec 84 6601 6706
subst 6700 6690 6684 6707 6698
subst 6687 6690 6688 6699 6708
subst 6687 6688 6603 6689 6709
* 17 6604
* 5 6711
* 112 5238
* 17 6713
= 6714 70
= 6713 1
* 6604 17
* 5238 1
* 5 638
= 6718 6719
spec 85 17 5106
spec 6720 17 6721
* 70 17
* 148 112
= 6724 548
= 638 548
spec 66 17 1227
spec 6726 1 6727
refl 6723
law 6729
subst 6725 70 6604 6728 6730
= 1 6724
spec 5496 1 5497
spec 6703 17 6733
subst 6732 6723 6711 6734 6730
subst 6716 6723 6717 6731 6735
subst 6716 6717 6683 6722 6736
refl 6712
law 6738
subst 6715 6711 6683 6737 6739
* 17 638
= 5584 6741
spec 6704 17 6705
spec 6742 6604 6743
subst 6682 6712 6684 6740 6744
subst 6682 6684 6603 6710 6745
refl 6679
law 6747
subst 6681 6673 6603 6746 6748
+ 1 6676
= 6677 6750
spec 53 5262 1227
refl 6674
law 6753
subst 6751 5557 5262 6752 6754
subst 6678 6679 6667 6749 6755
* 5240 415
+ 6675 5584
= 6757 6758
* 5264 8
* 5264 5
+ 6761 5490
= 6760 6762
all 6763
spec 74 5262 1227
spec 6764 51 6765
spec 6759 6604 6766
subst 6666 6674 6667 6756 6767
subst 6666 6667 6619 6672 6768
refl 6663
law 6770
subst 6665 6657 6619 6769 6771
+ 1 6660
= 6661 6773
= 6659 1
* 51 6604
+ 1307 6776
* 51 5238
+ 1307 6778
= 6779 1
+ 51 6776
+ 51 6778
= 6782 415
spec 56 6604 1227
refl 6781
law 6785
subst 6783 6776 6604 6784 6786
+ 1 6778
= 6779 6788
refl 6777
law 6790
subst 6789 1307 51 1308 6791
subst 6780 6781 6613 6787 6792
* 51 415
+ 1307 55
= 6794 6795
spec 6064 51 6065
spec 6796 6604 6797
subst 6775 6777 6613 6793 6798
refl 6658
law 6800
subst 6774 6656 6613 6799 6801
subst 6662 6663 6620 6772 6802
* 6615 1
+ 55 5584
= 6804 6805
spec 4767 5262 4768
spec 6806 6613 6807
subst 6618 6658 6620 6803 6808
subst 6618 6620 6607 6655 6809
* 6612 743
* 6615 6595
= 6812 6804
= 6595 1
+ 6604 51
+ 1 5238
= 6632 6816
spec 15 6604 1227
spec 6817 51 6818
s 6604
+ 5238 51
= 1 6821
= 6821 1
+ 6604 0
s 6824
+ 5238 0
s 6826
= 6827 193
add0 6604
law 6829
refl 6825
law 6831
subst 6828 6824 6604 6830 6832
addS 6604 0
law 6834
subst 6823 6825 6820 6833 6835
refl 6815
law 6837
subst 6822 6815 6820 6836 6838
= 6595 193
refl 743
law 6841
subst 6840 70 6604 6728 6842
subst 6814 6820 6815 6839 6843
subst 6814 6815 6613 6819 6844
refl 6811
law 6846
subst 6813 743 6613 6845 6847
* 1 6595
= 6609 6849
= 6608 1
+ 5262 51
spec 6670 51 6671
s 5262
+ 5240 51
= 1 6855
= 6855 1
+ 5262 0
s 6858
+ 5240 0
s 6860
= 6861 193
add0 5262
law 6863
refl 6859
law 6865
subst 6862 6858 5262 6864 6866
addS 5262 0
law 6868
subst 6857 6859 6854 6867 6869
refl 6852
law 6871
subst 6856 6852 6854 6870 6872
= 6608 193
spec 6726 5 6727
refl 748
law 6876
subst 6874 69 5262 6875 6877
subst 6851 6854 6852 6873 6878
subst 6851 6852 6612 6853 6879
refl 749
law 6881
subst 6850 748 6612 6880 6882
subst 6611 6811 6614 6848 6883
subst 6611 6614 6607 6810 6884
subst 6610 749 6607 6885 6882
+ 6606 51
+ 5238 5240
+ 6621 6888
+ 6889 51
= 6890 1
+ 51 6605
+ 6603 6892
+ 6621 415
+ 51 6630
= 6894 6895
* 17 5267
+ 6897 8
+ 6897 1
+ 5 6899
= 6898 6900
all 6901
spec 34 6603 1227
spec 6902 51 6903
spec 6896 6605 6904
+ 6605 51
+ 6603 6906
+ 6888 51
+ 6621 6908
= 6909 6630
= 6908 1
+ 6604 6612
+ 5238 415
= 6913 6647
spec 6639 51 6640
spec 6914 5262 6915
+ 6604 6852
+ 5238 6855
= 6918 6632
refl 6917
law 6920
subst 6919 6852 6612 6853 6921
+ 6888 1
+ 5238 6668
= 6923 6924
+ 1501 5
+ 6926 1
= 6927 6635
all 6928
spec 23 6604 1227
spec 6929 5262 6930
spec 6925 51 6931
subst 6911 6917 6912 6922 6932
subst 6911 6912 6892 6916 6933
refl 6907
law 6935
subst 6910 6906 6892 6934 6936
+ 6889 1
+ 6621 6923
= 6938 6939
+ 6897 5
+ 6941 1
= 6942 6898
all 6943
spec 23 6603 1227
spec 6944 6605 6945
spec 6940 51 6946
subst 6891 6907 6893 6937 6947
subst 6891 6893 6607 6905 6948
s 6606
= 1 6890
+ 6606 0
s 6952
+ 6889 0
s 6954
= 6955 193
add0 6606
law 6957
refl 6953
law 6959
subst 6956 6952 6606 6958 6960
addS 6606 0
law 6962
subst 6891 6953 6950 6961 6963
refl 6887
law 6965
subst 6951 6887 6950 6964 6966
= 6599 193
= 6598 1
* 1 5262
+ 6970 5
+ 1 6971
* 17 6972
* 5 5240
+ 6974 17
+ 5 6975
* 112 6976
= 6977 1
* 17 6971
+ 70 6979
* 112 6975
+ 148 6981
= 6982 1
+ 6604 6979
+ 5238 6981
= 6985 6632
= 6981 1
* 17 6970
+ 6988 69
* 112 6974
+ 6990 694
= 6991 1
+ 6603 69
+ 6621 694
= 6994 6630
refl 6993
law 6996
subst 6995 69 5262 6875 6997
+ 1 694
= 6991 6999
= 6990 1
* 17 5262
* 1 7002
* 5 5952
= 7004 59
= 5952 1
* 5262 17
spec 6742 17 6743
* 69 17
= 5958 548
refl 7009
law 7011
subst 7010 69 5262 6875 7012
= 1 5958
* 694 1
* 112 70
= 7015 7016
spec 5496 5 5497
spec 7017 17 7018
subst 7014 7009 7002 7019 7012
subst 7006 7009 7007 7013 7020
subst 7006 7007 6602 7008 7021
refl 7003
law 7023
subst 7005 7002 6602 7022 7024
* 6604 5262
spec 6720 5262 6721
* 70 5262
* 148 5240
= 7029 5241
refl 7028
law 7031
subst 7030 70 6604 6728 7032
= 1 7029
spec 6703 5262 6733
subst 7034 7028 6988 7035 7032
subst 7001 7028 7026 7033 7036
subst 7001 7026 7003 7027 7037
subst 7001 7003 6603 7025 7038
refl 6989
law 7040
subst 7000 6988 6603 7039 7041
subst 6992 6993 6619 6998 7042
+ 6974 1
* 112 7044
+ 6990 638
= 7045 7046
spec 5463 6970 5464
spec 7047 5 7048
subst 6987 6989 6619 7043 7049
refl 6984
law 7051
subst 6986 6979 6619 7050 7052
+ 1 6981
= 6982 7054
refl 6980
law 7056
subst 7055 70 6604 6728 7057
subst 6983 6984 6625 7053 7058
spec 5463 1 5464
spec 4611 6971 7060
subst 6978 6980 6625 7059 7061
subst 6978 6625 6606 6642 7062
= 6598 638
= 6597 1
+ 6971 1
+ 6975 5
= 7067 1
+ 6970 13
+ 6974 8
+ 5 7044
= 7070 7071
* 17 5264
+ 7073 8
+ 7073 1
+ 5 7075
= 7074 7076
all 7077
spec 34 6970 1227
spec 7078 1 7079
spec 7072 5 7080
+ 6970 8
+ 6974 18
= 7083 7044
refl 7082
law 7085
subst 7084 8 13 4813 7086
+ 6975 1
+ 6974 25
= 7088 7089
+ 7073 5
+ 7091 1
= 7092 7074
all 7093
spec 23 6970 1227
spec 7094 5 7095
spec 7090 1 7096
subst 7068 7082 7069 7087 7097
subst 7068 7069 6972 7081 7098
= 6597 13
= 6596 1
* 5 6613
* 17 6616
= 7103 1
+ 5 6970
spec 3903 6970 3904
* 5 6604
+ 1052 7107
* 17 5238
+ 4598 7109
= 7110 1
+ 5 7107
+ 17 7109
= 7113 25
= 7109 1
* 64 17
spec 5566 17 5567
* 59 17
* 69 112
= 7119 548
refl 7118
law 7121
subst 7120 59 64 6696 7122
= 1 7119
spec 84 17 6706
subst 7124 7118 7107 7125 7122
subst 7115 7118 7116 7123 7126
subst 7115 7116 6970 7117 7127
refl 7112
law 7129
subst 7114 7107 6970 7128 7130
+ 1 7109
= 7110 7132
refl 7108
law 7134
subst 7133 1052 5 4621 7135
subst 7111 7112 7105 7131 7136
spec 4628 6604 4629
subst 7104 7108 7105 7137 7138
subst 7104 7105 6971 7106 7139
= 6596 70
refl 744
law 7142
subst 7141 743 6613 6845 7143
subst 7101 7102 6971 7140 7144
refl 745
law 7146
subst 7100 744 6971 7145 7147
subst 7065 7066 6972 7099 7148
refl 746
law 7150
subst 7064 745 6972 7149 7151
subst 6969 6973 6606 7063 7152
refl 747
law 7154
subst 6968 746 6606 7153 7155
subst 6600 6950 6887 6967 7156
subst 6600 6887 6607 6949 7157
subst 6600 6607 749 6886 7158
gen 7159
gen 7160
gen 7161
mp 753 6594 7162
intro 7163
* 1818 5
* 2488 1
s 7166
= 7165 7167
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
= 58 225
imp 7175 89
all 7176
spec 3339 193 1227
spec 419 1 1227
mp 419 7178 7179
= 113 127
imp 7181 89
all 7182
imp 7183 89
imp 885 186
imp 3178 7185
spec 6242 17 6243
spec 7186 112 7187
+ 193 5
= 7189 17
spec 762 5 1227
+ 6 17
= 7192 1
+ 51 13
+ 168 5
= 1 7195
= 7195 1
+ 51 17
+ 7198 5
= 7199 1
+ 51 18
= 7201 415
refl 6095
law 7203
subst 7202 8 13 4813 7204
+ 7198 1
+ 51 25
= 7206 7207
spec 6651 5 6652
spec 7208 1 7209
subst 7200 6095 7194 7205 7210
= 7195 13
= 168 1
+ 5 51
spec 3903 51 3904
+ 17 51
= 1 7216
= 7216 1
+ 5 0
s 7219
+ 17 0
s 7221
= 7222 193
add0 5
law 7224
refl 7220
law 7226
subst 7223 7219 5 7225 7227
addS 5 0
law 7229
subst 7218 7220 6 7228 7230
refl 7214
law 7232
subst 7217 7214 6 7231 7233
subst 7213 7214 4763 7215 7234
refl 7
law 7236
subst 7212 6 4763 7235 7237
subst 7197 6649 7194 7211 7238
subst 7196 7 7194 7239 7237
+ 415 5
spec 6651 1 6652
spec 6650 5 7242
= 7192 42
= 6 1
+ 1 51
spec 15 1 1227
spec 14 51 7247
= 1 7214
= 7214 1
+ 1 0
s 7251
= 7220 193
add0 1
law 7254
refl 7252
law 7256
subst 7253 7251 1 7255 7257
addS 1 0
law 7259
subst 7250 7252 193 7258 7260
refl 7246
law 7262
subst 7249 7246 193 7261 7263
subst 7245 7246 415 7248 7264
refl 7189
law 7266
subst 7244 193 415 7265 7267
subst 7193 7241 7194 7243 7268
subst 7193 7194 7 7240 7269
subst 7193 7 17 1227 7270
mp 7190 7191 7271
intro 7272
mp 764 7188 7273
mp 7184 7274 1227
mp 3925 7180 7275
* 3493 5
s 6517
= 7277 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
* 1818 1
* 1817 1817
* 1817 7287
s 7288
= 7286 7289
imp 7290 89
all 7291
= 415 1817
imp 7293 89
all 7294
imp 7295 89
spec 692 721 1227
= 415 231
imp 7298 89
all 7299
imp 7300 89
imp 629 7301
imp 4108 7302
spec 636 168 1227
spec 7303 225 7304
mp 4104 7305 4139
mp 3386 7306 1227
mp 7296 7297 7307
* 226 501
s 7309
* 7310 5
s 6502
= 7311 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
* 223 17
* 223 3492
* 7320 7321
+ 7322 5
* 3493 7323
= 7324 7278
imp 7325 89
all 7326
imp 7327 89
* 246 1817
* 1071 7329
+ 7330 1
spec 7317 7331 1227
* 1818 7331
* 2488 7330
s 7334
= 7333 7335
spec 7326 7330 1227
= 7324 1
* 1818 7330
+ 7339 7286
* 3493 7322
+ 7341 7277
= 7342 1
+ 7339 7289
* 3492 3492
* 3492 7345
s 7346
+ 7341 7347
= 7348 1
* 838 7330
s 7350
+ 7339 7351
* 2401 7322
s 7353
+ 7341 7354
= 7355 1
+ 1818 838
* 7357 7330
s 7358
+ 3493 2401
* 7360 7322
s 7361
* 1 7322
s 7363
= 7362 7364
= 1 2517
= 2517 1
+ 246 168
* 7368 362
s 7369
+ 223 246
* 7371 449
s 7372
= 7373 1
+ 1817 838
s 7375
= 1 7360
+ 3493 1
+ 3492 1
s 7379
= 7378 7380
spec 11 1817 1227
spec 7381 838 7382
refl 7357
law 7384
subst 7377 7357 7376 7383 7385
= 7373 193
* 7371 1
+ 234 251
= 7388 7389
+ 226 5
* 7391 1
* 226 1
+ 7393 59
= 7392 7394
all 7395
spec 80 246 1227
spec 7396 168 7397
spec 7390 362 7398
refl 7370
law 7400
subst 7387 7369 7375 7399 7401
subst 7374 7376 7357 7386 7402
* 1 449
s 7404
= 2517 7405
+ 246 17
s 7407
= 1 7371
addS 246 17
law 7410
refl 7368
law 7412
subst 7409 7368 7408 7411 7413
= 226 193
+ 223 112
= 1 7416
refl 7407
law 7418
subst 7417 7407 127 1227 7419
refl 223
law 7421
subst 7415 127 7407 7420 7422
subst 4775 7408 7368 7414 7423
refl 2488
law 7425
subst 7406 223 7368 7424 7426
subst 7367 7370 7357 7403 7427
subst 7366 2488 7357 7428 7426
refl 7359
law 7430
subst 7365 7357 2488 7429 7431
+ 7339 7350
s 7433
+ 7341 7353
s 7435
= 7436 193
= 1 7361
* 7360 1
* 3493 1
* 2401 1
+ 7440 7441
= 7439 7442
+ 7310 5
* 7444 1
* 7310 1
+ 7446 59
= 7445 7447
all 7448
spec 80 1818 1227
spec 7449 838 7450
spec 7443 7330 7451
refl 7358
law 7453
subst 7438 7358 7433 7452 7454
refl 7434
law 7456
subst 7437 7433 7358 7455 7457
addS 7339 7350
law 7459
subst 7356 7434 7359 7458 7460
subst 7356 7359 7335 7432 7461
+ 7341 193
= 7348 7463
= 1 7353
= 7353 1
* 168 1071
* 362 7329
* 7467 7468
* 449 7321
* 1 7470
= 7471 7346
* 246 7320
= 1 7473
= 7473 1
* 168 5
* 246 7476
* 246 17
* 223 7478
= 7479 234
refl 7477
law 7481
subst 7480 7476 362 1227 7482
+ 6974 5238
+ 5262 7484
+ 5 7485
= 1 7479
= 7479 1
+ 5 5262
* 5405 7489
* 4744 5245
= 7491 1
+ 7489 7484
+ 5245 1
+ 17 6668
= 7494 7495
spec 4501 5262 4502
spec 7496 7484 7497
* 51 7489
* 112 7489
+ 7499 7500
* 51 5245
* 127 5245
+ 7502 7503
= 7504 1
+ 7489 7500
+ 5245 7503
= 7507 7494
= 7503 1
+ 5238 6974
+ 1 1501
= 6636 7511
spec 15 5238 1227
spec 7512 6974 7513
* 112 5262
+ 148 7515
* 127 5240
+ 146 7517
= 7518 1
+ 5238 7515
+ 1501 7517
= 7521 6636
= 7517 1
* 5 694
* 17 5233
= 7525 70
refl 7524
law 7527
subst 7526 694 5240 5658 7528
* 5238 17
* 1501 1
* 17 5109
= 7531 7532
spec 6704 112 6705
spec 7533 17 7534
* 148 17
* 146 112
= 7537 548
refl 7536
law 7539
subst 7538 148 5238 5993 7540
= 1 7537
* 146 1
* 127 70
= 7543 7544
spec 5968 5 5969
spec 7545 17 7546
subst 7542 7536 7515 7547 7540
subst 7523 7536 7530 7541 7548
subst 7523 7530 7524 7535 7549
subst 7523 7524 6974 7529 7550
refl 7520
law 7552
subst 7522 7515 6974 7551 7553
+ 1 7517
= 7518 7555
refl 7516
law 7557
subst 7556 148 5238 5993 7558
subst 7519 7520 7510 7554 7559
* 127 25
+ 146 5109
= 7561 7562
* 225 8
+ 5111 4760
= 7564 7565
all 7566
spec 74 112 1227
spec 7567 5 7568
spec 7563 5262 7569
subst 7509 7516 7510 7560 7570
subst 7509 7510 7484 7514 7571
refl 7506
law 7573
subst 7508 7500 7484 7572 7574
+ 1 7503
= 7504 7576
= 7502 1
* 51 5262
+ 343 7579
+ 1712 6039
= 7581 1
+ 5 7579
+ 17 6039
= 7584 25
spec 56 5262 1227
refl 7583
law 7587
subst 7585 7579 5262 7586 7588
+ 1 6039
= 7581 7590
refl 7580
law 7592
subst 7591 343 5 6053 7593
subst 7582 7583 7489 7589 7594
spec 6060 5262 6066
subst 7578 7580 7489 7595 7596
refl 7501
law 7598
subst 7577 7499 7489 7597 7599
subst 7505 7506 7493 7575 7600
spec 6161 7489 6162
subst 7492 7501 7493 7601 7602
subst 7492 7493 7486 7498 7603
* 5405 7476
* 4744 7478
= 7606 6159
= 7478 1
* 7198 5
* 5405 17
= 7610 1
+ 343 69
+ 1712 694
= 7613 1
+ 5 69
+ 17 694
= 7616 25
refl 7615
law 7618
subst 7617 69 5262 6875 7619
= 7613 6999
refl 7612
law 7622
subst 7621 343 5 6053 7623
subst 7614 7615 7489 7620 7624
= 6140 6143
spec 4767 17 4768
spec 7626 5 7627
subst 7611 7612 7489 7625 7628
= 7478 6604
= 246 1
spec 2981 51 2982
= 1 5612
= 5612 1
= 5617 193
add0 17
law 7636
refl 7222
law 7638
subst 7635 7221 17 7637 7639
addS 17 0
law 7641
subst 7634 7222 168 7640 7642
refl 7216
law 7644
subst 7633 7216 168 7643 7645
subst 7631 7216 7198 7632 7646
refl 7476
law 7648
subst 7630 168 7198 7647 7649
subst 7608 7609 7489 7629 7650
refl 7605
law 7652
subst 7607 7476 7489 7651 7653
* 1 7478
= 7479 7655
subst 7656 246 5405 5630 7482
subst 7488 7605 7490 7654 7657
subst 7488 7490 7486 7604 7658
subst 7487 7477 7486 7659 7482
+ 5 5238
* 7198 7661
+ 17 1501
* 5405 7663
= 7664 1
+ 5262 6974
+ 7661 7666
+ 5240 7073
+ 7663 7668
= 7669 1
+ 5238 7666
+ 5 7671
+ 1501 7668
+ 17 7673
= 7674 25
= 7673 1
+ 5262 7510
+ 1501 7073
+ 5240 7678
= 7679 6668
refl 7677
law 7681
subst 7680 7510 7484 7514 7682
+ 1501 6668
+ 5240 6636
= 7684 7685
+ 1021 8
+ 1021 1
+ 5 7688
= 7687 7689
all 7690
spec 34 5238 1227
spec 7691 5262 7692
spec 7686 6974 7693
subst 7676 7677 7485 7683 7694
refl 7672
law 7696
subst 7675 7671 7485 7695 7697
+ 7663 1
+ 17 6636
= 7699 7700
spec 4501 5238 4502
spec 7701 7666 7702
subst 7670 7672 7486 7698 7703
* 51 7661
* 17 7661
+ 7705 7706
* 51 7663
* 112 7663
+ 7708 7709
= 7710 1
+ 7661 7706
+ 7663 7709
= 7713 7699
= 7709 1
+ 69 7109
* 112 1501
+ 694 7717
= 7718 1
+ 5262 7109
+ 5240 7717
= 7721 6668
= 7717 1
* 5262 112
spec 6742 112 6743
* 694 127
= 7726 5101
refl 7119
law 7728
subst 7727 69 5262 6875 7729
= 1 7726
spec 7017 112 7018
subst 7731 7119 7109 7732 7729
subst 7723 7119 7724 7730 7733
subst 7723 7724 6974 7725 7734
refl 7720
law 7736
subst 7722 7109 6974 7735 7737
+ 1 7717
= 7718 7739
refl 7716
law 7741
subst 7740 69 5262 6875 7742
subst 7719 7720 7666 7738 7743
* 112 25
+ 694 638
= 7745 7746
spec 5463 5 5464
spec 7747 5238 7748
subst 7715 7716 7666 7744 7749
refl 7712
law 7751
subst 7714 7706 7666 7750 7752
+ 1 7709
= 7710 7754
= 7708 1
+ 343 6778
* 51 1501
+ 1712 7758
= 7759 1
+ 5 6778
+ 17 7758
= 7762 25
spec 56 5238 1227
refl 7761
law 7765
subst 7763 6778 5238 7764 7766
+ 1 7758
= 7759 7768
refl 7757
law 7770
subst 7769 343 5 6053 7771
subst 7760 7761 7661 7767 7772
spec 6060 5238 6066
subst 7756 7757 7661 7773 7774
refl 7707
law 7776
subst 7755 7705 7661 7775 7777
subst 7711 7712 7667 7753 7778
spec 7626 7661 7627
subst 7665 7707 7667 7779 7780
subst 7665 7667 7486 7704 7781
* 7198 1071
* 5405 7320
= 7784 6140
= 7320 1
* 5405 5
* 4744 17
= 7788 1
+ 343 148
+ 1712 146
= 7791 1
+ 5 148
+ 17 146
= 7794 25
refl 7793
law 7796
subst 7795 148 5238 5993 7797
+ 1 146
= 7791 7799
refl 7790
law 7801
subst 7800 343 5 6053 7802
subst 7792 7793 7661 7798 7803
spec 6161 5 6162
subst 7789 7790 7661 7804 7805
= 7320 6604
refl 1071
law 7808
subst 7807 246 5405 5630 7809
subst 7786 7787 7661 7806 7810
refl 7783
law 7812
subst 7785 1071 7661 7811 7813
* 1 7320
= 7473 7815
refl 7467
law 7817
subst 7816 168 7198 7647 7818
subst 7475 7783 7662 7814 7819
subst 7475 7662 7486 7782 7820
subst 7475 7486 7477 7660 7821
subst 7475 7477 1817 7483 7822
subst 7474 7467 1817 7823 7818
* 3492 1
= 7825 7346
= 1 7470
= 7470 1
* 362 246
* 7829 1817
* 449 223
* 7831 3492
* 1 3492
= 7832 7833
* 449 1
= 7835 7404
spec 66 362 1227
spec 7836 246 7837
refl 7830
law 7839
subst 7834 7829 1817 7838 7840
= 1 7832
* 7831 1
* 449 234
= 7843 7844
* 501 5
* 7846 1
* 501 59
= 7847 7848
all 7849
spec 86 362 1227
spec 7850 246 7851
spec 7845 1817 7852
subst 7842 7830 7468 7853 7840
subst 7828 7830 7287 7841 7854
refl 7468
law 7856
subst 7827 7468 7287 7855 7857
refl 7288
law 7859
subst 7826 7287 7468 7858 7860
subst 7472 1817 7467 7824 7861
* 7320 1
* 2401 7863
* 7473 7835
= 7864 7865
* 2447 59
* 501 1
* 231 7868
= 7867 7869
all 7870
* 226 17
* 7872 59
* 521 70
= 7873 7874
all 7875
all 7876
spec 700 168 1227
spec 7877 362 7878
spec 7871 1071 7879
spec 7866 7329 7880
subst 7466 7469 7288 7862 7881
refl 7350
law 7883
subst 7465 7350 7288 7882 7884
refl 7344
law 7886
subst 7464 7288 7350 7885 7887
subst 7349 7352 7335 7462 7888
+ 7341 1
= 7342 7890
refl 7340
law 7892
subst 7891 7286 7289 1227 7893
subst 7343 7344 7335 7889 7894
+ 7322 1
* 3493 7896
+ 7341 7440
= 7897 7898
* 7310 8
+ 7311 7446
= 7900 7901
all 7902
spec 74 1818 1227
spec 7903 7330 7904
spec 7899 1 7905
subst 7338 7340 7335 7895 7906
mp 7336 7337 7907
intro 7908
mp 7328 7332 7909
intro 7910
mp 7319 1227 7911
intro 7912
gen 7913
mp 7292 7308 7914
intro 7915
dne 7916
mp 7285 1227 7917
intro 7918
gen 7919
mp 7177 7276 7920
intro 7921
dne 7922
mp 7174 1227 7923
intro 7924
gen 7925
mp 218 1227 7926
intro 7927
dne 7928
intro 7929
intro 7930
intro 7931
intro 7932
gen 7933
gen 7934
gen 7935
gen 7936
mp 742 7164 7937
intro 7938
* 5233 69
= 7940 1
* 112 83
* 112 69
* 127 7943
= 7944 1
* 112 5565
* 146 148
= 1 7947
spec 7545 70 7546
refl 696
law 7950
subst 7948 696 7946 7949 7951
= 7944 5109
= 7943 1
* 17 148
= 1 7955
= 7955 1
= 7955 70
refl 5565
law 7959
subst 7958 70 6604 6728 7960
subst 7957 7107 6970 7128 7961
subst 7956 5565 6970 7962 7960
* 17 64
= 7515 1
* 1 69
= 7524 59
refl 7966
law 7968
subst 7967 69 5262 6875 7969
* 6604 5
spec 6720 5 6721
* 70 5
= 7536 6604
refl 7973
law 7975
subst 7974 70 6604 6728 7976
= 1 7536
spec 6703 5 6733
subst 7978 7973 7964 7979 7976
subst 7965 7973 7971 7977 7980
subst 7965 7971 7966 7972 7981
subst 7965 7966 6970 7970 7982
= 7943 638
refl 83
law 7985
subst 7984 59 64 6696 7986
subst 7954 7964 6970 7983 7987
subst 7954 6970 5565 7963 7988
refl 7942
law 7990
subst 7953 83 5565 7989 7991
subst 7945 7946 696 7952 7992
spec 5967 59 5970
subst 7941 7942 696 7993 7994
gen 7995
gen 7996
gen 7997
gen 7998
mp 701 7939 7999
intro 8000
spec 683 1 1227
mp 629 8002 1227
* 168 1
* 17 6601
s 8005
= 8004 8006
imp 8007 89
all 8008
imp 8009 89
s 59
* 6 8011
= 8012 687
spec 8008 8011 1227
s 64
* 193 8015
* 1 1
* 1 8017
s 8018
= 8016 8019
subst 2088 5 193 1227 2090
* 6 5
s 8022
* 2072 8023
= 8024 1
+ 8017 8018
+ 8017 8026
+ 8017 8027
+ 1 8028
+ 1 8029
+ 1 8030
+ 51 8031
+ 51 8032
* 193 193
* 193 8034
s 8035
* 6 6
* 6 8037
s 8038
= 1 8039
= 8039 1
+ 8032 51
+ 685 686
+ 685 8043
+ 685 8044
+ 5 8045
+ 5 8046
+ 5 8047
+ 51 8048
+ 8049 51
= 8050 1
+ 8031 51
+ 51 8052
+ 8048 51
+ 51 8054
= 8055 415
= 8054 1
+ 51 8030
+ 1 8058
spec 6096 8030 6098
+ 8030 51
+ 1 8061
+ 8047 51
+ 5 8063
= 8064 8
= 8063 1
+ 51 8029
+ 1 8067
spec 6096 8029 6098
+ 8029 51
+ 1 8070
+ 8046 51
+ 5 8072
= 8073 8
= 8072 1
+ 51 8028
+ 1 8076
spec 6096 8028 6098
+ 8028 51
+ 1 8079
+ 8045 51
+ 5 8081
= 8082 8
= 8081 1
+ 51 8027
+ 8017 8085
+ 685 415
+ 685 1
+ 51 8088
= 8087 8089
+ 6601 8
+ 6601 1
+ 5 8092
= 8091 8093
all 8094
spec 34 8017 1227
spec 8095 51 8096
spec 8090 8027 8097
+ 8027 51
+ 8017 8099
+ 8044 51
+ 685 8101
= 8102 8088
= 8101 1
+ 51 8026
+ 8017 8105
spec 8090 8026 8097
+ 8026 51
+ 8017 8108
+ 8043 51
+ 685 8110
= 8111 8088
= 8110 1
+ 51 8018
+ 8017 8114
spec 8090 8018 8097
+ 8018 51
+ 8017 8117
+ 686 51
+ 685 8119
= 8120 8088
+ 686 1
+ 1 686
= 8122 8123
spec 15 8018 1227
spec 8124 51 8125
refl 8118
law 8127
subst 8121 8117 8114 8126 8128
+ 8043 1
+ 685 8122
= 8130 8131
+ 6601 5
+ 8133 1
= 8134 8091
all 8135
spec 23 8017 1227
spec 8136 8018 8137
spec 8132 51 8138
subst 8113 8118 8115 8129 8139
subst 8113 8115 8105 8116 8140
refl 8109
law 8142
subst 8112 8108 8105 8141 8143
+ 8044 1
+ 685 8130
= 8145 8146
spec 8136 8026 8137
spec 8147 51 8148
subst 8104 8109 8106 8144 8149
subst 8104 8106 8085 8107 8150
refl 8100
law 8152
subst 8103 8099 8085 8151 8153
+ 8045 1
+ 685 8145
= 8155 8156
spec 8136 8027 8137
spec 8157 51 8158
subst 8084 8100 8086 8154 8159
subst 8084 8086 8076 8098 8160
refl 8080
law 8162
subst 8083 8079 8076 8161 8163
+ 8046 1
+ 5 8155
= 8165 8166
spec 22 8028 4544
spec 8167 51 8168
subst 8075 8080 8077 8164 8169
subst 8075 8077 8067 8078 8170
refl 8071
law 8172
subst 8074 8070 8067 8171 8173
+ 8047 1
+ 5 8165
= 8175 8176
spec 22 8029 4544
spec 8177 51 8178
subst 8066 8071 8068 8174 8179
subst 8066 8068 8058 8069 8180
refl 8062
law 8182
subst 8065 8061 8058 8181 8183
+ 8048 1
+ 5 8175
= 8185 8186
spec 22 8030 4544
spec 8187 51 8188
subst 8057 8062 8059 8184 8189
subst 8057 8059 8032 8060 8190
refl 8053
law 8192
subst 8056 8052 8032 8191 8193
+ 8049 1
+ 51 8185
= 8195 8196
spec 6651 8031 6652
spec 8197 51 8198
subst 8051 8053 8033 8194 8199
s 8032
= 1 8050
+ 8032 0
s 8203
+ 8049 0
s 8205
= 8206 193
add0 8032
law 8208
refl 8204
law 8210
subst 8207 8203 8032 8209 8211
addS 8032 0
law 8213
subst 8051 8204 8201 8212 8214
refl 8042
law 8216
subst 8202 8042 8201 8215 8217
= 8039 193
= 8038 1
+ 1 8017
+ 1 8221
+ 51 8222
* 415 8223
+ 5 685
+ 5 8225
+ 51 8226
* 4763 8227
= 8228 1
+ 1 8027
+ 8223 8230
+ 5 8044
+ 8227 8232
= 8233 1
+ 8222 8230
+ 51 8235
+ 8226 8232
+ 51 8237
= 8238 415
= 8237 1
+ 8221 8230
+ 1 8241
+ 8225 8232
+ 5 8243
= 8244 8
= 8243 1
+ 8017 8230
+ 1 8247
+ 685 8232
+ 5 8249
= 8250 8
+ 685 8
+ 5 8088
= 8252 8253
spec 8095 1 8096
spec 8254 8027 8255
refl 8248
law 8257
subst 8251 8247 8029 8256 8258
+ 8225 1
= 8260 8253
spec 22 8017 4544
spec 8261 8230 8262
subst 8246 8248 8030 8259 8263
refl 8242
law 8265
subst 8245 8241 8030 8264 8266
+ 8226 1
+ 5 8260
= 8268 8269
spec 22 8221 4544
spec 8270 8230 8271
subst 8240 8242 8031 8267 8272
refl 8236
law 8274
subst 8239 8235 8031 8273 8275
+ 8227 1
+ 51 8268
= 8277 8278
spec 6651 8222 6652
spec 8279 8230 8280
subst 8234 8236 8032 8276 8281
* 51 8223
* 1 8223
+ 8283 8284
* 51 8227
* 5 8227
+ 8286 8287
= 8288 1
+ 8223 8284
+ 8227 8287
= 8291 8277
= 8287 1
* 1 8222
+ 52 8294
* 5 8226
+ 1052 8296
= 8297 1
+ 1 8294
+ 5 8296
= 8300 8
= 8296 1
* 1 8221
+ 8017 8303
* 5 8225
+ 685 8305
= 8306 8088
* 5 8
+ 685 59
= 8308 8309
spec 73 1 4649
spec 8310 8017 8311
refl 8304
law 8313
subst 8307 8303 8026 8312 8314
spec 8310 8221 8311
subst 8302 8304 8027 8315 8316
refl 8299
law 8318
subst 8301 8294 8027 8317 8319
+ 1 8296
= 8297 8321
refl 8295
law 8323
subst 8322 52 1 4657 8324
subst 8298 8299 8230 8320 8325
spec 4664 8222 4665
subst 8293 8295 8230 8326 8327
refl 8290
law 8329
subst 8292 8284 8230 8328 8330
+ 1 8287
= 8288 8332
= 8286 1
* 51 8222
+ 1307 8335
* 51 8226
+ 1307 8337
= 8338 1
+ 51 8335
+ 51 8337
= 8341 415
= 8337 1
* 51 8221
+ 55 8344
* 51 8225
+ 343 8346
= 8347 1
+ 1 8344
+ 5 8346
= 8350 8
= 8346 1
* 51 8017
+ 55 8353
* 51 685
+ 343 8355
= 8356 1
+ 1 8353
+ 5 8355
= 8359 8
spec 56 8017 1227
refl 8358
law 8362
subst 8360 8353 8017 8361 8363
+ 1 8355
= 8356 8365
refl 8354
law 8367
subst 8366 55 1 5168 8368
subst 8357 8358 8221 8364 8369
spec 6064 1 6065
spec 6063 8017 8371
subst 8352 8354 8221 8370 8372
refl 8349
law 8374
subst 8351 8344 8221 8373 8375
+ 1 8346
= 8347 8377
refl 8345
law 8379
subst 8378 55 1 5168 8380
subst 8348 8349 8222 8376 8381
spec 6063 8221 8371
subst 8343 8345 8222 8382 8383
refl 8340
law 8385
subst 8342 8335 8222 8384 8386
+ 1 8337
= 8338 8388
refl 8336
law 8390
subst 8389 1307 51 1308 8391
subst 8339 8340 8223 8387 8392
spec 6796 8222 6797
subst 8334 8336 8223 8393 8394
refl 8285
law 8396
subst 8333 8283 8223 8395 8397
subst 8289 8290 8231 8331 8398
spec 4767 1 4768
spec 4766 8223 8400
subst 8229 8285 8231 8399 8401
subst 8229 8231 8032 8282 8402
* 415 8034
* 4763 8037
= 8405 4764
= 8037 1
* 415 415
* 4763 4763
= 8409 1
+ 415 8221
spec 6650 8221 7242
* 1 415
+ 6794 8413
* 51 4763
* 5 4763
+ 8415 8416
= 8417 1
+ 415 8413
+ 4763 8416
= 8420 6649
= 8416 1
+ 52 8017
+ 1052 685
+ 1 685
= 8424 8425
refl 8423
law 8427
subst 8426 52 1 4657 8428
spec 4664 1 4665
subst 8422 8423 8221 8429 8430
refl 8419
law 8432
subst 8421 8413 8221 8431 8433
+ 1 8416
= 8417 8435
= 8415 1
+ 1307 343
= 8438 1
+ 51 55
+ 51 343
= 8441 415
refl 8440
law 8443
subst 8442 55 1 5168 8444
+ 1 343
= 8438 8446
refl 6795
law 8448
subst 8447 1307 51 1308 8449
subst 8439 8440 415 8445 8450
spec 6796 1 6797
subst 8437 6795 415 8451 8452
refl 8414
law 8454
subst 8436 6794 415 8453 8455
subst 8418 8419 8411 8434 8456
spec 4766 415 8400
subst 8410 8414 8411 8457 8458
subst 8410 8411 8223 8412 8459
* 415 193
* 4763 6
= 8462 4764
refl 8461
law 8464
subst 8463 193 415 7265 8465
* 1 6
= 8037 8467
refl 8034
law 8469
subst 8468 193 415 7265 8470
subst 8407 8461 8408 8466 8471
subst 8407 8408 8223 8460 8472
refl 8404
law 8474
subst 8406 8034 8223 8473 8475
* 1 8037
= 8038 8477
refl 8035
law 8479
subst 8478 193 415 7265 8480
subst 8220 8404 8224 8476 8481
subst 8220 8224 8032 8403 8482
refl 8036
law 8484
subst 8219 8035 8032 8483 8485
subst 8041 8201 8042 8218 8486
subst 8041 8042 8033 8200 8487
subst 8040 8036 8033 8488 8485
+ 51 415
+ 51 8221
* 8490 8491
+ 51 4763
+ 51 8225
* 8493 8494
= 8495 1
+ 1 8230
+ 51 8497
+ 8491 8498
+ 5 8232
+ 51 8500
+ 8494 8501
= 8502 1
+ 8221 8498
+ 51 8504
+ 8225 8501
+ 51 8506
= 8507 415
= 8506 1
+ 8017 8498
+ 1 8510
+ 685 8501
+ 5 8512
= 8513 8
= 8512 1
+ 8017 8497
+ 51 8516
+ 685 8500
+ 51 8518
= 8519 415
= 8518 1
spec 8254 8230 8255
subst 8521 8248 8030 8259 8522
refl 8517
law 8524
subst 8520 8516 8030 8523 8525
spec 8090 8497 8097
subst 8515 8517 8058 8526 8527
refl 8511
law 8529
subst 8514 8510 8058 8528 8530
spec 8261 8498 8262
subst 8509 8511 8059 8531 8532
subst 8509 8059 8032 8060 8533
refl 8505
law 8535
subst 8508 8504 8032 8534 8536
+ 8494 1
+ 51 8260
= 8538 8539
spec 6651 8221 6652
spec 8540 8498 8541
subst 8503 8505 8033 8537 8542
* 51 8491
* 415 8491
+ 8544 8545
* 51 8494
* 4763 8494
+ 8547 8548
= 8549 1
+ 8491 8545
+ 8494 8548
= 8552 8538
= 8548 1
+ 1 8026
+ 8491 8555
+ 5 8043
+ 8494 8557
= 8558 1
+ 8221 8555
+ 51 8560
+ 8225 8557
+ 51 8562
= 8563 415
= 8562 1
+ 8017 8555
+ 1 8566
+ 685 8557
+ 5 8568
= 8569 8
spec 8254 8026 8255
refl 8567
law 8572
subst 8570 8566 8230 8571 8573
spec 8261 8555 8262
subst 8565 8567 8497 8574 8575
refl 8561
law 8577
subst 8564 8560 8497 8576 8578
spec 8540 8555 8541
subst 8559 8561 8498 8579 8580
* 1 8491
+ 8544 8582
* 5 8494
+ 8547 8584
= 8585 1
+ 8491 8582
+ 8494 8584
= 8588 8538
= 8584 1
+ 52 8303
+ 1052 8305
= 8592 1
+ 1 8303
+ 5 8305
= 8595 8
refl 8594
law 8597
subst 8596 8303 8026 8312 8598
+ 1 8305
= 8592 8600
refl 8591
law 8602
subst 8601 52 1 4657 8603
subst 8593 8594 8555 8599 8604
spec 4664 8221 4665
subst 8590 8591 8555 8605 8606
refl 8587
law 8608
subst 8589 8582 8555 8607 8609
+ 1 8584
= 8585 8611
= 8547 1
+ 1307 8344
+ 1307 8346
= 8615 1
+ 51 8344
+ 51 8346
= 8618 415
refl 8617
law 8620
subst 8619 8344 8221 8373 8621
= 8615 8377
refl 8614
law 8624
subst 8623 1307 51 1308 8625
subst 8616 8617 8491 8622 8626
spec 6796 8221 6797
subst 8613 8614 8491 8627 8628
refl 8583
law 8630
subst 8612 8544 8491 8629 8631
subst 8586 8587 8556 8610 8632
spec 4766 8491 8400
subst 8554 8583 8556 8633 8634
subst 8554 8556 8498 8581 8635
refl 8551
law 8637
subst 8553 8545 8498 8636 8638
+ 1 8548
= 8549 8640
refl 8546
law 8642
subst 8641 8544 8491 8629 8643
subst 8550 8551 8499 8639 8644
* 8493 1
+ 55 4764
= 8646 8647
spec 4767 415 4768
spec 8648 8491 8649
subst 8496 8546 8499 8645 8650
subst 8496 8499 8033 8543 8651
* 193 1
s 8653
* 8490 8654
* 8493 8023
= 8656 8646
= 8023 1
+ 8221 51
+ 8225 51
= 8660 1
+ 51 8017
+ 1 8662
spec 6096 8017 6098
+ 8017 51
+ 1 8665
+ 685 51
+ 5 8667
= 8668 8
= 8088 8425
spec 15 8017 1227
spec 8670 51 8671
refl 8666
law 8673
subst 8669 8665 8662 8672 8674
spec 8261 51 8262
subst 8661 8666 8663 8675 8676
subst 8661 8663 8491 8664 8677
s 8221
= 1 8660
+ 8221 0
s 8681
+ 8225 0
s 8683
= 8684 193
add0 8221
law 8686
refl 8682
law 8688
subst 8685 8681 8221 8687 8689
addS 8221 0
law 8691
subst 8661 8682 8679 8690 8692
refl 8659
law 8694
subst 8680 8659 8679 8693 8695
= 8023 193
= 8022 1
* 415 1
* 4763 5
= 8700 1
+ 55 8017
+ 343 685
= 8703 8425
refl 8702
law 8705
subst 8704 55 1 5168 8706
spec 4766 1 8400
subst 8701 8702 8221 8707 8708
= 8022 64
refl 8653
law 8711
subst 8710 193 415 7265 8712
subst 8698 8699 8221 8709 8713
refl 8654
law 8715
subst 8697 8653 8221 8714 8716
subst 8658 8679 8659 8696 8717
subst 8658 8659 8491 8678 8718
refl 8655
law 8720
subst 8657 8654 8491 8719 8721
* 1 8023
= 8024 8723
s 193
= 2072 1
+ 415 51
+ 4763 51
= 8728 1
+ 51 7246
+ 51 7214
= 8731 415
refl 8730
law 8733
subst 8732 7246 415 7248 8734
spec 6650 51 7242
subst 8729 8730 8490 8735 8736
s 415
= 1 8728
+ 415 0
s 8740
+ 4763 0
s 8742
= 8743 193
add0 415
law 8745
refl 8741
law 8747
subst 8744 8740 415 8746 8748
addS 415 0
law 8750
subst 8729 8741 8738 8749 8751
refl 8727
law 8753
subst 8739 8727 8738 8752 8754
= 2072 193
refl 8725
law 8757
subst 8756 193 415 7265 8758
subst 8726 8738 8727 8755 8759
subst 8726 8727 8490 8737 8760
* 8725 8654
refl 8762
law 8763
subst 8724 8725 8490 8761 8764
subst 8025 8655 8492 8722 8765
subst 8025 8492 8033 8652 8766
subst 8025 8033 8036 8489 8767
subst 8020 193 5 8021 8768
mp 8013 8014 8769
intro 8770
mp 8010 1227 8771
intro 8772
gen 8773
mp 196 8003 8774
intro 8775
dne 8776
intro 8777
gen 8778
mp 693 8001 8779
intro 8780
spec 198 1 1227
= 0 1
imp 8783 89
imp 629 8784
spec 189 0 1227
spec 8785 1 8786
mp 629 8787 1227
subst 6496 1 0 1227 6498
mp 8783 8788 8789
intro 8790
mp 192 8782 8791
intro 8792
gen 8793
mp 684 8781 8794
intro 8795
= 8 246
imp 8797 89
all 8798
imp 8799 89
imp 8800 668
imp 629 8801
all 8802
imp 8803 672
imp 8804 89
imp 8805 89
imp 629 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 680 8811
all 8812
= 8 0
imp 8814 89
all 8815
imp 8816 89
imp 8817 668
imp 629 8818
all 8819
imp 8820 200
imp 8821 89
imp 8822 89
imp 629 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
ind 680
= 59 168
imp 8830 89
all 8831
imp 8832 89
imp 8817 8833
imp 629 8834
all 8835
imp 102 89
imp 8836 8837
imp 8838 89
imp 8839 89
imp 419 8840
imp 8841 89
spec 8826 193 1227
mp 419 1227 7179
= 415 0
imp 8845 89
all 8846
imp 8847 89
spec 181 0 1227
imp 108 629
imp 625 8850
all 8851
spec 125 51 1227
spec 8852 1 8853
spec 8851 0 8854
mp 629 8855 1227
mp 8817 8856 1227
mp 8848 8849 8857
intro 8858
dne 8859
intro 8860
intro 8861
gen 8862
mp 8836 1227 8863
mp 102 8864 3869
intro 8865
mp 8839 8844 8866
intro 8867
mp 8842 8843 8868
intro 8869
mp 8828 8829 8870
= 8 223
imp 8872 89
all 8873
imp 8874 89
imp 8875 668
imp 629 8876
all 8877
imp 885 89
imp 8878 8879
imp 8880 89
imp 8881 89
imp 629 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
* 5 168
= 415 8888
imp 8889 89
all 8890
imp 8891 89
* 17 246
= 59 8893
imp 8894 89
all 8895
imp 8896 89
imp 8800 8897
imp 629 8898
all 8899
= 113 8888
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8900 8905
imp 8906 89
imp 8907 89
imp 8892 8908
imp 8909 89
spec 8885 8467 1227
= 415 168
imp 8912 89
all 8913
imp 8914 89
spec 636 1 1227
spec 635 6 8916
mp 629 8917 1227
spec 419 5 1227
mp 8915 8918 8919
mp 8892 1227 8920
= 1 168
imp 8922 89
= 70 112
imp 8924 89
all 8925
imp 8926 89
= 70 148
imp 8928 89
all 8929
imp 8930 89
imp 8927 8931
spec 649 1 1227
spec 648 5 8933
spec 8932 168 8934
imp 709 757
imp 629 8936
spec 8937 1 1227
mp 629 8938 1227
spec 651 17 6480
spec 209 168 6478
mp 8800 8941 1227
mp 8923 8942 1227
mp 263 8940 8943
mp 664 8939 8944
mp 668 8935 8945
mp 8897 1227 8946
intro 8947
= 64 8888
spec 8895 5 1227
= 6604 8893
subst 6496 1 168 1227 6498
* 1 246
= 251 8953
spec 66 168 1227
spec 8954 5 8955
subst 8951 168 1 8952 8956
mp 8949 8950 8957
intro 8958
mp 8897 1227 8959
intro 8960
mp 8923 8948 8961
intro 8962
dne 8963
intro 8964
intro 8965
gen 8966
mp 8900 1227 8967
= 8 8888
imp 8969 89
all 8970
imp 8971 89
spec 2973 1 2974
spec 4049 8467 8973
mp 121 8974 1227
spec 659 1 1227
spec 658 6 8976
mp 8915 8977 8919
mp 8972 8975 8978
mp 8904 8968 8979
intro 8980
mp 8907 8921 8981
intro 8982
mp 8910 8911 8983
intro 8984
intro 8985
mp 121 1227 1227
intro 8987
intro 8988
mp 673 1227 8989
intro 8990
dne 8991
mp 121 8986 8992
intro 8993
mp 671 1227 1227
intro 8995
intro 8996
mp 673 1227 8997
intro 8998
dne 8999
mp 671 8994 9000
intro 9001
mp 674 1227 1227
intro 9003
intro 9004
mp 676 1227 9005
intro 9006
dne 9007
mp 674 9002 9008
intro 9009
mp 676 1227 3156
intro 9011
dne 9012
mp 629 9010 9013
intro 9014
mp 677 9015 1227
mp 8887 1227 9016
intro 9017
gen 9018
mp 679 1227 9019
intro 9020
dne 9021
intro 9022
gen 9023
mp 8813 8871 9024
gen 9025
mp 682 8796 9026
intro 9027
+ 4598 1
= 9029 69
imp 9030 89
all 9031
imp 9032 89
= 25 4598
imp 9034 89
all 9035
imp 9036 89
= 113 1309
imp 9038 89
all 9039
imp 9040 89
+ 1309 1
= 9042 5
imp 9043 89
all 9044
imp 9045 89
imp 9046 121
imp 9041 9047
spec 4050 1052 4051
spec 9048 59 9049
= 5 1052
imp 2050 121
spec 110 5 1227
spec 9052 1052 9053
= 1 4598
refl 1052
law 9056
subst 9055 1052 5 4621 9057
mp 9051 9054 9058
mp 9037 9050 9059
= 9042 148
imp 9061 89
all 9062
imp 9063 89
imp 629 9064
imp 6287 9065
= 147 5460
imp 9067 89
all 9068
imp 9069 89
imp 108 9070
imp 4100 9071
all 9072
= 2691 112
imp 9074 89
all 9075
imp 9076 89
* 225 17
+ 9078 1
= 9079 148
imp 9080 89
all 9081
imp 9082 89
imp 108 9083
imp 9077 9084
all 9085
all 9086
spec 157 5 1227
spec 9087 5 9088
spec 9073 51 9089
spec 9066 1 9090
mp 3191 9091 3193
mp 629 9092 1227
mp 9033 9060 9093
intro 9094
gen 9095
gen 9096
mp 660 9028 9097
intro 9098
+ 7216 1
= 9100 7214
imp 9101 89
all 9102
imp 9103 89
= 5329 18
imp 9105 89
all 9106
imp 9107 89
imp 9108 4047
all 9109
spec 166 5 1227
spec 9110 1 9111
spec 164 51 9112
= 169 7214
imp 9114 89
all 9115
imp 9116 89
= 9100 168
imp 9118 89
all 9119
imp 9120 89
+ 5612 1
= 9122 246
imp 9123 89
all 9124
imp 9125 89
= 9122 5
imp 9127 89
all 9128
imp 9129 89
imp 1803 9130
imp 9126 9131
+ 4776 1
= 9133 17
imp 9134 89
all 9135
imp 9136 89
= 9133 5
imp 9138 89
all 9139
imp 9140 89
imp 108 9141
imp 9137 9142
all 9143
spec 125 7214 1227
spec 9144 6 9145
spec 9132 7246 9146
= 7214 6
imp 7218 9130
spec 110 7214 1227
spec 9149 6 9150
refl 6
law 9152
subst 8922 6 4763 7235 9153
subst 7218 4763 6 9154 7215
mp 9148 9151 9155
mp 9121 9147 9156
= 7 7214
imp 9158 89
all 9159
imp 9160 89
= 386 168
imp 9162 89
all 9163
imp 9164 89
imp 186 1803
imp 9165 9166
spec 3254 193 3255
spec 9167 7246 9168
mp 173 9169 1227
= 193 7246
imp 7245 186
spec 110 193 1227
spec 9172 7246 9173
subst 7249 7246 415 7248 7263
subst 7245 415 7246 9175 7265
mp 9171 9174 9176
mp 9161 9170 9177
mp 9117 9157 9178
mp 9104 9113 9179
intro 9180
gen 9181
gen 9182
mp 653 9099 9183
intro 9184
= 5109 694
imp 9186 89
all 9187
imp 9188 89
* 112 64
= 9190 69
spec 9187 64 1227
* 127 5262
= 9193 1
* 638 5
* 5460 17
= 9196 6604
refl 9195
law 9198
subst 9197 638 17 1227 9199
= 1 9196
spec 5968 1 5969
spec 5495 5 9202
subst 9201 9195 9190 9203 9199
subst 9194 9195 69 9200 9204
mp 9191 9192 9205
intro 9206
mp 9189 1227 9207
intro 9208
gen 9209
mp 641 1227 9210
intro 9211
dne 9212
intro 9213
gen 9214
gen 9215
gen 9216
mp 650 9185 9217
intro 9218
+ 1307 1
= 9220 69
imp 9221 89
all 9222
imp 9223 89
= 415 1307
imp 9225 89
all 9226
imp 9227 89
= 9220 5
imp 9229 89
all 9230
imp 9231 89
imp 9232 629
imp 9228 9233
spec 8852 1307 8853
spec 9234 59 9235
= 51 1307
= 51 1
imp 9238 629
spec 110 51 1227
spec 9239 1307 9240
= 1 1307
refl 1307
law 9243
subst 9242 1307 51 1308 9244
mp 9237 9241 9245
mp 9228 9236 9246
= 9220 148
imp 9248 89
all 9249
imp 9250 89
imp 629 9251
imp 819 9252
= 4119 5460
imp 9254 89
all 9255
imp 9256 89
imp 108 9257
imp 705 9258
all 9259
spec 4134 5 4135
spec 9260 51 9261
spec 9253 1 9262
mp 625 9263 1227
mp 629 9264 1227
mp 9224 9247 9265
intro 9266
intro 9267
gen 9268
gen 9269
mp 637 9219 9270
intro 9271
= 51 350
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 348 9277
imp 9278 89
= 51 285
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 283 9284
imp 9285 89
s 5756
+ 9287 1
= 9288 368
imp 9289 89
all 9290
imp 9291 89
+ 373 5756
= 51 9293
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 9292 9298
imp 9299 89
imp 9286 9300
imp 361 9301
all 9302
all 9303
imp 9279 89
imp 9304 9305
imp 9306 89
imp 9307 89
imp 9279 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
spec 618 51 1227
s 1307
= 342 9315
imp 9316 89
all 9317
imp 9318 89
* 1 9315
+ 9320 51
= 51 9321
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
imp 9319 9326
imp 9327 89
* 168 51
s 9329
= 7 9330
imp 9331 89
all 9332
imp 9333 89
* 1 9330
+ 9335 5
= 51 9336
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 9334 9341
imp 9342 89
s 5238
+ 9344 1
* 366 51
s 9346
= 9345 9347
imp 9348 89
all 9349
imp 9350 89
* 1 9347
+ 9352 5238
= 51 9353
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 9351 9358
imp 9359 89
imp 9343 9360
imp 361 9361
all 9362
all 9363
imp 9328 89
imp 9364 9365
imp 9366 89
imp 9367 89
imp 9328 9368
imp 9369 89
spec 9311 51 1227
+ 341 0
= 9372 9315
spec 9317 0 1227
= 9372 1
+ 51 51
= 1 9315
= 9315 1
= 1 9376
= 9376 1
+ 51 0
s 9381
= 9382 193
add0 51
law 9384
refl 9382
law 9386
subst 9383 9381 51 9385 9387
addS 51 0
law 9389
subst 9380 9382 341 9388 9390
refl 9376
law 9392
subst 9379 9376 341 9391 9393
= 9315 193
refl 9315
law 9396
subst 9395 1307 51 1308 9397
subst 9378 341 9376 9394 9398
subst 9377 9315 9376 9399 9397
+ 9376 0
add0 9376
law 9402
= 9372 7251
refl 9372
law 9405
subst 9404 341 9376 9394 9406
subst 9375 9401 9376 9403 9407
subst 9375 9376 9315 9400 9408
mp 9373 9374 9409
intro 9410
mp 9319 1227 9411
* 0 9315
+ 9413 51
= 51 9414
spec 9323 0 1227
= 1 9414
= 9414 1
+ 0 51
spec 3 51 1227
= 9414 7246
= 9413 1
* 0 9376
spec 49 9376 1227
= 9413 48
refl 9413
law 9426
subst 9425 9315 9376 9399 9427
subst 9422 9423 0 9424 9428
refl 9414
law 9430
subst 9421 9413 0 9429 9431
subst 9418 9419 51 9420 9432
subst 9417 9414 51 9433 9431
mp 9415 9416 9434
intro 9435
mp 9325 9412 9436
intro 9437
mp 9328 1227 9438
mp 9364 1227 3267
mp 9328 9440 9438
intro 9441
mp 9367 9439 9442
intro 9443
mp 9370 9371 9444
intro 9445
mp 9313 9314 9446
intro 9447
gen 9448
mp 621 9272 9449
intro 9450
= 224 1361
imp 9452 89
all 9453
imp 9454 89
+ 1366 127
= 17 9456
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
imp 9455 9461
imp 9462 89
imp 9463 89
imp 1355 9464
imp 9465 89
imp 9466 89
imp 357 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
= 386 1361
imp 9476 89
all 9477
imp 9478 89
+ 1366 112
= 17 9480
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
imp 9479 9485
imp 9486 89
imp 9487 89
imp 1355 9488
imp 9489 89
imp 9490 89
imp 357 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 104
imp 9475 9500
all 9501
all 9502
imp 587 9503
all 9504
imp 361 465
all 9506
all 9507
= 224 344
imp 9509 89
all 9510
imp 9511 89
+ 349 127
= 17 9513
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
imp 9512 9518
imp 9519 89
imp 9520 89
imp 9508 9521
imp 9522 89
imp 9523 89
imp 357 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9508 399
imp 9533 89
imp 9534 89
imp 357 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 9543 104
imp 9532 9544
all 9545
all 9546
ind 587
imp 361 517
all 9549
all 9550
imp 9551 399
imp 9552 89
imp 9553 89
imp 357 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 411
spec 413 17 1227
spec 9563 1 9564
mp 9543 9565 1227
subst 6496 1 51 9566 6498
spec 9563 5 9564
mp 9532 9568 1227
subst 2050 51 1 9567 9569
intro 9570
intro 9571
gen 9572
gen 9573
mp 9547 9548 9574
imp 1167 1407
all 9576
all 9577
imp 9578 1210
imp 9579 89
imp 9580 89
imp 357 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
= 17 5101
imp 9590 89
imp 9589 9591
imp 9592 89
imp 9593 89
all 9594
= 386 1416
imp 9596 89
all 9597
imp 9598 89
+ 1421 112
= 17 9600
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
imp 9599 9605
imp 9606 89
imp 9607 89
imp 1410 9608
imp 9609 89
imp 9610 89
imp 357 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 3008 1544
all 9620
all 9621
= 386 2991
imp 9623 89
all 9624
imp 9625 89
+ 2996 112
= 17 9627
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 9626 9632
imp 9633 89
imp 9634 89
imp 9622 9635
imp 9636 89
imp 9637 89
imp 357 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
= 5 4427
imp 9647 89
imp 9646 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 9619 9653
imp 448 1544
all 9655
all 9656
imp 9657 485
imp 9658 89
imp 9659 89
imp 357 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 500 1596
all 9669
all 9670
imp 9671 536
imp 9672 89
imp 9673 89
imp 357 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
= 5 4773
imp 9683 89
imp 9682 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9668 9689
all 9690
spec 558 112 1227
spec 9691 17 9692
spec 9654 5 9693
mp 9475 9694 1227
= 17 4427
imp 9696 89
imp 9646 9697
imp 9698 89
imp 9699 89
all 9700
= 224 1416
imp 9702 89
all 9703
imp 9704 89
+ 1421 127
= 17 9706
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
imp 9705 9711
imp 9712 89
imp 9713 89
imp 1410 9714
imp 9715 89
imp 9716 89
imp 357 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 1482 89
imp 1547 9726
imp 9727 89
imp 9728 89
imp 357 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 1849 1596
all 9738
all 9739
* 1387 5
s 9741
= 386 9742
imp 9743 89
all 9744
imp 9745 89
* 1 9742
+ 9747 112
= 17 9748
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
imp 9746 9753
imp 9754 89
imp 9755 89
imp 9740 9756
imp 9757 89
imp 9758 89
imp 357 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 9684
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9737 9772
imp 448 1596
all 9774
all 9775
imp 9776 485
imp 9777 89
imp 9778 89
imp 357 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
* 5 1887
s 9788
+ 9789 1
= 9790 368
imp 9791 89
all 9792
imp 9793 89
+ 373 9788
= 127 9795
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 9794 9800
imp 9801 89
imp 292 9802
imp 500 9803
all 9804
all 9805
imp 9806 536
imp 9807 89
imp 9808 89
imp 357 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
= 5 7404
imp 9818 89
imp 9817 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 9787 9824
all 9825
spec 558 127 1227
spec 9826 112 9827
spec 9773 5 9828
mp 9725 9829 1227
= 112 17
= 4446 1
mp 9696 1227 1227
intro 9833
intro 9834
mp 9698 1227 9835
intro 9836
dne 9837
subst 4414 17 4427 9838 4421
= 4446 4773
= 224 2991
imp 9841 89
all 9842
imp 9843 89
+ 2996 127
= 17 9845
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
imp 9844 9850
imp 9851 89
imp 9852 89
imp 9622 9853
imp 9854 89
imp 9855 89
imp 357 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
= 2794 9742
imp 9865 89
all 9866
imp 9867 89
+ 9747 225
= 17 9869
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
imp 9868 9874
imp 9875 89
imp 9876 89
imp 9740 9877
imp 9878 89
imp 9879 89
imp 357 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9767 2050
imp 9888 9889
= 169 1580
imp 9891 89
all 9892
imp 9893 89
imp 9894 9803
all 9895
all 9896
* 1483 5
s 9898
= 224 9899
imp 9900 89
all 9901
imp 9902 89
* 1 9899
+ 9904 127
= 17 9905
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
imp 9903 9910
imp 9911 89
imp 9912 89
imp 9897 9913
imp 9914 89
imp 9915 89
imp 357 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
= 386 9899
imp 9925 89
all 9926
imp 9927 89
+ 9904 112
= 17 9929
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
imp 9928 9934
imp 9935 89
imp 9936 89
imp 9897 9937
imp 9938 89
imp 9939 89
imp 357 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9948 104
imp 9924 9949
all 9950
spec 9951 5 1227
spec 9890 1 9952
= 112 590
imp 9954 89
imp 9864 9955
mp 9864 1227 1227
intro 9957
intro 9958
mp 9956 1227 9959
intro 9960
dne 9961
mp 9864 9953 9962
mp 9646 1227 1227
intro 9964
intro 9965
mp 9698 1227 9966
intro 9967
dne 9968
mp 9646 9963 9969
refl 590
law 9971
subst 9840 5 1 9970 9972
subst 9832 4427 17 9839 9973
mp 9954 1227 1227
intro 9975
intro 9976
mp 9956 1227 9977
intro 9978
dne 9979
subst 3699 590 17 9974 9980
mp 9831 1227 9981
intro 9982
gen 9983
mp 9701 9830 9984
intro 9985
dne 9986
mp 37 1227 9987
intro 9988
gen 9989
mp 9595 9695 9990
intro 9991
dne 9992
intro 9993
intro 9994
gen 9995
gen 9996
intro 9997
gen 9998
mp 9505 9575 9999
gen 10000
mp 589 9451 10001
intro 10002
imp 9595 89
= 112 4427
imp 10005 89
imp 9646 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
s 7872
= 7 10012
imp 10013 89
all 10014
imp 10015 89
* 1 10012
+ 10017 5
= 112 10018
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
imp 10016 10023
imp 10024 89
imp 10025 89
all 10026
imp 1644 89
all 10028
imp 10029 89
all 10030
spec 442 5 1227
spec 10031 1 10032
spec 440 112 10033
= 127 4773
imp 10035 89
imp 9767 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
spec 10039 1 1227
= 127 350
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
imp 348 10047
imp 10048 89
= 362 285
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
imp 283 10054
imp 10055 89
= 362 1399
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 1398 10061
imp 10062 89
imp 10056 10063
imp 1167 10064
all 10065
all 10066
= 169 1172
imp 10068 89
all 10069
imp 10070 89
+ 1177 17
= 127 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10071 10077
imp 10078 89
imp 10079 89
imp 10067 10080
imp 10081 89
imp 10082 89
imp 10049 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
spec 9644 17 1227
= 342 1713
imp 10090 89
all 10091
imp 10092 89
+ 1718 51
= 112 10094
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
imp 10093 10099
imp 10100 89
* 366 127
s 10102
= 504 10103
imp 10104 89
all 10105
imp 10106 89
* 1 10103
+ 10108 502
= 225 10109
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 10107 10114
imp 10115 89
imp 995 10116
imp 500 10117
all 10118
all 10119
imp 10120 10026
imp 10121 89
imp 10122 89
imp 10101 10123
imp 10124 89
spec 10086 5 1227
mp 10101 1227 1227
= 386 1387
imp 10128 89
all 10129
imp 10130 89
* 1246 225
s 10132
= 1394 10133
imp 10134 89
all 10135
imp 10136 89
* 1 10133
+ 10138 1392
= 362 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10137 10144
imp 10145 89
imp 2486 10146
imp 10131 10147
* 366 362
s 10149
= 1531 10150
imp 10151 89
all 10152
imp 10153 89
* 1 10150
+ 10155 1529
= 449 10156
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 10154 10161
imp 10162 89
imp 852 10163
imp 1487 10164
all 10165
spec 10166 5 1227
spec 10148 1 10167
= 2718 1348
imp 10169 89
all 10170
imp 10171 89
imp 2738 1803
imp 3035 10173
spec 3254 362 3255
spec 10174 444 10175
mp 500 10176 1227
spec 102 362 1227
mp 10172 10177 10178
mp 1352 10168 10179
mp 995 10180 1227
intro 10181
intro 10182
gen 10183
gen 10184
mp 10120 1227 10185
mp 10025 10186 1227
intro 10187
mp 10122 10127 10188
intro 10189
mp 10125 10126 10190
intro 10191
mp 10088 10089 10192
intro 10193
mp 9646 1227 10194
* 1359 17
s 10196
= 365 10197
imp 10198 89
all 10199
imp 10200 89
* 1 10197
+ 10202 363
= 112 10203
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
imp 10201 10208
imp 10209 89
= 224 10197
imp 10211 89
all 10212
imp 10213 89
+ 10202 127
= 112 10215
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
imp 10214 10220
imp 10221 89
* 1414 112
s 10223
= 2794 10224
imp 10225 89
all 10226
imp 10227 89
* 1 10224
+ 10229 225
= 127 10230
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 10228 10235
imp 10236 89
= 7 10224
imp 10238 89
all 10239
imp 10240 89
+ 10229 5
= 127 10242
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
imp 10241 10247
imp 10248 89
imp 10249 3699
imp 10237 10250
* 1467 127
s 10252
= 169 10253
imp 10254 89
all 10255
imp 10256 89
* 1 10253
+ 10258 17
= 225 10259
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
imp 10257 10264
imp 10265 89
= 7 10253
imp 10267 89
all 10268
imp 10269 89
+ 10258 5
= 225 10271
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
imp 10270 10276
imp 10277 89
imp 10278 104
imp 10266 10279
all 10280
imp 2486 104
imp 2474 10282
all 10283
all 10284
= 449 314
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
imp 312 10290
imp 10291 89
= 449 326
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
imp 325 10297
imp 10298 89
imp 10299 104
imp 10292 10300
all 10301
all 10302
all 10303
spec 339 17 1227
spec 10304 5 10305
spec 10285 223 10306
spec 10281 112 10307
spec 10251 4427 10308
mp 10222 10309 1227
= 2794 226
imp 10311 89
all 10312
imp 10313 89
= 2989 444
imp 10315 89
all 10316
imp 10317 89
* 444 112
s 10319
= 7 10320
imp 10321 89
all 10322
imp 10323 89
* 1 10320
+ 10325 5
= 127 10326
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
imp 10324 10331
imp 10332 89
= 452 10224
imp 10334 89
all 10335
imp 10336 89
+ 10229 450
= 127 10338
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
imp 10337 10343
imp 10344 89
imp 10333 10345
imp 10318 10346
imp 1352 10117
all 10348
spec 10349 127 1227
spec 10347 1 10350
spec 92 223 1227
mp 10314 10351 10352
mp 10025 10353 1227
mp 10210 10310 10354
mp 10005 10195 10355
intro 10356
mp 10008 10042 10357
intro 10358
mp 10041 1227 10359
intro 10360
gen 10361
mp 10027 10034 10362
intro 10363
dne 10364
intro 10365
mp 484 1227 1227
intro 10367
intro 10368
mp 486 1227 10369
intro 10370
dne 10371
mp 484 10366 10372
intro 10373
mp 468 1227 1227
intro 10375
intro 10376
mp 486 1227 10377
intro 10378
dne 10379
mp 468 10374 10380
intro 10381
mp 487 1227 1227
intro 10383
intro 10384
mp 489 1227 10385
intro 10386
dne 10387
mp 487 10382 10388
intro 10389
mp 489 1227 2376
intro 10391
dne 10392
mp 357 10390 10393
intro 10394
mp 490 10395 1227
mp 10011 1227 10396
intro 10397
gen 10398
mp 492 1227 10399
intro 10400
dne 10401
mp 10004 1227 10402
intro 10403
gen 10404
mp 495 1227 10405
intro 10406
dne 10407
intro 10408
gen 10409
gen 10410
gen 10411
mp 559 10003 10412
intro 10413
imp 301 89
all 10415
+ 796 5
= 10417 17
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 325 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
* 193 5
spec 431 10428 1227
spec 10427 17 10429
imp 333 89
all 10431
imp 10432 89
spec 10431 1 1227
= 10417 225
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
imp 325 10439
imp 10440 89
imp 10441 333
* 722 1
+ 10443 5
= 10444 362
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
imp 1445 10449
imp 10450 89
imp 10451 1454
all 10452
= 294 449
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
imp 283 10458
imp 10459 89
= 449 285
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 283 10465
imp 10466 89
imp 10460 10467
all 10468
all 10469
spec 436 112 1227
spec 10470 17 10471
spec 10453 5 10472
spec 10442 1 10473
mp 301 10474 1227
mp 292 10434 10475
intro 10476
mp 10433 1227 10477
intro 10478
gen 10479
mp 10416 10430 10480
intro 10481
dne 10482
gen 10483
gen 10484
gen 10485
mp 443 10414 10486
intro 10487
mp 283 1227 1227
intro 10489
intro 10490
mp 300 1227 10491
intro 10492
dne 10493
mp 283 1227 10494
mp 298 1227 1227
intro 10496
intro 10497
mp 300 1227 10498
intro 10499
dne 10500
spec 316 1 1227
= 225 1
+ 3984 17
= 10504 42
= 796 313
spec 66 279 1227
spec 10506 1 10507
refl 294
law 10509
subst 10505 293 284 10508 10510
= 1 10504
subst 10512 294 127 1227 10510
subst 10503 294 285 10511 10513
mp 286 10502 10514
intro 10515
mp 318 1227 10516
intro 10517
gen 10518
mp 297 10501 10519
intro 10520
dne 10521
mp 289 10495 10522
intro 10523
intro 10524
gen 10525
gen 10526
gen 10527
gen 10528
mp 437 10488 10529
intro 10530
= 264 168
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 263 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
imp 430 10541
all 10542
= 7 168
imp 10544 89
all 10545
imp 10546 89
+ 8004 5
= 10548 0
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
imp 10547 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
ind 430
+ 58 0
= 10560 0
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 419 10565
imp 10566 89
spec 10556 0 1227
* 193 0
+ 10569 0
= 10570 0
spec 10562 0 1227
* 6 0
+ 10573 0
= 10574 1
mul0 193
law 10576
add0 10569
law 10578
subst 10575 10569 0 10577 10579
mp 10571 10572 10580
intro 10581
mp 10564 8844 10582
intro 10583
mp 10567 10568 10584
intro 10585
mp 10558 10559 10586
+ 234 5
= 10588 246
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 6265 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
mp 424 1227 1227
intro 10599
intro 10600
mp 426 1227 10601
intro 10602
dne 10603
+ 7393 5
= 10605 223
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
imp 6356 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
= 6 246
imp 10616 89
= 1752 223
imp 10618 89
all 10619
imp 10620 89
+ 234 168
= 10622 246
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 10621 10627
imp 10628 89
spec 10613 6 1227
imp 7213 89
= 1757 5
imp 10632 89
all 10633
imp 10634 89
imp 10631 10635
imp 1803 10636
spec 210 6 1227
spec 10637 246 10638
mp 3199 10639 1227
mp 10617 10640 1227
mp 10621 1227 10641
+ 251 6
= 10643 168
spec 10624 1 1227
+ 231 168
= 10646 1
s 264
+ 231 17
s 10649
= 10650 193
refl 10648
law 10652
subst 10651 264 17 1227 10653
addS 251 5
law 10655
subst 10647 10648 168 10654 10656
mp 10644 10645 10657
intro 10658
mp 10626 10642 10659
intro 10660
mp 10629 10630 10661
intro 10662
mp 10615 1227 10663
intro 10664
+ 234 0
= 10666 246
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 4108 10671
imp 10672 89
spec 10613 0 1227
spec 419 112 1227
mp 4108 1227 10675
* 246 193
+ 10677 0
= 10678 168
spec 10668 193 1227
* 223 6
+ 10681 0
= 10682 1
+ 251 246
+ 231 223
= 10685 1
+ 64 1
+ 64 168
= 10687 10688
= 1 223
subst 8922 6 246 1227 9153
refl 246
law 10692
subst 10690 246 6 10691 10693
+ 58 6
refl 10695
law 10696
subst 10689 6 246 10694 10697
subst 10686 10643 168 10657 10698
mulS 246 1
law 10700
add0 10677
law 10702
subst 10683 10677 10684 10701 10703
subst 10683 10684 168 10699 10704
mp 10679 10680 10705
intro 10706
mp 10670 10676 10707
intro 10708
mp 10673 10674 10709
intro 10710
mp 10615 1227 10711
intro 10712
mp 10617 10665 10713
intro 10714
dne 10715
mp 10615 1227 10716
intro 10717
gen 10718
mp 423 10604 10719
intro 10720
dne 10721
intro 10722
mp 263 1227 1227
intro 10724
intro 10725
mp 426 1227 10726
intro 10727
dne 10728
mp 263 10723 10729
mp 10598 1227 10730
intro 10731
gen 10732
mp 429 1227 10733
intro 10734
dne 10735
intro 10736
gen 10737
mp 10543 10587 10738
gen 10739
mp 432 10531 10740
intro 10741
imp 97 419
spec 175 0 1227
spec 10743 1 10744
mp 97 10745 6247
gen 10746
mp 420 10742 10747
intro 10748
= 5 51
= 17 51
= 224 1713
imp 10752 89
all 10753
imp 10754 89
+ 1718 127
= 112 10756
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
imp 10755 10761
imp 10762 89
= 112 1
imp 1726 10764
imp 10763 10765
= 169 1675
imp 10767 89
all 10768
imp 10769 89
+ 1680 17
= 127 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 10770 10776
imp 10777 89
= 7 1675
imp 10779 89
all 10780
imp 10781 89
+ 1680 5
= 127 10783
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 10782 10788
imp 10789 89
imp 10790 104
imp 10778 10791
all 10792
= 362 314
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 312 10798
imp 10799 89
= 362 326
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
imp 325 10805
imp 10806 89
imp 10807 104
imp 10800 10808
all 10809
all 10810
all 10811
spec 339 5 1227
spec 10812 1 10813
spec 337 0 10814
spec 10793 17 10815
spec 10766 51 10816
mp 398 10817 1227
mp 357 10818 1227
intro 10819
mp 398 1227 1227
intro 10821
intro 10822
mp 400 1227 10823
intro 10824
dne 10825
mp 398 10820 10826
intro 10827
mp 385 1227 1227
intro 10829
intro 10830
mp 400 1227 10831
intro 10832
dne 10833
mp 385 10828 10834
intro 10835
mp 401 1227 1227
intro 10837
intro 10838
mp 403 1227 10839
intro 10840
dne 10841
mp 401 10836 10842
intro 10843
mp 403 1227 2376
intro 10845
dne 10846
mp 357 10844 10847
intro 10848
mp 404 10849 1227
mp 10751 1227 10850
intro 10851
gen 10852
mp 406 1227 10853
intro 10854
dne 10855
mp 10750 1227 10856
intro 10857
gen 10858
mp 409 1227 10859
intro 10860
dne 10861
intro 10862
gen 10863
gen 10864
mp 414 10749 10865
intro 10866
+ 796 17
= 10868 225
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
imp 312 10873
imp 10874 89
+ 4161 112
= 10876 362
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 3965 10881
imp 10882 89
= 7 3307
imp 10884 89
all 10885
imp 10886 89
+ 4161 5
= 10888 362
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 10887 10893
imp 10894 89
imp 10895 2050
imp 10883 10896
+ 4173 17
= 10898 449
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
imp 3346 10903
imp 10904 89
= 7 3342
imp 10906 89
all 10907
imp 10908 89
+ 4173 5
= 10910 449
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
imp 10909 10915
imp 10916 89
imp 10917 104
imp 10905 10918
all 10919
= 252 501
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
imp 250 10925
imp 10926 89
= 264 501
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
imp 263 10932
imp 10933 89
imp 10934 104
imp 10927 10935
all 10936
all 10937
spec 276 127 1227
spec 10938 278 10939
spec 10920 5 10940
spec 10897 1 10941
+ 3312 5
= 362 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10887 10948
imp 10949 89
imp 10950 10895
+ 4195 5
= 10952 449
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
imp 843 10957
imp 10958 89
imp 852 10959
all 10960
= 501 285
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
imp 283 10966
imp 10967 89
= 294 501
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
imp 283 10973
imp 10974 89
imp 10968 10975
all 10976
all 10977
spec 305 127 1227
spec 10978 112 10979
spec 10961 17 10980
spec 10951 5 10981
mp 321 10982 1227
mp 10875 10942 10983
spec 10951 1 10981
mp 333 10985 1227
mp 10441 10984 10986
intro 10987
intro 10988
gen 10989
gen 10990
gen 10991
gen 10992
gen 10993
mp 340 10867 10994
intro 10995
mp 291 1227 10491
intro 10997
dne 10998
mp 283 1227 10999
spec 10870 1 1227
= 10504 1
subst 11002 285 127 3902 10511
mp 295 11001 11003
intro 11004
mp 10872 1227 11005
intro 11006
gen 11007
mp 288 3892 11008
intro 11009
dne 11010
mp 298 11000 11011
intro 11012
intro 11013
gen 11014
gen 11015
gen 11016
gen 11017
mp 306 10996 11018
intro 11019
imp 236 89
all 11021
= 232 10649
= 4548 2980
= 127 112
imp 11024 11025
= 4777 13
= 225 5
imp 11027 11028
all 11029
spec 46 112 1227
spec 11030 17 11031
spec 11026 231 11032
+ 7872 127
= 11034 1
= 362 1
+ 7393 112
+ 7872 112
= 11037 11038
imp 664 2050
imp 121 11040
spec 214 5 1227
spec 11041 1 11042
= 386 226
imp 11044 89
all 11045
imp 11046 89
= 224 444
imp 11048 89
all 11049
imp 11050 89
+ 521 112
= 11052 362
+ 7393 127
= 11054 362
imp 11055 204
imp 11053 11056
imp 11051 11057
= 2794 1348
imp 11059 89
all 11060
imp 11061 89
+ 1171 127
= 11063 449
* 444 1
+ 11065 225
= 11066 449
imp 11067 204
imp 11064 11068
imp 11062 11069
all 11070
= 2989 1387
imp 11072 89
all 11073
imp 11074 89
+ 2990 225
= 11076 501
* 1348 1
+ 11078 17
= 11079 501
imp 11080 204
imp 11077 11081
imp 11075 11082
all 11083
all 11084
= 224 1483
imp 11086 89
all 11087
imp 11088 89
+ 9741 112
= 11090 971
* 1387 1
+ 11092 17
= 11093 971
imp 11094 204
imp 11091 11095
imp 11089 11096
all 11097
all 11098
all 11099
= 232 1528
= 235 1528
imp 11102 204
imp 11101 11103
imp 230 11104
all 11105
all 11106
all 11107
all 11108
spec 244 225 1227
spec 11109 127 11110
spec 11100 17 11111
spec 11085 112 11112
spec 11071 1 11113
spec 11058 5 11114
mp 11047 11115 1227
mp 236 11116 1227
mp 233 11117 1227
mp 108 11043 11118
= 2794 444
imp 11120 89
all 11121
imp 11122 89
= 11034 362
= 11037 362
imp 11125 664
imp 11124 11126
imp 11123 11127
= 2989 1348
imp 11129 89
all 11130
imp 11131 89
+ 1171 225
= 11133 449
+ 11065 127
= 11135 449
imp 11136 204
imp 11134 11137
imp 11132 11138
all 11139
= 2123 1387
imp 11141 89
all 11142
imp 11143 89
+ 2990 362
= 11145 501
imp 11146 11081
imp 11144 11147
all 11148
all 11149
spec 11100 112 11111
spec 11150 17 11151
spec 11140 5 11152
spec 11128 1 11153
mp 230 11154 1227
mp 233 11155 1227
mp 236 11156 1227
mp 204 11119 11157
subst 2088 5 1 11158 2090
subst 6496 1 5 11159 6498
refl 10649
law 11161
subst 11039 5 1 11160 11162
= 1 11052
refl 235
law 11165
subst 11164 235 225 1227 11166
subst 11036 235 10649 11163 11167
subst 11035 225 10649 11168 1227
mp 11023 11033 11169
mp 9831 1227 11170
intro 11171
gen 11172
mp 11022 1227 11173
intro 11174
dne 11175
mp 37 1227 11176
intro 11177
gen 11178
mp 255 1227 11179
intro 11180
dne 11181
intro 11182
mp 268 1227 1227
intro 11184
intro 11185
mp 270 1227 11186
intro 11187
dne 11188
mp 268 11183 11189
intro 11190
mp 270 1227 10726
intro 11192
dne 11193
mp 263 11191 11194
intro 11195
mp 271 11196 1227
intro 11197
mp 256 1227 1227
intro 11199
intro 11200
mp 258 1227 11201
intro 11202
dne 11203
mp 256 11198 11204
intro 11205
mp 250 1227 1227
intro 11207
intro 11208
mp 258 1227 11209
intro 11210
dne 11211
mp 250 11206 11212
intro 11213
mp 259 11214 1227
intro 11215
intro 11216
gen 11217
gen 11218
gen 11219
gen 11220
mp 277 11020 11221
intro 11222
s 11034
+ 11224 1
= 11225 11034
imp 11226 89
all 11227
imp 11228 89
spec 181 232 1227
+ 11052 1
= 11231 11034
imp 11232 89
all 11233
imp 11234 89
= 11225 11052
imp 11236 89
all 11237
imp 11238 89
+ 10319 225
s 11240
+ 11241 1
* 444 17
+ 11243 127
= 11242 11244
imp 11245 89
all 11246
imp 11247 89
+ 11244 1
= 11249 5
imp 11250 89
all 11251
imp 11252 89
= 11242 5
imp 11254 89
all 11255
imp 11256 89
imp 11253 11257
imp 11248 11258
* 1348 127
+ 11260 362
s 11261
+ 11262 1
= 11263 17
imp 11264 89
all 11265
imp 11266 89
= 11263 5
imp 11268 89
all 11269
imp 11270 89
imp 108 11271
imp 11267 11272
all 11273
s 232
spec 125 11275 1227
spec 11274 235 11276
spec 11259 232 11277
+ 7872 226
+ 11279 1
= 11280 11052
imp 11281 89
all 11282
imp 11283 89
= 11225 11279
imp 11285 89
all 11286
imp 11287 89
+ 10319 444
= 11242 11289
imp 11290 89
all 11291
imp 11292 89
+ 11289 1
= 11294 5
imp 11295 89
all 11296
imp 11297 89
imp 11298 11257
imp 11293 11299
spec 11274 10685 11276
spec 11300 235 11301
+ 7872 223
+ 11303 1
= 11304 11279
imp 11305 89
all 11306
imp 11307 89
= 11225 11303
imp 11309 89
all 11310
imp 11311 89
+ 10319 226
= 11242 11313
imp 11314 89
all 11315
imp 11316 89
+ 11313 1
= 11318 5
imp 11319 89
all 11320
imp 11321 89
imp 11322 11257
imp 11317 11323
+ 231 246
spec 11274 11325 11276
spec 11324 10685 11326
= 11275 11325
= 11224 1
imp 11329 11257
spec 110 11275 1227
spec 11330 11325 11331
= 1 11303
addS 231 112
law 11334
refl 11325
law 11336
subst 11333 11325 11275 11335 11337
mp 11328 11332 11338
mp 11312 11327 11339
+ 7872 1
= 11341 7872
imp 11342 89
all 11343
imp 11344 89
+ 10319 1
= 11346 10319
imp 11347 89
all 11348
imp 11349 89
= 2794 5
imp 11351 89
all 11352
imp 11353 89
+ 10319 5
= 11318 11355
imp 11356 89
all 11357
imp 11358 89
imp 11354 11359
imp 11350 11360
+ 11260 1
= 11362 11260
imp 11363 89
all 11364
imp 11365 89
+ 11260 17
+ 11367 1
+ 11260 5
= 11368 11369
imp 11370 89
all 11371
imp 11372 89
imp 108 11373
imp 11366 11374
all 11375
+ 2237 1
= 11377 112
imp 11378 89
all 11379
imp 11380 89
+ 2237 17
+ 11382 1
= 11383 135
imp 11384 89
all 11385
imp 11386 89
imp 108 11387
imp 11381 11388
all 11389
all 11390
spec 144 231 1227
spec 11391 231 11392
spec 11376 246 11393
spec 11361 223 11394
spec 92 231 1227
mp 11345 11395 11396
mp 230 11397 1227
mp 11308 11340 11398
mp 11288 11302 11399
+ 521 1
= 11401 11052
imp 11402 89
all 11403
imp 11404 89
= 11280 521
imp 11406 89
all 11407
imp 11408 89
= 11294 11243
imp 11410 89
all 11411
imp 11412 89
+ 11243 1
= 11414 5
imp 11415 89
all 11416
imp 11417 89
imp 11418 11298
imp 11413 11419
+ 11260 1348
+ 11421 1
= 11422 17
imp 11423 89
all 11424
imp 11425 89
= 11422 5
imp 11427 89
all 11428
imp 11429 89
imp 108 11430
imp 11426 11431
all 11432
spec 125 10685 1227
spec 11433 234 11434
spec 11420 235 11435
* 226 168
+ 11437 1
= 11438 521
imp 11439 89
all 11440
imp 11441 89
= 11280 11437
imp 11443 89
all 11444
imp 11445 89
* 444 246
= 11294 11447
imp 11448 89
all 11449
imp 11450 89
+ 11447 1
= 11452 5
imp 11453 89
all 11454
imp 11455 89
imp 11456 11298
imp 11451 11457
spec 11433 10681 11434
spec 11458 234 11459
= 10685 10681
= 11279 1
imp 11462 11298
spec 110 10685 1227
spec 11463 10681 11464
= 1 11437
mulS 223 5
law 11467
refl 10681
law 11469
subst 11466 10681 10685 11468 11470
mp 11461 11465 11471
mp 11446 11460 11472
= 11452 1171
imp 11474 89
all 11475
imp 11476 89
imp 1803 11477
imp 10318 11478
= 2123 1348
imp 11480 89
all 11481
imp 11482 89
* 1348 17
+ 11484 1
= 11485 2990
imp 11486 89
all 11487
imp 11488 89
imp 108 11489
imp 11483 11490
all 11491
= 2136 112
imp 11493 89
all 11494
imp 11495 89
* 1387 17
+ 11497 1
= 11498 148
imp 11499 89
all 11500
imp 11501 89
imp 108 11502
imp 11496 11503
all 11504
all 11505
spec 157 223 1227
spec 11506 223 11507
spec 11492 6 11508
spec 11479 1 11509
mp 10314 11510 10352
mp 186 11511 1227
mp 11442 11473 11512
mp 11409 11436 11513
= 235 235
spec 11403 17 1227
mp 11515 11516 11166
intro 11517
mp 11405 11514 11518
mp 11284 11400 11519
mp 11239 11278 11520
= 235 232
= 11052 1
imp 11523 11253
spec 110 235 1227
spec 11524 232 11525
= 1 11034
refl 232
law 11528
subst 11527 232 225 1227 11529
subst 11523 225 232 11530 1227
mp 11522 11526 11531
mp 11235 11521 11532
mp 11229 11230 11533
intro 11534
imp 204 89
spec 221 1 1227
spec 220 5 11537
mp 11536 11538 1227
mp 186 11535 11539
intro 11540
dne 11541
intro 11542
intro 11543
intro 11544
gen 11545
gen 11546
gen 11547
gen 11548
gen 11549
gen 11550
mp 245 11223 11551
intro 11552
imp 6496 89
spec 209 5 6478
imp 672 664
spec 206 5 1227
spec 11556 1 11557
mp 200 11558 1227
mp 204 11555 11559
spec 9052 1 9053
subst 6496 1 5 1227 6498
mp 104 11561 11562
mp 108 1227 11563
intro 11564
mp 11554 11560 11565
intro 11566
gen 11567
gen 11568
mp 222 11553 11569
intro 11570
spec 3254 1 3255
spec 6241 5 11572
spec 2053 1 2054
mp 108 11574 1227
mp 187 11575 1227
mp 186 11573 11576
mp 204 11577 1227
mp 3236 3237 11578
intro 11579
dne 11580
intro 11581
intro 11582
gen 11583
gen 11584
mp 215 11571 11585
intro 11586
mp 192 8782 1227
= 224 112
imp 11589 89
all 11590
imp 11591 89
spec 11590 1 1227
+ 223 5
= 11594 1
= 1 133
refl 135
law 11597
subst 11596 135 17 1227 11598
subst 4414 17 135 11599 4421
= 11594 128
+ 51 2980
+ 112 193
+ 127 6
= 1 11604
= 11604 1
+ 112 415
+ 127 4763
= 11608 1
+ 51 113
+ 51 2781
= 11611 415
spec 5002 1 5003
refl 11610
law 11614
subst 11612 113 2980 11613 11615
+ 127 415
+ 51 128
= 11617 11618
spec 5014 51 5015
spec 11619 1 11620
subst 11609 11610 11602 11616 11621
= 11604 128
refl 11603
law 11624
subst 11623 193 415 7265 11625
subst 11606 11607 11602 11622 11626
subst 11605 11603 11602 11627 11625
+ 5405 1
+ 4744 5
= 11630 1
+ 4744 1
= 11632 11618
spec 6651 112 6652
spec 11633 1 11634
subst 11631 11610 11602 11616 11635
= 11594 13
refl 386
law 11638
subst 11637 246 5405 5630 11639
subst 11595 11629 11602 11636 11640
subst 11595 11602 11603 11628 11641
subst 11601 193 5 8021 11642
subst 11595 135 17 11600 11643
mp 6236 11593 11644
intro 11645
mp 11592 1227 11646
intro 11647
gen 11648
mp 196 11588 11649
intro 11650
dne 11651
mp 6239 1227 11652
intro 11653
= 112 113
= 1 5616
refl 7221
law 11657
subst 11656 7221 17 7637 11658
subst 11655 0 1 8789 11659
subst 10764 25 5 1227 11660
mp 37 1227 11661
intro 11662
dne 11663
mp 6239 1227 11664
intro 11665
mp 192 11654 11666
intro 11667
dne 11668
mp 6239 1227 11669
intro 11670
gen 11671
mp 107 1227 11672
intro 11673
dne 11674
intro 11675
intro 11676
gen 11677
gen 11678
mp 211 11587 11679
intro 11680
imp 186 89
= 8 168
imp 11683 89
all 11684
imp 11685 89
imp 11682 11686
all 11687
imp 206 11688
all 11689
imp 97 89
imp 11691 8817
all 11692
ind 206
mp 97 1227 6247
intro 11695
dne 11696
intro 11697
gen 11698
mp 11693 11694 11699
= 25 246
imp 11701 89
all 11702
imp 11703 89
spec 175 1 1227
spec 174 17 11705
imp 8879 709
spec 11707 1 1227
= 224 6
imp 11709 89
all 11710
imp 11711 89
imp 885 11712
spec 175 17 1227
spec 11713 1 11714
mp 121 11715 1227
subst 3251 193 5 8021 11716
mp 6239 1227 11717
intro 11718
mp 672 11708 11719
mp 664 11706 11720
subst 8875 193 5 8021 11721
mp 11704 1227 11722
intro 11723
gen 11724
mp 196 11588 11725
intro 11726
dne 11727
mp 11686 1227 11728
intro 11729
spec 97 6 1227
subst 8800 0 1 8789 11731
mp 11686 1227 11732
intro 11733
mp 192 11730 11734
intro 11735
dne 11736
intro 11737
gen 11738
intro 11739
gen 11740
mp 11690 11700 11741
mp 207 11681 11742
intro 11743
= 193 0
imp 11745 89
= 6 193
imp 11747 89
all 11748
imp 11749 89
imp 11746 11750
imp 198 11751
all 11752
= 0 0
imp 11754 89
= 0 193
imp 11756 89
all 11757
imp 11758 89
imp 11755 11759
ind 198
refl 0
law 11762
mp 11754 1227 11763
intro 11764
dne 11765
intro 11766
mp 11760 11761 11767
= 193 193
spec 11748 1 1227
refl 193
law 11771
mp 11769 11770 11772
intro 11773
intro 11774
intro 11775
gen 11776
mp 11753 11768 11777
mp 199 11744 11778
intro 11779
mp 186 11573 1227
spec 110 1 1227
spec 109 5 11782
subst 2088 5 1 1227 2090
mp 6496 11783 11784
mp 204 11781 11785
mp 3236 3237 11786
intro 11787
intro 11788
gen 11789
gen 11790
mp 190 11780 11791
intro 11792
nz 1
law 11794
+ 5 193
= 11796 7219
+ 1 6
= 11798 7251
= 6 0
imp 11799 11800
+ 1 168
= 11802 13
= 168 5
imp 11803 11804
all 11805
spec 46 193 1227
spec 11806 0 11807
spec 11801 5 11808
+ 17 6
= 11810 1
= 1 7221
refl 7219
law 11813
subst 11812 7219 5 7225 11814
subst 7197 5 7219 11815 1227
+ 17 4763
= 11817 1
+ 17 415
= 11819 7207
spec 4855 51 4856
spec 11820 1 11821
subst 11818 6095 7194 7205 11822
= 11810 25
refl 11796
law 11825
subst 11824 193 415 7265 11826
subst 11811 6094 7194 11823 11827
subst 11811 7194 7 7240 11828
subst 11811 7 7219 11816 11829
mp 11797 11809 11830
mp 11745 11795 11831
mp 89 1227 11832
intro 11833
gen 11834
mp 179 1227 11835
intro 11836
dne 11837
intro 11838
gen 11839
mp 182 11793 11840
intro 11841
spec 9163 1 1227
+ 246 5
= 11844 193
= 1 135
refl 25
law 11847
subst 11846 25 5 1227 11848
subst 2088 5 25 11849 2090
= 11844 1
+ 51 42
s 25
s 135
= 1 11854
= 11854 1
+ 42 51
+ 5 112
+ 11858 51
= 11859 1
+ 1 7198
spec 6096 17 6098
+ 1 7216
+ 5 5612
= 11864 8
refl 11863
law 11866
subst 11865 7216 7198 7632 11867
+ 11858 1
= 11869 4853
spec 22 17 4544
spec 11870 51 11871
subst 11860 11863 11861 11868 11872
subst 11860 11861 11852 11862 11873
s 42
= 1 11859
+ 42 0
s 11877
+ 11858 0
s 11879
= 11880 193
add0 42
law 11882
refl 11878
law 11884
subst 11881 11877 42 11883 11885
addS 42 0
law 11887
subst 11860 11878 11875 11886 11888
refl 11857
law 11890
subst 11876 11857 11875 11889 11891
= 11854 193
spec 2981 1 2982
refl 11853
law 11895
subst 11893 25 42 11894 11896
subst 11856 11875 11857 11892 11897
subst 11856 11857 11852 11874 11898
subst 11855 11853 11852 11899 11896
+ 5405 5
= 11901 1
+ 51 135
= 11903 415
refl 7207
law 11905
subst 11904 25 42 11894 11906
= 11629 11610
spec 6651 17 6652
spec 11908 1 11909
subst 11902 7207 11852 11907 11910
= 11844 13
refl 169
law 11913
subst 11912 168 7198 7647 11914
subst 11851 7206 11852 11911 11915
subst 11851 11852 11853 11900 11916
subst 11845 25 5 11850 11917
mp 170 11843 11918
intro 11919
mp 9165 1227 11920
intro 11921
gen 11922
mp 107 1227 11923
intro 11924
dne 11925
intro 11926
gen 11927
gen 11928
mp 176 11842 11929
intro 11930
spec 130 1 1227
+ 113 5
= 11933 18
= 5329 113
= 2781 112
imp 11935 11936
= 2642 8
= 2641 5
imp 11938 11939
all 11940
spec 40 113 1227
spec 11941 17 11942
spec 11937 5 11943
+ 2781 17
= 11945 1
+ 1 11858
+ 133 5
= 1 11948
= 11948 1
+ 17 127
+ 11951 5
= 11952 1
+ 5 2980
spec 32 112 4871
+ 17 2781
= 11956 25
refl 4853
law 11958
subst 11957 113 2980 11613 11959
+ 11951 1
+ 17 128
= 11961 11962
spec 4501 112 4502
spec 11963 1 11964
subst 11953 4853 11954 11960 11965
subst 11953 11954 11947 11955 11966
= 11948 13
spec 5002 5 5003
refl 159
law 11970
subst 11968 135 11858 11969 11971
subst 11950 11869 11947 11967 11972
subst 11949 159 11947 11973 11971
+ 2980 5
+ 5 127
+ 11976 17
= 11977 1
+ 1 135
+ 5 133
= 11980 8
refl 11979
law 11982
subst 11981 135 11858 11969 11983
+ 11976 1
= 11985 5023
spec 22 112 4544
spec 11986 5 11987
subst 11978 11979 11947 11984 11988
= 11945 42
refl 11933
law 11991
subst 11990 113 2980 11613 11992
subst 11946 11975 11947 11989 11993
subst 11946 11947 159 11974 11994
subst 11946 159 18 1227 11995
mp 11934 11944 11996
mp 114 11932 11997
intro 11998
mp 132 1227 11999
intro 12000
gen 12001
mp 162 1227 12002
intro 12003
dne 12004
intro 12005
gen 12006
gen 12007
gen 12008
mp 167 11931 12009
intro 12010
* 225 112
+ 12012 1
= 12013 146
imp 12014 89
all 12015
imp 12016 89
* 362 127
+ 12018 1
= 12019 12012
imp 12020 89
all 12021
imp 12022 89
+ 5238 5109
+ 12012 12024
= 12025 146
spec 12021 12024 1227
+ 1501 64
+ 12018 12028
= 12029 548
= 1 4383
refl 801
law 12032
subst 12031 801 127 1227 12033
subst 3899 127 801 12034 3901
* 4383 5
+ 1501 12036
+ 12018 12037
* 4383 1
= 12038 12039
= 1 2781
refl 113
law 12042
subst 12041 113 17 1227 12043
subst 4414 17 113 12044 4421
= 12038 1
+ 5238 1021
+ 4427 12047
+ 64 12048
* 801 113
* 4383 2781
= 1 12051
= 12051 1
+ 5 225
* 12054 2980
+ 17 362
* 12056 11976
= 12057 1
+ 64 5238
+ 4427 1021
+ 12059 12060
+ 5262 1501
+ 363 1356
+ 12062 12063
= 12064 1
+ 5238 12060
+ 64 12066
+ 1501 12063
+ 5262 12068
= 12069 5280
+ 1501 4471
+ 363 6636
= 12071 12072
spec 7691 4427 7692
spec 12073 1021 12074
refl 12067
law 12076
subst 12070 12066 12048 12075 12077
+ 12062 1
+ 5262 6636
= 12079 12080
spec 5396 5238 5397
spec 12081 12060 12082
subst 12065 12067 12049 12078 12083
* 5 2980
* 225 2980
+ 12085 12086
* 17 11976
* 362 11976
+ 12088 12089
= 12090 1
+ 12059 12086
+ 12062 12089
= 12093 12079
= 12089 1
+ 4760 12012
+ 5082 12018
= 12097 1
+ 4427 12012
+ 363 12018
= 12100 4471
spec 5089 112 5090
refl 12099
law 12103
subst 12101 12012 1021 12102 12104
+ 1 12018
= 12097 12106
refl 12096
law 12108
subst 12107 4760 4427 5091 12109
subst 12098 12099 12060 12105 12110
* 362 8
+ 5082 5088
= 12112 12113
* 449 8
* 449 5
+ 12116 7835
= 12115 12117
all 12118
spec 74 225 1227
spec 12119 1 12120
spec 12114 112 12121
subst 12095 12096 12060 12111 12122
refl 12092
law 12124
subst 12094 12086 12060 12123 12125
+ 1 12089
= 12090 12127
= 12088 1
+ 59 5238
+ 69 1501
= 12131 7511
refl 12130
law 12133
subst 12132 59 64 6696 12134
spec 4612 1 4613
spec 72 112 12136
subst 12129 12130 12059 12135 12137
refl 12087
law 12139
subst 12128 12085 12059 12138 12140
subst 12091 12092 12061 12126 12141
* 12056 1
+ 70 5088
= 12143 12144
* 135 1
+ 638 59
= 12146 12147
all 12148
spec 80 5 1227
spec 12149 225 12150
spec 12145 2980 12151
subst 12058 12087 12061 12142 12152
subst 12058 12061 12049 12084 12153
* 12054 113
* 12056 2781
= 12156 12143
refl 12155
law 12158
subst 12157 113 2980 11613 12159
* 1 2781
= 12051 12161
spec 4706 5 4707
refl 12050
law 12164
subst 12162 801 12054 12163 12165
subst 12053 12155 12055 12160 12166
subst 12053 12055 12049 12154 12167
subst 12052 12050 12049 12168 12165
+ 4427 5238
+ 64 12170
+ 1021 12171
+ 363 1501
+ 5262 12173
+ 1356 12174
= 12175 1
+ 1021 12170
+ 64 12177
+ 1356 12173
+ 5262 12179
= 12180 5280
= 12179 1
+ 1021 5238
+ 4427 12183
+ 1356 1501
+ 363 12185
= 12186 4471
+ 1356 1
+ 1 1356
= 12188 12189
spec 15 1021 1227
spec 12190 5238 12191
refl 12184
law 12193
subst 12187 12183 12047 12192 12194
+ 1356 4471
+ 363 12188
= 12196 12197
+ 1411 8
+ 1411 1
+ 5 12200
= 12199 12201
all 12202
spec 34 1021 1227
spec 12203 4427 12204
spec 12198 5238 12205
subst 12182 12184 12048 12195 12206
refl 12178
law 12208
subst 12181 12177 12048 12207 12209
+ 1356 5280
+ 5262 12188
= 12211 12212
spec 12203 64 12204
spec 12213 12170 12214
subst 12176 12178 12049 12210 12215
* 801 1
+ 5238 12217
+ 1021 12218
+ 1356 12037
= 12220 12188
= 12037 1
+ 64 4427
+ 5238 12223
+ 5262 363
+ 1501 12225
= 12226 1
+ 5238 4427
+ 64 12228
+ 1501 363
+ 5262 12230
= 12231 5280
spec 7512 4427 7513
refl 12229
law 12234
subst 12232 12228 12170 12233 12235
+ 1501 5280
= 12237 12080
spec 7691 64 7692
spec 12238 4427 12239
subst 12227 12229 12171 12236 12240
= 12037 6636
= 12036 1
* 12054 1
* 12056 5
= 12245 1
+ 59 4760
+ 69 5082
= 12248 1
+ 64 4760
+ 5262 5082
= 12251 5280
refl 12250
law 12253
subst 12252 4760 4427 5091 12254
= 12248 5095
refl 12247
law 12257
subst 12256 59 64 6696 12258
subst 12249 12250 12223 12255 12259
spec 12145 1 12151
subst 12246 12247 12223 12260 12261
= 12036 64
refl 12217
law 12264
subst 12263 801 12054 12163 12265
subst 12243 12244 12223 12262 12266
refl 12218
law 12268
subst 12242 12217 12223 12267 12269
subst 12222 12224 12171 12241 12270
refl 12219
law 12272
subst 12221 12218 12171 12271 12273
+ 1 12037
= 12038 12275
+ 12012 12218
refl 12277
law 12278
subst 12276 12012 1021 12102 12279
subst 12046 12219 12172 12274 12280
subst 12046 12172 12049 12216 12281
subst 12046 12049 12050 12169 12282
subst 12040 113 17 12045 12283
subst 12030 801 127 12035 12284
mp 12026 12027 12285
intro 12286
mp 12023 1227 12287
intro 12288
gen 12289
mp 116 1227 12290
intro 12291
dne 12292
mp 12017 1227 12293
intro 12294
gen 12295
mp 131 1227 12296
intro 12297
dne 12298
intro 12299
intro 12300
gen 12301
gen 12302
gen 12303
gen 12304
mp 158 12011 12305
intro 12306
+ 225 112
+ 12308 1
= 12309 133
imp 12310 89
all 12311
imp 12312 89
+ 362 127
+ 12314 1
= 12315 12308
imp 12316 89
all 12317
imp 12318 89
+ 12308 8
= 12320 133
spec 12317 8 1227
+ 12314 18
= 12323 2980
+ 4383 1
= 12323 12325
= 12323 1
+ 112 225
+ 5 12328
+ 1 12329
+ 801 113
+ 4383 2781
= 1 12332
= 12332 1
+ 12054 2980
+ 12056 11976
= 12336 1
+ 1 12328
+ 5 12338
spec 32 12328 4871
+ 225 2980
+ 5 12341
+ 362 11976
+ 17 12343
= 12344 25
= 12343 1
+ 1 12308
+ 5 12314
= 12348 8
spec 4706 112 4707
refl 12347
law 12351
subst 12349 12308 12328 12350 12352
+ 362 8
+ 5 2703
= 12354 12355
+ 449 8
+ 5 2718
= 12357 12358
all 12359
spec 34 225 1227
spec 12360 1 12361
spec 12356 112 12362
subst 12346 12347 12338 12353 12363
refl 12342
law 12365
subst 12345 12341 12338 12364 12366
+ 12056 1
+ 17 2703
= 12368 12369
spec 4501 225 4502
spec 12370 2980 12371
subst 12337 12342 12339 12367 12372
subst 12337 12339 12330 12340 12373
+ 12054 113
+ 12056 2781
= 12376 12368
refl 12375
law 12378
subst 12377 113 2980 11613 12379
+ 1 2781
= 12332 12381
refl 12331
law 12383
subst 12382 801 12054 12163 12384
subst 12334 12375 12335 12380 12385
subst 12334 12335 12330 12374 12386
subst 12333 12331 12330 12387 12384
+ 12328 13
+ 127 362
+ 12390 4554
= 12391 1
+ 1 12054
+ 112 12393
+ 5 12056
+ 127 12395
= 12396 1
+ 112 12054
+ 1 12398
+ 127 12056
+ 5 12400
= 12401 8
+ 127 25
= 12403 11962
spec 5014 5 5015
spec 12404 225 12405
refl 12399
law 12407
subst 12402 12398 12329 12406 12408
spec 5024 12054 5025
subst 12397 12399 12330 12409 12410
+ 225 13
+ 112 12412
+ 362 4554
+ 127 12414
= 12415 128
= 12414 1
+ 1 801
+ 5 4383
= 12419 8
refl 12418
law 12421
subst 12420 801 12054 12163 12422
spec 12356 5 12362
subst 12417 12418 12393 12423 12424
refl 12413
law 12426
subst 12416 12412 12393 12425 12427
+ 12390 1
+ 127 2703
= 12429 12430
+ 801 1
= 12432 5011
all 12433
spec 23 112 1227
spec 12434 225 12435
spec 12431 13 12436
subst 12392 12413 12394 12428 12437
subst 12392 12394 12330 12411 12438
+ 12328 8
+ 12390 18
= 12441 12429
refl 12440
law 12443
subst 12442 8 13 4813 12444
+ 1 18
= 12323 12446
refl 12320
law 12448
subst 12447 12308 12328 12350 12449
subst 12327 12440 12389 12445 12450
subst 12327 12389 12330 12439 12451
subst 12327 12330 12331 12388 12452
subst 12326 113 17 12045 12453
subst 12324 801 127 12035 12454
mp 12321 12322 12455
intro 12456
mp 12319 1227 12457
intro 12458
gen 12459
mp 116 1227 12460
intro 12461
dne 12462
mp 12313 1227 12463
intro 12464
gen 12465
mp 131 1227 12466
intro 12467
dne 12468
intro 12469
intro 12470
gen 12471
gen 12472
gen 12473
gen 12474
mp 145 12307 12475
intro 12476
= 5022 17
spec 9075 8 1227
+ 225 18
= 12480 1
= 12480 13
= 1 2641
subst 12483 2781 112 1227 2788
refl 112
law 12485
subst 6434 112 2781 12484 12486
+ 1 11976
+ 2641 5
= 1 12489
= 12489 1
+ 2977 5
= 12492 1
+ 5 4548
spec 32 127 4871
+ 17 801
= 12496 25
spec 4778 1 4779
refl 5023
law 12499
subst 12497 128 4548 12498 12500
+ 2977 1
+ 17 2691
= 12502 12503
spec 4501 127 4502
spec 12504 1 12505
subst 12493 5023 12494 12501 12506
subst 12493 12494 12488 12495 12507
= 12489 13
spec 4778 5 4779
refl 5329
law 12511
subst 12509 2781 11976 12510 12512
subst 12491 11985 12488 12508 12513
subst 12490 5329 12488 12514 12512
+ 127 13
+ 225 4554
= 12517 1
+ 5 2641
= 12519 8
refl 12381
law 12521
subst 12520 2781 11976 12510 12522
all 12356
spec 34 127 1227
spec 12524 1 12525
spec 5013 5 12526
subst 12518 12381 12488 12523 12527
= 12480 2691
refl 5022
law 12530
subst 12529 8 13 4813 12531
subst 12481 12516 12488 12528 12532
subst 12481 12488 5329 12515 12533
subst 12482 2781 112 12487 12534
subst 12481 113 17 12045 12535
mp 12478 12479 12536
intro 12537
mp 9077 1227 12538
intro 12539
gen 12540
mp 116 1227 12541
intro 12542
dne 12543
mp 4047 1227 12544
intro 12545
gen 12546
mp 116 1227 12547
intro 12548
dne 12549
intro 12550
intro 12551
gen 12552
gen 12553
gen 12554
mp 126 12477 12555
intro 12556
= 7219 1
spec 106 0 1227
= 7221 1
subst 12560 5 1 1227 7225
mp 12558 12559 12561
intro 12562
intro 12563
gen 12564
gen 12565
mp 111 12557 12566
intro 12567
= 7246 193
spec 100 51 1227
= 1 6
subst 12571 193 415 7265 11772
subst 7250 415 193 12572 7248
mp 12569 12570 12573
intro 12574
gen 12575
mp 103 12568 12576
intro 12577
spec 95 1 1227
spec 3 1 1227
mp 3 12579 12580
intro 12581
gen 12582
mp 98 12578 12583
intro 12584
= 7251 1
spec 90 0 1227
mp 12586 12587 7255
intro 12588
gen 12589
mp 93 12585 12590
intro 12591
* 69 193
* 5 193
* 17 12594
= 12593 12595
imp 84 12596
all 12597
* 59 0
* 1 0
* 5 12600
= 12599 12601
ind 84
* 69 0
= 12604 1
* 5 0
* 17 0
= 12607 70
= 1 12606
mul0 1
law 12610
refl 12600
law 12612
subst 12609 12600 0 12611 12613
refl 12606
law 12615
subst 12608 0 12600 12614 12616
= 1 12607
mul0 5
law 12619
subst 12618 12606 0 12620 12616
subst 8783 12606 12601 12617 12621
mul0 59
law 12623
subst 12605 0 12601 12622 12624
mp 12602 12603 12625
* 694 6
= 12627 1
+ 82 69
* 694 5
+ 12630 694
= 12631 1
+ 83 69
+ 7943 694
= 12634 1
+ 59 5
* 17 12636
+ 69 17
* 112 12638
= 12639 638
* 17 6
= 1 12641
mulS 5 1
law 12643
refl 12594
law 12645
subst 12642 12594 12636 12644 12646
refl 12637
law 12648
subst 12640 12636 12594 12647 12649
= 1 12639
+ 69 1
* 112 12652
+ 7943 638
= 12653 12654
spec 5463 59 5464
spec 12655 5 12656
subst 12651 12637 12633 12657 12649
subst 12635 12637 12595 12650 12658
= 12631 6999
refl 12629
law 12661
subst 12660 82 83 1227 12662
subst 12632 12633 12595 12659 12663
mulS 69 1
law 12665
subst 12628 12629 12595 12664 12666
intro 12667
gen 12668
mp 12598 12626 12669
gen 12670
gen 12671
mp 87 12592 12672
intro 12673
+ 112 17
* 12675 5
= 12676 1
* 1 18
* 5 12675
= 12679 1
+ 6604 64
+ 5238 5262
= 12682 1
+ 70 64
+ 148 5262
+ 148 1
= 12685 12686
spec 66 1 1227
spec 65 5 12688
refl 12684
law 12690
subst 12687 64 59 12689 12691
+ 1 5262
= 12682 12693
spec 65 17 12688
refl 12681
law 12696
subst 12694 6604 70 12695 12697
subst 12683 12684 77 12692 12698
* 5 113
+ 5238 59
= 12700 12701
spec 73 17 4649
spec 12702 5 12703
subst 12680 12681 77 12699 12704
* 12675 1
* 1 12675
= 12706 12707
spec 66 18 1227
spec 12708 1 12709
subst 12677 12678 77 12705 12710
gen 12711
gen 12712
gen 12713
mp 81 12674 12714
intro 12715
* 17 11796
* 17 193
+ 69 12718
= 12717 12719
imp 72 12720
all 12721
* 5 7251
+ 59 12606
= 12723 12724
ind 72
* 17 7219
= 12727 1
= 69 1
+ 59 0
+ 69 0
= 12731 12652
refl 12730
law 12733
subst 12732 0 12606 12621 12734
= 1 12731
add0 59
law 12737
subst 12736 12730 59 12738 12734
subst 12729 12730 12724 12735 12739
= 12727 70
refl 12723
law 12742
subst 12741 7251 1 7255 12743
subst 12728 59 12724 12740 12744
mp 12725 12726 12745
* 112 11810
= 12747 1
* 17 9
s 18
* 112 12750
= 12751 1
+ 68 17
* 112 18
+ 12754 112
= 12755 1
+ 71 17
+ 694 148
+ 12758 112
= 12759 1
+ 70 17
+ 69 12761
+ 148 112
+ 694 12763
+ 694 1
= 12764 12765
* 112 6
= 1 12767
mulS 17 1
law 12769
refl 12718
law 12771
subst 12768 12718 12761 12770 12772
refl 12762
law 12774
subst 12766 12761 12718 12773 12775
+ 12758 1
+ 694 12686
= 12777 12778
+ 5233 5
+ 12780 1
+ 5233 8
= 12781 12782
all 12783
spec 23 69 1227
spec 12784 70 12785
spec 12779 17 12786
subst 12760 12762 12719 12776 12787
= 12755 2980
refl 12753
law 12790
subst 12789 68 71 1227 12791
subst 12756 12757 12719 12788 12792
mulS 17 8
law 12794
subst 12752 12753 12719 12793 12795
= 12747 638
addS 5 1
law 12798
refl 12717
law 12800
subst 12797 11796 9 12799 12801
subst 12748 12749 12719 12796 12802
intro 12803
gen 12804
mp 12722 12746 12805
gen 12806
gen 12807
mp 75 12716 12808
intro 12809
= 12594 10428
imp 65 12811
all 12812
= 12600 48
ind 65
= 12606 1
* 0 5
= 1 12817
spec 49 1 1227
refl 48
law 12820
subst 12818 48 0 12819 12821
subst 12816 0 48 12822 12611
mp 12814 12815 12823
= 12641 1
= 12638 1
+ 64 5
* 6 17
= 1 12828
spec 62 1 1227
spec 61 5 12830
refl 10428
law 12832
subst 12829 10428 12827 12831 12833
= 12638 42
refl 12636
law 12836
subst 12835 59 64 1227 12837
subst 12826 12827 10428 12834 12838
subst 12825 12636 10428 12839 12644
intro 12840
gen 12841
mp 12813 12824 12842
gen 12843
mp 67 12810 12844
intro 12845
* 6 193
+ 12594 193
= 12847 12848
imp 61 12849
all 12850
+ 12600 0
= 10569 12852
ind 61
= 10573 1
+ 12606 0
= 1 12856
add0 12600
law 12858
refl 12852
law 12860
subst 12857 12852 12600 12859 12861
subst 8783 12600 12852 12862 12614
subst 12855 0 12852 12863 10577
mp 12853 12854 12864
* 168 6
= 12866 1
+ 7476 168
= 12868 1
+ 60 6
+ 69 5
+ 12871 168
= 12872 1
+ 60 5
s 12874
+ 12871 17
s 12876
= 12877 1
+ 12636 1
s 12879
+ 12638 5
s 12881
= 12882 1
+ 12636 193
+ 12638 6
= 12885 11798
refl 12884
law 12887
subst 12886 12636 12594 12647 12888
= 1 12885
addS 12636 1
law 12891
subst 12890 12884 12880 12892 12888
subst 12883 12884 12848 12889 12893
= 12877 193
+ 12871 1
+ 12652 5
= 12896 12897
+ 784 1
+ 12765 5
= 12899 12900
all 12901
spec 29 59 1227
spec 12902 1 12903
spec 12898 5 12904
refl 12875
law 12906
subst 12895 12874 12879 12905 12907
subst 12878 12880 12848 12894 12908
addS 60 5
law 12910
subst 12873 12875 12848 12909 12911
= 12868 11802
subst 12913 58 60 1227 10697
subst 12869 12870 12848 12912 12914
mulS 6 1
law 12916
subst 12867 10695 12848 12915 12917
intro 12918
gen 12919
mp 12851 12865 12920
gen 12921
mp 63 12846 12922
intro 12923
* 51 193
= 12925 193
imp 56 12926
all 12927
* 51 0
= 12929 0
ind 56
mul0 51
law 12932
mp 12930 12931 12933
* 51 6
= 12935 1
+ 55 51
+ 343 51
= 12938 1
+ 55 0
s 12940
+ 343 0
s 12942
= 12943 1
s 55
= 344 193
refl 12945
law 12947
subst 12946 55 1 1227 12948
= 12943 193
add0 55
law 12951
refl 12941
law 12953
subst 12950 12940 55 12952 12954
subst 12944 12945 193 12949 12955
addS 55 0
law 12957
subst 12939 12941 193 12956 12958
mulS 51 1
law 12960
subst 12936 12937 193 12959 12961
intro 12962
gen 12963
mp 12928 12934 12964
mp 57 12924 12965
intro 12966
= 1052 1
+ 12600 1
+ 12606 5
= 12970 1
= 12970 13
refl 12969
law 12973
subst 12972 12600 0 12611 12974
subst 12971 2 1 12580 12975
mulS 1 0
law 12977
subst 12968 12969 1 12976 12978
gen 12979
mp 54 12967 12980
intro 12981
* 0 193
= 12983 0
imp 49 12984
all 12985
* 0 0
= 12987 0
ind 49
mul0 0
law 12990
mp 12988 12989 12991
* 0 6
= 12993 1
+ 48 0
+ 12817 0
= 12996 1
add0 48
law 12998
subst 12997 48 0 1227 12999
mulS 0 1
law 13001
subst 12994 12995 0 13000 13002
intro 13003
gen 13004
mp 12986 12992 13005
mp 50 12982 13006
intro 13007
= 113 25
imp 13009 9831
= 128 8
= 127 5
imp 13011 13012
all 13013
spec 40 17 1227
spec 13014 5 13015
spec 13010 1 13016
= 135 1
= 11858 1
spec 14 5 7247
subst 13019 13 8 13020 1227
subst 13018 42 8 13021 11894
mp 36 13017 13022
intro 13023
gen 13024
gen 13025
gen 13026
mp 47 13008 13027
intro 13028
+ 17 193
= 13030 11796
imp 13031 37
imp 38 13032
all 13033
= 7219 7251
imp 13035 104
ind 38
subst 12560 7251 1 7255 1227
subst 2050 7219 1 13038 11815
intro 13039
mp 13036 13037 13040
= 11853 9
inj 25 8
law 13043
+ 112 6
= 13045 1
subst 13046 11796 9 12799 1227
= 1 13045
addS 17 1
law 13049
refl 13030
law 13051
subst 13048 13030 11853 13050 13052
subst 11856 13030 9 13047 13053
mp 13042 13044 13054
mp 36 1227 13055
intro 13056
intro 13057
gen 13058
mp 13034 13041 13059
gen 13060
gen 13061
mp 41 13029 13062
intro 13063
+ 112 18
= 13065 1
+ 12675 5
= 13067 1
+ 4554 1
+ 17 112
+ 13070 1
= 13071 5307
spec 4501 17 4502
spec 13072 1 13073
= 13067 13
spec 2981 5 2982
refl 19
law 13077
subst 13075 18 4554 13076 13078
subst 13068 13069 31 13074 13079
= 1 13067
+ 12675 1
= 13082 5306
spec 5331 5 5332
spec 13083 1 13084
subst 13081 19 20 13085 13078
subst 13066 19 31 13080 13086
gen 13087
gen 13088
gen 13089
mp 35 13064 13090
intro 13091
+ 17 13
+ 135 17
= 1 13094
spec 5331 1 5332
spec 4500 5 13096
refl 26
law 13098
subst 13095 26 13093 13097 13099
= 13065 113
refl 20
law 13102
subst 13101 8 13 4813 13103
subst 13066 13093 26 13100 13104
subst 13068 20 26 13105 13085
gen 13106
gen 13107
gen 13108
mp 30 13092 13109
intro 13110
+ 18 193
+ 17 11796
= 13112 13113
imp 21 13114
all 13115
+ 8 0
+ 5 7251
= 13117 13118
ind 21
+ 18 0
= 13121 1
= 18 25
= 1 7219
refl 7251
law 13125
subst 13124 7251 1 7255 13126
refl 8
law 13128
subst 13123 1 7251 13127 13129
add0 8
law 13131
subst 13122 8 13118 13130 13132
mp 13119 13120 13133
+ 12675 6
= 13135 1
s 19
s 13067
= 13138 1
s 20
s 13065
= 13141 1
+ 17 9
+ 112 12750
= 13144 113
= 1 11810
subst 13146 11796 9 12799 11826
refl 13143
law 13148
subst 13145 9 11796 13147 13149
= 1 13144
addS 17 8
law 13152
subst 13151 13143 13140 13153 13149
subst 13142 13143 13113 13150 13154
= 13138 193
refl 13137
law 13157
subst 13156 19 20 1227 13158
subst 13139 13140 13113 13155 13159
addS 18 1
law 13161
subst 13136 13137 13113 13160 13162
intro 13163
gen 13164
mp 13116 13134 13165
gen 13166
gen 13167
mp 24 13111 13168
intro 13169
= 11796 7189
imp 14 13171
all 13172
= 7251 2
ind 14
+ 0 5
= 1 13176
refl 2
law 13178
subst 13177 2 1 12580 13179
subst 12558 1 2 13180 7255
mp 13174 13175 13181
= 12750 1
s 13
= 1 7192
spec 11 1 1227
spec 10 5 13186
subst 13185 7189 13184 13187 7267
= 12750 193
refl 9
law 13190
subst 13189 8 13 1227 13191
subst 13183 13184 7189 13188 13192
subst 11811 9 7189 13193 12799
intro 13194
gen 13195
mp 13173 13182 13196
gen 13197
mp 16 13170 13198
intro 13199
+ 6 193
s 11796
= 13201 13202
imp 10 13203
all 13204
+ 193 0
= 13206 7252
ind 10
+ 6 0
= 13209 1
subst 11747 1 7251 13127 11772
add0 193
law 13212
subst 13210 193 7252 13211 13213
mp 13207 13208 13214
+ 168 6
= 13216 1
s 7
s 7195
= 13219 1
s 9
s 12750
= 13222 193
refl 13221
law 13224
subst 13223 9 11796 13147 13225
= 13219 193
refl 13218
law 13228
subst 13227 7 9 1227 13229
subst 13220 13221 13202 13226 13230
addS 6 1
law 13232
subst 13217 13218 13202 13231 13233
intro 13234
gen 13235
mp 13205 13215 13236
gen 13237
mp 12 13200 13238
intro 13239
+ 0 193
= 13241 193
imp 3 13242
all 13243
+ 0 0
= 13245 0
ind 3
add0 0
law 13248
mp 13246 13247 13249
+ 0 6
= 13251 1
s 2
s 13176
= 13254 193
refl 13253
law 13256
subst 13255 2 1 1227 13257
addS 0 1
law 13259
subst 13252 13253 193 13258 13260
intro 13261
gen 13262
mp 13244 13250 13263
mp 4 13240 13264"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 5 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ 0))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ 0)))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ 0))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ 0)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))) :=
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
