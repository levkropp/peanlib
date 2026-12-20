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
s 25
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
* 5 0
s 50
+ 51 3
s 23
* 53 33
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 40 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 49 68
imp 30 69
all 70
all 71
s 33
+ 73 3
s 40
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 33
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 72 92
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
= 3 0
imp 103 104
all 105
all 106"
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
s 0
+ 191 1
= 192 6
imp 193 76
all 194
imp 195 76
all 196
s 99
= 7 198
imp 199 76
all 200
imp 201 76
* 198 1
+ 203 5
= 204 17
imp 205 76
all 206
imp 207 76
imp 208 76
imp 202 209
imp 210 76
imp 211 76
all 212
imp 213 76
all 214
all 215
* 146 99
s 217
= 7 218
imp 219 76
all 220
imp 221 76
* 218 1
+ 223 5
= 224 114
imp 225 76
all 226
imp 227 76
imp 228 76
imp 222 229
imp 230 76
* 1 218
+ 232 5
= 114 233
imp 234 76
all 235
imp 236 76
imp 237 76
imp 222 238
imp 239 76
imp 231 240
all 241
all 242
all 243
all 244
imp 240 76
all 246
imp 247 76
all 248
all 249
all 250
= 7 17
imp 252 76
all 253
imp 254 76
imp 170 255
all 256
all 257
s 114
+ 259 1
v n5
s 261
= 260 262
imp 263 76
all 264
imp 265 76
* 259 5
+ 267 99
= 268 261
* 259 1
+ 270 17
= 271 261
imp 272 174
imp 269 273
imp 266 274
all 275
all 276
all 277
all 278
all 279
all 280
= 147 198
imp 282 76
all 283
imp 284 76
+ 203 17
= 286 114
imp 287 76
all 288
imp 289 76
imp 290 76
imp 285 291
imp 292 76
= 204 114
imp 294 76
all 295
imp 296 76
imp 297 76
imp 202 298
imp 299 76
imp 300 91
imp 293 301
all 302
all 303
all 304
all 305
imp 240 231
all 307
all 308
all 309
all 310
* 198 114
s 312
= 147 313
imp 314 76
all 315
imp 316 76
* 1 313
+ 318 17
= 261 319
imp 320 76
all 321
imp 322 76
imp 323 76
imp 317 324
imp 325 76
= 7 313
imp 327 76
all 328
imp 329 76
+ 318 5
= 261 331
imp 332 76
all 333
imp 334 76
imp 335 76
imp 330 336
imp 337 76
imp 338 91
imp 326 339
all 340
all 341
all 342
all 343
all 344
s 191
+ 346 1
* 191 5
s 348
= 347 349
imp 350 76
all 351
imp 352 76
* 1 349
+ 354 191
= 17 355
imp 356 76
all 357
imp 358 76
imp 359 76
imp 353 360
imp 361 76
v n6
s 363
= 147 364
imp 365 76
all 366
imp 367 76
v n7
* 5 369
s 370
+ 371 1
s 146
* 373 99
s 374
= 372 375
imp 376 76
all 377
imp 378 76
* 1 375
+ 380 370
= 114 381
imp 382 76
all 383
imp 384 76
imp 385 76
imp 379 386
imp 387 76
imp 240 388
imp 368 389
all 390
all 391
+ 198 1
s 259
* 394 5
s 395
= 393 396
imp 397 76
all 398
imp 399 76
* 1 396
+ 401 99
= 17 402
imp 403 76
all 404
imp 405 76
imp 406 76
imp 400 407
imp 408 76
imp 409 76
imp 392 410
imp 411 76
imp 412 76
imp 362 413
imp 414 76
imp 415 76
all 416
imp 417 76
imp 418 76
all 419
imp 420 76
= 147 369
imp 422 76
all 423
imp 424 76
v n8
* 5 426
s 427
+ 428 1
= 429 375
imp 430 76
all 431
imp 432 76
+ 380 427
= 114 434
imp 435 76
all 436
imp 437 76
imp 438 76
imp 433 439
imp 440 76
imp 240 441
imp 425 442
all 443
all 444
* 262 5
s 446
= 393 447
imp 448 76
all 449
imp 450 76
* 1 447
+ 452 99
= 17 453
imp 454 76
all 455
imp 456 76
imp 457 76
imp 451 458
imp 459 76
imp 460 76
imp 445 461
imp 462 76
imp 463 76
imp 362 464
imp 465 76
imp 466 76
all 467
imp 468 76
imp 469 76
all 470
imp 471 76
* 1 99
= 5 473
imp 474 76
imp 472 475
imp 476 76
imp 477 76
all 478
imp 479 76
imp 421 480
all 481
all 482
all 483
* 5 0
s 485
+ 486 1
= 487 375
imp 488 76
all 489
imp 490 76
+ 380 485
= 114 492
imp 493 76
all 494
imp 495 76
imp 496 76
imp 491 497
imp 498 76
imp 240 499
imp 368 500
all 501
all 502
imp 503 410
imp 504 76
imp 505 76
imp 362 506
imp 507 76
imp 508 76
all 509
imp 510 76
imp 511 76
all 512
imp 513 76
imp 514 161
all 515
all 516
s 369
= 147 518
imp 519 76
all 520
imp 521 76
imp 522 500
all 523
all 524
s 262
* 526 5
s 527
= 393 528
imp 529 76
all 530
imp 531 76
* 1 528
+ 533 99
= 17 534
imp 535 76
all 536
imp 537 76
imp 538 76
imp 532 539
imp 540 76
imp 541 76
imp 525 542
imp 543 76
imp 544 76
imp 362 545
imp 546 76
imp 547 76
all 548
imp 549 76
imp 550 76
all 551
imp 552 76
imp 553 161
hyp
spec 516 5 555
spec 554 1 556
mp 514 557 555
intro 558
gen 559
gen 560
intro 561
imp 425 500
all 563
all 564
imp 565 461
imp 566 76
imp 567 76
imp 362 568
imp 569 76
imp 570 76
all 571
imp 572 76
imp 573 76
all 574
imp 575 76
* 1 0
= 5 577
imp 578 76
imp 576 579
imp 580 76
imp 581 76
all 582
= 147 426
imp 584 76
all 585
imp 586 76
imp 587 500
all 588
all 589
* 364 5
s 591
= 393 592
imp 593 76
all 594
imp 595 76
* 1 592
+ 597 99
= 17 598
imp 599 76
all 600
imp 601 76
imp 602 76
imp 596 603
imp 604 76
imp 605 76
imp 590 606
imp 607 76
imp 608 76
imp 362 609
imp 610 76
imp 611 76
all 612
imp 613 76
imp 614 76
all 615
imp 616 76
imp 617 579
imp 618 76
imp 619 76
all 620
imp 621 76
imp 553 622
imp 583 76
imp 514 624
all 625
spec 483 0 555
spec 626 5 627
spec 623 1 628
mp 514 629 555
= 5 0
= 17 1
mul0 1
law 633
subst 632 577 0 634 555
intro 635
mp 578 555 555
intro 637
intro 638
mp 580 555 639
intro 640
dne 641
mp 578 636 642
intro 643
mp 576 555 555
intro 645
intro 646
mp 580 555 647
intro 648
dne 649
mp 576 644 650
intro 651
mp 581 652 555
mp 631 555 653
intro 654
gen 655
mp 583 630 656
intro 657
dne 658
intro 659
gen 660
gen 661
mp 517 562 662
intro 663
v n9
* 5 665
s 666
+ 667 1
= 668 375
imp 669 76
all 670
imp 671 76
+ 380 666
= 114 673
imp 674 76
all 675
imp 676 76
imp 677 76
imp 672 678
imp 679 76
imp 240 680
imp 587 681
all 682
all 683
imp 684 606
imp 685 76
imp 686 76
imp 362 687
imp 688 76
imp 689 76
all 690
imp 691 76
imp 692 76
all 693
imp 694 76
* 1 114
= 17 696
imp 697 76
imp 695 698
imp 699 76
imp 700 76
all 701
imp 702 76
= 147 665
imp 704 76
all 705
imp 706 76
v n10
* 5 708
s 709
+ 710 1
= 711 375
imp 712 76
all 713
imp 714 76
+ 380 709
= 114 716
imp 717 76
all 718
imp 719 76
imp 720 76
imp 715 721
imp 722 76
imp 240 723
imp 707 724
all 725
all 726
* 518 5
s 728
= 393 729
imp 730 76
all 731
imp 732 76
* 1 729
+ 734 99
= 17 735
imp 736 76
all 737
imp 738 76
imp 739 76
imp 733 740
imp 741 76
imp 742 76
imp 727 743
imp 744 76
imp 745 76
imp 362 746
imp 747 76
imp 748 76
all 749
imp 750 76
imp 751 76
all 752
imp 753 76
* 1 261
= 99 755
imp 756 76
imp 754 757
imp 758 76
imp 759 76
all 760
imp 761 76
* 262 17
s 763
= 7 764
imp 765 76
all 766
imp 767 76
* 1 764
+ 769 5
= 99 770
imp 771 76
all 772
imp 773 76
imp 774 76
imp 768 775
imp 776 76
imp 777 76
all 778
= 261 233
imp 780 76
all 781
imp 782 76
imp 783 76
imp 222 784
imp 785 76
imp 786 76
all 787
imp 788 76
all 789
spec 250 5 555
spec 790 1 791
spec 248 99 792
= 147 708
imp 794 76
all 795
imp 796 76
v n11
* 5 798
s 799
+ 800 1
= 801 375
imp 802 76
all 803
imp 804 76
+ 380 799
= 114 806
imp 807 76
all 808
imp 809 76
imp 810 76
imp 805 811
imp 812 76
imp 240 813
imp 797 814
all 815
all 816
s 426
* 818 5
s 819
= 393 820
imp 821 76
all 822
imp 823 76
* 1 820
+ 825 99
= 17 826
imp 827 76
all 828
imp 829 76
imp 830 76
imp 824 831
imp 832 76
imp 833 76
imp 817 834
imp 835 76
imp 836 76
imp 362 837
imp 838 76
imp 839 76
all 840
imp 841 76
imp 842 76
all 843
imp 844 76
* 1 363
= 114 846
imp 847 76
imp 845 848
imp 849 76
imp 850 76
all 851
imp 852 76
spec 851 1 555
= 114 355
imp 855 76
all 856
imp 857 76
imp 858 76
imp 353 859
imp 860 76
= 363 233
imp 862 76
all 863
imp 864 76
imp 865 76
imp 222 866
imp 867 76
= 363 673
imp 869 76
all 870
imp 871 76
imp 872 76
imp 672 873
imp 874 76
imp 868 875
imp 587 876
all 877
all 878
= 147 592
imp 880 76
all 881
imp 882 76
+ 597 17
= 114 884
imp 885 76
all 886
imp 887 76
imp 888 76
imp 883 889
imp 890 76
imp 891 76
imp 879 892
imp 893 76
imp 894 76
imp 861 895
imp 896 76
imp 897 76
all 898
imp 899 76
spec 752 17 555
* 191 17
s 902
= 347 903
imp 904 76
all 905
imp 906 76
* 1 903
+ 908 191
= 99 909
imp 910 76
all 911
imp 912 76
imp 913 76
imp 907 914
imp 915 76
* 146 114
s 917
= 7 918
imp 919 76
all 920
imp 921 76
* 1 918
+ 923 5
= 261 924
imp 925 76
all 926
imp 927 76
imp 928 76
imp 922 929
imp 930 76
* 373 114
s 932
= 429 933
imp 934 76
all 935
imp 936 76
* 1 933
+ 938 427
= 261 939
imp 940 76
all 941
imp 942 76
imp 943 76
imp 937 944
imp 945 76
imp 931 946
imp 425 947
all 948
all 949
imp 950 778
imp 951 76
imp 952 76
imp 916 953
imp 954 76
spec 898 5 555
mp 916 555 555
= 393 818
imp 958 76
all 959
imp 960 76
* 198 261
s 962
= 7 963
imp 964 76
all 965
imp 966 76
* 1 963
+ 968 5
= 363 969
imp 970 76
all 971
imp 972 76
imp 973 76
imp 967 974
imp 975 76
s 198
* 977 261
s 978
= 668 979
imp 980 76
all 981
imp 982 76
* 1 979
+ 984 666
= 363 985
imp 986 76
all 987
imp 988 76
imp 989 76
imp 983 990
imp 991 76
imp 976 992
imp 961 993
s 665
= 147 995
imp 996 76
all 997
imp 998 76
* 146 363
s 1000
= 7 1001
imp 1002 76
all 1003
imp 1004 76
* 1 1001
+ 1006 5
= 369 1007
imp 1008 76
all 1009
imp 1010 76
imp 1011 76
imp 1005 1012
imp 1013 76
* 373 363
s 1015
= 711 1016
imp 1017 76
all 1018
imp 1019 76
* 1 1016
+ 1021 709
= 369 1022
imp 1023 76
all 1024
imp 1025 76
imp 1026 76
imp 1020 1027
imp 1028 76
imp 1014 1029
imp 999 1030
all 1031
spec 1032 5 555
spec 994 1 1033
+ 369 1
= 1035 518
imp 1036 76
all 1037
imp 1038 76
= 393 426
imp 1040 76
all 1041
imp 1042 76
+ 426 1
= 1044 5
imp 1045 76
all 1046
imp 1047 76
= 393 5
imp 1049 76
all 1050
imp 1051 76
imp 1048 1052
imp 1043 1053
= 260 17
imp 1055 76
all 1056
imp 1057 76
= 260 5
imp 1059 76
all 1060
imp 1061 76
imp 95 1062
imp 1058 1063
all 1064
spec 112 6 555
spec 1065 363 1066
spec 1054 364 1067
mp 425 1068 555
spec 89 363 555
mp 1039 1069 1070
mp 522 1034 1071
mp 931 1072 555
intro 1073
intro 1074
gen 1075
gen 1076
mp 950 555 1077
mp 777 1078 555
intro 1079
mp 952 957 1080
intro 1081
mp 955 956 1082
intro 1083
mp 900 901 1084
intro 1085
mp 754 555 1086
* 5 363
s 1088
+ 1089 1
* 526 17
s 1091
= 1090 1092
imp 1093 76
all 1094
imp 1095 76
* 1 1092
+ 1097 1088
= 99 1098
imp 1099 76
all 1100
imp 1101 76
imp 1102 76
imp 1096 1103
imp 1104 76
= 260 1092
imp 1106 76
all 1107
imp 1108 76
+ 1097 114
= 99 1110
imp 1111 76
all 1112
imp 1113 76
imp 1114 76
imp 1109 1115
imp 1116 76
+ 262 1
s 364
* 1119 99
s 1120
= 1118 1121
imp 1122 76
all 1123
imp 1124 76
* 1 1121
+ 1126 261
= 114 1127
imp 1128 76
all 1129
imp 1130 76
imp 1131 76
imp 1125 1132
imp 1133 76
= 7 1121
imp 1135 76
all 1136
imp 1137 76
+ 1126 5
= 114 1139
imp 1140 76
all 1141
imp 1142 76
imp 1143 76
imp 1138 1144
imp 1145 76
= 114 1
imp 1146 1147
imp 1134 1148
s 518
* 1150 114
s 1151
= 147 1152
imp 1153 76
all 1154
imp 1155 76
* 1 1152
+ 1157 17
= 261 1158
imp 1159 76
all 1160
imp 1161 76
imp 1162 76
imp 1156 1163
imp 1164 76
= 7 1152
imp 1166 76
all 1167
imp 1168 76
+ 1157 5
= 261 1170
imp 1171 76
all 1172
imp 1173 76
imp 1174 76
imp 1169 1175
imp 1176 76
imp 1177 91
imp 1165 1178
all 1179
= 147 963
imp 1181 76
all 1182
imp 1183 76
+ 968 17
= 363 1185
imp 1186 76
all 1187
imp 1188 76
imp 1189 76
imp 1184 1190
imp 1191 76
imp 976 91
imp 1192 1193
all 1194
all 1195
= 369 319
imp 1197 76
all 1198
imp 1199 76
imp 1200 76
imp 317 1201
imp 1202 76
= 369 331
imp 1204 76
all 1205
imp 1206 76
imp 1207 76
imp 330 1208
imp 1209 76
imp 1210 91
imp 1203 1211
all 1212
all 1213
all 1214
spec 344 17 555
spec 1215 5 1216
spec 1196 259 1217
spec 1180 99 1218
spec 1149 755 1219
mp 1117 1220 555
= 1118 262
imp 1222 76
all 1223
imp 1224 76
+ 364 1
= 1226 364
imp 1227 76
all 1228
imp 1229 76
* 364 99
s 1231
= 7 1232
imp 1233 76
all 1234
imp 1235 76
* 1 1232
+ 1237 5
= 114 1238
imp 1239 76
all 1240
imp 1241 76
imp 1242 76
imp 1236 1243
imp 1244 76
= 372 1121
imp 1246 76
all 1247
imp 1248 76
+ 1126 370
= 114 1250
imp 1251 76
all 1252
imp 1253 76
imp 1254 76
imp 1249 1255
imp 1256 76
imp 1245 1257
imp 1230 1258
imp 522 947
all 1260
spec 1261 114 555
spec 1259 1 1262
spec 79 259 555
mp 1225 1263 1264
mp 777 1265 555
mp 1105 1221 1266
mp 756 1087 1267
intro 1268
mp 759 854 1269
intro 1270
mp 853 555 1271
intro 1272
gen 1273
mp 779 793 1274
intro 1275
dne 1276
intro 1277
mp 409 555 555
intro 1279
intro 1280
mp 411 555 1281
intro 1282
dne 1283
mp 409 1278 1284
intro 1285
mp 392 555 555
intro 1287
intro 1288
mp 411 555 1289
intro 1290
dne 1291
mp 392 1286 1292
intro 1293
mp 412 555 555
intro 1295
intro 1296
mp 414 555 1297
intro 1298
dne 1299
mp 412 1294 1300
intro 1301
mp 362 555 555
intro 1303
intro 1304
mp 414 555 1305
intro 1306
dne 1307
mp 362 1302 1308
intro 1309
mp 415 1310 555
mp 762 555 1311
intro 1312
gen 1313
mp 417 555 1314
intro 1315
dne 1316
mp 703 555 1317
intro 1318
gen 1319
mp 420 555 1320
intro 1321
dne 1322
intro 1323
gen 1324
gen 1325
gen 1326
mp 484 664 1327
intro 1328
* 313 1
+ 1330 5
= 1331 261
imp 1332 76
all 1333
imp 1334 76
imp 1335 76
imp 330 1336
imp 1337 76
+ 1330 17
= 1339 261
imp 1340 76
all 1341
imp 1342 76
imp 1343 76
imp 317 1344
imp 1345 76
* 259 261
s 1347
= 393 1348
imp 1349 76
all 1350
imp 1351 76
* 1348 1
+ 1353 99
= 1354 363
imp 1355 76
all 1356
imp 1357 76
imp 1358 76
imp 1352 1359
imp 1360 76
= 7 1348
imp 1362 76
all 1363
imp 1364 76
+ 1353 5
= 1366 363
imp 1367 76
all 1368
imp 1369 76
imp 1370 76
imp 1365 1371
imp 1372 76
imp 1373 632
imp 1361 1374
* 262 363
s 1376
= 147 1377
imp 1378 76
all 1379
imp 1380 76
* 1377 1
+ 1382 17
= 1383 369
imp 1384 76
all 1385
imp 1386 76
imp 1387 76
imp 1381 1388
imp 1389 76
= 7 1377
imp 1391 76
all 1392
imp 1393 76
+ 1382 5
= 1395 369
imp 1396 76
all 1397
imp 1398 76
imp 1399 76
imp 1394 1400
imp 1401 76
imp 1402 91
imp 1390 1403
all 1404
= 286 426
imp 1406 76
all 1407
imp 1408 76
imp 1409 76
imp 285 1410
imp 1411 76
= 204 426
imp 1413 76
all 1414
imp 1415 76
imp 1416 76
imp 202 1417
imp 1418 76
imp 1419 91
imp 1412 1420
all 1421
all 1422
spec 305 114 555
spec 1423 217 1424
spec 1405 5 1425
spec 1375 1 1426
* 1 1348
+ 1428 5
= 363 1429
imp 1430 76
all 1431
imp 1432 76
imp 1433 76
imp 1365 1434
imp 1435 76
imp 1436 1373
* 1001 1
+ 1438 5
= 1439 369
imp 1440 76
all 1441
imp 1442 76
imp 1443 76
imp 1005 1444
imp 1445 76
imp 1014 1446
all 1447
= 426 233
imp 1449 76
all 1450
imp 1451 76
imp 1452 76
imp 222 1453
imp 1454 76
= 224 426
imp 1456 76
all 1457
imp 1458 76
imp 1459 76
imp 222 1460
imp 1461 76
imp 1455 1462
all 1463
all 1464
spec 310 114 555
spec 1465 99 1466
spec 1448 17 1467
spec 1437 5 1468
mp 326 1469 555
mp 1346 1427 1470
spec 1437 1 1468
mp 338 1472 555
mp 1338 1471 1473
intro 1474
intro 1475
gen 1476
gen 1477
gen 1478
gen 1479
gen 1480
mp 345 1329 1481
intro 1482
mp 222 555 555
intro 1484
intro 1485
mp 239 555 1486
intro 1487
dne 1488
mp 222 555 1489
mp 237 555 555
intro 1491
intro 1492
mp 239 555 1493
intro 1494
dne 1495
spec 1341 1 555
* 313 5
+ 1498 17
= 1499 1
= 1 261
refl 114
law 1502
subst 1501 114 233 555 1503
= 1499 42
= 1330 318
spec 59 218 555
spec 1506 1 1507
refl 224
law 1509
subst 1505 223 232 1508 1510
subst 1500 233 114 1504 1511
mp 225 1497 1512
intro 1513
mp 1343 555 1514
intro 1515
gen 1516
mp 236 1496 1517
intro 1518
dne 1519
mp 228 1490 1520
intro 1521
intro 1522
gen 1523
gen 1524
gen 1525
gen 1526
mp 311 1483 1527
intro 1528
imp 272 76
all 1530
= 99 17
+ 267 17
= 268 1533
+ 1 114
+ 1 99
= 1535 1536
= 114 99
imp 1537 1538
+ 1 261
= 1540 13
= 261 5
imp 1541 1542
all 1543
spec 46 99 555
spec 1544 17 1545
spec 1539 267 1546
+ 763 114
= 1548 1
= 363 1
* 262 1
+ 1551 99
+ 763 99
= 1552 1553
= 1 5
= 1 17
= 8 99
imp 1557 76
all 1558
imp 1559 76
imp 1560 632
imp 108 1561
spec 189 5 555
spec 1562 1 1563
= 393 262
imp 1565 76
all 1566
imp 1567 76
= 260 364
imp 1569 76
all 1570
imp 1571 76
+ 446 99
= 1573 363
+ 1551 114
= 1575 363
imp 1576 174
imp 1574 1577
imp 1572 1578
= 1118 518
imp 1580 76
all 1581
imp 1582 76
+ 591 114
= 1584 369
* 364 1
+ 1586 261
= 1587 369
imp 1588 174
imp 1585 1589
imp 1583 1590
all 1591
= 1226 818
imp 1593 76
all 1594
imp 1595 76
+ 728 261
= 1597 426
* 518 1
+ 1599 17
= 1600 426
imp 1601 174
imp 1598 1602
imp 1596 1603
all 1604
all 1605
= 260 995
imp 1607 76
all 1608
imp 1609 76
+ 819 99
= 1611 665
* 818 1
+ 1613 17
= 1614 665
imp 1615 174
imp 1612 1616
imp 1610 1617
all 1618
all 1619
all 1620
= 268 708
= 271 708
imp 1623 174
imp 1622 1624
imp 266 1625
all 1626
all 1627
all 1628
all 1629
spec 280 261 555
spec 1630 114 1631
spec 1621 17 1632
spec 1606 99 1633
spec 1592 1 1634
spec 1579 5 1635
mp 1568 1636 555
mp 272 1637 555
mp 269 1638 555
mp 95 1564 1639
= 1118 364
imp 1641 76
all 1642
imp 1643 76
= 1548 363
= 1552 363
imp 1646 1560
imp 1645 1647
imp 1644 1648
= 1226 518
imp 1650 76
all 1651
imp 1652 76
+ 591 261
= 1654 369
+ 1586 114
= 1656 369
imp 1657 174
imp 1655 1658
imp 1653 1659
all 1660
+ 518 1
= 1662 818
imp 1663 76
all 1664
imp 1665 76
+ 728 363
= 1667 426
imp 1668 1602
imp 1666 1669
all 1670
all 1671
spec 1621 99 1632
spec 1672 17 1673
spec 1661 5 1674
spec 1649 1 1675
mp 266 1676 555
mp 269 1677 555
mp 272 1678 555
mp 174 1640 1679
refl 5
law 1681
subst 1556 5 1 1680 1682
refl 1
law 1684
subst 1555 1 5 1683 1685
refl 1533
law 1687
subst 1554 5 1 1686 1688
= 1 1573
refl 271
law 1691
subst 1690 271 261 555 1692
subst 1550 271 1533 1689 1693
subst 1549 261 1533 1694 555
mp 1534 1547 1695
mp 1532 555 1696
intro 1697
gen 1698
mp 1531 555 1699
intro 1700
dne 1701
mp 37 555 1702
intro 1703
gen 1704
mp 289 555 1705
intro 1706
dne 1707
intro 1708
mp 297 555 555
intro 1710
intro 1711
mp 299 555 1712
intro 1713
dne 1714
mp 297 1709 1715
intro 1716
mp 202 555 555
intro 1718
intro 1719
mp 299 555 1720
intro 1721
dne 1722
mp 202 1717 1723
intro 1724
mp 300 1725 555
intro 1726
mp 290 555 555
intro 1728
intro 1729
mp 292 555 1730
intro 1731
dne 1732
mp 290 1727 1733
intro 1734
mp 285 555 555
intro 1736
intro 1737
mp 292 555 1738
intro 1739
dne 1740
mp 285 1735 1741
intro 1742
mp 293 1743 555
intro 1744
intro 1745
gen 1746
gen 1747
gen 1748
gen 1749
mp 306 1529 1750
intro 1751
s 1548
+ 1753 1
= 1754 1548
imp 1755 76
all 1756
imp 1757 76
spec 159 268 555
+ 1573 1
= 1760 1548
imp 1761 76
all 1762
imp 1763 76
= 1754 1573
imp 1765 76
all 1766
imp 1767 76
+ 1231 261
s 1769
+ 1770 1
* 364 17
+ 1772 114
= 1771 1773
imp 1774 76
all 1775
imp 1776 76
+ 1773 1
= 1778 5
imp 1779 76
all 1780
imp 1781 76
= 1771 5
imp 1783 76
all 1784
imp 1785 76
imp 1782 1786
imp 1777 1787
* 518 114
+ 1789 363
s 1790
+ 1791 1
= 1792 17
imp 1793 76
all 1794
imp 1795 76
= 1792 5
imp 1797 76
all 1798
imp 1799 76
imp 95 1800
imp 1796 1801
all 1802
s 268
spec 112 1804 555
spec 1803 271 1805
spec 1788 268 1806
+ 763 262
+ 1808 1
= 1809 1573
imp 1810 76
all 1811
imp 1812 76
= 1754 1808
imp 1814 76
all 1815
imp 1816 76
+ 1231 364
= 1771 1818
imp 1819 76
all 1820
imp 1821 76
+ 1818 1
= 1823 5
imp 1824 76
all 1825
imp 1826 76
imp 1827 1786
imp 1822 1828
+ 267 259
spec 1803 1830 1805
spec 1829 271 1831
+ 763 259
+ 1833 1
= 1834 1808
imp 1835 76
all 1836
imp 1837 76
= 1754 1833
imp 1839 76
all 1840
imp 1841 76
+ 1231 262
= 1771 1843
imp 1844 76
all 1845
imp 1846 76
+ 1843 1
= 1848 5
imp 1849 76
all 1850
imp 1851 76
imp 1852 1786
imp 1847 1853
+ 267 198
spec 1803 1855 1805
spec 1854 1830 1856
= 1804 1855
= 1753 1
imp 1859 1786
spec 97 1804 555
spec 1860 1855 1861
= 1 1833
addS 267 99
law 1864
refl 1855
law 1866
subst 1863 1855 1804 1865 1867
mp 1858 1862 1868
mp 1842 1857 1869
+ 763 1
= 1871 763
imp 1872 76
all 1873
imp 1874 76
+ 1231 1
= 1876 1231
imp 1877 76
all 1878
imp 1879 76
= 1118 5
imp 1881 76
all 1882
imp 1883 76
+ 1231 5
= 1848 1885
imp 1886 76
all 1887
imp 1888 76
imp 1884 1889
imp 1880 1890
+ 1789 1
= 1892 1789
imp 1893 76
all 1894
imp 1895 76
+ 1789 17
+ 1897 1
+ 1789 5
= 1898 1899
imp 1900 76
all 1901
imp 1902 76
imp 95 1903
imp 1896 1904
all 1905
* 818 261
+ 1907 1
= 1908 99
imp 1909 76
all 1910
imp 1911 76
+ 1907 17
+ 1913 1
= 1914 122
imp 1915 76
all 1916
imp 1917 76
imp 95 1918
imp 1912 1919
all 1920
all 1921
spec 131 267 555
spec 1922 267 1923
spec 1906 198 1924
spec 1891 259 1925
spec 79 267 555
mp 1875 1926 1927
mp 266 1928 555
mp 1838 1870 1929
mp 1817 1832 1930
+ 446 1
= 1932 1573
imp 1933 76
all 1934
imp 1935 76
= 1809 446
imp 1937 76
all 1938
imp 1939 76
= 1823 1772
imp 1941 76
all 1942
imp 1943 76
+ 1772 1
= 1945 5
imp 1946 76
all 1947
imp 1948 76
imp 1949 1827
imp 1944 1950
+ 1789 518
+ 1952 1
= 1953 17
imp 1954 76
all 1955
imp 1956 76
= 1953 5
imp 1958 76
all 1959
imp 1960 76
imp 95 1961
imp 1957 1962
all 1963
spec 112 1830 555
spec 1964 270 1965
spec 1951 271 1966
* 262 146
+ 1968 1
= 1969 446
imp 1970 76
all 1971
imp 1972 76
= 1809 1968
imp 1974 76
all 1975
imp 1976 76
* 364 198
= 1823 1978
imp 1979 76
all 1980
imp 1981 76
+ 1978 1
= 1983 5
imp 1984 76
all 1985
imp 1986 76
imp 1987 1827
imp 1982 1988
* 259 6
spec 1964 1990 1965
spec 1989 270 1991
= 1830 1990
= 1808 1
imp 1994 1827
spec 97 1830 555
spec 1995 1990 1996
= 1 1968
mulS 259 5
law 1999
refl 1990
law 2001
subst 1998 1990 1830 2000 2002
mp 1993 1997 2003
mp 1977 1992 2004
= 1983 591
imp 2006 76
all 2007
imp 2008 76
imp 1052 2009
imp 1230 2010
= 1662 518
imp 2012 76
all 2013
imp 2014 76
* 518 17
+ 2016 1
= 2017 728
imp 2018 76
all 2019
imp 2020 76
imp 95 2021
imp 2015 2022
all 2023
+ 818 1
= 2025 99
imp 2026 76
all 2027
imp 2028 76
* 818 17
+ 2030 1
= 2031 135
imp 2032 76
all 2033
imp 2034 76
imp 95 2035
imp 2029 2036
all 2037
all 2038
spec 144 259 555
spec 2039 259 2040
spec 2024 6 2041
spec 2011 1 2042
mp 1225 2043 1264
mp 182 2044 555
mp 1973 2005 2045
mp 1940 1967 2046
= 271 271
spec 1934 17 555
mp 2048 2049 1692
intro 2050
mp 1936 2047 2051
mp 1813 1931 2052
mp 1768 1807 2053
= 271 268
= 1573 1
imp 2056 1782
spec 97 271 555
spec 2057 268 2058
= 1 1548
refl 268
law 2061
subst 2060 268 261 555 2062
subst 2056 261 268 2063 555
mp 2055 2059 2064
mp 1764 2054 2065
mp 1758 1759 2066
intro 2067
imp 174 76
spec 257 1 555
spec 256 5 2070
mp 2069 2071 555
mp 182 2068 2072
intro 2073
dne 2074
intro 2075
intro 2076
intro 2077
gen 2078
gen 2079
gen 2080
gen 2081
gen 2082
gen 2083
mp 281 1752 2084
intro 2085
imp 1555 76
spec 185 1 555
spec 184 5 2088
imp 108 76
imp 2090 1560
spec 176 5 555
spec 2091 1 2092
mp 170 2093 555
mp 174 2089 2094
imp 632 108
spec 97 5 555
spec 2096 1 2097
subst 1555 1 5 555 1685
mp 91 2098 2099
mp 95 555 2100
intro 2101
mp 2087 2095 2102
intro 2103
gen 2104
gen 2105
mp 258 2086 2106
intro 2107
imp 231 76
all 2109
= 1331 17
imp 2111 76
all 2112
imp 2113 76
imp 2114 76
imp 330 2115
imp 2116 76
imp 2117 76
all 2118
imp 2119 76
* 163 5
spec 215 2121 555
spec 2120 17 2122
imp 338 76
all 2124
imp 2125 76
spec 2124 1 555
imp 1338 338
* 146 261
s 2129
= 7 2130
imp 2131 76
all 2132
imp 2133 76
* 2130 1
+ 2135 5
= 2136 363
imp 2137 76
all 2138
imp 2139 76
imp 2140 76
imp 2134 2141
imp 2142 76
* 1 2130
+ 2144 5
= 363 2145
imp 2146 76
all 2147
imp 2148 76
imp 2149 76
imp 2134 2150
imp 2151 76
imp 2143 2152
all 2153
= 224 369
imp 2155 76
all 2156
imp 2157 76
imp 2158 76
imp 222 2159
imp 2160 76
= 369 233
imp 2162 76
all 2163
imp 2164 76
imp 2165 76
imp 222 2166
imp 2167 76
imp 2161 2168
all 2169
all 2170
spec 244 99 555
spec 2171 17 2172
spec 2154 5 2173
spec 2128 1 2174
mp 231 2175 555
mp 240 2127 2176
intro 2177
mp 2126 555 2178
intro 2179
gen 2180
mp 2110 2123 2181
intro 2182
dne 2183
gen 2184
gen 2185
gen 2186
mp 251 2108 2187
intro 2188
mp 230 555 1486
intro 2190
dne 2191
mp 222 555 2192
mp 228 555 555
intro 2194
intro 2195
mp 230 555 2196
intro 2197
dne 2198
spec 321 1 555
= 261 1
= 1 1499
subst 2202 224 114 555 1510
subst 2201 224 233 1511 2203
mp 234 2200 2204
intro 2205
mp 323 555 2206
intro 2207
gen 2208
mp 227 2199 2209
intro 2210
dne 2211
mp 237 2193 2212
intro 2213
intro 2214
gen 2215
gen 2216
gen 2217
gen 2218
mp 245 2189 2219
intro 2220
= 204 146
imp 2222 76
all 2223
imp 2224 76
imp 2225 76
imp 202 2226
imp 2227 76
imp 2228 76
all 2229
imp 2230 76
imp 214 2231
all 2232
= 7 146
imp 2234 76
all 2235
imp 2236 76
* 146 1
+ 2238 5
= 2239 0
imp 2240 76
all 2241
imp 2242 76
imp 2243 76
imp 2237 2244
imp 2245 76
imp 2246 76
all 2247
imp 2248 76
ind 214
+ 51 0
= 2251 0
imp 2252 76
all 2253
imp 2254 76
imp 2255 76
imp 196 2256
imp 2257 76
spec 2247 0 555
spec 196 1 555
mp 196 555 2260
* 163 0
+ 2262 0
= 2263 0
spec 2253 0 555
* 6 0
+ 2266 0
= 2267 1
mul0 163
law 2269
add0 2262
law 2271
subst 2268 2262 0 2270 2272
mp 2264 2265 2273
intro 2274
mp 2255 2261 2275
intro 2276
mp 2258 2259 2277
intro 2278
mp 2249 2250 2279
= 7 259
imp 2281 76
all 2282
imp 2283 76
+ 270 5
= 2285 198
imp 2286 76
all 2287
imp 2288 76
imp 2289 76
imp 2284 2290
imp 2291 76
imp 2292 76
all 2293
imp 2294 76
mp 208 555 555
intro 2296
intro 2297
mp 210 555 2298
intro 2299
dne 2300
= 7 262
imp 2302 76
all 2303
imp 2304 76
+ 1551 5
= 2306 259
imp 2307 76
all 2308
imp 2309 76
imp 2310 76
imp 2305 2311
imp 2312 76
imp 2313 76
all 2314
imp 2315 76
= 6 198
imp 2317 76
+ 373 1
= 2319 259
imp 2320 76
all 2321
imp 2322 76
+ 270 146
= 2324 198
imp 2325 76
all 2326
imp 2327 76
imp 2328 76
imp 2323 2329
imp 2330 76
spec 2314 6 555
= 147 259
imp 2333 76
all 2334
imp 2335 76
= 146 1
imp 2337 76
+ 977 1
= 2339 5
imp 2340 76
all 2341
imp 2342 76
imp 2338 2343
imp 1052 2344
spec 185 6 555
spec 2345 198 2346
mp 2336 2347 555
mp 2318 2348 555
mp 2323 555 2349
+ 203 6
= 2351 146
spec 2326 1 555
+ 267 146
= 2354 1
s 204
s 1533
= 2357 163
refl 2356
law 2359
subst 2358 204 17 555 2360
addS 203 5
law 2362
subst 2355 2356 146 2361 2363
mp 2352 2353 2364
intro 2365
mp 2328 2350 2366
intro 2367
mp 2331 2332 2368
intro 2369
mp 2316 555 2370
intro 2371
= 192 259
imp 2373 76
all 2374
imp 2375 76
+ 270 0
= 2377 198
imp 2378 76
all 2379
imp 2380 76
imp 2381 76
imp 2376 2382
imp 2383 76
spec 2314 0 555
spec 196 99 555
mp 2376 555 2386
* 198 163
+ 2388 0
= 2389 146
spec 2379 163 555
+ 1990 0
= 2392 1
+ 203 198
= 1830 1
+ 57 1
+ 57 146
= 2396 2397
= 1 259
= 1 146
refl 6
law 2401
subst 2400 6 198 555 2402
refl 198
law 2404
subst 2399 198 6 2403 2405
+ 51 6
refl 2407
law 2408
subst 2398 6 198 2406 2409
subst 2395 2351 146 2364 2410
mulS 198 1
law 2412
add0 2388
law 2414
subst 2393 2388 2394 2413 2415
subst 2393 2394 146 2411 2416
mp 2390 2391 2417
intro 2418
mp 2381 2387 2419
intro 2420
mp 2384 2385 2421
intro 2422
mp 2316 555 2423
intro 2424
mp 2318 2372 2425
intro 2426
dne 2427
mp 2316 555 2428
intro 2429
gen 2430
mp 207 2301 2431
intro 2432
dne 2433
intro 2434
mp 210 555 1720
intro 2436
dne 2437
mp 202 2435 2438
mp 2295 555 2439
intro 2440
gen 2441
mp 213 555 2442
intro 2443
dne 2444
intro 2445
gen 2446
mp 2233 2280 2447
gen 2448
mp 216 2221 2449
intro 2450
imp 84 196
spec 153 0 555
spec 2452 1 2453
spec 84 1 555
mp 84 2454 2455
gen 2456
mp 197 2451 2457
intro 2458
= 147 17
imp 2460 76
all 2461
imp 2462 76
spec 159 5 555
= 393 17
imp 2465 76
all 2466
imp 2467 76
imp 95 1052
imp 2468 2469
spec 1065 1 1066
spec 2470 5 2471
imp 632 76
imp 2473 1052
imp 108 2474
spec 185 5 555
spec 2475 1 2476
mp 95 2477 555
mp 178 2478 555
mp 182 2472 2479
mp 174 2480 555
mp 2463 2464 2481
intro 2482
dne 2483
intro 2484
intro 2485
gen 2486
gen 2487
mp 190 2459 2488
intro 2489
spec 168 1 555
mp 162 2491 555
= 260 99
imp 2493 76
all 2494
imp 2495 76
spec 2494 1 555
+ 259 5
= 2498 1
= 1 99
= 1 120
refl 122
law 2502
subst 2501 122 17 555 2503
refl 17
law 2505
subst 2500 17 122 2504 2506
= 2498 115
subst 1556 5 163 555 1682
+ 191 1536
+ 99 163
+ 114 6
= 1 2512
= 2512 1
+ 99 192
+ 191 5
+ 114 2516
= 2517 1
+ 191 100
+ 114 5
+ 191 2520
= 2521 192
= 115 1535
spec 15 99 555
spec 2523 1 2524
refl 2519
law 2526
subst 2522 100 1536 2525 2527
+ 114 192
+ 191 115
= 2529 2530
+ 261 8
+ 261 1
+ 5 2533
= 2532 2534
all 2535
spec 34 99 555
spec 2536 191 2537
spec 2531 1 2538
subst 2518 2519 2510 2528 2539
= 2512 115
= 6 1
+ 1 191
spec 15 1 555
spec 14 191 2544
+ 5 191
= 1 2546
= 2546 1
+ 1 0
s 2549
+ 5 0
s 2551
= 2552 163
add0 1
law 2554
refl 2550
law 2556
subst 2553 2549 1 2555 2557
addS 1 0
law 2559
subst 2548 2550 163 2558 2560
refl 2543
law 2562
subst 2547 2543 163 2561 2563
subst 2542 2543 192 2545 2564
refl 2511
law 2566
subst 2541 163 192 2565 2567
subst 2514 2515 2510 2540 2568
subst 2513 2511 2510 2569 2567
+ 191 99
+ 2571 1
+ 191 114
+ 2573 5
= 2574 1
+ 2573 1
= 2576 2530
+ 2516 1
+ 191 8
= 2578 2579
all 2580
spec 23 191 555
spec 2581 99 2582
spec 2577 1 2583
subst 2575 2519 2510 2528 2584
= 2498 13
= 259 1
+ 99 191
spec 2523 191 2524
+ 114 191
= 1 2590
= 2590 1
+ 99 0
s 2593
+ 114 0
s 2595
= 2596 163
add0 99
law 2598
refl 2594
law 2600
subst 2597 2593 99 2599 2601
addS 99 0
law 2603
subst 2592 2594 198 2602 2604
refl 2588
law 2606
subst 2591 2588 198 2605 2607
subst 2587 2588 2571 2589 2608
refl 393
law 2610
subst 2586 198 2571 2609 2611
subst 2499 2572 2510 2585 2612
subst 2499 2510 2511 2570 2613
subst 2508 163 5 2509 2614
subst 2499 122 17 2507 2615
mp 2465 2497 2616
intro 2617
mp 2496 555 2618
intro 2619
gen 2620
mp 166 2492 2621
intro 2622
dne 2623
mp 2468 555 2624
intro 2625
= 99 1
= 99 100
subst 1555 1 0 555 1685
= 1 2593
+ 17 0
add0 17
law 2632
refl 2631
law 2634
subst 2630 2631 17 2633 2635
subst 2628 0 1 2629 2636
subst 2627 25 5 555 2637
mp 37 555 2638
intro 2639
dne 2640
mp 2468 555 2641
intro 2642
mp 162 2626 2643
intro 2644
dne 2645
mp 2468 555 2646
intro 2647
gen 2648
mp 94 555 2649
intro 2650
dne 2651
intro 2652
intro 2653
gen 2654
gen 2655
mp 186 2490 2656
intro 2657
imp 182 76
= 8 146
imp 2660 76
all 2661
imp 2662 76
imp 2659 2663
all 2664
imp 176 2665
all 2666
imp 84 76
= 8 0
imp 2669 76
all 2670
imp 2671 76
imp 2668 2672
all 2673
ind 176
mp 84 555 2455
intro 2676
dne 2677
intro 2678
gen 2679
mp 2674 2675 2680
= 25 198
imp 2682 76
all 2683
imp 2684 76
= 8 259
imp 2686 76
all 2687
imp 2688 76
spec 153 1 555
spec 152 17 2690
= 115 5
imp 2692 76
all 2693
imp 2694 76
imp 2695 76
= 8 114
imp 2697 76
all 2698
imp 2699 76
imp 2696 2700
spec 2701 1 555
= 260 6
imp 2703 76
all 2704
imp 2705 76
imp 2695 2706
spec 153 17 555
spec 2707 1 2708
mp 108 2709 555
subst 1062 163 5 2509 2710
mp 2468 555 2711
intro 2712
mp 2090 2702 2713
mp 1560 2691 2714
subst 2689 163 5 2509 2715
mp 2685 555 2716
intro 2717
gen 2718
mp 166 2492 2719
intro 2720
dne 2721
mp 2663 555 2722
intro 2723
= 8 198
imp 2725 76
all 2726
imp 2727 76
spec 84 6 555
subst 2728 0 1 2629 2729
mp 2663 555 2730
intro 2731
mp 162 2724 2732
intro 2733
dne 2734
intro 2735
gen 2736
intro 2737
gen 2738
mp 2667 2681 2739
mp 177 2658 2740
intro 2741
= 163 0
imp 2743 76
= 6 163
imp 2745 76
all 2746
imp 2747 76
imp 2744 2748
imp 168 2749
all 2750
= 0 0
imp 2752 76
= 0 163
imp 2754 76
all 2755
imp 2756 76
imp 2753 2757
ind 168
refl 0
law 2760
mp 2752 555 2761
intro 2762
dne 2763
intro 2764
mp 2758 2759 2765
= 163 163
spec 2746 1 555
refl 163
law 2769
mp 2767 2768 2770
intro 2771
intro 2772
intro 2773
gen 2774
mp 2751 2766 2775
mp 169 2742 2776
intro 2777
nz 1
law 2779
+ 5 163
= 2781 2551
+ 1 6
= 2783 2549
= 6 0
imp 2784 2785
+ 1 146
= 2787 13
= 146 5
imp 2788 2789
all 2790
spec 46 163 555
spec 2791 0 2792
spec 2786 5 2793
+ 17 6
= 2795 1
+ 146 5
= 2797 1
= 1 2631
add0 5
law 2800
refl 2551
law 2802
subst 2799 2551 5 2801 2803
subst 2798 5 2551 2804 555
+ 191 13
= 1 2797
+ 191 17
+ 2808 5
= 2809 1
+ 191 18
= 2811 192
= 25 42
spec 15 5 555
spec 2813 1 2814
refl 2579
law 2816
subst 2812 8 13 2815 2817
+ 2808 1
+ 191 25
= 2819 2820
spec 2581 5 2582
spec 2821 1 2822
subst 2810 2579 2806 2818 2823
= 2797 13
spec 2813 191 2814
+ 17 191
= 1 2827
= 2827 1
s 2631
= 2830 163
refl 2552
law 2832
subst 2831 2551 5 2801 2833
addS 5 0
law 2835
subst 2829 2552 6 2834 2836
refl 2546
law 2838
subst 2828 2546 6 2837 2839
subst 2337 2546 2516 2826 2840
refl 7
law 2842
subst 2825 6 2516 2841 2843
subst 2798 2578 2806 2824 2844
subst 2807 7 2806 2845 2843
+ 5 192
+ 17 2516
= 2848 1
+ 17 192
= 2850 2820
+ 99 8
+ 5 100
= 2852 2853
all 2854
spec 34 5 555
spec 2855 191 2856
spec 2851 1 2857
subst 2849 2579 2806 2818 2858
= 2795 25
refl 2781
law 2861
subst 2860 163 192 2565 2862
subst 2796 2847 2806 2859 2863
subst 2796 2806 7 2846 2864
subst 2796 7 2551 2805 2865
mp 2782 2794 2866
mp 2743 2780 2867
mp 76 555 2868
intro 2869
gen 2870
mp 157 555 2871
intro 2872
dne 2873
intro 2874
gen 2875
mp 160 2778 2876
intro 2877
= 393 146
imp 2879 76
all 2880
imp 2881 76
spec 2880 1 555
+ 198 5
= 2884 163
= 1 122
refl 25
law 2887
subst 2886 25 5 555 2888
subst 1556 5 25 2889 1682
= 2884 1
+ 191 42
s 25
s 122
= 1 2894
= 2894 1
+ 42 191
+ 5 99
+ 2898 191
= 2899 1
+ 1 2808
= 2847 2579
spec 34 1 555
spec 33 191 2903
spec 2902 17 2904
+ 1 2827
+ 5 2588
= 2907 8
= 100 1536
spec 15 17 555
spec 2909 191 2910
refl 2906
law 2912
subst 2908 2827 2808 2911 2913
+ 2898 1
= 2915 2853
spec 23 1 555
spec 22 17 2917
spec 2916 191 2918
subst 2900 2906 2901 2914 2919
subst 2900 2901 2892 2905 2920
s 42
= 1 2899
+ 42 0
s 2924
+ 2898 0
s 2926
= 2927 163
add0 42
law 2929
refl 2925
law 2931
subst 2928 2924 42 2930 2932
addS 42 0
law 2934
subst 2900 2925 2922 2933 2935
refl 2897
law 2937
subst 2923 2897 2922 2936 2938
= 2894 163
spec 2909 1 2910
refl 2893
law 2942
subst 2940 25 42 2941 2943
subst 2896 2922 2897 2939 2944
subst 2896 2897 2892 2921 2945
subst 2895 2893 2892 2946 2943
+ 2571 5
= 2948 1
+ 191 122
= 2950 192
refl 2820
law 2952
subst 2951 25 42 2941 2953
= 2572 2519
spec 2581 17 2582
spec 2955 1 2956
subst 2949 2820 2892 2954 2957
= 2884 13
= 198 1
= 1 2588
= 2588 1
= 2594 163
refl 2830
law 2964
subst 2963 2631 17 2633 2965
addS 17 0
law 2967
subst 2962 2830 146 2966 2968
refl 2827
law 2970
subst 2961 2827 146 2969 2971
subst 2960 2827 2808 2911 2972
refl 147
law 2974
subst 2959 146 2808 2973 2975
subst 2891 2819 2892 2958 2976
subst 2891 2892 2893 2947 2977
subst 2885 25 5 2890 2978
mp 148 2883 2979
intro 2980
mp 2882 555 2981
intro 2982
gen 2983
mp 94 555 2984
intro 2985
dne 2986
intro 2987
gen 2988
gen 2989
mp 154 2878 2990
intro 2991
* 261 99
+ 2993 1
= 2994 133
imp 2995 76
all 2996
imp 2997 76
* 363 114
+ 2999 1
= 3000 2993
imp 3001 76
all 3002
imp 3003 76
* 5 99
* 114 1
+ 3005 3006
+ 2993 3007
= 3008 133
spec 3002 3007 555
* 17 114
+ 3011 57
+ 2999 3012
= 3013 473
+ 261 5
+ 363 17
= 1 3016
refl 3015
law 3018
subst 3017 3015 114 555 3019
subst 1501 114 3015 3020 1503
* 3016 5
+ 3011 3022
+ 2999 3023
* 3016 1
= 3024 3025
= 1 2520
refl 100
law 3028
subst 3027 100 17 555 3029
subst 2500 17 100 3030 2506
= 3024 1
* 99 261
+ 3005 3033
+ 755 3034
+ 57 3035
* 3015 100
* 3016 2520
= 1 3038
= 3038 1
+ 5 261
* 3041 1536
+ 17 363
+ 5 114
* 3043 3044
= 3045 1
+ 57 3005
+ 755 3033
+ 3047 3048
* 5 17
+ 3050 3011
* 114 363
+ 1088 3052
+ 3051 3053
= 3054 1
+ 3005 3048
+ 57 3056
+ 3011 3053
+ 3050 3058
+ 3050 1
= 3059 3060
+ 1088 1
+ 3011 3062
+ 3011 1
+ 1088 3064
= 3063 3065
+ 3033 8
+ 3033 1
+ 5 3068
= 3067 3069
all 3070
spec 34 3005 555
spec 3071 755 3072
spec 3066 3033 3073
refl 3057
law 3075
subst 3061 3056 3035 3074 3076
+ 3051 1
+ 3050 3064
= 3078 3079
* 17 99
+ 3081 5
+ 3082 1
+ 3081 8
= 3083 3084
all 3085
spec 23 57 555
spec 3086 3005 3087
spec 3080 3048 3088
subst 3055 3057 3036 3077 3089
* 5 1536
* 261 1536
+ 3091 3092
* 17 3044
* 363 3044
+ 3094 3095
= 3096 1
+ 3047 3092
+ 3051 3095
= 3099 3078
= 3095 1
* 261 1
+ 3102 2993
* 363 5
+ 3104 2999
= 3105 1
+ 755 2993
+ 1088 2999
= 3108 3062
* 363 1
= 3110 846
spec 59 261 555
spec 3111 99 3112
refl 3107
law 3114
subst 3109 2993 3033 3113 3115
+ 1 2999
= 3105 3117
spec 3111 1 3112
refl 3103
law 3120
subst 3118 3102 755 3119 3121
subst 3106 3107 3048 3116 3122
* 363 8
+ 3104 3110
= 3124 3125
* 369 8
* 369 5
* 369 1
+ 3128 3129
= 3127 3130
all 3131
spec 67 261 555
spec 3132 1 3133
spec 3126 99 3134
subst 3101 3103 3048 3123 3135
refl 3098
law 3137
subst 3100 3092 3048 3136 3138
+ 1 3095
= 3096 3140
= 3094 1
+ 52 3005
+ 62 3011
+ 1 3011
= 3144 3145
* 1 17
= 63 3147
spec 59 5 555
spec 3148 1 3149
refl 3143
law 3151
subst 3146 52 57 3150 3152
* 99 8
* 99 1
+ 135 3155
= 3154 3156
all 3157
spec 67 5 555
spec 3158 1 3159
spec 65 99 3160
subst 3142 3143 3047 3153 3161
refl 3093
law 3163
subst 3141 3091 3047 3162 3164
subst 3097 3098 3049 3139 3165
* 3043 1
+ 63 3110
= 3167 3168
* 122 1
+ 3155 52
= 3170 3171
all 3172
spec 73 5 555
spec 3173 261 3174
spec 3169 1536 3175
subst 3046 3093 3049 3166 3176
subst 3046 3049 3036 3090 3177
* 3041 100
* 3043 2520
= 3180 3167
refl 3179
law 3182
subst 3181 100 1536 2525 3183
* 1 2520
= 3038 3185
+ 363 1
+ 1 363
= 3187 3188
spec 15 261 555
spec 3189 5 3190
refl 3037
law 3192
subst 3186 3015 3041 3191 3193
subst 3040 3179 3042 3184 3194
subst 3040 3042 3036 3178 3195
subst 3039 3037 3036 3196 3193
+ 755 3005
+ 57 3198
+ 3033 3199
+ 1088 3011
+ 3050 3201
+ 3052 3202
= 3203 1
+ 3033 3198
+ 57 3205
+ 3052 3201
+ 3050 3207
= 3208 3060
= 3207 1
+ 3033 3005
+ 755 3211
+ 3052 3011
+ 1088 3213
= 3214 3062
+ 3052 1
+ 1 3052
= 3216 3217
spec 15 3033 555
spec 3218 3005 3219
refl 3212
law 3221
subst 3215 3211 3034 3220 3222
+ 3052 3062
+ 1088 3216
= 3224 3225
* 261 369
+ 3227 8
+ 3227 1
+ 5 3229
= 3228 3230
all 3231
spec 34 3033 555
spec 3232 755 3233
spec 3226 3005 3234
subst 3210 3212 3035 3223 3235
refl 3206
law 3237
subst 3209 3205 3035 3236 3238
+ 3052 3060
+ 3050 3216
= 3240 3241
spec 3232 57 3233
spec 3242 3198 3243
subst 3204 3206 3036 3239 3244
* 3015 1
+ 3005 3246
+ 3033 3247
+ 3052 3023
= 3249 3216
= 3023 1
+ 57 755
+ 3005 3252
+ 3050 1088
+ 3011 3254
= 3255 1
+ 3005 755
+ 57 3257
+ 3011 1088
+ 3050 3259
= 3260 3060
= 3064 3145
spec 15 3005 555
spec 3262 755 3263
refl 3258
law 3265
subst 3261 3257 3198 3264 3266
+ 3011 3060
= 3268 3079
spec 3071 57 3072
spec 3269 755 3270
subst 3256 3258 3199 3267 3271
= 3023 3064
= 3022 1
* 3041 1
* 3043 5
= 3276 1
+ 52 3102
+ 62 3104
= 3279 1
+ 57 3102
+ 3050 3104
= 3282 3060
refl 3281
law 3284
subst 3283 3102 755 3119 3285
+ 1 3104
= 3279 3287
refl 3278
law 3289
subst 3288 52 57 3150 3290
subst 3280 3281 3252 3286 3291
spec 3169 1 3175
subst 3277 3278 3252 3292 3293
= 3022 57
refl 3246
law 3296
subst 3295 3015 3041 3191 3297
subst 3274 3275 3252 3294 3298
refl 3247
law 3300
subst 3273 3246 3252 3299 3301
subst 3251 3253 3199 3272 3302
refl 3248
law 3304
subst 3250 3247 3199 3303 3305
+ 1 3023
= 3024 3307
+ 2993 3247
refl 3309
law 3310
subst 3308 2993 3033 3113 3311
subst 3032 3248 3200 3306 3312
subst 3032 3200 3036 3245 3313
subst 3032 3036 3037 3197 3314
subst 3026 100 17 3031 3315
subst 3014 3015 114 3021 3316
mp 3009 3010 3317
intro 3318
mp 3004 555 3319
intro 3320
gen 3321
mp 103 555 3322
intro 3323
dne 3324
mp 2998 555 3325
intro 3326
gen 3327
mp 118 555 3328
intro 3329
dne 3330
intro 3331
intro 3332
gen 3333
gen 3334
gen 3335
gen 3336
mp 145 2992 3337
intro 3338
+ 261 99
+ 3340 1
= 3341 120
imp 3342 76
all 3343
imp 3344 76
+ 363 114
+ 3346 1
= 3347 3340
imp 3348 76
all 3349
imp 3350 76
+ 3340 8
= 3352 120
spec 3349 8 555
+ 3346 18
= 3355 1536
+ 3016 1
= 3355 3357
= 3355 1
+ 99 261
+ 5 3360
+ 1 3361
+ 3015 100
+ 3016 2520
= 1 3364
= 3364 1
+ 3041 1536
+ 3043 3044
= 3368 1
+ 1 3360
+ 5 3370
spec 2855 1 2856
spec 32 3360 3372
+ 261 1536
+ 5 3374
+ 363 3044
+ 17 3376
= 3377 25
= 3376 1
+ 1 3340
+ 5 3346
= 3381 8
spec 3189 99 3190
refl 3380
law 3384
subst 3382 3340 3360 3383 3385
+ 363 8
+ 5 3187
= 3387 3388
+ 369 8
+ 5 1035
= 3390 3391
all 3392
spec 34 261 555
spec 3393 1 3394
spec 3389 99 3395
subst 3379 3380 3370 3386 3396
refl 3375
law 3398
subst 3378 3374 3370 3397 3399
+ 3043 1
+ 17 3187
= 3401 3402
+ 122 1
= 3404 2852
all 3405
spec 23 5 555
spec 3406 261 3407
spec 3403 1536 3408
subst 3369 3375 3371 3400 3409
subst 3369 3371 3362 3373 3410
+ 3041 100
+ 3043 2520
= 3413 3401
refl 3412
law 3415
subst 3414 100 1536 2525 3416
+ 1 2520
= 3364 3418
refl 3363
law 3420
subst 3419 3015 3041 3191 3421
subst 3366 3412 3367 3417 3422
subst 3366 3367 3362 3411 3423
subst 3365 3363 3362 3424 3421
+ 3360 13
+ 114 363
+ 5 17
+ 3427 3428
= 3429 1
+ 1 3041
+ 99 3431
+ 5 3043
+ 114 3433
= 3434 1
+ 99 3041
+ 1 3436
+ 114 3043
+ 5 3438
= 3439 8
+ 114 25
+ 17 115
= 3441 3442
spec 2536 5 2537
spec 3443 261 3444
refl 3437
law 3446
subst 3440 3436 3361 3445 3447
+ 114 8
+ 5 115
= 3449 3450
spec 2536 1 2537
spec 3451 3041 3452
subst 3435 3437 3362 3448 3453
+ 261 13
+ 99 3455
+ 363 3428
+ 114 3457
= 3458 115
= 3457 1
+ 1 3015
+ 5 3016
= 3462 8
refl 3461
law 3464
subst 3463 3015 3041 3191 3465
spec 3389 5 3395
subst 3460 3461 3431 3466 3467
refl 3456
law 3469
subst 3459 3455 3431 3468 3470
+ 3427 1
+ 114 3187
= 3472 3473
+ 3015 1
= 3475 2532
all 3476
spec 23 99 555
spec 3477 261 3478
spec 3474 13 3479
subst 3430 3456 3432 3471 3480
subst 3430 3432 3362 3454 3481
+ 3360 8
+ 3427 18
= 3484 3472
refl 3483
law 3486
subst 3485 8 13 2815 3487
+ 1 18
= 3355 3489
refl 3352
law 3491
subst 3490 3340 3360 3383 3492
subst 3359 3483 3426 3488 3493
subst 3359 3426 3362 3482 3494
subst 3359 3362 3363 3425 3495
subst 3358 100 17 3031 3496
subst 3356 3015 114 3021 3497
mp 3353 3354 3498
intro 3499
mp 3351 555 3500
intro 3501
gen 3502
mp 103 555 3503
intro 3504
dne 3505
mp 3345 555 3506
intro 3507
gen 3508
mp 118 555 3509
intro 3510
dne 3511
intro 3512
intro 3513
gen 3514
gen 3515
gen 3516
gen 3517
mp 132 3339 3518
intro 3519
= 115 17
imp 3521 76
all 3522
imp 3523 76
= 2533 99
imp 3525 76
all 3526
imp 3527 76
= 3449 17
spec 3526 8 555
+ 261 18
= 3531 1
= 3531 13
= 1 114
+ 261 17
= 1 3535
refl 2520
law 3537
subst 3536 2520 99 555 3538
refl 99
law 3540
subst 3534 99 2520 3539 3541
+ 1 3044
+ 2520 1
+ 3535 5
= 1 3545
= 3545 1
+ 3044 1
+ 17 261
+ 3549 5
= 3550 1
+ 5 1535
spec 32 114 3372
+ 17 3015
= 3554 25
= 2533 1540
spec 15 114 555
spec 3556 1 3557
refl 3450
law 3559
subst 3555 115 1535 3558 3560
+ 3549 1
+ 17 2533
= 3562 3563
spec 3406 114 3407
spec 3564 1 3565
subst 3551 3450 3552 3561 3566
subst 3551 3552 3543 3553 3567
= 3545 13
spec 3556 5 3557
refl 3544
law 3571
subst 3569 2520 3044 3570 3572
subst 3547 3548 3543 3568 3573
subst 3546 3544 3543 3574 3572
+ 114 13
+ 261 3428
= 3577 1
+ 5 3535
= 3579 8
refl 3418
law 3581
subst 3580 2520 3044 3570 3582
all 3389
spec 34 114 555
spec 3584 1 3585
spec 2535 5 3586
subst 3578 3418 3543 3583 3587
= 3531 2533
refl 3449
law 3590
subst 3589 8 13 2815 3591
subst 3532 3576 3543 3588 3592
subst 3532 3543 3544 3575 3593
subst 3533 2520 99 3542 3594
subst 3532 100 17 3031 3595
mp 3529 3530 3596
intro 3597
mp 3528 555 3598
intro 3599
gen 3600
mp 103 555 3601
intro 3602
dne 3603
mp 3524 555 3604
intro 3605
gen 3606
mp 103 555 3607
intro 3608
dne 3609
intro 3610
intro 3611
gen 3612
gen 3613
gen 3614
mp 113 3520 3615
intro 3616
= 2551 1
spec 93 0 555
= 2631 1
subst 3620 5 1 555 2801
mp 3618 3619 3621
intro 3622
intro 3623
gen 3624
gen 3625
mp 98 3617 3626
intro 3627
= 2543 163
spec 87 191 555
= 1 6
subst 3631 163 192 2565 2770
subst 2548 192 163 3632 2545
mp 3629 3630 3633
intro 3634
gen 3635
mp 90 3628 3636
intro 3637
spec 82 1 555
spec 3 1 555
mp 3 3639 3640
intro 3641
gen 3642
mp 85 3638 3643
intro 3644
= 2549 1
spec 77 0 555
mp 3646 3647 2555
intro 3648
gen 3649
mp 80 3645 3650
intro 3651
+ 99 17
* 3653 5
= 3654 1
* 1 18
* 5 3653
= 3657 1
+ 3147 57
+ 3005 3050
= 3660 1
+ 63 57
+ 135 3050
+ 135 1
= 3663 3664
spec 59 1 555
spec 58 5 3666
refl 3662
law 3668
subst 3665 57 52 3667 3669
+ 1 3050
= 3660 3671
spec 58 17 3666
refl 3659
law 3674
subst 3672 3147 63 3673 3675
subst 3661 3662 70 3670 3676
* 5 100
+ 3005 52
= 3678 3679
spec 67 1 555
spec 66 17 3681
spec 3680 5 3682
subst 3658 3659 70 3677 3683
* 3653 1
* 1 3653
= 3685 3686
spec 59 18 555
spec 3687 1 3688
subst 3655 3656 70 3684 3689
gen 3690
gen 3691
gen 3692
mp 74 3652 3693
intro 3694
* 17 2781
* 17 163
+ 62 3697
= 3696 3698
imp 65 3699
all 3700
* 5 2549
+ 52 485
= 3702 3703
ind 65
* 17 2551
= 3706 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 3710 3711
* 17 0
= 1 3713
mul0 5
law 3715
refl 485
law 3717
subst 3714 485 0 3716 3718
refl 3709
law 3720
subst 3712 0 485 3719 3721
= 1 3710
add0 52
law 3724
subst 3723 3709 52 3725 3721
subst 3708 3709 3703 3722 3726
= 3706 63
refl 3702
law 3729
subst 3728 2549 1 2555 3730
subst 3707 52 3703 3727 3731
mp 3704 3705 3732
* 99 2795
= 3734 1
* 17 9
s 18
* 99 3737
= 3738 1
+ 61 17
* 99 18
+ 3741 99
= 3742 1
+ 64 17
* 99 17
+ 3745 135
+ 3746 99
= 3747 1
+ 63 17
+ 62 3749
+ 135 99
+ 3745 3751
+ 3745 1
= 3752 3753
* 99 6
= 1 3755
mulS 17 1
law 3757
refl 3697
law 3759
subst 3756 3697 3749 3758 3760
refl 3750
law 3762
subst 3754 3749 3697 3761 3763
+ 3746 1
+ 3745 3664
= 3765 3766
* 114 99
+ 3768 5
+ 3769 1
+ 3768 8
= 3770 3771
all 3772
spec 23 62 555
spec 3773 63 3774
spec 3767 17 3775
subst 3748 3750 3698 3764 3776
= 3742 1536
refl 3740
law 3779
subst 3778 61 64 555 3780
subst 3743 3744 3698 3777 3781
mulS 17 8
law 3783
subst 3739 3740 3698 3782 3784
= 3734 3155
addS 5 1
law 3787
refl 3696
law 3789
subst 3786 2781 9 3788 3790
subst 3735 3736 3698 3785 3791
intro 3792
gen 3793
mp 3701 3733 3794
gen 3795
gen 3796
mp 68 3695 3797
intro 3798
* 5 163
= 3800 2121
imp 58 3801
all 3802
= 577 48
ind 58
= 485 1
* 0 5
= 1 3807
spec 49 1 555
refl 48
law 3810
subst 3808 48 0 3809 3811
subst 3806 0 48 3812 634
mp 3804 3805 3813
* 17 6
= 3815 1
+ 52 5
+ 62 17
= 3818 1
+ 57 5
* 6 17
= 1 3821
spec 55 1 555
spec 54 5 3823
refl 2121
law 3825
subst 3822 2121 3820 3824 3826
= 3818 42
refl 3817
law 3829
subst 3828 52 57 555 3830
subst 3819 3820 2121 3827 3831
mulS 5 1
law 3833
subst 3816 3817 2121 3832 3834
intro 3835
gen 3836
mp 3803 3814 3837
gen 3838
mp 60 3799 3839
intro 3840
* 6 163
+ 3800 163
= 3842 3843
imp 54 3844
all 3845
+ 577 0
= 2262 3847
ind 54
= 2266 1
= 0 1
+ 485 0
= 1 3852
add0 577
law 3854
refl 3847
law 3856
subst 3853 3847 577 3855 3857
= 1 485
refl 577
law 3860
subst 3859 577 0 634 3861
subst 3851 577 3847 3858 3862
subst 3850 0 3847 3863 2270
mp 3848 3849 3864
* 146 6
= 3866 1
* 146 5
+ 3868 146
= 3869 1
+ 53 6
+ 62 5
+ 3872 146
= 3873 1
+ 53 5
s 3875
+ 3872 17
s 3877
= 3878 1
+ 3817 1
s 3880
+ 3818 5
s 3882
= 3883 1
+ 3817 163
+ 3818 6
= 3886 2783
= 1 3815
refl 3800
law 3889
subst 3888 3800 3817 3834 3890
refl 3885
law 3892
subst 3887 3817 3800 3891 3893
= 1 3886
addS 3817 1
law 3896
subst 3895 3885 3881 3897 3893
subst 3884 3885 3843 3894 3898
= 3878 163
+ 3872 1
+ 3711 5
= 3901 3902
+ 3745 5
+ 3904 1
+ 3753 5
= 3905 3906
all 3907
spec 29 52 555
spec 3908 1 3909
spec 3903 5 3910
refl 3876
law 3912
subst 3900 3875 3880 3911 3913
subst 3879 3881 3843 3899 3914
addS 53 5
law 3916
subst 3874 3876 3843 3915 3917
= 3869 2787
subst 3919 51 53 555 2409
subst 3870 3871 3843 3918 3920
mulS 6 1
law 3922
subst 3867 2407 3843 3921 3923
intro 3924
gen 3925
mp 3846 3865 3926
gen 3927
mp 56 3841 3928
intro 3929
* 0 163
= 3931 0
imp 49 3932
all 3933
* 0 0
= 3935 0
ind 49
mul0 0
law 3938
mp 3936 3937 3939
* 0 6
= 3941 1
+ 48 0
+ 3807 0
= 3944 1
add0 48
law 3946
subst 3945 48 0 555 3947
mulS 0 1
law 3949
subst 3942 3943 0 3948 3950
intro 3951
gen 3952
mp 3934 3940 3953
mp 50 3930 3954
intro 3955
= 100 25
imp 3957 1532
= 115 8
= 114 5
imp 3959 3960
all 3961
spec 40 17 555
spec 3962 5 3963
spec 3958 1 3964
= 122 1
= 2898 1
spec 14 5 2544
subst 3967 13 8 3968 555
subst 3966 42 8 3969 2941
mp 36 3965 3970
intro 3971
gen 3972
gen 3973
gen 3974
mp 47 3956 3975
intro 3976
+ 17 163
= 3978 2781
imp 3979 37
imp 38 3980
all 3981
= 2551 2549
imp 3983 91
ind 38
subst 3620 2549 1 2555 555
subst 632 2551 1 3986 2804
intro 3987
mp 3984 3985 3988
= 2893 9
inj 25 8
law 3991
+ 99 6
= 3993 1
subst 3994 2781 9 3788 555
= 1 3993
addS 17 1
law 3997
refl 3978
law 3999
subst 3996 3978 2893 3998 4000
subst 2896 3978 9 3995 4001
mp 3990 3992 4002
mp 36 555 4003
intro 4004
intro 4005
gen 4006
mp 3982 3989 4007
gen 4008
gen 4009
mp 41 3977 4010
intro 4011
+ 99 18
= 4013 1
+ 3653 5
= 4015 1
+ 3428 1
+ 17 99
+ 4018 1
+ 17 100
= 4019 4020
spec 3406 17 3407
spec 4021 1 4022
= 4015 13
spec 2909 5 2910
refl 19
law 4026
subst 4024 18 3428 4025 4027
subst 4016 4017 31 4023 4028
= 1 4015
+ 3653 1
+ 99 25
= 4031 4032
= 3544 3449
all 4034
spec 23 17 555
spec 4035 5 4036
spec 4033 1 4037
subst 4030 19 20 4038 4027
subst 4014 19 31 4029 4039
gen 4040
gen 4041
gen 4042
mp 35 4012 4043
intro 4044
+ 17 13
+ 122 17
= 1 4047
spec 4035 1 4036
spec 3405 5 4049
refl 26
law 4051
subst 4048 26 4046 4050 4052
= 4013 100
refl 20
law 4055
subst 4054 8 13 2815 4056
subst 4014 4046 26 4053 4057
subst 4016 20 26 4058 4038
gen 4059
gen 4060
gen 4061
mp 30 4045 4062
intro 4063
+ 18 163
+ 17 2781
= 4065 4066
imp 21 4067
all 4068
+ 8 0
+ 5 2549
= 4070 4071
ind 21
+ 18 0
= 4074 1
= 18 25
= 1 2551
refl 2549
law 4078
subst 4077 2549 1 2555 4079
refl 8
law 4081
subst 4076 1 2549 4080 4082
add0 8
law 4084
subst 4075 8 4071 4083 4085
mp 4072 4073 4086
+ 3653 6
= 4088 1
s 19
s 4015
= 4091 1
s 20
s 4013
= 4094 1
+ 17 9
+ 99 3737
= 4097 100
= 1 2795
subst 4099 2781 9 3788 2862
refl 4096
law 4101
subst 4098 9 2781 4100 4102
= 1 4097
addS 17 8
law 4105
subst 4104 4096 4093 4106 4102
subst 4095 4096 4066 4103 4107
= 4091 163
refl 4090
law 4110
subst 4109 19 20 555 4111
subst 4092 4093 4066 4108 4112
addS 18 1
law 4114
subst 4089 4090 4066 4113 4115
intro 4116
gen 4117
mp 4069 4087 4118
gen 4119
gen 4120
mp 24 4064 4121
intro 4122
+ 163 5
= 2781 4124
imp 14 4125
all 4126
= 2549 2
ind 14
+ 0 5
= 1 4130
refl 2
law 4132
subst 4131 2 1 3640 4133
subst 3618 1 2 4134 2555
mp 4128 4129 4135
= 3737 1
s 13
+ 6 17
= 1 4139
spec 11 1 555
spec 10 5 4141
refl 4124
law 4143
subst 4140 4124 4138 4142 4144
= 3737 163
refl 9
law 4147
subst 4146 8 13 555 4148
subst 4137 4138 4124 4145 4149
subst 2796 9 4124 4150 3788
intro 4151
gen 4152
mp 4127 4136 4153
gen 4154
mp 16 4123 4155
intro 4156
+ 6 163
s 2781
= 4158 4159
imp 10 4160
all 4161
+ 163 0
= 4163 2550
ind 10
+ 6 0
= 4166 1
subst 2745 1 2549 4080 2770
add0 163
law 4169
subst 4167 163 2550 4168 4170
mp 4164 4165 4171
+ 146 6
= 4173 1
s 7
s 2797
= 4176 1
s 9
s 3737
= 4179 163
refl 4178
law 4181
subst 4180 9 2781 4100 4182
= 4176 163
refl 4175
law 4185
subst 4184 7 9 555 4186
subst 4177 4178 4159 4183 4187
addS 6 1
law 4189
subst 4174 4175 4159 4188 4190
intro 4191
gen 4192
mp 4162 4172 4193
gen 4194
mp 12 4157 4195
intro 4196
+ 0 163
= 4198 163
imp 3 4199
all 4200
+ 0 0
= 4202 0
ind 3
add0 0
law 4205
mp 4203 4204 4206
+ 0 6
= 4208 1
s 2
s 4130
= 4211 163
refl 4210
law 4213
subst 4212 2 1 555 4214
addS 0 1
law 4216
subst 4209 4210 163 4215 4217
intro 4218
gen 4219
mp 4201 4207 4220
mp 4 4197 4221"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n0)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * 0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ n0))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * 0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)))))))) → (n1 = 0)))) :=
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
