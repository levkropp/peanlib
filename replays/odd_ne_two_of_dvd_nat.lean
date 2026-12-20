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
s 1
s 2
v n0
* 3 4
+ 5 2
= 0 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 12 4
= 13 0
imp 14 8
all 15
imp 16 8
= 0 3
imp 18 8
imp 17 19
imp 11 20
all 21
all 22"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
imp 219 196
all 220
= 215 6
imp 222 83
all 223
imp 224 83
all 225
s 111
= 7 227
imp 228 83
all 229
imp 230 83
* 227 1
+ 232 5
= 233 17
imp 234 83
all 235
imp 236 83
imp 237 83
imp 231 238
imp 239 83
imp 240 83
all 241
imp 242 83
all 243
all 244
= 7 111
imp 246 83
all 247
imp 248 83
+ 69 1
= 250 111
imp 251 83
imp 249 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 257 83
all 258
imp 259 83
imp 219 260
all 261
all 262
= 17 0
= 5 0
imp 264 265
= 215 111
imp 267 83
all 268
imp 269 83
= 7 126
imp 271 83
all 272
imp 273 83
* 111 17
+ 275 1
= 276 126
imp 277 83
imp 274 278
imp 279 83
imp 280 83
all 281
imp 282 83
imp 270 283
imp 284 83
imp 266 285
imp 286 83
imp 254 287
all 288
all 289
all 290
all 291
imp 265 190
= 215 17
imp 294 83
all 295
imp 296 83
imp 297 257
imp 298 83
imp 293 299
imp 300 83
imp 301 83
all 302
imp 303 83
all 304
all 305
= 1 111
imp 264 307
* 111 1
+ 309 5
= 310 126
imp 311 83
all 312
imp 313 83
imp 314 83
imp 249 315
imp 316 83
imp 270 317
imp 318 83
imp 308 319
imp 320 83
imp 254 321
all 322
all 323
all 324
all 325
= 1 17
imp 265 327
= 7 17
imp 329 83
all 330
imp 331 83
+ 70 5
= 333 111
imp 334 83
all 335
imp 336 83
imp 337 83
imp 332 338
imp 339 83
imp 297 340
imp 341 83
imp 328 342
imp 343 83
imp 344 83
all 345
imp 346 83
all 347
all 348
imp 172 107
all 350
all 351
s 51
= 353 0
= 1 5
imp 354 355
= 215 353
imp 357 83
all 358
imp 359 83
= 7 353
imp 361 83
all 362
imp 363 83
* 353 1
+ 365 5
= 366 17
imp 367 83
all 368
imp 369 83
imp 370 83
imp 364 371
imp 372 83
imp 360 373
imp 374 83
imp 356 375
imp 376 83
= 1 51
imp 191 378
imp 377 379
all 380
all 381
+ 1 1
= 5 383
imp 384 83
all 385
imp 386 83
= 365 5
imp 388 83
all 389
imp 390 83
imp 387 391
imp 391 387
imp 393 83
imp 392 394
imp 395 83
all 396
= 8 0
imp 398 83
all 399
imp 400 83
imp 401 190
all 402
= 309 17
imp 404 83
all 405
imp 406 83
= 309 18
imp 408 83
all 409
imp 410 83
= 309 5
imp 412 83
all 413
imp 414 83
imp 411 415
imp 407 416
all 417
all 418
all 419
imp 411 407
imp 415 421
all 422
all 423
all 424
+ 17 147
+ 0 309
= 426 427
imp 428 83
all 429
imp 430 83
imp 431 83
all 432
imp 433 83
= 70 5
imp 435 83
all 436
imp 437 83
imp 434 438
all 439
all 440
* 126 5
+ 111 442
* 126 1
+ 17 444
= 443 445
imp 446 83
all 447
imp 448 83
imp 449 83
all 450
imp 451 83
+ 17 442
+ 111 444
= 453 454
imp 455 83
all 456
imp 457 83
imp 458 83
all 459
imp 460 83
imp 452 461
all 462
all 463
all 464
imp 199 332
all 466
all 467
s 126
+ 469 1
v n5
s 471
= 470 472
imp 473 83
all 474
imp 475 83
* 469 5
+ 477 111
= 478 471
* 469 1
+ 480 17
= 481 471
imp 482 203
imp 479 483
imp 476 484
all 485
all 486
all 487
all 488
all 489
all 490
+ 227 1
= 492 471
imp 493 83
all 494
imp 495 83
* 126 111
+ 497 17
= 498 471
imp 499 83
imp 496 500
imp 501 83
= 7 471
imp 503 83
all 504
imp 505 83
+ 442 1
= 507 471
imp 508 83
imp 506 509
imp 510 83
= 111 5
= 17 1
imp 513 83
imp 512 514
imp 515 83
imp 511 516
imp 502 517
all 518
all 519
all 520
all 521
all 522
all 523
imp 321 254
imp 287 525
imp 270 526
all 527
all 528
all 529
all 530
imp 321 251
imp 287 532
all 533
all 534
all 535
all 536
+ 126 309
= 426 538
imp 539 83
all 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 344 545
all 546
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 219 553
all 554
all 555
imp 191 107
imp 438 557
all 558
all 559
+ 17 126
* 471 5
+ 561 562
+ 17 111
* 471 1
+ 564 565
= 563 566
imp 567 83
all 568
imp 569 83
imp 570 83
all 571
imp 572 83
+ 126 562
+ 111 565
= 574 575
imp 576 83
all 577
imp 578 83
imp 579 83
all 580
imp 581 83
imp 573 582
all 583
all 584
all 585
all 586
imp 582 573
all 588
all 589
all 590
all 591
imp 438 434
all 593
all 594
+ 111 17
+ 596 444
= 443 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 415
imp 415 604
imp 606 83
imp 605 607
imp 608 83
all 609
all 610
all 611
+ 564 1
= 613 5
imp 614 83
all 615
imp 616 83
imp 185 617
imp 452 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 452 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 249 103
imp 636 637
imp 452 638
all 639
all 640
all 641
+ 111 562
+ 17 565
= 643 644
imp 645 83
all 646
imp 647 83
imp 648 83
all 649
imp 650 83
= 574 644
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
imp 651 658
imp 582 659
all 660
all 661
all 662
all 663
+ 17 309
= 426 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 215 471
imp 695 83
all 696
imp 697 83
= 168 471
imp 699 83
all 700
imp 701 83
+ 565 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 327
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 506 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 471 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 264 693
+ 309 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 270 760
imp 761 83
imp 752 762
imp 763 83
imp 321 103
imp 764 765
all 766
all 767
all 768
all 769
= 333 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 332 775
imp 776 83
imp 297 777
imp 778 83
imp 293 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 344 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 265 307
= 333 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 332 812
imp 813 83
imp 297 814
imp 815 83
imp 807 816
imp 817 83
imp 818 327
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 377 190
all 826
imp 387 827
imp 827 387
imp 829 83
imp 828 830
imp 831 83
all 832
imp 387 83
imp 377 378
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 353 5
+ 843 51
= 365 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 383
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 365 51
= 5 858
imp 859 83
all 860
imp 861 83
imp 834 862
imp 862 834
imp 864 83
imp 863 865
imp 866 83
all 867
imp 391 83
imp 862 869
all 870
hyp
spec 870 1 872
mp 862 873 872
= 59 17
imp 875 83
all 876
imp 877 83
subst 878 5 353 872 872
mp 391 874 879
intro 880
intro 881
intro 882
gen 883
gen 884
intro 885
spec 867 1 872
mp 864 872 872
intro 888
intro 889
mp 866 887 890
intro 891
dne 892
mp 862 893 872
spec 396 1 872
mp 393 872 872
intro 896
intro 897
mp 395 895 898
intro 899
dne 900
mp 391 901 872
mp 387 894 902
intro 903
intro 904
gen 905
mp 871 886 906
intro 907
imp 354 190
+ 843 1
= 910 17
imp 911 83
imp 364 912
imp 913 83
imp 914 83
all 915
imp 916 83
imp 360 917
imp 918 83
imp 909 919
imp 920 83
imp 921 83
all 922
spec 305 1 872
spec 304 353 924
= 17 858
imp 926 83
all 927
imp 928 83
imp 354 327
= 366 111
imp 931 83
all 932
imp 933 83
imp 934 83
imp 364 935
imp 936 83
imp 360 937
imp 938 83
imp 930 939
imp 940 83
imp 941 83
all 942
imp 818 83
all 944
imp 945 83
spec 348 5 872
spec 946 353 947
= 111 858
imp 949 83
all 950
imp 951 83
= 17 844
spec 950 5 872
* 353 17
+ 955 51
= 1 956
= 956 1
imp 354 265
+ 955 1
= 960 111
imp 961 83
imp 364 962
imp 963 83
imp 964 83
all 965
imp 966 83
imp 360 967
imp 968 83
imp 959 969
imp 970 83
imp 354 264
* 353 111
+ 973 1
= 974 126
imp 975 83
imp 364 976
imp 977 83
imp 978 83
all 979
imp 980 83
imp 360 981
imp 982 83
imp 972 983
imp 984 83
imp 354 307
= 366 126
imp 987 83
all 988
imp 989 83
imp 990 83
imp 364 991
imp 992 83
imp 360 993
imp 994 83
imp 986 995
imp 996 83
imp 997 961
imp 985 998
= 960 471
imp 1000 83
imp 364 1001
imp 1002 83
imp 1003 83
all 1004
imp 1005 83
imp 360 1006
imp 1007 83
imp 959 1008
imp 1009 83
= 1 126
imp 354 1011
= 366 471
imp 1013 83
all 1014
imp 1015 83
imp 1016 83
imp 364 1017
imp 1018 83
imp 360 1019
imp 1020 83
imp 1012 1021
imp 1022 83
= 910 126
imp 1023 1024
imp 1010 1025
all 1026
= 276 728
imp 1028 83
imp 274 1029
imp 1030 83
imp 1031 83
all 1032
imp 1033 83
imp 270 1034
imp 1035 83
imp 266 1036
imp 1037 83
= 1 471
imp 264 1039
= 310 728
imp 1041 83
all 1042
imp 1043 83
imp 1044 83
imp 249 1045
imp 1046 83
imp 270 1047
imp 1048 83
imp 1040 1049
imp 1050 83
= 250 471
imp 1051 1052
imp 1038 1053
all 1054
all 1055
spec 536 17 872
spec 1056 353 1057
spec 1027 5 1058
spec 999 1 1059
mp 971 1060 872
mp 941 1061 872
= 956 960
imp 997 378
= 111 383
imp 1065 83
all 1066
imp 1067 83
imp 1068 83
all 1064
imp 1069 1070
imp 1070 1069
imp 1072 83
imp 1071 1073
spec 841 17 872
mp 1071 872 872
intro 1076
intro 1077
mp 1074 1075 1078
intro 1079
dne 1080
mp 1069 1081 872
spec 1064 1 1082
mp 941 1083 872
refl 1
law 1085
subst 355 1 51 1084 1086
refl 844
law 1088
subst 1063 51 1 1087 1089
subst 958 910 17 1062 1090
subst 957 844 17 1091 1089
mp 953 954 1092
intro 1093
mp 952 872 1094
intro 1095
gen 1096
mp 943 948 1097
intro 1098
dne 1099
mp 929 872 1100
intro 1101
gen 1102
mp 923 925 1103
intro 1104
dne 1105
intro 1106
mp 863 872 1107
= 17 383
imp 1109 83
all 1110
imp 1111 83
imp 1112 83
refl 5
law 1114
subst 327 5 858 872 1115
spec 856 1 872
subst 834 858 5 1116 1117
mp 1113 872 1118
intro 1119
gen 1120
mp 861 872 1121
intro 1122
dne 1123
intro 1124
mp 864 1108 1125
intro 1126
gen 1127
mp 868 908 1128
intro 1129
spec 850 1 872
imp 855 849
imp 849 855
imp 1133 83
imp 1132 1134
spec 396 858 872
mp 1132 872 872
intro 1137
intro 1138
mp 1135 1136 1139
intro 1140
dne 1141
mp 855 1142 872
mp 849 1131 1143
intro 1144
gen 1145
mp 857 1130 1146
intro 1147
= 365 956
imp 1149 83
spec 847 5 872
spec 1150 1 1151
mp 845 1152 872
mp 83 872 1153
intro 1154
gen 1155
mp 847 872 1156
intro 1157
dne 1158
intro 1159
gen 1160
mp 851 1148 1161
intro 1162
imp 203 83
s 956
+ 1165 1
= 1166 956
imp 1167 83
all 1168
imp 1169 83
spec 180 844 872
+ 956 1
= 1172 956
imp 1173 83
all 1174
imp 1175 83
+ 973 51
s 1177
+ 1178 1
= 1179 1177
imp 1180 83
all 1181
imp 1182 83
+ 1177 1
= 1184 5
imp 1185 83
all 1186
imp 1187 83
= 1179 5
imp 1189 83
all 1190
imp 1191 83
imp 1188 1192
imp 1183 1193
* 353 126
+ 1195 51
s 1196
+ 1197 1
= 1198 17
imp 1199 83
all 1200
imp 1201 83
= 1198 5
imp 1203 83
all 1204
imp 1205 83
imp 107 1206
imp 1202 1207
all 1208
s 844
spec 124 1210 872
spec 1209 844 1211
spec 1194 844 1212
* 353 167
+ 1214 1
= 1215 956
imp 1216 83
all 1217
imp 1218 83
= 1166 1214
imp 1220 83
all 1221
imp 1222 83
* 353 227
= 1179 1224
imp 1225 83
all 1226
imp 1227 83
+ 1224 1
= 1229 5
imp 1230 83
all 1231
imp 1232 83
imp 1233 1192
imp 1228 1234
* 353 6
spec 1209 1236 1211
spec 1235 844 1237
= 1210 1236
= 1165 1
imp 1240 1192
spec 109 1210 872
spec 1241 1236 1242
+ 5 5
+ 51 1244
+ 51 1245
= 1 1214
= 1214 1
+ 51 51
+ 51 5
* 1249 1250
+ 51 17
* 1249 1252
= 1253 1
+ 1250 1250
+ 1252 1252
= 1256 1
+ 5 1250
+ 51 1258
+ 17 1252
+ 51 1260
= 1261 215
+ 17 215
+ 51 25
= 1263 1264
+ 111 8
+ 5 112
= 1266 1267
all 1268
spec 34 5 872
spec 1269 51 1270
spec 1265 5 1271
refl 1259
law 1273
subst 1262 1258 1245 1272 1274
+ 1252 1
= 1276 1264
+ 1250 1
+ 51 8
= 1278 1279
all 1280
spec 23 51 872
spec 1281 5 1282
spec 1277 1250 1283
subst 1257 1259 1246 1275 1284
* 51 1250
+ 1286 1286
* 51 1252
+ 1288 1288
= 1289 1
+ 1250 1286
+ 1252 1288
= 1292 1276
= 1288 1
* 51 51
* 51 5
+ 1295 1296
* 51 17
+ 1295 1298
= 1299 1
+ 51 1296
+ 51 1298
= 1302 215
spec 56 5 872
refl 1301
law 1305
subst 1303 1296 5 1304 1306
+ 1 1298
= 1299 1308
spec 56 51 872
refl 1297
law 1311
subst 1309 1295 51 1310 1312
subst 1300 1301 1250 1307 1313
* 51 215
+ 1295 55
= 1315 1316
* 51 8
+ 1296 55
= 1318 1319
all 1320
spec 74 51 872
spec 1321 51 1322
spec 1317 5 1323
subst 1294 1297 1250 1314 1324
refl 1291
law 1326
subst 1293 1286 1250 1325 1327
+ 1 1288
= 1289 1329
refl 1287
law 1331
subst 1330 1286 1250 1325 1332
subst 1290 1291 1255 1328 1333
* 1249 1
+ 55 55
= 1335 1336
* 1250 1
+ 55 59
= 1338 1339
all 1340
spec 80 51 872
spec 1341 51 1342
spec 1337 1250 1343
subst 1254 1287 1255 1334 1344
subst 1254 1255 1246 1285 1345
* 1249 6
* 1249 167
= 1348 1335
= 167 1
+ 5 51
= 25 42
spec 15 5 872
spec 1352 51 1353
+ 17 51
= 1 1355
= 1355 1
+ 5 0
s 1358
+ 17 0
s 1360
= 1361 192
add0 5
law 1363
refl 1359
law 1365
subst 1362 1358 5 1364 1366
addS 5 0
law 1368
subst 1357 1359 6 1367 1369
refl 1351
law 1371
subst 1356 1351 6 1370 1372
subst 1350 1351 1250 1354 1373
refl 1347
law 1375
subst 1349 6 1250 1374 1376
* 1 167
= 1214 1378
= 1 1249
= 1249 1
+ 51 0
s 1382
= 1383 192
add0 51
law 1385
refl 1383
law 1387
subst 1384 1382 51 1386 1388
addS 51 0
law 1390
subst 1381 1383 353 1389 1391
refl 1249
law 1393
subst 1380 1249 353 1392 1394
refl 1236
law 1396
subst 1379 353 1249 1395 1397
subst 1248 1347 1251 1377 1398
subst 1248 1251 1246 1346 1399
subst 1247 1236 1246 1400 1397
+ 1245 51
+ 17 17
+ 51 1403
+ 1404 51
= 1405 1
+ 1244 51
+ 51 1407
+ 1403 51
+ 51 1409
= 1410 215
= 1409 1
+ 5 1351
+ 17 1355
= 1414 25
refl 1413
law 1416
subst 1415 1351 1250 1354 1417
+ 1403 1
+ 17 25
= 1419 1420
= 158 1266
all 1422
spec 23 5 872
spec 1423 5 1424
spec 1421 51 1425
subst 1412 1413 1258 1418 1426
subst 1412 1258 1245 1272 1427
refl 1408
law 1429
subst 1411 1407 1245 1428 1430
+ 1404 1
+ 51 1419
= 1432 1433
spec 1281 1244 1282
spec 1434 51 1435
subst 1406 1408 1246 1431 1436
s 1245
= 1 1405
+ 1245 0
s 1440
+ 1404 0
s 1442
= 1443 192
add0 1245
law 1445
refl 1441
law 1447
subst 1444 1440 1245 1446 1448
addS 1245 0
law 1450
subst 1406 1441 1438 1449 1451
refl 1402
law 1453
subst 1439 1402 1438 1452 1454
= 1165 192
+ 1 51
= 956 1457
= 955 1
* 1249 5
* 1249 17
= 1461 1
+ 1296 1296
+ 1298 1298
= 1464 1
+ 5 1296
+ 17 1298
= 1467 25
refl 1466
law 1469
subst 1468 1296 5 1304 1470
= 1464 1308
refl 1463
law 1473
subst 1472 1296 5 1304 1474
subst 1465 1466 1244 1471 1475
spec 1337 5 1343
subst 1462 1463 1244 1476 1477
* 1 17
= 955 1479
refl 843
law 1481
subst 1480 353 1249 1395 1482
subst 1459 1460 1244 1478 1483
subst 1458 843 1244 1484 1089
subst 958 1407 1245 1428 1485
refl 1210
law 1487
subst 1456 844 1245 1486 1488
subst 1240 1438 1402 1455 1489
subst 1240 1402 1246 1437 1490
subst 1240 1246 1236 1401 1491
mp 1239 1243 1492
mp 1223 1238 1493
= 910 956
imp 1495 83
all 1496
imp 1497 83
= 1215 843
imp 1499 83
all 1500
imp 1501 83
= 1229 955
imp 1503 83
all 1504
imp 1505 83
= 960 5
imp 1507 83
all 1508
imp 1509 83
imp 1510 1233
imp 1506 1511
* 353 469
+ 1513 1
= 1514 17
imp 1515 83
all 1516
imp 1517 83
= 1514 5
imp 1519 83
all 1520
imp 1521 83
imp 107 1522
imp 1518 1523
all 1524
spec 124 1236 872
spec 1525 365 1526
spec 1512 844 1527
+ 353 1
= 1529 353
imp 1530 83
all 1531
imp 1532 83
= 492 5
imp 1534 83
all 1535
imp 1536 83
= 1229 843
imp 1538 83
all 1539
imp 1540 83
imp 1537 1541
imp 1533 1542
= 960 843
imp 1544 83
all 1545
imp 1546 83
imp 107 1547
imp 1533 1548
all 1549
= 1529 111
imp 1551 83
all 1552
imp 1553 83
= 960 147
imp 1555 83
all 1556
imp 1557 83
imp 107 1558
imp 1554 1559
all 1560
all 1561
spec 156 353 872
spec 1562 353 1563
spec 1550 6 1564
spec 1543 1 1565
spec 91 353 872
mp 1533 1566 1567
spec 467 1 872
spec 466 5 1569
mp 1164 1570 872
mp 185 1568 1571
mp 1502 1528 1572
= 843 1
imp 1574 1510
spec 109 365 872
spec 1575 844 1576
mp 845 1577 872
mp 1498 1573 1578
mp 1219 1494 1579
mp 1170 1213 1580
spec 91 844 872
mp 1176 1581 1582
mp 1170 1171 1583
mp 83 872 1584
intro 1585
s 955
+ 1587 1
= 1588 955
imp 1589 83
all 1590
imp 1591 83
spec 180 843 872
= 960 955
imp 1594 83
all 1595
imp 1596 83
s 973
+ 1598 1
= 1599 973
imp 1600 83
all 1601
imp 1602 83
= 974 5
imp 1604 83
all 1605
imp 1606 83
= 1599 5
imp 1608 83
all 1609
imp 1610 83
imp 1607 1611
imp 1603 1612
s 1195
+ 1614 1
= 1615 17
imp 1616 83
all 1617
imp 1618 83
= 1615 5
imp 1620 83
all 1621
imp 1622 83
imp 107 1623
imp 1619 1624
all 1625
s 843
spec 124 1627 872
spec 1626 843 1628
spec 1613 843 1629
= 910 955
imp 1631 83
all 1632
imp 1633 83
= 1588 843
imp 1635 83
all 1636
imp 1637 83
= 1599 955
imp 1639 83
all 1640
imp 1641 83
imp 1510 1611
imp 1642 1643
spec 1626 365 1628
spec 1644 843 1645
= 1627 365
= 1587 1
imp 1648 1611
spec 109 1627 872
spec 1649 365 1650
= 1 843
refl 365
law 1653
subst 1652 365 844 872 1654
subst 957 844 1245 1486 1089
s 1244
= 1 1409
+ 1244 0
s 1659
+ 1403 0
s 1661
= 1662 192
add0 1244
law 1664
refl 1660
law 1666
subst 1663 1659 1244 1665 1667
addS 1244 0
law 1669
subst 1412 1660 1657 1668 1670
refl 1407
law 1672
subst 1658 1407 1657 1671 1673
= 1587 192
refl 1627
law 1676
subst 1675 843 1244 1484 1677
subst 1648 1657 1407 1674 1678
subst 1648 1407 1245 1428 1679
subst 1648 1245 844 1656 1680
subst 1648 844 365 1655 1681
mp 1647 1651 1682
mp 1638 1646 1683
spec 1550 1 1564
spec 1549 5 1685
mp 1533 1686 1567
mp 203 1687 872
mp 1634 1684 1688
mp 1592 1630 1689
spec 91 843 872
mp 1597 1690 1691
mp 1592 1593 1692
mp 83 872 1693
intro 1694
mp 1164 1586 1695
intro 1696
dne 1697
intro 1698
gen 1699
gen 1700
mp 848 1163 1701
intro 1702
imp 941 379
spec 381 5 872
spec 1704 1 1705
mp 377 1706 872
= 365 17
imp 1708 83
all 1709
imp 1710 83
imp 1112 1711
imp 1711 1112
imp 1713 83
imp 1712 1714
spec 396 5 872
mp 1713 872 872
intro 1717
intro 1718
mp 1715 1716 1719
intro 1720
dne 1721
imp 190 1711
imp 1711 190
imp 1724 83
imp 1723 1725
= 365 111
imp 1727 83
all 1728
imp 1729 83
imp 190 1730
imp 1730 190
imp 1732 83
imp 1731 1733
imp 1734 83
imp 941 1735
= 70 126
imp 1737 83
all 1738
imp 1739 83
imp 190 1740
imp 1740 190
imp 1742 83
imp 1741 1743
imp 1744 83
imp 818 1745
all 1746
spec 796 5 872
spec 1747 353 1748
spec 1736 1 1749
mp 377 1750 872
mp 1723 872 872
intro 1752
intro 1753
mp 1726 1751 1754
intro 1755
dne 1756
mp 190 1757 872
mp 1711 1722 1758
mp 1112 872 1759
intro 1760
mp 191 1707 1761
intro 1762
gen 1763
intro 1764
mp 837 872 1765
imp 377 83
all 1767
spec 348 1 872
spec 347 353 1769
= 0 51
= 215 51
imp 1772 83
all 1773
imp 1774 83
= 0 1
imp 1776 83
imp 219 1777
spec 188 0 872
spec 1778 51 1779
spec 225 0 872
mp 1775 1780 1781
imp 941 378
spec 1783 1 872
mp 377 1784 872
imp 941 190
all 1786
imp 1112 1787
imp 1787 1112
imp 1789 83
imp 1788 1790
spec 832 5 872
mp 1788 872 872
intro 1793
intro 1794
mp 1791 1792 1795
intro 1796
dne 1797
mp 1112 1798 872
spec 1786 1 1799
mp 377 1800 872
subst 355 1 0 1801 1086
subst 1776 1 51 1785 1802
mp 1771 1782 1803
mp 83 872 1804
intro 1805
gen 1806
mp 1768 1770 1807
intro 1808
dne 1809
intro 1810
intro 1811
mp 838 1766 1812
intro 1813
gen 1814
mp 842 1703 1815
intro 1816
+ 17 843
+ 0 365
= 1818 1819
imp 1820 83
all 1821
imp 1822 83
imp 1823 83
all 1824
imp 1825 83
+ 111 69
+ 0 70
= 1827 1828
imp 1829 83
all 1830
imp 1831 83
imp 1832 83
all 1833
imp 1834 83
imp 344 190
all 1836
imp 219 1837
imp 1835 1838
spec 824 1 872
spec 823 0 1840
spec 1839 353 1841
imp 391 1826
spec 594 353 872
spec 1843 1 1844
mp 392 872 872
intro 1846
intro 1847
mp 395 895 1848
intro 1849
dne 1850
mp 387 1851 872
mp 391 1845 1852
mp 1826 1842 1853
= 1249 353
spec 358 51 872
= 1 353
refl 353
law 1858
subst 1857 353 1249 1395 1859
mp 1855 1856 1860
intro 1861
mp 360 1854 1862
intro 1863
mp 828 872 1864
imp 1826 391
spec 440 353 872
spec 1866 1 1867
+ 111 843
= 1869 1819
imp 1870 83
all 1871
imp 1872 83
imp 1873 83
all 1874
imp 1875 83
+ 126 843
+ 17 365
= 1877 1878
imp 1879 83
all 1880
imp 1881 83
imp 1882 83
all 1883
imp 1884 83
spec 1786 1 872
mp 377 1886 872
+ 111 365
= 1818 1888
imp 1889 83
all 1890
imp 1891 83
imp 1892 83
all 1893
imp 1894 83
= 1869 1878
imp 1896 83
all 1897
imp 1898 83
imp 1899 83
all 1900
imp 1901 83
imp 1902 1895
all 1903
spec 464 353 872
spec 1904 1 1905
spec 1903 5 1906
+ 126 365
= 1818 1908
imp 1909 83
all 1910
imp 1911 83
imp 1912 83
all 1913
imp 1914 83
imp 941 1915
+ 471 309
= 426 1917
imp 1918 83
all 1919
imp 1920 83
imp 1921 83
all 1922
imp 1923 83
imp 818 1924
all 1925
spec 548 5 872
spec 1926 353 1927
spec 1916 1 1928
mp 377 1929 872
mp 1895 1907 1930
subst 1885 1 0 1887 1931
mp 1876 872 1932
intro 1933
gen 1934
mp 1768 1770 1935
intro 1936
dne 1937
mp 1826 1868 1938
mp 391 901 1939
intro 1940
mp 829 1865 1941
intro 1942
gen 1943
mp 833 1817 1944
intro 1945
= 492 17
imp 1947 83
all 1948
imp 1949 83
= 168 126
imp 1951 83
all 1952
imp 1953 83
imp 274 103
imp 1954 1955
imp 651 1956
all 1957
spec 641 5 872
spec 1958 1 1959
spec 639 17 1960
+ 471 147
= 1962 538
imp 1963 83
all 1964
imp 1965 83
imp 1966 83
all 1967
imp 1968 83
+ 728 444
= 443 1970
imp 1971 83
all 1972
imp 1973 83
imp 1974 83
all 1975
imp 1976 83
+ 728 442
= 1978 445
imp 1979 83
all 1980
imp 1981 83
imp 1982 83
all 1983
imp 1984 83
imp 1985 452
imp 1977 1986
+ 126 729
+ 111 731
= 1988 1989
imp 1990 83
all 1991
imp 1992 83
imp 1993 83
all 1994
imp 1995 83
+ 111 729
+ 17 731
= 1997 1998
imp 1999 83
all 2000
imp 2001 83
imp 2002 83
all 2003
imp 2004 83
= 1988 1998
imp 2006 83
all 2007
imp 2008 83
imp 2009 83
all 2010
imp 2011 83
imp 2005 2012
imp 1996 2013
all 2014
all 2015
spec 663 5 872
spec 2016 1 2017
spec 661 111 2018
spec 1987 17 2019
imp 264 1011
= 310 471
imp 2022 83
all 2023
imp 2024 83
imp 2025 83
imp 249 2026
imp 2027 83
imp 270 2028
imp 2029 83
imp 2021 2030
imp 2031 83
= 453 1970
imp 2033 83
all 2034
imp 2035 83
imp 2036 83
all 2037
imp 2038 83
imp 2032 2039
imp 265 1039
= 333 728
imp 2042 83
all 2043
imp 2044 83
imp 2045 83
imp 332 2046
imp 2047 83
imp 297 2048
imp 2049 83
imp 2041 2050
imp 2051 83
v n7
+ 2053 309
= 426 2054
imp 2055 83
all 2056
imp 2057 83
imp 2058 83
all 2059
imp 2060 83
imp 2052 2061
all 2062
spec 548 111 872
spec 2063 5 2064
spec 2040 1 2065
mp 818 2066 872
mp 1924 2020 2067
mp 1969 2068 872
mp 545 1961 2069
mp 815 872 872
intro 2071
intro 2072
mp 817 872 2073
intro 2074
dne 2075
= 215 227
imp 2077 83
all 2078
imp 2079 83
= 215 469
imp 2081 83
all 2082
imp 2083 83
= 470 5
imp 2085 83
all 2086
imp 2087 83
imp 2088 219
imp 2084 2089
imp 107 219
imp 297 2091
all 2092
spec 124 51 872
spec 2093 167 2094
spec 2090 5 2095
= 2 111
imp 2097 83
all 2098
imp 2099 83
imp 96 225
spec 174 0 872
spec 2101 17 2102
spec 96 17 872
mp 2100 2103 2104
mp 2080 2096 2105
mp 1950 2106 872
mp 297 2076 2107
mp 332 872 872
intro 2109
intro 2110
mp 813 2108 2111
intro 2112
dne 2113
mp 332 2070 2114
mp 1950 2115 872
intro 2116
gen 2117
intro 2118
intro 2119
gen 2120
gen 2121
gen 2122
mp 825 1946 2123
intro 2124
+ 126 147
= 2126 427
imp 2127 83
all 2128
imp 2129 83
imp 2130 83
all 2131
imp 2132 83
+ 0 444
= 453 2134
imp 2135 83
all 2136
imp 2137 83
imp 2138 83
all 2139
imp 2140 83
imp 2141 415
spec 440 5 872
spec 2142 17 2143
+ 471 442
= 2145 445
imp 2146 83
all 2147
imp 2148 83
imp 2149 83
all 2150
imp 2151 83
+ 17 562
= 2153 575
imp 2154 83
all 2155
imp 2156 83
imp 2157 83
all 2158
imp 2159 83
imp 651 2160
all 2161
spec 464 5 872
spec 2162 1 2163
spec 462 17 2164
+ 471 444
= 453 2166
imp 2167 83
all 2168
imp 2169 83
imp 2170 83
all 2171
imp 2172 83
imp 321 2173
imp 265 1011
= 333 471
imp 2176 83
all 2177
imp 2178 83
imp 2179 83
imp 332 2180
imp 2181 83
imp 297 2182
imp 2183 83
imp 2175 2184
imp 2185 83
+ 728 309
= 426 2187
imp 2188 83
all 2189
imp 2190 83
imp 2191 83
all 2192
imp 2193 83
imp 2186 2194
all 2195
spec 548 17 872
spec 2196 5 2197
spec 2174 1 2198
mp 344 2199 872
mp 545 2165 2200
subst 2152 1 0 872 2201
mp 2133 2144 2202
intro 2203
mp 789 872 2204
imp 264 190
= 310 0
imp 2207 83
all 2208
imp 2209 83
imp 2210 83
imp 249 2211
imp 2212 83
imp 270 2213
imp 2214 83
imp 2206 2215
imp 2216 83
imp 2217 83
all 2218
imp 781 83
all 2220
imp 2221 83
spec 348 0 872
spec 2222 5 2223
= 111 0
imp 2225 190
= 215 126
imp 2227 83
all 2228
imp 2229 83
+ 444 5
= 2231 0
imp 2232 83
all 2233
imp 2234 83
imp 2235 83
imp 274 2236
imp 2237 83
imp 2230 2238
imp 2239 83
imp 2226 2240
imp 2241 83
imp 2242 190
spec 783 17 872
spec 2243 1 2244
mp 2217 2245 872
= 2145 2134
imp 2247 83
all 2248
imp 2249 83
imp 2250 83
all 2251
imp 2252 83
imp 2253 103
imp 103 2253
imp 2255 83
imp 2254 2256
= 17 126
imp 2225 2258
= 492 126
imp 2260 83
all 2261
imp 2262 83
+ 444 111
= 2264 471
imp 2265 83
all 2266
imp 2267 83
imp 2268 83
imp 2263 2269
imp 2270 83
imp 2230 2271
imp 2272 83
imp 2259 2273
imp 2274 83
+ 728 562
+ 0 565
= 2276 2277
imp 2278 83
all 2279
imp 2280 83
imp 2281 83
all 2282
imp 2283 83
imp 2284 513
imp 513 2284
imp 2286 83
imp 2285 2287
imp 2288 83
imp 2242 2289
imp 2275 2290
= 5 471
imp 692 2292
= 703 728
imp 2294 83
all 2295
imp 2296 83
imp 2297 83
imp 702 2298
imp 2299 83
imp 698 2300
imp 2301 83
imp 2293 2302
imp 2303 83
imp 692 190
= 716 0
imp 2306 83
all 2307
imp 2308 83
imp 2309 83
imp 506 2310
imp 2311 83
imp 698 2312
imp 2313 83
imp 2305 2314
imp 2315 83
+ 2053 729
+ 0 731
= 2317 2318
imp 2319 83
all 2320
imp 2321 83
imp 2322 83
all 2323
imp 2324 83
imp 2325 103
imp 103 2325
imp 2327 83
imp 2326 2328
imp 2329 83
imp 2316 2330
imp 2304 2331
all 2332
= 471 0
= 5 728
imp 2334 2335
= 215 728
imp 2337 83
all 2338
imp 2339 83
= 168 728
imp 2341 83
all 2342
imp 2343 83
+ 731 17
= 2345 2053
imp 2346 83
all 2347
imp 2348 83
imp 2349 83
imp 2344 2350
imp 2351 83
imp 2340 2352
imp 2353 83
imp 2336 2354
imp 2355 83
imp 2334 327
= 7 728
imp 2358 83
all 2359
imp 2360 83
+ 731 5
= 2362 111
imp 2363 83
all 2364
imp 2365 83
imp 2366 83
imp 2361 2367
imp 2368 83
imp 2340 2369
imp 2370 83
imp 2357 2371
imp 2372 83
v n8
* 2053 5
+ 2374 2375
* 2053 1
+ 126 2377
= 2376 2378
imp 2379 83
all 2380
imp 2381 83
imp 2382 83
all 2383
imp 2384 83
imp 2385 103
imp 103 2385
imp 2387 83
imp 2386 2388
imp 2389 83
imp 2373 2390
imp 2356 2391
all 2392
all 2393
= 728 0
imp 2395 693
= 215 2053
imp 2397 83
all 2398
imp 2399 83
= 168 2053
imp 2401 83
all 2402
imp 2403 83
+ 2377 17
= 2405 126
imp 2406 83
all 2407
imp 2408 83
imp 2409 83
imp 2404 2410
imp 2411 83
imp 2400 2412
imp 2413 83
imp 2396 2414
imp 2415 83
imp 2395 327
= 7 2053
imp 2418 83
all 2419
imp 2420 83
+ 2377 5
= 2422 111
imp 2423 83
all 2424
imp 2425 83
imp 2426 83
imp 2421 2427
imp 2428 83
imp 2400 2429
imp 2430 83
imp 2417 2431
imp 2432 83
* 2374 5
+ 471 2434
* 2374 1
+ 126 2436
= 2435 2437
imp 2438 83
all 2439
imp 2440 83
imp 2441 83
all 2442
imp 2443 83
imp 2444 103
imp 103 2444
imp 2446 83
imp 2445 2447
imp 2448 83
imp 2433 2449
imp 2416 2450
all 2451
all 2452
all 2453
spec 750 17 872
spec 2454 111 2455
spec 2394 0 2456
spec 2333 5 2457
spec 2291 1 2458
mp 764 2459 872
mp 2217 2460 872
mp 2254 872 872
intro 2462
intro 2463
mp 2257 2461 2464
intro 2465
dne 2466
= 309 126
imp 2468 83
all 2469
imp 2470 83
= 444 5
imp 2472 83
all 2473
imp 2474 83
= 2153 2277
imp 2476 83
all 2477
imp 2478 83
imp 2479 83
all 2480
imp 2481 83
imp 2475 2482
spec 594 17 872
spec 2483 111 2484
mp 2471 2485 872
mp 2253 2467 2486
subst 513 1 0 2246 2487
mp 265 872 2488
intro 2489
gen 2490
mp 2219 2224 2491
intro 2492
dne 2493
intro 2494
mp 790 2205 2495
intro 2496
intro 2497
gen 2498
gen 2499
gen 2500
mp 797 2125 2501
intro 2502
= 0 0
imp 265 2504
+ 70 0
= 2506 0
imp 2507 83
all 2508
imp 2509 83
imp 2510 83
imp 297 2511
imp 2512 83
imp 297 2513
imp 2514 83
imp 2505 2515
imp 2516 83
= 753 0
imp 2518 83
all 2519
imp 2520 83
imp 2521 83
imp 636 2522
imp 2523 83
imp 270 2524
imp 2525 83
imp 266 2526
imp 2527 83
imp 2217 103
imp 2528 2529
imp 2225 265
+ 444 17
= 2532 0
imp 2533 83
all 2534
imp 2535 83
imp 2536 83
imp 1954 2537
imp 2538 83
imp 2230 2539
imp 2540 83
imp 2531 2541
imp 2542 83
imp 2242 103
imp 2543 2544
all 2545
all 2530
all 2547
spec 769 0 872
spec 2548 5 2549
spec 2546 1 2550
spec 2530 0 2551
mp 781 2552 872
refl 0
law 2554
intro 2555
mp 2505 872 2556
mp 297 872 872
* 5 0
+ 2559 0
= 2560 0
spec 2508 0 872
* 17 0
+ 2563 0
= 2564 1
+ 0 0
add0 0
law 2567
+ 1 0
= 2564 2569
mul0 5
law 2571
refl 2560
law 2573
subst 2570 2559 0 2572 2574
subst 2565 2566 0 2568 2575
mp 2561 2562 2576
intro 2577
mp 2510 2558 2578
intro 2579
intro 2580
mp 2514 2557 2581
intro 2582
mp 2517 2553 2583
intro 2584
gen 2585
gen 2586
mp 784 2503 2587
intro 2588
imp 264 83
imp 2263 755
imp 2591 83
= 2532 471
imp 2593 83
all 2594
imp 2595 83
imp 2596 83
imp 1954 2597
imp 2598 83
= 111 17
imp 496 2594
imp 2601 83
imp 2600 83
imp 103 2603
= 470 471
imp 2605 83
all 2606
imp 2607 83
+ 442 111
= 2609 471
imp 2610 83
imp 2608 2611
imp 2612 83
+ 472 1
= 2614 728
imp 2615 83
all 2616
imp 2617 83
* 471 17
+ 2619 126
= 2620 728
imp 2621 83
imp 2618 2622
imp 2623 83
+ 562 1
= 2625 728
imp 2626 83
imp 2361 2627
imp 2628 83
= 126 1
imp 2630 83
imp 37 2631
imp 2632 83
imp 2629 2633
imp 2624 2634
s 728
+ 2636 1
= 2637 2053
imp 2638 83
all 2639
imp 2640 83
* 728 111
+ 2642 471
= 2643 2053
imp 2644 83
imp 2641 2645
imp 2646 83
+ 729 1
= 2648 2053
imp 2649 83
imp 2421 2650
imp 2651 83
= 471 1
imp 2653 83
imp 512 2654
imp 2655 83
imp 2652 2656
imp 2647 2657
all 2658
= 492 2374
imp 2660 83
all 2661
imp 2662 83
* 2053 126
+ 2664 17
= 2665 2374
imp 2666 83
imp 2663 2667
imp 2668 83
= 7 2374
imp 2670 83
all 2671
imp 2672 83
+ 2375 1
= 2674 2374
imp 2675 83
imp 2673 2676
imp 2677 83
= 126 5
imp 2679 514
imp 2680 83
imp 2678 2681
imp 2669 2682
all 2683
all 2684
v n9
= 492 2686
imp 2687 83
all 2688
imp 2689 83
* 2374 111
+ 2691 17
= 2692 2686
imp 2693 83
imp 2690 2694
imp 2695 83
= 7 2686
imp 2697 83
all 2698
imp 2699 83
+ 2434 1
= 2701 2686
imp 2702 83
imp 2700 2703
imp 2704 83
imp 2705 516
imp 2696 2706
all 2707
all 2708
all 2709
v n10
= 498 2711
imp 2712 83
imp 496 2713
imp 2714 83
= 507 2711
imp 2716 83
imp 506 2717
imp 2718 83
imp 2719 516
imp 2715 2720
all 2721
all 2722
all 2723
all 2724
spec 523 471 872
spec 2725 126 2726
spec 2710 5 2727
spec 2685 111 2728
spec 2659 1 2729
spec 2635 17 2730
mp 2613 2731 872
mp 2602 2732 872
mp 2600 872 872
intro 2734
intro 2735
mp 2604 2733 2736
intro 2737
dne 2738
intro 2739
mp 496 872 872
mp 2593 2741 872
intro 2742
mp 2602 2740 2743
mp 2600 872 2744
intro 2745
gen 2746
mp 2595 872 2747
intro 2748
dne 2749
intro 2750
mp 2596 872 872
intro 2752
intro 2753
mp 2598 872 2754
intro 2755
dne 2756
mp 2596 2751 2757
intro 2758
mp 1954 872 872
intro 2760
intro 2761
mp 2598 872 2762
intro 2763
dne 2764
mp 1954 2759 2765
intro 2766
= 5 126
imp 2225 2768
imp 2230 2599
imp 2770 83
imp 2769 2771
mp 2770 872 872
intro 2773
intro 2774
mp 2772 872 2775
intro 2776
dne 2777
= 0 111
imp 2779 83
= 2 126
imp 2781 83
all 2782
imp 2783 83
imp 1777 219
imp 96 2785
spec 209 0 872
spec 2786 111 2787
spec 96 111 872
mp 2784 2788 2789
subst 190 0 111 872 2555
mp 2225 872 2791
intro 2792
mp 2780 2790 2793
mp 2230 2778 2794
mp 2599 2767 2795
intro 2796
mp 2263 872 872
mp 754 2798 872
intro 2799
mp 2592 2797 2800
mp 37 872 2801
intro 2802
gen 2803
mp 756 872 2804
intro 2805
dne 2806
intro 2807
mp 757 872 872
intro 2809
intro 2810
mp 759 872 2811
intro 2812
dne 2813
mp 757 2808 2814
intro 2815
mp 636 872 872
intro 2817
intro 2818
mp 759 872 2819
intro 2820
dne 2821
mp 636 2816 2822
intro 2823
mp 761 872 872
intro 2825
intro 2826
mp 763 872 2827
intro 2828
dne 2829
= 0 17
imp 2831 83
spec 2786 17 2787
mp 2100 2833 2104
subst 190 0 17 872 2555
mp 264 872 2835
intro 2836
mp 2832 2834 2837
mp 270 2830 2838
mp 760 2824 2839
mp 103 872 2840
intro 2841
mp 308 872 872
intro 2843
intro 2844
mp 320 872 2845
intro 2846
dne 2847
mp 264 2848 872
subst 355 1 111 2849 1086
mp 752 872 872
intro 2851
intro 2852
mp 763 872 2853
intro 2854
dne 2855
mp 264 2856 872
subst 513 111 1 2850 2857
mp 103 872 2858
intro 2859
mp 2590 2842 2860
intro 2861
dne 2862
intro 2863
intro 2864
gen 2865
gen 2866
gen 2867
gen 2868
mp 770 2589 2869
intro 2870
imp 692 83
+ 126 2375
+ 17 2377
= 2873 2874
imp 2875 83
all 2876
imp 2877 83
imp 2878 83
all 2879
imp 2880 83
= 492 728
imp 2882 83
all 2883
imp 2884 83
imp 2361 513
imp 2885 2886
imp 2881 2887
+ 111 2434
+ 17 2436
= 2889 2890
imp 2891 83
all 2892
imp 2893 83
imp 2894 83
all 2895
imp 2896 83
imp 2421 103
imp 2404 2898
imp 2897 2899
all 2900
spec 641 126 872
spec 2901 5 2902
spec 2888 1 2903
= 730 1998
imp 2905 83
all 2906
imp 2907 83
imp 2908 83
all 2909
imp 2910 83
+ 471 731
= 1997 2912
imp 2913 83
all 2914
imp 2915 83
imp 2916 83
all 2917
imp 2918 83
+ 728 2377
= 2873 2920
imp 2921 83
all 2922
imp 2923 83
imp 2924 83
all 2925
imp 2926 83
+ 728 2375
= 2928 2874
imp 2929 83
all 2930
imp 2931 83
imp 2932 83
all 2933
imp 2934 83
imp 2935 2881
imp 2927 2936
+ 111 2436
= 2435 2938
imp 2939 83
all 2940
imp 2941 83
imp 2942 83
all 2943
imp 2944 83
= 2435 2890
imp 2946 83
all 2947
imp 2948 83
imp 2949 83
all 2950
imp 2951 83
imp 2897 2952
imp 2945 2953
all 2954
* 2686 5
+ 126 2956
* 2686 1
+ 111 2958
= 2957 2959
imp 2960 83
all 2961
imp 2962 83
imp 2963 83
all 2964
imp 2965 83
+ 111 2956
+ 17 2958
= 2967 2968
imp 2969 83
all 2970
imp 2971 83
imp 2972 83
all 2973
imp 2974 83
= 2957 2968
imp 2976 83
all 2977
imp 2978 83
imp 2979 83
all 2980
imp 2981 83
imp 2975 2982
imp 2966 2983
all 2984
all 2985
spec 663 126 872
spec 2986 5 2987
spec 2955 111 2988
spec 2937 1 2989
imp 2334 1011
= 2362 471
imp 2992 83
all 2993
imp 2994 83
imp 2995 83
imp 2361 2996
imp 2997 83
imp 2340 2998
imp 2999 83
imp 2991 3000
imp 3001 83
+ 17 2375
= 3003 2920
imp 3004 83
all 3005
imp 3006 83
imp 3007 83
all 3008
imp 3009 83
imp 3002 3010
spec 2063 126 2064
spec 3011 5 3012
mp 714 3013 872
mp 2919 2990 3014
+ 471 2377
= 2928 3016
imp 3017 83
all 3018
imp 3019 83
imp 3020 83
all 3021
imp 3022 83
+ 471 2375
= 3024 2874
imp 3025 83
all 3026
imp 3027 83
imp 3028 83
all 3029
imp 3030 83
imp 3031 2935
imp 3023 3032
+ 2053 2434
= 3034 2938
imp 3035 83
all 3036
imp 3037 83
imp 3038 83
all 3039
imp 3040 83
= 3034 2890
imp 3042 83
all 3043
imp 3044 83
imp 3045 83
all 3046
imp 3047 83
imp 2897 3048
imp 3041 3049
all 3050
spec 2986 111 2987
spec 3051 17 3052
spec 3033 1 3053
mp 739 3054 872
+ 17 729
= 3056 732
imp 3057 83
all 3058
imp 3059 83
imp 3060 83
all 3061
imp 3062 83
+ 111 2375
= 3064 2874
imp 3065 83
all 3066
imp 3067 83
imp 3068 83
all 3069
imp 3070 83
+ 111 2377
= 3003 3072
imp 3073 83
all 3074
imp 3075 83
imp 3076 83
all 3077
imp 3078 83
imp 3071 3079
+ 17 2434
= 3081 2938
imp 3082 83
all 3083
imp 3084 83
imp 3085 83
all 3086
imp 3087 83
imp 2897 3088
all 3089
spec 464 126 872
spec 3090 1 3091
spec 3080 17 3092
imp 2334 307
= 2362 126
imp 3095 83
all 3096
imp 3097 83
imp 3098 83
imp 2361 3099
imp 3100 83
imp 2340 3101
imp 3102 83
imp 3094 3103
imp 3104 83
= 3003 3016
imp 3106 83
all 3107
imp 3108 83
imp 3109 83
all 3110
imp 3111 83
imp 3105 3112
spec 2196 126 2197
spec 3113 1 3114
mp 727 3115 872
mp 3063 3093 3116
mp 2012 3055 3117
mp 2911 3015 3118
mp 2005 2904 3119
mp 711 872 872
intro 3121
intro 3122
mp 713 872 3123
intro 3124
dne 3125
= 0 126
imp 3127 83
= 2 471
imp 3129 83
all 3130
imp 3131 83
spec 2786 126 2787
spec 96 126 872
mp 3132 3133 3134
subst 190 0 126 872 2555
mp 692 872 3136
intro 3137
mp 3128 3135 3138
mp 698 3126 3139
mp 702 872 872
intro 3141
intro 3142
mp 709 3140 3143
intro 3144
dne 3145
mp 702 3120 3146
mp 724 872 872
intro 3148
intro 3149
mp 726 872 3150
intro 3151
dne 3152
mp 698 3153 3139
mp 506 872 872
intro 3155
intro 3156
mp 722 3154 3157
intro 3158
dne 3159
mp 506 3147 3160
mp 103 872 3161
intro 3162
mp 715 872 872
intro 3164
intro 3165
mp 726 872 3166
intro 3167
dne 3168
mp 692 3169 872
subst 355 1 17 3170 1086
+ 471 675
+ 126 48
= 3172 3173
imp 3174 83
all 3175
imp 3176 83
imp 3177 83
all 3178
imp 3179 83
imp 3180 2600
imp 2600 3180
imp 3182 83
imp 3181 3183
+ 728 675
= 3185 677
imp 3186 83
all 3187
imp 3188 83
imp 3189 83
all 3190
imp 3191 83
imp 3192 2630
imp 2630 3192
imp 3194 83
imp 3193 3195
imp 3196 83
spec 690 111 872
spec 3197 17 3198
mp 3181 872 872
intro 3200
intro 3201
mp 3184 3199 3202
intro 3203
dne 3204
+ 728 69
+ 471 70
= 3206 3207
imp 3208 83
all 3209
imp 3210 83
imp 3211 83
all 3212
imp 3213 83
subst 3214 126 0 872 872
mp 3180 3205 3215
subst 2630 17 1 3171 3216
mp 694 872 872
intro 3218
intro 3219
mp 713 872 3220
intro 3221
dne 3222
mp 692 3223 872
subst 513 111 1 3217 3224
mp 103 872 3225
intro 3226
mp 2872 3163 3227
intro 3228
dne 3229
intro 3230
mp 740 872 3231
= 1997 732
imp 3233 83
all 3234
imp 3235 83
imp 3236 83
all 3237
imp 3238 83
= 730 1989
imp 3240 83
all 3241
imp 3242 83
imp 3243 83
all 3244
imp 3245 83
= 2928 2378
imp 3247 83
all 3248
imp 3249 83
imp 3250 83
all 3251
imp 3252 83
imp 2881 2935
imp 3253 3254
spec 3051 5 3052
spec 3255 17 3256
= 3003 2378
imp 3258 83
all 3259
imp 3260 83
imp 3261 83
all 3262
imp 3263 83
imp 2881 3264
spec 3090 5 3091
spec 3265 111 3266
mp 2919 3267 3014
mp 3246 3257 3268
subst 327 5 1 872 1115
subst 3112 1 5 3270 3116
mp 3239 3269 3271
intro 3272
mp 741 3232 3273
intro 3274
intro 3275
intro 3276
gen 3277
gen 3278
gen 3279
gen 3280
gen 3281
mp 751 2871 3282
intro 3283
* 0 17
+ 126 3285
= 3286 1
= 676 1
add0 17
law 3289
= 676 112
spec 49 1 872
refl 677
law 3293
subst 3291 48 0 3292 3294
subst 3288 1360 17 3290 3295
subst 3287 677 17 3296 872
= 1 3286
+ 111 0
add0 111
law 3300
= 3286 127
spec 49 5 872
refl 676
law 3304
subst 3302 675 0 3303 3305
subst 3287 3299 111 3301 3306
subst 3298 676 111 3307 3305
subst 2630 676 17 3297 3308
mp 2600 872 3309
intro 3310
gen 3311
mp 680 872 3312
intro 3313
dne 3314
mp 37 872 3315
intro 3316
gen 3317
mp 683 872 3318
intro 3319
dne 3320
intro 3321
mp 685 872 3322
+ 126 675
= 3324 677
imp 3325 83
all 3326
imp 3327 83
imp 3328 83
all 3329
imp 3330 83
+ 17 675
= 3332 677
imp 3333 83
all 3334
imp 3335 83
imp 3336 83
all 3337
imp 3338 83
spec 673 0 872
spec 3339 5 3340
subst 3331 5 1 872 3341
intro 3342
mp 686 3323 3343
intro 3344
gen 3345
gen 3346
mp 691 3284 3347
intro 3348
+ 5 2563
+ 5 70
= 3350 3351
imp 3352 83
all 3353
imp 3354 83
spec 670 0 872
+ 1 2559
= 3357 3357
spec 3353 0 872
refl 3357
law 3360
mp 3358 3359 3361
intro 3362
mp 3355 3356 3363
intro 3364
gen 3365
gen 3366
mp 674 3349 3367
intro 3368
= 3024 2378
imp 3370 83
all 3371
imp 3372 83
imp 3373 83
all 3374
+ 471 2436
= 3034 3376
imp 3377 83
all 3378
imp 3379 83
imp 3380 83
all 3381
imp 3382 83
+ 2374 2956
+ 728 2958
= 3384 3385
imp 3386 83
all 3387
imp 3388 83
imp 3389 83
all 3390
imp 3391 83
* 2374 132
+ 2053 3393
= 3394 3376
imp 3395 83
all 3396
imp 3397 83
spec 3390 134 872
* 2053 134
+ 728 3400
* 2053 25
+ 126 3402
= 3401 3403
spec 3396 25 872
= 3394 1
* 2053 111
+ 728 3407
+ 3408 2375
* 2374 126
+ 2053 3410
* 2374 17
+ 3411 3412
= 3413 1
* 2053 17
+ 471 3415
+ 3416 2375
+ 728 2691
+ 3418 3412
= 3419 1
+ 3024 3415
+ 728 3412
+ 3422 2691
= 3423 1
+ 2378 3415
+ 2435 2691
= 3426 1
* 1 2053
* 17 2053
+ 3429 126
+ 3428 3430
* 2374 134
+ 471 3432
= 1 3433
= 3433 1
+ 3428 3429
+ 126 3436
* 5 2374
* 111 2374
+ 3438 3439
+ 471 3440
= 3441 1
+ 126 3429
+ 3428 3443
+ 471 3439
+ 3438 3445
+ 3438 1
= 3446 3447
+ 471 1
+ 1 471
= 3449 3450
spec 15 126 872
spec 3451 3429 3452
refl 3444
law 3454
subst 3448 3443 3430 3453 3455
+ 471 3447
+ 3438 3449
= 3457 3458
+ 728 8
+ 728 1
+ 5 3461
= 3460 3462
all 3463
spec 34 126 872
spec 3464 3428 3465
spec 3459 3429 3466
subst 3442 3444 3431 3456 3467
= 3433 3449
= 3432 1
* 2053 42
* 2374 623
= 3472 1
+ 2377 3415
+ 2434 2691
= 3475 1
+ 3428 3415
+ 3438 2691
= 3478 3447
* 1 2374
= 2436 3480
spec 66 2053 872
spec 3481 17 3482
refl 3477
law 3484
subst 3479 3415 3429 3483 3485
+ 1 2691
= 3475 3487
spec 3481 1 3482
refl 3474
law 3490
subst 3488 2377 3428 3489 3491
subst 3476 3477 3436 3486 3492
* 2374 8
+ 2434 2436
= 3494 3495
* 2686 8
+ 2956 2958
= 3497 3498
all 3499
spec 74 2053 872
spec 3500 1 3501
spec 3496 17 3502
subst 3473 3474 3436 3493 3503
= 3432 2436
+ 1 111
= 112 3506
spec 15 17 872
spec 3507 1 3508
refl 3402
law 3510
subst 3505 25 42 3509 3511
subst 3470 3471 3436 3504 3512
refl 3403
law 3514
subst 3469 3402 3436 3513 3515
subst 3435 3437 3431 3468 3516
subst 3434 3403 3431 3517 3515
+ 3428 126
+ 3519 3429
+ 3438 471
+ 3521 3439
= 3522 1
+ 3521 1
= 3524 3458
* 17 2686
+ 3526 5
+ 3527 1
+ 3526 8
= 3528 3529
all 3530
spec 23 3428 872
spec 3531 126 3532
spec 3525 3429 3533
subst 3523 3444 3431 3456 3534
+ 3519 3415
+ 3521 2691
= 3537 3524
refl 3536
law 3539
subst 3538 3415 3429 3483 3540
= 3426 3487
= 2435 1
+ 126 3428
spec 3451 3428 3452
= 2435 3449
refl 2378
law 3547
subst 3546 2377 3428 3489 3548
subst 3543 3544 3519 3545 3549
refl 3425
law 3551
subst 3542 2378 3519 3550 3552
subst 3427 3536 3520 3541 3553
subst 3427 3520 3431 3535 3554
subst 3427 3431 3403 3518 3555
= 3423 3487
refl 3421
law 3558
subst 3557 3024 2378 872 3559
subst 3424 3425 3403 3556 3560
* 5 2053
+ 3429 471
+ 3562 3563
= 1 3423
+ 3562 471
+ 3566 3429
* 17 2374
+ 3568 728
+ 3569 3439
= 3570 1
+ 471 3429
+ 3562 3572
+ 728 3439
+ 3568 3574
+ 3568 1
= 3575 3576
+ 1 728
= 3461 3578
spec 15 471 872
spec 3579 3429 3580
refl 3573
law 3582
subst 3577 3572 3563 3581 3583
+ 3569 1
+ 3568 3461
= 3585 3586
* 111 2686
+ 3588 5
+ 3589 1
+ 3588 8
= 3590 3591
all 3592
spec 23 3562 872
spec 3593 471 3594
spec 3587 3429 3595
subst 3571 3573 3564 3584 3596
+ 3566 3415
+ 3569 2691
= 3599 3585
refl 3598
law 3601
subst 3600 3415 3429 3483 3602
= 3422 1
+ 471 3562
spec 3579 3562 3580
= 3422 3461
spec 3481 5 3482
refl 3024
law 3609
subst 3607 2375 3562 3608 3610
subst 3604 3605 3566 3606 3611
subst 3557 3024 3566 3612 3559
subst 3424 3598 3567 3603 3613
subst 3424 3567 3564 3597 3614
subst 3565 3421 3564 3615 3559
+ 3563 3562
+ 3439 728
+ 3618 3568
= 3619 1
+ 3429 3566
+ 3439 3576
+ 3439 1
+ 3568 3623
= 3622 3624
* 126 2686
+ 3626 8
+ 3626 1
+ 5 3628
= 3627 3629
all 3630
spec 34 3429 872
spec 3631 3562 3632
spec 3625 471 3633
+ 3429 3605
+ 728 3568
+ 3439 3636
= 3637 3623
refl 3635
law 3639
subst 3638 3605 3566 3606 3640
+ 3618 1
+ 3439 3461
= 3642 3643
+ 3626 5
+ 3645 1
= 3646 3627
all 3647
spec 23 3429 872
spec 3648 471 3649
spec 3644 3562 3650
subst 3620 3635 3621 3641 3651
subst 3620 3621 3564 3634 3652
+ 3563 2375
+ 3618 3412
= 3655 3642
refl 3654
law 3657
subst 3656 2375 3562 3608 3658
+ 1 3412
= 3419 3660
= 3418 1
= 3418 3461
refl 3416
law 3664
subst 3663 3415 3429 3483 3665
subst 3662 3572 3563 3581 3666
refl 3417
law 3668
subst 3661 3416 3563 3667 3669
subst 3420 3654 3617 3659 3670
subst 3420 3617 3564 3653 3671
subst 3420 3564 3421 3616 3672
subst 3420 3421 3403 3561 3673
= 3413 3660
refl 3409
law 3676
subst 3675 3408 3416 872 3677
subst 3414 3417 3403 3674 3678
* 111 2053
+ 3680 728
+ 3562 3681
= 1 3413
+ 3681 3562
* 126 2374
+ 3685 2053
+ 3686 3568
= 3687 1
+ 3562 728
+ 3680 3689
+ 3685 3576
+ 3685 1
+ 3568 3692
= 3691 3693
* 471 2686
+ 3695 8
+ 3695 1
+ 5 3697
= 3696 3698
all 3699
spec 34 3680 872
spec 3700 3562 3701
spec 3694 728 3702
+ 728 3562
+ 3680 3704
+ 2053 3568
+ 3685 3706
= 3707 3692
+ 2053 1
+ 1 2053
= 3709 3710
spec 15 728 872
spec 3711 3562 3712
refl 3705
law 3714
subst 3708 3704 3689 3713 3715
+ 3686 1
+ 3685 3709
= 3717 3718
+ 3695 5
+ 3720 1
= 3721 3696
all 3722
spec 23 3680 872
spec 3723 728 3724
spec 3719 3562 3725
subst 3688 3705 3690 3716 3726
subst 3688 3690 3682 3703 3727
+ 3681 2375
+ 3686 3412
= 3730 3717
refl 3729
law 3732
subst 3731 2375 3562 3608 3733
= 3411 1
+ 728 3680
spec 3711 3680 3712
= 3411 3709
spec 3481 111 3482
refl 3408
law 3740
subst 3738 3407 3680 3739 3741
subst 3735 3736 3681 3737 3742
subst 3675 3408 3681 3743 3677
subst 3414 3729 3684 3734 3744
subst 3414 3684 3682 3728 3745
subst 3683 3409 3682 3746 3677
+ 3562 3680
+ 728 3748
+ 3568 3685
+ 2053 3750
= 3751 1
+ 3562 3736
+ 2053 3685
+ 3568 3754
= 3755 3576
refl 3753
law 3757
subst 3756 3736 3681 3737 3758
+ 2053 3576
+ 3568 3709
= 3760 3761
+ 2374 8
+ 2374 1
+ 5 3764
= 3763 3765
all 3766
spec 34 728 872
spec 3767 3562 3768
spec 3762 3680 3769
subst 3752 3753 3682 3759 3770
= 3394 3709
= 3393 1
* 2053 623
* 2374 561
= 3775 1
+ 2375 3407
+ 3412 3410
= 3778 1
+ 3562 3407
+ 3568 3410
= 3781 3576
refl 3780
law 3783
subst 3782 3407 3680 3739 3784
+ 1 3410
= 3778 3786
refl 3777
law 3788
subst 3787 2375 3562 3608 3789
subst 3779 3780 3748 3785 3790
* 2374 25
+ 3412 2436
= 3792 3793
spec 3500 5 3501
spec 3794 111 3795
subst 3776 3777 3748 3791 3796
= 3393 2436
+ 1 126
= 127 3799
spec 15 111 872
spec 3800 5 3801
refl 3400
law 3803
subst 3798 134 623 3802 3804
subst 3773 3774 3748 3797 3805
refl 3401
law 3807
subst 3772 3400 3748 3806 3808
subst 3406 3749 3682 3771 3809
subst 3406 3682 3409 3747 3810
subst 3406 3409 3403 3679 3811
mp 3404 3405 3812
intro 3813
mp 3398 3399 3814
intro 3815
mp 3392 872 3816
intro 3817
gen 3818
mp 3372 872 3819
intro 3820
dne 3821
mp 3383 872 3822
intro 3823
gen 3824
mp 3375 872 3825
intro 3826
dne 3827
mp 3253 872 3828
intro 3829
gen 3830
mp 578 872 3831
intro 3832
dne 3833
mp 3246 872 3834
intro 3835
gen 3836
mp 581 872 3837
intro 3838
dne 3839
intro 3840
intro 3841
gen 3842
gen 3843
gen 3844
gen 3845
mp 664 3369 3846
intro 3847
= 8 111
imp 3849 83
all 3850
imp 3851 83
imp 3852 513
imp 120 3853
spec 213 5 872
spec 3854 1 3855
+ 5 126
= 492 3857
imp 3858 83
all 3859
imp 3860 83
imp 3861 120
imp 658 3862
+ 5 471
= 168 3864
imp 3865 83
all 3866
imp 3867 83
imp 3868 107
imp 2005 3869
all 3870
spec 631 17 872
spec 3871 5 3872
spec 3863 1 3873
mp 452 3874 872
= 112 623
imp 3876 83
all 3877
imp 3878 83
= 127 5
imp 3880 83
all 3881
imp 3882 83
imp 3883 1537
imp 2263 3884
= 470 17
imp 3886 83
all 3887
imp 3888 83
imp 107 2088
imp 3889 3890
all 3891
spec 124 6 872
spec 3892 17 3893
spec 3885 42 3894
mp 636 3895 872
spec 3877 1 872
mp 1352 3897 3509
intro 3898
mp 3879 3896 3899
mp 627 3875 3900
mp 107 3856 3901
= 7 564
imp 3903 83
all 3904
imp 3905 83
= 168 3857
imp 3907 83
all 3908
imp 3909 83
imp 3910 107
imp 651 3911
spec 3871 1 3872
spec 3912 5 3913
+ 126 565
= 2153 3915
imp 3916 83
all 3917
imp 3918 83
imp 3919 83
all 3920
imp 3921 83
imp 658 3922
= 3056 1989
imp 3924 83
all 3925
imp 3926 83
imp 3927 83
all 3928
imp 3929 83
imp 2005 3930
all 3931
spec 464 17 872
spec 3932 5 3933
spec 3923 1 3934
mp 452 3935 872
mp 461 3914 3936
= 112 564
imp 3938 83
all 3939
imp 3940 83
imp 3883 185
imp 1954 3942
+ 5 17
imp 107 1537
imp 1950 3945
all 3946
spec 124 192 872
spec 3947 17 3948
spec 3943 3944 3949
mp 249 3950 872
= 18 3944
spec 3939 5 872
spec 3507 5 3508
mp 3952 3953 3954
intro 3955
mp 3941 3951 3956
mp 3906 3937 3957
mp 203 3902 3958
intro 3959
intro 3960
intro 3961
gen 3962
gen 3963
gen 3964
mp 642 3848 3965
intro 3966
= 168 17
imp 3968 83
all 3969
imp 3970 83
spec 180 5 872
+ 623 1
= 3973 17
imp 3974 83
all 3975
imp 3976 83
= 492 561
imp 3978 83
all 3979
imp 3980 83
+ 561 1
= 3982 5
imp 3983 83
all 3984
imp 3985 83
imp 3986 1537
imp 3981 3987
spec 3892 42 3893
spec 3988 5 3989
mp 627 3990 872
imp 185 3986
imp 651 3992
+ 17 471
+ 3994 1
= 3995 5
imp 3996 83
all 3997
imp 3998 83
imp 185 3999
imp 2005 4000
all 4001
spec 621 17 872
spec 4002 1 4003
spec 3993 5 4004
mp 461 4005 3936
imp 120 83
imp 4007 249
spec 467 5 872
spec 4008 1 4009
mp 199 4010 872
mp 332 4006 4011
mp 3977 3991 4012
mp 3971 3972 4013
intro 4014
dne 4015
intro 4016
intro 4017
gen 4018
gen 4019
gen 4020
mp 632 3967 4021
intro 4022
= 25 167
imp 4024 83
all 4025
imp 4026 83
= 112 227
imp 4028 83
all 4029
imp 4030 83
imp 1537 120
imp 4031 4032
= 127 17
imp 4034 83
all 4035
imp 4036 83
imp 107 3883
imp 4037 4038
all 4039
spec 124 5 872
spec 4040 6 4041
spec 4033 1 4042
spec 101 5 872
mp 4027 4043 4044
mp 185 4045 872
+ 111 126
+ 4047 1
= 4048 17
imp 4049 83
all 4050
imp 4051 83
= 158 17
imp 4053 83
all 4054
imp 4055 83
= 4048 134
imp 4057 83
all 4058
imp 4059 83
+ 126 471
+ 4061 1
= 4062 132
imp 4063 83
all 4064
imp 4065 83
= 133 5
imp 4067 83
all 4068
imp 4069 83
= 4062 5
imp 4071 83
all 4072
imp 4073 83
imp 4070 4074
imp 4066 4075
+ 471 728
+ 4077 1
= 4078 17
imp 4079 83
all 4080
imp 4081 83
= 4078 5
imp 4083 83
all 4084
imp 4085 83
imp 107 4086
imp 4082 4087
all 4088
spec 124 564 872
spec 4089 25 4090
spec 4076 5 4091
= 112 111
imp 4093 83
all 4094
imp 4095 83
= 127 126
imp 4097 83
all 4098
imp 4099 83
= 3449 5
imp 4101 83
all 4102
imp 4103 83
+ 126 5
= 4062 4105
imp 4106 83
all 4107
imp 4108 83
imp 4104 4109
imp 4100 4110
= 3449 471
imp 4112 83
all 4113
imp 4114 83
+ 471 17
+ 4116 1
+ 471 5
= 4117 4118
imp 4119 83
all 4120
imp 4121 83
imp 107 4122
imp 4115 4123
all 4124
= 3461 111
imp 4126 83
all 4127
imp 4128 83
+ 728 17
+ 4130 1
= 4131 134
imp 4132 83
all 4133
imp 4134 83
imp 107 4135
imp 4129 4136
all 4137
all 4138
spec 143 17 872
spec 4139 17 4140
spec 4125 111 4141
spec 4111 1 4142
spec 91 17 872
mp 4096 4143 4144
= 565 5
imp 4146 83
all 4147
imp 4148 83
imp 191 4104
imp 4149 4150
spec 559 111 872
spec 4151 1 4152
+ 132 565
= 574 4154
imp 4155 83
all 4156
imp 4157 83
imp 4158 83
all 4159
imp 4160 83
imp 4161 2475
imp 2475 4161
imp 4163 83
imp 4162 4164
+ 4116 731
= 730 4166
imp 4167 83
all 4168
imp 4169 83
imp 4170 83
all 4171
imp 4172 83
imp 4173 4149
imp 4149 4173
imp 4175 83
imp 4174 4176
imp 4177 83
+ 596 2377
= 3064 4179
imp 4180 83
all 4181
imp 4182 83
imp 4183 83
all 4184
imp 4185 83
= 731 5
imp 4187 83
all 4188
imp 4189 83
imp 4186 4190
imp 4190 4186
imp 4192 83
imp 4191 4193
imp 4194 83
all 4195
spec 611 111 872
spec 4196 17 4197
spec 4178 1 4198
mp 4162 872 872
intro 4200
intro 4201
mp 4165 4199 4202
intro 4203
dne 4204
= 1 134
refl 25
law 4207
subst 4206 25 5 872 4208
subst 2911 5 25 4209 872
mp 4161 4205 4210
mp 2475 4153 4211
mp 191 4212 872
mp 3883 4145 4213
mp 4060 4092 4214
= 134 1
imp 4216 4070
spec 109 25 872
spec 4217 5 4218
mp 104 4219 872
mp 4056 4215 4220
intro 4221
= 111 1
imp 4223 83
imp 2088 4224
spec 188 17 872
spec 4225 5 4226
mp 1950 4227 872
= 3299 1
= 3299 112
subst 355 1 0 872 1086
refl 1360
law 4232
subst 4230 0 1 4231 4233
subst 4229 25 5 872 4234
= 1 3299
subst 4236 1360 17 3290 4233
subst 4223 1360 5 4235 4237
mp 37 4228 4238
intro 4239
mp 191 4222 4240
mp 4052 872 4241
intro 4242
gen 4243
mp 106 4046 4244
intro 4245
dne 4246
intro 4247
intro 4248
gen 4249
gen 4250
gen 4251
mp 622 4023 4252
intro 4253
imp 2482 2475
spec 440 17 872
spec 4255 1 4256
+ 596 442
+ 3299 444
= 4258 4259
imp 4260 83
all 4261
imp 4262 83
imp 4263 83
all 4264
imp 4265 83
+ 564 562
+ 1360 565
= 4267 4268
imp 4269 83
all 4270
imp 4271 83
imp 4272 83
all 4273
imp 4274 83
= 643 2277
imp 4276 83
all 4277
imp 4278 83
imp 4279 83
all 4280
imp 4281 83
imp 4275 4282
+ 561 729
+ 564 731
= 4284 4285
imp 4286 83
all 4287
imp 4288 83
imp 4289 83
all 4290
imp 4291 83
imp 4292 1996
all 4293
+ 561 2375
+ 564 2377
= 4295 4296
imp 4297 83
all 4298
imp 4299 83
imp 4300 83
all 4301
imp 4302 83
= 2873 3072
imp 4304 83
all 4305
imp 4306 83
imp 4307 83
all 4308
imp 4309 83
imp 4303 4310
all 4311
all 4312
spec 586 17 872
spec 4313 1 4314
spec 4294 0 4315
spec 4283 5 4316
+ 126 111
+ 4318 562
= 4319 644
imp 4320 83
all 4321
imp 4322 83
imp 4323 83
all 4324
imp 4325 83
= 1 1360
refl 1358
law 4328
subst 4327 1358 5 1364 4329
refl 8
law 4331
spec 3923 8 3934
mp 604 4333 872
subst 3922 8 8 4332 4334
subst 4326 5 1358 4330 4335
mp 4266 4317 4336
mp 2141 4257 4337
intro 4338
mp 605 872 4339
= 4258 454
imp 4341 83
all 4342
imp 4343 83
imp 4344 83
all 4345
imp 4346 83
+ 4318 565
= 2153 4348
imp 4349 83
all 4350
imp 4351 83
imp 4352 83
all 4353
imp 4354 83
imp 4326 4355
spec 3932 8 3933
spec 4356 5 4357
+ 126 0
+ 4359 565
= 2153 4360
imp 4361 83
all 4362
imp 4363 83
imp 4364 83
all 4365
imp 4366 83
imp 4282 4275
imp 1996 4292
all 4369
imp 4310 4303
all 4371
all 4372
spec 591 17 872
spec 4373 1 4374
spec 4370 0 4375
spec 4368 5 4376
spec 2483 1 2484
mp 415 4378 872
mp 2141 4377 4379
subst 4367 8 8 4332 4380
subst 4326 1358 5 1364 4381
mp 4347 4358 4382
intro 4383
mp 606 4340 4384
intro 4385
gen 4386
gen 4387
gen 4388
mp 612 4254 4389
intro 4390
= 443 2134
imp 4392 83
all 4393
imp 4394 83
imp 4395 83
all 4396
imp 4397 83
* 111 0
+ 17 4399
= 4400 427
imp 4401 83
all 4402
imp 4403 83
spec 4396 0 872
= 3350 1828
spec 4402 1 872
= 4400 1
= 147 1
+ 0 147
= 1 4410
= 4410 1
+ 0 1479
spec 3 1479 872
= 4410 2
* 1 111
= 309 4416
spec 66 17 872
spec 4417 1 4418
refl 1828
law 4420
subst 4415 70 1479 4419 4421
subst 4412 4413 1479 4414 4422
subst 4411 1828 1479 4423 4421
subst 4409 1479 1828 4424 4419
= 1 147
refl 70
law 4427
subst 4426 70 5 872 4428
subst 513 70 1828 4425 4429
= 4400 25
mul0 17
law 4432
refl 3350
law 4434
subst 4431 2563 0 4433 4435
subst 4408 1358 5 1364 4436
subst 4408 5 1828 4430 4437
mp 4406 4407 4438
intro 4439
mp 4404 4405 4440
intro 4441
mp 4398 872 4442
intro 4443
gen 4444
mp 437 872 4445
intro 4446
dne 4447
intro 4448
gen 4449
gen 4450
mp 595 4391 4451
intro 4452
+ 111 471
+ 4454 729
+ 4047 731
= 4455 4456
imp 4457 83
all 4458
imp 4459 83
imp 4460 83
all 4461
imp 4462 83
+ 126 728
+ 4464 2375
+ 4061 2377
= 4465 4466
imp 4467 83
all 4468
imp 4469 83
imp 4470 83
all 4471
imp 4472 83
* 728 17
+ 4454 4474
= 4475 4456
imp 4476 83
all 4477
imp 4478 83
spec 4471 5 872
spec 4477 1 872
= 4475 1
+ 17 574
+ 471 4474
+ 111 4484
= 4485 1
+ 17 575
+ 111 1988
= 4488 1
* 1 471
+ 4490 564
+ 4047 729
= 1 4492
= 4492 1
+ 564 4490
* 5 728
+ 4047 4496
= 4497 1
+ 4490 111
+ 17 4499
+ 4496 1
+ 111 4501
+ 4496 112
= 4502 4503
+ 126 8
+ 5 127
= 4505 4506
all 4507
spec 34 17 872
spec 4508 4490 4509
spec 4504 111 4510
+ 111 4490
+ 17 4512
+ 126 4496
+ 111 4514
= 4515 112
spec 3800 4490 3801
refl 4513
law 4518
subst 4516 4512 4499 4517 4519
+ 111 127
= 4048 4521
+ 4105 1
= 4523 4505
all 4524
spec 23 17 872
spec 4525 111 4526
spec 4522 4490 4527
subst 4498 4513 4500 4520 4528
subst 4498 4500 4491 4511 4529
= 4492 4048
* 1 728
= 731 4532
spec 66 471 872
spec 4533 1 4534
refl 566
law 4536
subst 4531 565 4490 4535 4537
subst 4494 4495 4491 4530 4538
subst 4493 566 4491 4539 4537
= 4488 112
= 1988 1
= 1988 127
refl 575
law 4544
subst 4543 565 4490 4535 4545
subst 4542 4512 4499 4517 4546
refl 4487
law 4548
subst 4541 575 4499 4547 4549
subst 4489 4500 4491 4511 4550
subst 4489 4491 566 4540 4551
= 4485 112
refl 4483
law 4554
subst 4553 574 575 872 4555
subst 4486 4487 566 4552 4556
* 5 471
+ 4558 561
= 1 4485
+ 4558 126
+ 17 4561
* 17 728
+ 4563 1
+ 111 4564
+ 4563 112
= 4565 4566
spec 4508 4558 4509
spec 4567 126 4568
= 4484 1
+ 126 4558
spec 3451 4558 3452
= 4484 3449
spec 4533 5 4534
refl 574
law 4575
subst 4573 562 4558 4574 4576
subst 4570 4571 4561 4572 4577
subst 4553 574 4561 4578 4555
subst 4486 4562 4559 4569 4579
subst 4560 4483 4559 4580 4555
+ 561 4558
+ 4454 4563
= 4583 1
+ 17 4571
+ 471 4563
+ 111 4586
= 4587 112
refl 4585
law 4589
subst 4588 4571 4561 4572 4590
+ 4454 1
+ 111 3449
= 4592 4593
spec 4525 126 4526
spec 4594 4558 4595
subst 4584 4585 4562 4591 4596
subst 4584 4562 4559 4569 4597
= 4475 4592
refl 563
law 4600
subst 4599 562 4558 4574 4601
subst 4482 4582 4559 4598 4602
subst 4482 4559 4483 4581 4603
subst 4482 4483 566 4557 4604
mp 567 4481 4605
intro 4606
mp 4479 4480 4607
intro 4608
mp 4473 872 4609
intro 4610
gen 4611
mp 578 872 4612
intro 4613
dne 4614
mp 4463 872 4615
intro 4616
gen 4617
mp 581 872 4618
intro 4619
dne 4620
intro 4621
gen 4622
gen 4623
gen 4624
gen 4625
mp 592 4453 4626
intro 4627
= 4484 732
imp 4629 83
all 4630
imp 4631 83
spec 3021 5 872
spec 4630 1 872
= 4483 4487
+ 1 4484
+ 1 1988
= 4636 4637
= 4484 1988
imp 4638 4639
+ 1 3408
= 4641 13
= 3408 5
imp 4642 4643
all 4644
spec 46 574 872
spec 4645 575 4646
spec 4640 17 4647
= 1 4488
subst 4649 4487 4491 4551 4549
subst 4494 4491 4487 4650 4539
subst 4482 566 4487 4651 872
= 1 4475
subst 4653 563 4559 4603 4601
subst 4486 4559 563 4654 4580
subst 4486 563 4487 4652 4655
mp 4635 4648 4656
mp 576 4634 4657
intro 4658
mp 4632 4633 4659
intro 4660
mp 3023 872 4661
intro 4662
gen 4663
mp 569 872 4664
intro 4665
dne 4666
mp 739 872 4667
intro 4668
gen 4669
mp 572 872 4670
intro 4671
dne 4672
intro 4673
gen 4674
gen 4675
gen 4676
gen 4677
mp 587 4628 4678
intro 4679
+ 147 1
= 4681 17
imp 4682 83
all 4683
imp 4684 83
= 112 147
imp 4686 83
all 4687
imp 4688 83
= 127 145
imp 4690 83
all 4691
imp 4692 83
= 146 5
imp 4694 83
all 4695
imp 4696 83
imp 4697 3883
imp 4693 4698
= 3449 17
imp 4700 83
all 4701
imp 4702 83
imp 107 4104
imp 4703 4704
all 4705
spec 124 17 872
spec 4706 70 4707
spec 4699 5 4708
= 127 442
imp 4710 83
all 4711
imp 4712 83
imp 219 4713
spec 555 17 872
spec 4714 1 4715
spec 2786 1 2787
spec 96 1 872
mp 96 4717 4718
subst 190 0 1 872 2555
mp 190 872 4720
intro 4721
mp 1777 4719 4722
mp 219 4716 4723
mp 4689 4709 4724
imp 4409 4697
spec 109 70 872
spec 4726 5 4727
mp 435 4728 872
mp 4685 4725 4729
intro 4730
= 147 309
subst 4732 1 0 872 4428
subst 4409 2563 0 4433 4733
subst 513 70 0 4734 4429
mp 265 872 4735
intro 4736
mp 191 4731 4737
mp 116 872 4738
intro 4739
gen 4740
mp 437 872 4741
intro 4742
dne 4743
intro 4744
intro 4745
gen 4746
gen 4747
mp 560 4680 4748
intro 4749
* 17 51
+ 4751 1
= 4752 69
imp 4753 83
all 4754
imp 4755 83
= 25 4751
imp 4757 83
all 4758
imp 4759 83
* 111 51
= 112 4761
imp 4762 83
all 4763
imp 4764 83
+ 4761 1
= 4766 5
imp 4767 83
all 4768
imp 4769 83
imp 4770 120
imp 4765 4771
* 5 51
spec 4040 4773 4041
spec 4772 59 4774
= 5 4773
imp 513 120
spec 109 5 872
spec 4777 4773 4778
= 1 4751
spec 53 5 872
refl 4773
law 4782
subst 4780 4773 5 4781 4783
mp 4776 4779 4784
mp 4760 4775 4785
= 25 17
imp 4787 83
all 4788
imp 4789 83
= 4766 147
imp 4791 83
all 4792
imp 4793 83
imp 219 4794
imp 4096 4795
= 146 442
imp 4797 83
all 4798
imp 4799 83
imp 107 4800
imp 4100 4801
all 4802
= 3449 111
imp 4804 83
all 4805
imp 4806 83
+ 2619 1
= 4808 147
imp 4809 83
all 4810
imp 4811 83
imp 107 4812
imp 4807 4813
all 4814
all 4815
spec 156 5 872
spec 4816 5 4817
spec 4803 51 4818
spec 4796 1 4819
spec 91 5 872
mp 4790 4820 4821
mp 219 4822 872
mp 4756 4786 4823
intro 4824
gen 4825
gen 4826
mp 556 4750 4827
intro 4828
= 4681 126
imp 4830 83
imp 274 4831
imp 4832 83
imp 4833 83
all 4834
imp 4835 83
imp 270 4836
imp 4837 83
imp 2206 4838
imp 4839 83
imp 4840 83
all 4841
imp 1052 83
imp 249 4843
imp 4844 83
imp 4845 83
all 4846
imp 4847 83
imp 297 4848
imp 4849 83
imp 293 4850
imp 4851 83
imp 4852 83
all 4853
imp 4854 83
spec 305 17 872
spec 4855 5 4856
= 443 2166
imp 4858 83
all 4859
imp 4860 83
imp 4861 83
all 4862
imp 4863 83
spec 4862 1 872
+ 111 2563
= 3351 4866
spec 540 0 872
= 426 1
+ 147 17
= 4870 1
+ 126 4399
= 1 4872
= 4872 1
= 4872 127
refl 4866
law 4876
subst 4875 2563 0 4433 4877
subst 4874 3299 111 3301 4878
subst 4873 4866 111 4879 4877
= 146 471
imp 4881 83
imp 506 4882
imp 4883 83
imp 4884 83
all 4885
imp 4886 83
imp 2230 4887
imp 4888 83
imp 2531 4889
imp 4890 83
imp 2225 1011
= 2231 471
imp 4893 83
all 4894
imp 4895 83
imp 4896 83
imp 274 4897
imp 4898 83
imp 2230 4899
imp 4900 83
imp 4892 4901
imp 4902 83
imp 4903 4830
imp 4891 4904
imp 692 265
= 4808 728
imp 4907 83
imp 2361 4908
imp 4909 83
imp 4910 83
all 4911
imp 4912 83
imp 698 4913
imp 4914 83
imp 4906 4915
imp 4916 83
imp 692 1039
= 716 728
imp 4919 83
all 4920
imp 4921 83
imp 4922 83
imp 506 4923
imp 4924 83
imp 698 4925
imp 4926 83
imp 4918 4927
imp 4928 83
imp 4929 508
imp 4917 4930
all 4931
= 276 2053
imp 4933 83
imp 274 4934
imp 4935 83
imp 4936 83
all 4937
imp 4938 83
imp 270 4939
imp 4940 83
imp 266 4941
imp 4942 83
= 1 728
imp 264 4944
= 310 2053
imp 4946 83
all 4947
imp 4948 83
imp 4949 83
imp 249 4950
imp 4951 83
imp 270 4952
imp 4953 83
imp 4945 4954
imp 4955 83
= 250 728
imp 4956 4957
imp 4943 4958
all 4959
all 4960
spec 536 111 872
spec 4961 17 4962
spec 4932 1 4963
spec 4905 5 4964
mp 4840 4965 872
mp 764 4966 872
subst 4871 111 4866 4880 4967
+ 1479 5
= 1 4870
= 4870 42
refl 333
law 4972
subst 4971 70 1479 4419 4973
subst 4970 333 4969 4974 4973
+ 5 1479
spec 1352 1479 1353
= 426 25
refl 3351
law 4979
subst 4978 70 1479 4419 4980
subst 4869 4976 4969 4977 4981
subst 4869 4969 333 4975 4982
subst 4869 333 4866 4968 4983
mp 4867 4868 4984
intro 4985
mp 542 4865 4986
intro 4987
mp 4864 872 4988
intro 4989
gen 4990
mp 4842 4857 4991
intro 4992
dne 4993
intro 4994
gen 4995
gen 4996
gen 4997
mp 549 4829 4998
intro 4999
imp 2225 264
+ 497 1
= 5002 471
imp 5003 83
imp 506 5004
imp 5005 83
imp 5006 83
all 5007
imp 5008 83
imp 2230 5009
imp 5010 83
imp 5001 5011
imp 5012 83
imp 4903 280
imp 5013 5014
imp 2230 5015
imp 4929 511
imp 4917 5017
imp 698 5018
all 5019
imp 4957 83
imp 249 5021
imp 5022 83
imp 4956 5023
imp 4943 5024
imp 270 5025
all 5026
all 5027
spec 530 111 872
spec 5028 17 5029
spec 5020 5 5030
spec 5016 1 5031
mp 270 5032 2838
mp 287 5033 872
mp 321 5034 872
mp 251 872 872
intro 5036
intro 5037
mp 253 5035 5038
intro 5039
dne 5040
mp 251 872 5041
intro 5042
+ 275 5
= 5044 1
spec 3 1 872
= 5044 13
= 275 1
= 275 1479
refl 69
law 5050
subst 5049 17 0 872 5051
subst 5048 675 0 3303 5052
refl 250
law 5054
subst 5047 69 0 5053 5055
subst 5045 2 1 5046 5056
subst 5045 1 111 2849 5057
mp 251 872 5058
intro 5059
mp 2590 5043 5060
intro 5061
dne 5062
intro 5063
intro 5064
gen 5065
gen 5066
gen 5067
gen 5068
mp 537 5000 5069
intro 5070
mp 284 872 872
intro 5072
intro 5073
mp 286 872 5074
intro 5075
dne 5076
mp 270 5077 872
= 5044 126
imp 5079 83
imp 1954 5080
imp 5081 83
* 471 126
+ 5083 1
= 5084 728
imp 5085 83
imp 2361 5086
imp 5087 83
= 5 17
imp 5089 83
imp 4223 5090
+ 497 5
= 5092 471
imp 5093 83
imp 702 5094
imp 5095 83
+ 5083 17
= 5097 728
imp 5098 83
imp 2885 5099
imp 5100 83
imp 2629 2681
imp 5101 5102
= 470 2053
imp 5104 83
all 5105
imp 5106 83
* 728 471
+ 5108 111
= 5109 2053
imp 5110 83
imp 5107 5111
imp 5112 83
= 471 5
imp 5114 4224
imp 5115 83
imp 2652 5116
imp 5113 5117
all 5118
* 2053 728
+ 5120 17
= 5121 2374
imp 5122 83
imp 2663 5123
imp 5124 83
= 728 5
imp 5126 514
imp 5127 83
imp 2678 5128
imp 5125 5129
all 5130
all 5131
spec 2710 111 2727
spec 5132 5 5133
spec 5119 1 5134
spec 5103 17 5135
mp 5096 5136 872
mp 2602 5137 872
mp 5089 872 872
intro 5139
intro 5140
mp 5091 5138 5141
intro 5142
dne 5143
subst 5088 5 17 5144 872
intro 5145
mp 2602 5146 2743
mp 502 872 5147
intro 5148
gen 5149
mp 2595 872 5150
intro 5151
dne 5152
intro 5153
mp 2596 5154 2757
intro 5155
mp 1954 5156 2765
intro 5157
mp 2230 2778 872
mp 2599 5158 5159
intro 5160
mp 277 872 872
intro 5162
intro 5163
mp 279 872 5164
intro 5165
dne 5166
mp 277 5161 5167
intro 5168
mp 274 872 872
intro 5170
intro 5171
mp 279 872 5172
intro 5173
dne 5174
mp 274 5169 5175
intro 5176
mp 280 5177 872
mp 5082 872 5178
intro 5179
gen 5180
mp 282 5078 5181
intro 5182
dne 5183
intro 5184
intro 5185
intro 5186
gen 5187
gen 5188
gen 5189
gen 5190
mp 531 5071 5191
intro 5192
= 471 192
imp 5194 83
all 5195
spec 220 126 872
spec 2090 126 2095
mp 2080 5198 2105
intro 2741
intro 5200
mp 501 872 5201
intro 5202
dne 5203
mp 496 5199 5204
mp 698 5197 5205
= 126 17
imp 512 83
imp 5207 5208
imp 5209 83
= 470 6
imp 5211 83
all 5212
imp 5213 83
* 192 126
+ 5215 111
= 5216 728
imp 5217 83
imp 5214 5218
imp 5219 83
* 192 17
+ 5221 5
= 5222 728
imp 5223 83
imp 172 5224
imp 5225 83
= 112 471
imp 5227 83
all 5228
imp 5229 83
= 3461 5
imp 5231 83
all 5232
imp 5233 83
= 8 728
imp 5235 83
all 5236
imp 5237 83
imp 5238 2653
imp 5234 5239
spec 213 126 872
spec 5240 17 5241
= 492 167
imp 5243 83
all 5244
imp 5245 83
* 6 111
+ 5247 17
= 5248 2053
+ 58 126
= 5250 2053
= 8 126
imp 5252 83
all 5253
imp 5254 83
imp 5251 5255
imp 5249 5256
imp 5246 5257
= 470 227
imp 5259 83
all 5260
imp 5261 83
* 167 5
+ 5263 111
= 5264 2374
* 167 1
+ 5266 471
= 5267 2374
imp 5268 203
imp 5265 5269
imp 5262 5270
all 5271
= 2614 469
imp 5273 83
all 5274
imp 5275 83
* 227 5
+ 5277 126
= 5278 2686
+ 232 17
= 5280 2686
imp 5281 203
imp 5279 5282
imp 5276 5283
all 5284
all 5285
= 478 2711
= 481 2711
imp 5288 203
imp 5287 5289
imp 476 5290
all 5291
all 5292
all 5293
v n11
= 478 5295
= 481 5295
imp 5297 203
imp 5296 5298
imp 476 5299
all 5300
all 5301
all 5302
all 5303
spec 490 728 872
spec 5304 1 5305
spec 5294 5 5306
spec 5286 111 5307
spec 5272 17 5308
spec 5258 126 5309
mp 172 5310 872
mp 5223 5311 872
mp 5217 5312 872
mp 4807 5242 5313
= 2614 167
imp 5315 83
all 5316
imp 5317 83
* 6 471
+ 5319 126
= 5320 2053
+ 58 17
= 5322 2053
imp 5323 5238
imp 5321 5324
imp 5318 5325
= 2637 227
imp 5327 83
all 5328
imp 5329 83
+ 5263 471
= 5331 2374
+ 5266 111
= 5333 2374
imp 5334 203
imp 5332 5335
imp 5330 5336
all 5337
s 2053
+ 5339 1
= 5340 469
imp 5341 83
all 5342
imp 5343 83
+ 5277 728
= 5345 2686
imp 5346 5282
imp 5344 5347
all 5348
all 5349
spec 5294 111 5306
spec 5350 5 5351
spec 5338 126 5352
spec 5326 17 5353
mp 5214 5354 872
mp 5217 5355 872
mp 5223 5356 872
mp 5230 5314 5357
mp 5207 872 5358
+ 5215 5
= 5216 5360
= 3799 42
imp 5362 5207
= 3450 13
imp 5364 5114
all 5365
spec 46 111 872
spec 5366 5 5367
spec 5363 5215 5368
= 5320 1
= 2053 1
= 5248 5322
refl 126
law 5373
subst 1039 126 17 5358 5374
refl 5222
law 5376
subst 5372 17 126 5375 5377
= 1 5248
subst 5379 5222 728 872 5377
subst 5371 5222 5360 5378 5380
subst 5370 728 5360 5381 872
mp 5361 5369 5382
mp 512 5359 5383
intro 5384
intro 5385
mp 5223 872 872
intro 5387
intro 5388
mp 5225 872 5389
intro 5390
dne 5391
mp 5223 5386 5392
intro 5393
mp 172 872 872
intro 5395
intro 5396
mp 5225 872 5397
intro 5398
dne 5399
mp 172 5394 5400
intro 5401
+ 4416 17
= 5403 2053
imp 5404 83
imp 1537 5405
imp 5406 83
subst 5407 471 192 872 872
mp 5226 5402 5408
intro 5409
mp 5217 872 872
intro 5411
intro 5412
mp 5219 872 5413
intro 5414
dne 5415
mp 5217 5410 5416
intro 5417
mp 5214 872 872
intro 5419
intro 5420
mp 5219 872 5421
intro 5422
dne 5423
mp 5214 5418 5424
intro 5425
= 2614 5
imp 5427 83
all 5428
imp 5429 83
+ 4490 126
= 5431 2053
imp 5432 83
imp 5430 5433
imp 5434 83
subst 5435 471 192 872 872
mp 5220 5426 5436
mp 5210 872 5437
intro 5438
gen 5439
mp 5196 5206 5440
intro 5441
dne 5442
intro 5443
intro 5444
gen 5445
gen 5446
gen 5447
gen 5448
gen 5449
gen 5450
mp 524 5193 5451
intro 5452
* 472 17
+ 5454 126
s 5455
+ 5456 1
= 5457 5455
imp 5458 83
all 5459
imp 5460 83
spec 180 478 872
* 472 5
+ 5463 111
+ 5464 1
= 5465 5455
imp 5466 83
all 5467
imp 5468 83
= 5457 5464
imp 5470 83
all 5471
imp 5472 83
* 2636 111
+ 5474 471
s 5475
+ 5476 1
* 2636 17
+ 5478 126
= 5477 5479
imp 5480 83
all 5481
imp 5482 83
+ 5479 1
= 5484 5
imp 5485 83
all 5486
imp 5487 83
= 5477 5
imp 5489 83
all 5490
imp 5491 83
imp 5488 5492
imp 5483 5493
* 5339 126
+ 5495 728
s 5496
+ 5497 1
= 5498 17
imp 5499 83
all 5500
imp 5501 83
= 5498 5
imp 5503 83
all 5504
imp 5505 83
imp 107 5506
imp 5502 5507
all 5508
s 478
spec 124 5510 872
spec 5509 481 5511
spec 5494 478 5512
+ 5454 472
+ 5514 1
= 5515 5464
imp 5516 83
all 5517
imp 5518 83
= 5457 5514
imp 5520 83
all 5521
imp 5522 83
+ 5474 2636
= 5477 5524
imp 5525 83
all 5526
imp 5527 83
+ 5524 1
= 5529 5
imp 5530 83
all 5531
imp 5532 83
imp 5533 5492
imp 5528 5534
+ 477 469
spec 5509 5536 5511
spec 5535 481 5537
+ 5454 469
+ 5539 1
= 5540 5514
imp 5541 83
all 5542
imp 5543 83
= 5457 5539
imp 5545 83
all 5546
imp 5547 83
+ 5474 472
= 5477 5549
imp 5550 83
all 5551
imp 5552 83
+ 5549 1
= 5554 5
imp 5555 83
all 5556
imp 5557 83
imp 5558 5492
imp 5553 5559
+ 477 227
spec 5509 5561 5511
spec 5560 5536 5562
= 5510 5561
= 5456 1
imp 5565 5492
spec 109 5510 872
spec 5566 5561 5567
= 1 5539
addS 477 111
law 5570
refl 5561
law 5572
subst 5569 5561 5510 5571 5573
mp 5564 5568 5574
mp 5548 5563 5575
+ 5454 1
= 5577 5454
imp 5578 83
all 5579
imp 5580 83
+ 5474 1
= 5582 5474
imp 5583 83
all 5584
imp 5585 83
+ 5474 5
= 5554 5587
imp 5588 83
all 5589
imp 5590 83
imp 5430 5591
imp 5586 5592
+ 5495 1
= 5594 5495
imp 5595 83
all 5596
imp 5597 83
+ 5495 17
+ 5599 1
+ 5495 5
= 5600 5601
imp 5602 83
all 5603
imp 5604 83
imp 107 5605
imp 5598 5606
all 5607
s 2374
* 5609 471
+ 5610 1
= 5611 111
imp 5612 83
all 5613
imp 5614 83
+ 5610 17
+ 5616 1
= 5617 134
imp 5618 83
all 5619
imp 5620 83
imp 107 5621
imp 5615 5622
all 5623
all 5624
spec 143 477 872
spec 5625 477 5626
spec 5608 227 5627
spec 5593 469 5628
spec 91 477 872
mp 5581 5629 5630
mp 476 5631 872
mp 5544 5576 5632
mp 5523 5538 5633
+ 5463 1
= 5635 5464
imp 5636 83
all 5637
imp 5638 83
= 5515 5463
imp 5640 83
all 5641
imp 5642 83
= 5529 5478
imp 5644 83
all 5645
imp 5646 83
+ 5478 1
= 5648 5
imp 5649 83
all 5650
imp 5651 83
imp 5652 5533
imp 5647 5653
+ 5495 5339
+ 5655 1
= 5656 17
imp 5657 83
all 5658
imp 5659 83
= 5656 5
imp 5661 83
all 5662
imp 5663 83
imp 107 5664
imp 5660 5665
all 5666
spec 124 5536 872
spec 5667 480 5668
spec 5654 481 5669
* 472 167
+ 5671 1
= 5672 5463
imp 5673 83
all 5674
imp 5675 83
= 5515 5671
imp 5677 83
all 5678
imp 5679 83
* 2636 227
= 5529 5681
imp 5682 83
all 5683
imp 5684 83
+ 5681 1
= 5686 5
imp 5687 83
all 5688
imp 5689 83
imp 5690 5533
imp 5685 5691
* 469 6
spec 5667 5693 5668
spec 5692 480 5694
= 5536 5693
= 5514 1
imp 5697 5533
spec 109 5536 872
spec 5698 5693 5699
= 1 5671
mulS 469 5
law 5702
refl 5693
law 5704
subst 5701 5693 5536 5703 5705
mp 5696 5700 5706
mp 5680 5695 5707
= 2614 472
imp 5709 83
all 5710
imp 5711 83
= 2637 2636
imp 5713 83
all 5714
imp 5715 83
* 2636 5
= 5686 5717
imp 5718 83
all 5719
imp 5720 83
imp 1537 5721
imp 5716 5722
= 5340 5339
imp 5724 83
all 5725
imp 5726 83
* 5339 17
+ 5728 1
* 5339 5
= 5729 5730
imp 5731 83
all 5732
imp 5733 83
imp 107 5734
imp 5727 5735
all 5736
+ 5609 1
= 5738 111
imp 5739 83
all 5740
imp 5741 83
* 5609 17
+ 5743 1
= 5744 147
imp 5745 83
all 5746
imp 5747 83
imp 107 5748
imp 5742 5749
all 5750
all 5751
spec 156 469 872
spec 5752 469 5753
spec 5737 6 5754
spec 5723 1 5755
spec 91 469 872
mp 5712 5756 5757
mp 185 5758 872
mp 5676 5708 5759
mp 5643 5670 5760
= 481 481
spec 5637 17 872
refl 481
law 5764
mp 5762 5763 5765
intro 5766
mp 5639 5761 5767
mp 5519 5634 5768
mp 5473 5513 5769
= 481 478
= 5464 1
imp 5772 5488
spec 109 481 872
spec 5773 478 5774
= 1 5455
refl 478
law 5777
subst 5776 478 471 872 5778
subst 5772 471 478 5779 872
mp 5771 5775 5780
mp 5469 5770 5781
mp 5461 5462 5782
intro 5783
mp 185 5784 1571
intro 5785
dne 5786
intro 5787
intro 5788
intro 5789
gen 5790
gen 5791
gen 5792
gen 5793
gen 5794
gen 5795
mp 491 5453 5796
intro 5797
imp 355 83
spec 209 1 872
spec 208 5 5800
imp 4007 3852
spec 205 5 872
spec 5802 1 5803
mp 199 5804 872
mp 203 5801 5805
spec 4777 1 4778
subst 355 1 5 872 1086
mp 103 5807 5808
mp 107 872 5809
intro 5810
mp 5799 5806 5811
intro 5812
gen 5813
gen 5814
mp 468 5798 5815
intro 5816
= 643 3915
imp 5818 83
all 5819
imp 5820 83
imp 5821 83
all 5822
imp 5823 83
= 1988 2912
imp 5825 83
all 5826
imp 5827 83
imp 5828 83
all 5829
imp 5830 83
spec 5829 1 872
= 445 443
spec 5819 5 872
+ 126 2619
= 1 5835
refl 443
law 5837
subst 5836 443 445 872 5838
mp 5833 5834 5839
intro 5840
mp 5821 5832 5841
intro 5842
mp 5831 872 5843
intro 5844
gen 5845
mp 448 872 5846
intro 5847
dne 5848
mp 5824 872 5849
intro 5850
gen 5851
mp 451 872 5852
intro 5853
dne 5854
intro 5855
gen 5856
gen 5857
gen 5858
mp 465 5817 5859
intro 5860
= 444 111
imp 5862 83
all 5863
imp 5864 83
+ 111 145
= 444 5866
imp 5867 83
all 5868
imp 5869 83
= 444 145
imp 5871 83
all 5872
imp 5873 83
= 565 4105
imp 5875 83
all 5876
imp 5877 83
= 565 126
imp 5879 83
all 5880
imp 5881 83
imp 5878 5882
imp 4149 5883
= 731 18
imp 5885 83
all 5886
imp 5887 83
= 731 17
imp 5889 83
all 5890
imp 5891 83
imp 5888 5892
imp 4190 5893
all 5894
spec 424 111 872
spec 5895 17 5896
spec 5884 147 5897
= 147 147
spec 5872 5 872
refl 147
law 5901
mp 5899 5900 5902
intro 5903
mp 5874 5898 5904
= 309 426
spec 5868 1 872
= 442 1
= 1 5866
refl 426
law 5910
subst 5909 426 427 872 5911
+ 0 442
= 1 5913
= 5913 1
+ 0 4416
spec 3 4416 872
= 5913 2
* 1 126
= 444 5919
spec 66 111 872
spec 5920 1 5921
refl 427
law 5923
subst 5918 309 4416 5922 5924
subst 5915 5916 4416 5917 5925
subst 5914 427 4416 5926 5924
subst 5908 4416 427 5927 5922
subst 5908 427 426 5912 5928
mp 5906 5907 5929
intro 5930
mp 5870 5905 5931
mp 5865 872 5932
intro 5933
gen 5934
mp 430 872 5935
intro 5936
dne 5937
mp 407 872 5938
intro 5939
gen 5940
mp 433 872 5941
intro 5942
dne 5943
intro 5944
gen 5945
gen 5946
mp 441 5861 5947
intro 5948
= 309 3944
imp 5950 83
all 5951
imp 5952 83
= 444 17
imp 5954 83
all 5955
imp 5956 83
= 444 18
imp 5958 83
all 5959
imp 5960 83
imp 5961 2475
imp 5957 5962
= 565 17
imp 5964 83
all 5965
imp 5966 83
= 565 18
imp 5968 83
all 5969
imp 5970 83
imp 5971 4149
imp 5967 5972
all 5973
spec 419 17 872
spec 5974 1 5975
spec 5963 5 5976
mp 415 5977 872
spec 1352 1 1353
subst 2475 8 13 5979 872
mp 5953 5978 5980
intro 5981
intro 5982
gen 5983
gen 5984
gen 5985
mp 425 5949 5986
intro 5987
= 444 596
imp 5989 83
all 5990
= 565 111
imp 5992 83
all 5993
imp 5994 83
+ 4318 1
= 5996 126
imp 5997 83
all 5998
imp 5999 83
refl 17
law 6001
subst 307 17 0 872 6002
spec 86 126 872
subst 4190 0 17 6003 6004
intro 6005
= 112 0
imp 6007 83
all 6008
imp 6009 83
spec 402 17 872
+ 0 126
= 4048 6012
imp 6013 83
all 6014
imp 6015 83
+ 0 5
= 4523 6017
imp 6018 83
all 6019
imp 6020 83
= 127 0
imp 6022 83
all 6023
imp 6024 83
imp 6021 6025
+ 4118 1
= 6027 18
imp 6028 83
all 6029
imp 6030 83
imp 6031 4703
all 6032
spec 165 17 872
spec 6033 0 6034
spec 6026 111 6035
= 5996 6012
imp 6037 83
all 6038
imp 6039 83
= 4048 4318
imp 6041 83
all 6042
imp 6043 83
+ 471 126
= 4062 6045
imp 6046 83
all 6047
imp 6048 83
+ 6045 1
= 6050 5
imp 6051 83
all 6052
imp 6053 83
imp 6054 4074
imp 6049 6055
+ 0 111
spec 4089 596 4090
spec 6056 6057 6058
= 564 596
= 4047 1
imp 6061 4074
spec 109 564 872
spec 6062 596 6063
= 1 4318
spec 3800 17 3801
refl 596
law 6067
subst 6065 596 564 6066 6068
mp 6060 6064 6069
mp 6044 6059 6070
= 127 6012
imp 6072 83
all 6073
imp 6074 83
= 6050 471
imp 6076 83
all 6077
imp 6078 83
imp 4104 6054
imp 6079 6080
+ 728 471
+ 6082 1
= 6083 17
imp 6084 83
all 6085
imp 6086 83
= 6083 5
imp 6088 83
all 6089
imp 6090 83
imp 107 6091
imp 6087 6092
all 6093
spec 124 596 872
spec 6094 111 6095
spec 6081 6057 6096
mp 6000 6097 872
= 111 6057
imp 2630 4104
spec 109 111 872
spec 6100 6057 6101
= 1 6012
spec 3 111 872
refl 6057
law 6105
subst 6103 6057 111 6104 6106
mp 6099 6102 6107
mp 6075 6098 6108
mp 6040 6071 6109
mp 6016 6036 6110
mp 6010 6011 6111
mp 264 6006 6112
intro 6113
= 2625 126
imp 6115 83
all 6116
imp 6117 83
= 5996 562
imp 6119 83
all 6120
imp 6121 83
= 6050 4474
imp 6123 83
all 6124
imp 6125 83
+ 4474 1
= 6127 5
imp 6128 83
all 6129
imp 6130 83
imp 6131 6054
imp 6126 6132
spec 6094 444 6095
spec 6133 111 6134
= 596 444
= 4318 1
imp 6137 6054
spec 109 596 872
spec 6138 444 6139
= 1 562
refl 444
law 6142
subst 6141 444 596 872 6143
mp 6136 6140 6144
mp 6122 6135 6145
= 4808 126
imp 6147 83
all 6148
imp 6149 83
= 2625 2619
imp 6151 83
all 6152
imp 6153 83
= 6127 2642
imp 6155 83
all 6156
imp 6157 83
+ 2642 1
= 6159 5
imp 6160 83
all 6161
imp 6162 83
imp 6163 6131
imp 6158 6164
+ 3407 1
= 6166 17
imp 6167 83
all 6168
imp 6169 83
= 6166 5
imp 6171 83
all 6172
imp 6173 83
imp 107 6174
imp 6170 6175
all 6176
spec 124 444 872
spec 6177 442 6178
spec 6165 111 6179
= 3461 728
imp 6181 83
all 6182
imp 6183 83
= 6127 729
imp 6185 83
all 6186
imp 6187 83
imp 107 6188
imp 6184 6189
= 3709 2053
imp 6191 83
all 6192
imp 6193 83
+ 3415 1
= 6195 2375
imp 6196 83
all 6197
imp 6198 83
imp 107 6199
imp 6194 6200
all 6201
= 3764 111
imp 6203 83
all 6204
imp 6205 83
+ 3412 1
= 6207 147
imp 6208 83
all 6209
imp 6210 83
imp 107 6211
imp 6206 6212
all 6213
all 6214
spec 156 126 872
spec 6215 126 6216
spec 6202 1 6217
spec 6190 5 6218
spec 91 126 872
mp 4115 6219 6220
mp 203 6221 5805
mp 6154 6180 6222
= 442 111
= 2619 1
imp 6225 6163
spec 109 442 872
spec 6226 111 6227
mp 6224 6228 872
mp 6150 6223 6229
mp 6118 6146 6230
mp 6000 6114 6231
mp 5995 872 6232
intro 6233
= 731 126
imp 6235 83
all 6236
imp 6237 83
spec 6236 1 872
= 3915 4318
+ 1 729
= 6241 3799
= 729 126
imp 6242 6243
+ 1 3415
= 6245 13
= 3415 5
imp 6246 6247
all 6248
spec 46 565 872
spec 6249 111 6250
spec 6244 126 6251
= 730 1
+ 2619 565
+ 2642 729
= 6255 1
* 471 25
* 728 134
= 6258 1
= 6258 731
refl 6257
law 6261
subst 6260 25 5 872 6262
subst 6259 562 4318 872 6263
= 1 6258
* 728 112
+ 2642 731
= 6266 6267
* 2053 8
+ 2375 2377
= 6269 6270
all 6271
spec 74 471 872
spec 6272 17 6273
spec 6268 1 6274
subst 6265 6257 6254 6275 6262
subst 6256 6257 4318 6264 6276
= 730 6241
= 1 2642
refl 2619
law 6280
subst 6279 2619 126 872 6281
refl 3915
law 6283
subst 6278 126 2619 6282 6284
subst 6253 6254 4318 6277 6285
mp 6240 6252 6286
mp 5992 6239 6287
intro 6288
mp 6238 872 6289
intro 6290
gen 6291
mp 106 872 6292
intro 6293
dne 6294
mp 5995 872 6295
intro 6296
mp 199 6234 6297
intro 6298
dne 6299
mp 5995 872 6300
intro 6301
gen 6302
mp 5991 872 6303
intro 6304
dne 6305
mp 5957 872 6306
intro 6307
gen 6308
mp 406 872 6309
intro 6310
dne 6311
intro 6312
intro 6313
gen 6314
gen 6315
gen 6316
mp 420 5988 6317
intro 6318
spec 213 1 872
spec 212 0 6320
mp 401 6321 872
mp 96 6322 4718
intro 6323
gen 6324
mp 403 6319 6325
intro 6326
spec 1709 1 872
subst 327 5 383 872 1115
= 1460 1
= 1463 1
+ 1 55
= 1466 8
spec 56 1 872
refl 6332
law 6335
subst 6333 55 1 6334 6336
+ 1 1296
= 1463 6338
refl 1336
law 6340
subst 6339 55 1 6334 6341
subst 6331 6332 383 6337 6342
spec 1337 1 1343
subst 6330 1336 383 6343 6344
= 843 64
subst 6346 353 1249 1395 1654
subst 1574 1335 383 6345 6347
subst 1574 383 5 6329 6348
mp 388 6328 6349
intro 6350
mp 1711 872 6351
intro 6352
gen 6353
mp 386 872 6354
intro 6355
dne 6356
intro 6357
mp 392 872 6358
spec 1110 1 872
subst 1652 365 5 872 1654
subst 513 365 383 6348 6361
mp 384 6360 6362
intro 6363
mp 1112 872 6364
intro 6365
gen 6366
mp 390 872 6367
intro 6368
dne 6369
intro 6370
mp 393 6359 6371
intro 6372
gen 6373
mp 397 6327 6374
intro 6375
= 8 51
imp 6377 83
all 6378
imp 6379 83
spec 212 51 6320
spec 351 1 872
spec 350 51 6382
mp 374 872 872
intro 6384
intro 6385
mp 376 872 6386
intro 6387
dne 6388
spec 225 51 872
mp 360 6389 6390
mp 364 872 872
intro 6392
intro 6393
mp 372 6391 6394
intro 6395
dne 6396
mp 364 6383 6397
mp 6380 6381 6398
mp 219 6399 4723
intro 6400
intro 6401
gen 6402
gen 6403
mp 382 6376 6404
intro 6405
+ 1355 1
= 6407 1351
imp 6408 83
all 6409
imp 6410 83
= 4523 18
imp 6412 83
all 6413
imp 6414 83
imp 6415 4037
all 6416
spec 165 5 872
spec 6417 1 6418
spec 163 51 6419
= 168 1351
imp 6421 83
all 6422
imp 6423 83
= 6407 167
imp 6425 83
all 6426
imp 6427 83
+ 111 51
+ 6429 1
= 6430 227
imp 6431 83
all 6432
imp 6433 83
= 6430 5
imp 6435 83
all 6436
imp 6437 83
imp 1537 6438
imp 6434 6439
+ 126 51
+ 6441 1
= 6442 17
imp 6443 83
all 6444
imp 6445 83
= 6442 5
imp 6447 83
all 6448
imp 6449 83
imp 107 6450
imp 6446 6451
all 6452
spec 124 1351 872
spec 6453 6 6454
spec 6440 1457 6455
= 1351 6
imp 1357 6438
spec 109 1351 872
spec 6458 6 6459
= 1 167
refl 6
law 6462
subst 6461 6 1250 1374 6463
subst 1357 1250 6 6464 1354
mp 6457 6460 6465
mp 6428 6456 6466
= 7 1351
imp 6468 83
all 6469
imp 6470 83
imp 185 1537
imp 5246 6472
spec 3892 192 3893
spec 6473 1457 6474
mp 172 6475 872
= 192 1457
= 6 1
imp 6478 185
spec 109 192 872
spec 6479 1457 6480
= 1 1351
spec 15 1 872
spec 14 51 6483
refl 1457
law 6485
subst 6482 1457 215 6484 6486
= 1351 1
s 2569
= 1359 192
add0 1
law 6491
refl 6489
law 6493
subst 6490 2569 1 6492 6494
addS 1 0
law 6496
subst 6488 6489 192 6495 6497
subst 6482 1457 192 6498 6486
subst 6478 1457 215 6484 6499
subst 6478 215 1457 6487 6500
mp 6477 6481 6501
mp 6471 6476 6502
mp 6424 6467 6503
mp 6411 6420 6504
intro 6505
gen 6506
gen 6507
mp 352 6406 6508
intro 6509
= 250 126
imp 6511 83
imp 249 6512
imp 6513 83
imp 6514 83
all 6515
imp 6516 83
imp 6517 83
all 6518
imp 6519 83
imp 219 6520
spec 262 5 872
spec 6521 1 6522
mp 219 6523 4723
imp 321 83
all 6525
imp 6526 83
imp 4903 83
all 6528
imp 6529 83
spec 6528 1 872
imp 280 4903
imp 511 4929
all 6533
imp 5023 4956
all 6535
all 6536
spec 325 111 872
spec 6537 17 6538
spec 6534 5 6539
spec 6532 1 6540
mp 254 6541 872
mp 321 6531 6542
intro 6543
mp 6530 872 6544
intro 6545
gen 6546
mp 256 872 6547
intro 6548
dne 6549
mp 6527 872 6550
intro 6551
gen 6552
mp 259 6524 6553
intro 6554
dne 6555
mp 347 872 6556
intro 6557
= 5 5
imp 190 6559
+ 59 17
= 6561 17
imp 6562 83
all 6563
imp 6564 83
imp 6565 83
imp 185 6566
imp 6567 83
imp 219 6568
imp 6569 83
imp 6560 6570
imp 6571 83
spec 345 5 872
intro 1115
mp 6560 872 6574
spec 1778 1 1779
mp 219 6576 872
mp 1776 6577 4231
intro 6578
dne 6579
intro 6580
mp 6569 6575 6581
intro 6582
mp 6572 6573 6583
intro 6584
mp 347 872 6585
intro 6586
mp 191 6558 6587
intro 6588
dne 6589
gen 6590
gen 6591
mp 349 6510 6592
intro 6593
spec 1778 17 1779
= 215 167
imp 6596 83
all 6597
imp 6598 83
imp 185 219
imp 6599 6600
spec 2093 192 2094
spec 6601 17 6602
spec 2101 1 2102
mp 96 6604 4718
mp 225 6603 6605
mp 249 872 872
intro 6607
intro 6608
mp 253 872 6609
intro 6610
dne 6611
mp 249 6606 6612
mp 270 6595 6613
mp 2831 6614 6003
intro 6615
dne 6616
intro 6617
mp 308 872 6618
mp 249 872 6612
spec 312 5 872
mp 253 872 5038
intro 6622
dne 6623
mp 251 6621 6624
intro 6625
mp 314 6620 6626
intro 6627
intro 6628
mp 318 6619 6629
intro 6630
intro 6631
gen 6632
gen 6633
gen 6634
gen 6635
mp 326 6594 6636
intro 6637
imp 4842 83
imp 511 83
all 6640
imp 6641 83
imp 2230 6642
imp 6643 83
imp 2226 6644
imp 6645 83
imp 6646 83
all 6647
imp 6648 83
spec 6647 5 872
imp 280 5013
imp 511 4917
all 6652
imp 5023 4943
all 6654
all 6655
spec 291 111 872
spec 6656 17 6657
spec 6653 5 6658
spec 6651 1 6659
mp 254 6660 872
mp 287 6650 6661
intro 6662
mp 6649 872 6663
intro 6664
gen 6665
mp 256 872 6666
intro 6667
dne 6668
mp 6639 872 6669
intro 6670
gen 6671
mp 259 6524 6672
intro 6673
dne 6674
mp 304 872 6675
intro 6676
imp 190 2504
+ 2559 1
= 6679 17
imp 6680 83
imp 332 6681
imp 6682 83
imp 6683 83
all 6684
imp 6685 83
imp 219 6686
imp 6687 83
imp 6678 6688
imp 6689 83
spec 302 0 872
mp 6678 872 2556
mp 6687 6692 6581
intro 6693
mp 6690 6691 6694
intro 6695
mp 304 872 6696
intro 6697
mp 191 6677 6698
intro 6699
dne 6700
gen 6701
gen 6702
mp 306 6638 6703
intro 6704
mp 266 872 6618
spec 281 1 872
mp 254 6707 872
intro 6708
intro 6709
mp 284 6706 6710
intro 6711
intro 6712
gen 6713
gen 6714
gen 6715
gen 6716
mp 292 6705 6717
intro 6718
spec 220 1 872
mp 219 6720 872
imp 4836 83
all 6722
imp 6723 83
imp 4848 83
all 6725
imp 6726 83
subst 327 5 192 872 1115
= 7 167
imp 6729 83
all 6730
imp 6731 83
+ 5266 5
= 6733 126
imp 6734 83
all 6735
imp 6736 83
imp 6737 83
imp 6732 6738
imp 6739 83
imp 6740 83
all 6741
spec 244 1 872
spec 243 17 6743
= 7 469
imp 6745 83
all 6746
imp 6747 83
+ 5277 1
= 6749 471
imp 6750 83
imp 6748 6751
imp 6752 83
imp 6753 83
all 6754
imp 6755 83
imp 6756 83
all 6757
imp 6758 83
= 7 472
imp 6760 83
all 6761
imp 6762 83
+ 477 1
= 6764 728
imp 6765 83
imp 6763 6766
imp 6767 83
imp 6768 83
all 6769
imp 6770 83
imp 6771 83
all 6772
imp 6773 83
spec 6772 1 872
= 168 227
imp 6776 83
all 6777
imp 6778 83
imp 6779 6735
imp 6780 83
spec 6754 5 872
mp 6779 872 872
mp 6734 6783 872
intro 6784
mp 6781 6782 6785
intro 6786
mp 6756 6775 6787
intro 6788
mp 6774 872 6789
intro 6790
gen 6791
mp 6736 872 6792
intro 6793
dne 6794
intro 6795
mp 6737 872 872
intro 6797
intro 6798
mp 6739 872 6799
intro 6800
dne 6801
mp 6737 6796 6802
intro 6803
mp 6732 872 872
intro 6805
intro 6806
mp 6739 872 6807
intro 6808
dne 6809
mp 6732 6804 6810
intro 6811
mp 6740 6812 872
mp 6759 872 6813
intro 6814
gen 6815
mp 6742 6744 6816
intro 6817
dne 6818
subst 6727 192 5 6728 6819
mp 6724 872 6820
intro 6821
gen 6822
mp 195 6721 6823
intro 6824
dne 6825
intro 6826
gen 6827
gen 6828
mp 263 6719 6829
intro 6830
= 233 167
imp 6832 83
all 6833
imp 6834 83
imp 6835 83
imp 231 6836
imp 6837 83
imp 6838 83
all 6839
imp 6840 83
imp 243 6841
all 6842
= 6733 0
imp 6844 83
all 6845
imp 6846 83
imp 6847 83
imp 6732 6848
imp 6849 83
imp 6850 83
all 6851
imp 6852 83
ind 243
+ 58 0
= 6855 0
imp 6856 83
all 6857
imp 6858 83
imp 6859 83
imp 225 6860
imp 6861 83
spec 6851 0 872
spec 225 1 872
mp 225 872 6864
* 192 0
+ 6866 0
= 6867 0
spec 6857 0 872
* 6 0
+ 6870 0
= 6871 1
mul0 192
law 6873
add0 6866
law 6875
subst 6872 6866 0 6874 6876
mp 6868 6869 6877
intro 6878
mp 6859 6865 6879
intro 6880
mp 6862 6863 6881
intro 6882
mp 6853 6854 6883
+ 480 5
= 6885 227
imp 6886 83
all 6887
imp 6888 83
imp 6889 83
imp 6748 6890
imp 6891 83
imp 6892 83
all 6893
imp 6894 83
mp 237 872 872
intro 6896
intro 6897
mp 239 872 6898
intro 6899
dne 6900
* 472 1
+ 6902 5
= 6903 469
imp 6904 83
all 6905
imp 6906 83
imp 6907 83
imp 6763 6908
imp 6909 83
imp 6910 83
all 6911
imp 6912 83
= 6 227
imp 6914 83
s 167
+ 6916 1
= 6917 469
imp 6918 83
all 6919
imp 6920 83
+ 480 167
= 6922 227
imp 6923 83
all 6924
imp 6925 83
imp 6926 83
imp 6921 6927
imp 6928 83
spec 6911 6 872
= 168 469
imp 6931 83
all 6932
imp 6933 83
imp 1350 83
s 227
+ 6936 1
= 6937 5
imp 6938 83
all 6939
imp 6940 83
imp 6935 6941
imp 1537 6942
spec 209 6 872
spec 6943 227 6944
mp 6934 6945 872
mp 6915 6946 872
mp 6921 872 6947
+ 232 6
= 6949 167
spec 6924 1 872
+ 477 167
= 6952 1
s 233
+ 477 17
s 6955
= 6956 192
refl 6954
law 6958
subst 6957 233 17 872 6959
addS 232 5
law 6961
subst 6953 6954 167 6960 6962
mp 6950 6951 6963
intro 6964
mp 6926 6948 6965
intro 6966
mp 6929 6930 6967
intro 6968
mp 6913 872 6969
intro 6970
+ 480 0
= 6972 227
imp 6973 83
all 6974
imp 6975 83
imp 6976 83
imp 2084 6977
imp 6978 83
spec 6911 0 872
spec 225 111 872
mp 2084 872 6981
* 227 192
+ 6983 0
= 6984 167
spec 6974 192 872
+ 5693 0
= 6987 1
+ 232 227
= 5536 1
+ 64 1
+ 64 167
= 6991 6992
= 1 469
subst 6461 6 227 872 6463
refl 227
law 6996
subst 6994 227 6 6995 6997
+ 58 6
refl 6999
law 7000
subst 6993 6 227 6998 7001
subst 6990 6949 167 6963 7002
mulS 227 1
law 7004
add0 6983
law 7006
subst 6988 6983 6989 7005 7007
subst 6988 6989 167 7003 7008
mp 6985 6986 7009
intro 7010
mp 6976 6982 7011
intro 7012
mp 6979 6980 7013
intro 7014
mp 6913 872 7015
intro 7016
mp 6915 6971 7017
intro 7018
dne 7019
mp 6913 872 7020
intro 7021
gen 7022
mp 236 6901 7023
intro 7024
dne 7025
intro 7026
mp 231 872 872
intro 7028
intro 7029
mp 239 872 7030
intro 7031
dne 7032
mp 231 7027 7033
mp 6895 872 7034
intro 7035
gen 7036
mp 242 872 7037
intro 7038
dne 7039
intro 7040
gen 7041
mp 6843 6884 7042
gen 7043
mp 245 6831 7044
intro 7045
gen 6605
mp 226 7046 7047
intro 7048
spec 197 1 872
mp 191 7050 6579
intro 7051
gen 7052
mp 221 7049 7053
intro 7054
spec 3892 1 3893
spec 3946 5 7056
imp 514 1537
imp 120 7058
spec 209 5 872
spec 7059 1 7060
mp 107 7061 872
mp 186 7062 872
mp 185 7057 7063
mp 203 7064 872
mp 3971 3972 7065
intro 7066
dne 7067
intro 7068
intro 7069
gen 7070
gen 7071
mp 214 7055 7072
intro 7073
mp 191 7050 872
= 470 111
imp 7076 83
all 7077
imp 7078 83
spec 7077 1 872
+ 469 5
= 7081 1
= 1 132
refl 134
law 7084
subst 7083 134 17 872 7085
subst 307 17 134 7086 6002
= 7081 127
+ 51 3506
+ 111 192
+ 126 6
= 1 7091
= 7091 1
+ 111 215
+ 126 1250
= 7095 1
+ 51 112
+ 51 4105
= 7098 215
spec 3800 1 3801
refl 7097
law 7101
subst 7099 112 3506 7100 7102
+ 126 215
+ 51 127
= 7104 7105
+ 471 8
+ 5 3449
= 7107 7108
all 7109
spec 34 111 872
spec 7110 51 7111
spec 7106 1 7112
subst 7096 7097 7089 7103 7113
= 7091 127
refl 7090
law 7116
subst 7115 192 215 6500 7117
subst 7093 7094 7089 7114 7118
subst 7092 7090 7089 7119 7117
+ 51 111
+ 7121 1
+ 51 126
+ 7123 5
= 7124 1
+ 7123 1
= 7126 7105
spec 1281 111 1282
spec 7127 1 7128
subst 7125 7097 7089 7103 7129
= 7081 13
= 469 1
spec 3800 51 3801
= 1 6441
= 6441 1
s 3299
s 4359
= 7137 192
refl 7136
law 7139
subst 7138 3299 111 3301 7140
addS 111 0
law 7142
subst 7135 7136 227 7141 7143
refl 6429
law 7145
subst 7134 6429 227 7144 7146
subst 7132 6429 7121 7133 7147
refl 492
law 7149
subst 7131 227 7121 7148 7150
subst 7082 7122 7089 7130 7151
subst 7082 7089 7090 7120 7152
subst 7088 192 5 6728 7153
subst 7082 134 17 7087 7154
mp 1947 7080 7155
intro 7156
mp 7079 872 7157
intro 7158
gen 7159
mp 195 7075 7160
intro 7161
dne 7162
mp 1950 872 7163
intro 7164
= 111 112
subst 7166 0 1 4231 4237
subst 4223 25 5 872 7167
mp 37 872 7168
intro 7169
dne 7170
mp 1950 872 7171
intro 7172
mp 191 7165 7173
intro 7174
dne 7175
mp 1950 872 7176
intro 7177
gen 7178
mp 106 872 7179
intro 7180
dne 7181
intro 7182
intro 7183
gen 7184
gen 7185
mp 210 7074 7186
intro 7187
imp 185 83
= 8 167
imp 7190 83
all 7191
imp 7192 83
imp 7189 7193
all 7194
imp 205 7195
all 7196
imp 96 83
imp 7198 401
all 7199
ind 205
mp 96 872 4718
intro 7202
dne 7203
intro 7204
gen 7205
mp 7200 7201 7206
= 25 227
imp 7208 83
all 7209
imp 7210 83
= 8 469
imp 7212 83
all 7213
imp 7214 83
spec 174 1 872
spec 173 17 7216
imp 3883 83
imp 7218 5255
spec 7219 1 872
imp 3883 5214
spec 174 17 872
spec 7221 1 7222
mp 120 7223 872
subst 2088 192 5 6728 7224
mp 1950 872 7225
intro 7226
mp 4007 7220 7227
mp 3852 7217 7228
subst 7215 192 5 6728 7229
mp 7211 872 7230
intro 7231
gen 7232
mp 195 7075 7233
intro 7234
dne 7235
mp 7193 872 7236
intro 7237
= 8 227
imp 7239 83
all 7240
imp 7241 83
spec 96 6 872
subst 7242 0 1 4231 7243
mp 7193 872 7244
intro 7245
mp 191 7238 7246
intro 7247
dne 7248
intro 7249
gen 7250
intro 7251
gen 7252
mp 7197 7207 7253
mp 206 7188 7254
intro 7255
= 192 0
imp 7257 83
= 6 192
imp 7259 83
all 7260
imp 7261 83
imp 7258 7262
imp 197 7263
all 7264
imp 2504 83
= 0 192
imp 7267 83
all 7268
imp 7269 83
imp 7266 7270
ind 197
mp 2504 872 2555
intro 7273
dne 7274
intro 7275
mp 7271 7272 7276
= 192 192
spec 7260 1 872
refl 192
law 7280
mp 7278 7279 7281
intro 7282
intro 7283
intro 7284
gen 7285
mp 7265 7277 7286
mp 198 7256 7287
intro 7288
mp 185 7057 872
spec 109 1 872
spec 108 5 7291
mp 355 7292 3270
mp 203 7290 7293
mp 3971 3972 7294
intro 7295
intro 7296
gen 7297
gen 7298
mp 189 7289 7299
intro 7300
nz 1
law 7302
+ 5 192
= 7304 1358
+ 1 6
= 7306 2569
= 6 0
imp 7307 7308
+ 1 167
= 7310 13
= 167 5
imp 7311 7312
all 7313
spec 46 192 872
spec 7314 0 7315
spec 7309 5 7316
+ 17 6
= 7318 1
+ 167 5
= 7320 1
subst 7321 5 1358 4330 872
+ 51 13
= 1 7320
+ 1252 5
= 7325 1
+ 51 18
= 7327 215
refl 1279
law 7329
subst 7328 8 13 5979 7330
spec 1277 1 1283
subst 7326 1279 7323 7331 7332
= 7320 13
refl 7
law 7335
subst 7334 6 1250 1374 7336
subst 7321 1278 7323 7333 7337
subst 7324 7 7323 7338 7336
+ 5 215
+ 17 1250
= 7341 1
spec 1265 1 1271
subst 7342 1279 7323 7331 7343
= 7318 25
refl 7304
law 7346
subst 7345 192 215 6500 7347
subst 7319 7340 7323 7344 7348
subst 7319 7323 7 7339 7349
subst 7319 7 1358 7322 7350
mp 7305 7317 7351
mp 7257 7303 7352
mp 83 872 7353
intro 7354
gen 7355
mp 178 872 7356
intro 7357
dne 7358
intro 7359
gen 7360
mp 181 7301 7361
intro 7362
spec 5244 1 872
+ 227 5
= 7365 192
subst 327 5 25 4209 1115
= 7365 1
+ 51 42
s 25
s 134
= 1 7371
= 7371 1
+ 42 51
+ 623 51
= 7375 1
+ 1 1252
= 7340 1279
spec 34 1 872
spec 33 51 7379
spec 7378 17 7380
+ 1 1355
+ 5 6429
= 7383 8
spec 3507 51 3508
refl 7382
law 7386
subst 7384 1355 1252 7385 7387
= 3973 1267
spec 23 1 872
spec 22 17 7390
spec 7389 51 7391
subst 7376 7382 7377 7388 7392
subst 7376 7377 7369 7381 7393
s 42
= 1 7375
+ 42 0
s 7397
+ 623 0
s 7399
= 7400 192
add0 42
law 7402
refl 7398
law 7404
subst 7401 7397 42 7403 7405
addS 42 0
law 7407
subst 7376 7398 7395 7406 7408
refl 7374
law 7410
subst 7396 7374 7395 7409 7411
= 7371 192
refl 7370
law 7414
subst 7413 25 42 3509 7415
subst 7373 7395 7374 7412 7416
subst 7373 7374 7369 7394 7417
subst 7372 7370 7369 7418 7415
+ 7121 5
= 7420 1
+ 51 134
= 7422 215
refl 1264
law 7424
subst 7423 25 42 3509 7425
= 7122 7097
spec 1281 17 1282
spec 7427 1 7428
subst 7421 1264 7369 7426 7429
= 7365 13
= 227 1
= 1 6429
= 6429 1
= 7136 192
refl 1361
law 7436
subst 7435 1360 17 3290 7437
addS 17 0
law 7439
subst 7434 1361 167 7438 7440
refl 1355
law 7442
subst 7433 1355 167 7441 7443
subst 7432 1355 1252 7385 7444
refl 168
law 7446
subst 7431 167 1252 7445 7447
subst 7368 1276 7369 7430 7448
subst 7368 7369 7370 7419 7449
subst 7366 25 5 7367 7450
mp 169 7364 7451
intro 7452
mp 5246 872 7453
intro 7454
gen 7455
mp 106 872 7456
intro 7457
dne 7458
intro 7459
gen 7460
gen 7461
mp 175 7363 7462
intro 7463
spec 129 1 872
+ 112 5
= 7466 18
= 4523 112
= 4105 111
imp 7468 7469
= 4117 8
= 4116 5
imp 7471 7472
all 7473
spec 40 112 872
spec 7474 17 7475
spec 7470 5 7476
+ 4105 17
= 7478 1
+ 1 623
+ 132 5
= 1 7481
= 7481 1
+ 561 5
= 7484 1
+ 5 3506
spec 1269 1 1270
spec 32 111 7487
+ 17 4105
= 7489 25
refl 1267
law 7491
subst 7490 112 3506 7100 7492
+ 17 127
= 3982 7494
spec 1423 111 1424
spec 7495 1 7496
subst 7485 1267 7486 7493 7497
subst 7485 7486 7480 7488 7498
= 7481 13
refl 158
law 7501
subst 7500 134 623 3802 7502
subst 7483 3973 7480 7499 7503
subst 7482 158 7480 7504 7502
+ 3506 5
+ 3857 17
= 7507 1
+ 1 134
+ 5 132
= 7510 8
refl 7509
law 7512
subst 7511 134 623 3802 7513
+ 3857 1
= 7515 4506
spec 22 111 7390
spec 7516 5 7517
subst 7508 7509 7480 7514 7518
= 7478 42
refl 7466
law 7521
subst 7520 112 3506 7100 7522
subst 7479 7506 7480 7519 7523
subst 7479 7480 158 7505 7524
subst 7479 158 18 872 7525
mp 7467 7477 7526
mp 113 7465 7527
intro 7528
mp 131 872 7529
intro 7530
gen 7531
mp 161 872 7532
intro 7533
dne 7534
intro 7535
gen 7536
gen 7537
gen 7538
mp 166 7464 7539
intro 7540
* 471 111
+ 7542 1
= 7543 145
imp 7544 83
all 7545
imp 7546 83
* 728 126
+ 7548 1
= 7549 7542
imp 7550 83
all 7551
imp 7552 83
* 5 111
+ 7554 444
+ 7542 7555
= 7556 145
spec 7551 7555 872
* 17 126
+ 7559 64
+ 7548 7560
= 7561 4416
= 1 4130
refl 4118
law 7564
subst 7563 4118 126 872 7565
subst 1039 126 4118 7566 5374
* 4130 5
+ 7559 7568
+ 7548 7569
* 4130 1
= 7570 7571
= 1 4105
refl 112
law 7574
subst 7573 112 17 872 7575
subst 307 17 112 7576 6002
= 7570 1
* 111 471
+ 7554 7579
+ 4490 7580
+ 64 7581
* 4118 112
* 4130 4105
= 1 7584
= 7584 1
* 3864 3506
+ 17 728
* 7588 3857
= 7589 1
+ 64 7554
+ 4490 7579
+ 7591 7592
* 5 17
+ 7594 7559
* 126 728
+ 4496 7596
+ 7595 7597
= 7598 1
+ 7554 7592
+ 64 7600
+ 7559 7597
+ 7594 7602
+ 7594 1
= 7603 7604
+ 7559 4501
+ 7559 1
+ 4496 7607
= 7606 7608
+ 7579 8
+ 7579 1
+ 5 7611
= 7610 7612
all 7613
spec 34 7554 872
spec 7614 4490 7615
spec 7609 7579 7616
refl 7601
law 7618
subst 7605 7600 7581 7617 7619
+ 7595 1
+ 7594 7607
= 7621 7622
* 17 111
+ 7624 5
+ 7625 1
+ 7624 8
= 7626 7627
all 7628
spec 23 64 872
spec 7629 7554 7630
spec 7623 7592 7631
subst 7599 7601 7582 7620 7632
* 5 3506
* 471 3506
+ 7634 7635
* 17 3857
* 728 3857
+ 7637 7638
= 7639 1
+ 7591 7635
+ 7595 7638
= 7642 7621
= 7638 1
+ 565 7542
+ 729 7548
= 7646 1
+ 4490 7542
+ 4496 7548
= 7649 4501
spec 4533 111 4534
refl 7648
law 7652
subst 7650 7542 7579 7651 7653
+ 1 7548
= 7646 7655
refl 7645
law 7657
subst 7656 565 4490 4535 7658
subst 7647 7648 7592 7654 7659
* 728 8
+ 729 731
= 7661 7662
spec 6272 1 6273
spec 7663 111 7664
subst 7644 7645 7592 7660 7665
refl 7641
law 7667
subst 7643 7635 7592 7666 7668
+ 1 7638
= 7639 7670
= 7637 1
+ 59 7554
+ 69 7559
+ 1 7559
= 7674 7675
= 70 1479
spec 66 5 872
spec 7677 1 7678
refl 7673
law 7680
subst 7676 59 64 7679 7681
* 111 8
+ 147 309
= 7683 7684
all 7685
spec 74 5 872
spec 7686 1 7687
spec 72 111 7688
subst 7672 7673 7591 7682 7689
refl 7636
law 7691
subst 7671 7634 7591 7690 7692
subst 7640 7641 7593 7669 7693
* 7588 1
+ 70 731
= 7695 7696
* 134 1
+ 309 59
= 7698 7699
all 7700
spec 80 5 872
spec 7701 471 7702
spec 7697 3506 7703
subst 7590 7636 7593 7694 7704
subst 7590 7593 7582 7633 7705
* 3864 112
* 7588 4105
= 7708 7695
refl 7707
law 7710
subst 7709 112 3506 7100 7711
* 1 4105
= 7584 7713
spec 3579 5 3580
refl 7583
law 7716
subst 7714 4118 3864 7715 7717
subst 7586 7707 7587 7712 7718
subst 7586 7587 7582 7706 7719
subst 7585 7583 7582 7720 7717
+ 4490 7554
+ 64 7722
+ 7579 7723
+ 4496 7559
+ 7594 7725
+ 7596 7726
= 7727 1
+ 7579 7722
+ 64 7729
+ 7596 7725
+ 7594 7731
= 7732 7604
= 7731 1
+ 7579 7554
+ 4490 7735
+ 7596 7559
+ 4496 7737
= 7738 4501
+ 7596 1
+ 1 7596
= 7740 7741
spec 15 7579 872
spec 7742 7554 7743
refl 7736
law 7745
subst 7739 7735 7580 7744 7746
+ 7596 4501
+ 4496 7740
= 7748 7749
* 471 2053
+ 7751 8
+ 7751 1
+ 5 7753
= 7752 7754
all 7755
spec 34 7579 872
spec 7756 4490 7757
spec 7750 7554 7758
subst 7734 7736 7581 7747 7759
refl 7730
law 7761
subst 7733 7729 7581 7760 7762
+ 7596 7604
+ 7594 7740
= 7764 7765
spec 7756 64 7757
spec 7766 7722 7767
subst 7728 7730 7582 7763 7768
* 4118 1
+ 7554 7770
+ 7579 7771
+ 7596 7569
= 7773 7740
= 7569 1
+ 64 4490
+ 7554 7776
+ 7594 4496
+ 7559 7778
= 7779 1
+ 7554 4490
+ 64 7781
+ 7559 4496
+ 7594 7783
= 7784 7604
= 7607 7675
spec 15 7554 872
spec 7786 4490 7787
refl 7782
law 7789
subst 7785 7781 7722 7788 7790
+ 7559 7604
= 7792 7622
spec 7614 64 7615
spec 7793 4490 7794
subst 7780 7782 7723 7791 7795
= 7569 7607
= 7568 1
* 3864 1
* 7588 5
= 7800 1
+ 59 565
+ 69 729
= 7803 1
+ 64 565
+ 7594 729
= 7806 7604
refl 7805
law 7808
subst 7807 565 4490 4535 7809
= 7803 6241
refl 7802
law 7812
subst 7811 59 64 7679 7813
subst 7804 7805 7776 7810 7814
spec 7697 1 7703
subst 7801 7802 7776 7815 7816
= 7568 64
refl 7770
law 7819
subst 7818 4118 3864 7715 7820
subst 7798 7799 7776 7817 7821
refl 7771
law 7823
subst 7797 7770 7776 7822 7824
subst 7775 7777 7723 7796 7825
refl 7772
law 7827
subst 7774 7771 7723 7826 7828
+ 1 7569
= 7570 7830
+ 7542 7771
refl 7832
law 7833
subst 7831 7542 7579 7651 7834
subst 7578 7772 7724 7829 7835
subst 7578 7724 7582 7769 7836
subst 7578 7582 7583 7721 7837
subst 7572 112 17 7577 7838
subst 7562 4118 126 7567 7839
mp 7557 7558 7840
intro 7841
mp 7553 872 7842
intro 7843
gen 7844
mp 115 872 7845
intro 7846
dne 7847
mp 7547 872 7848
intro 7849
gen 7850
mp 130 872 7851
intro 7852
dne 7853
intro 7854
intro 7855
gen 7856
gen 7857
gen 7858
gen 7859
mp 157 7541 7860
intro 7861
+ 471 111
+ 7863 1
= 7864 132
imp 7865 83
all 7866
imp 7867 83
+ 728 126
+ 7869 1
= 7870 7863
imp 7871 83
all 7872
imp 7873 83
+ 7863 8
= 7875 132
spec 7872 8 872
+ 7869 18
= 7878 3506
= 7878 4131
= 7878 1
+ 5 4454
+ 1 7882
+ 4118 112
+ 4130 4105
= 1 7885
= 7885 1
+ 3864 3506
+ 7588 3857
= 7889 1
+ 1 4454
+ 5 7891
spec 32 4454 7487
+ 471 3506
+ 5 7894
+ 728 3857
+ 17 7896
= 7897 25
= 7896 1
+ 1 7863
+ 5 7869
= 7901 8
spec 3579 111 3580
refl 7900
law 7904
subst 7902 7863 4454 7903 7905
+ 2053 8
+ 5 3709
= 7907 7908
all 7909
spec 34 471 872
spec 7910 1 7911
spec 3463 111 7912
subst 7899 7900 7891 7906 7913
refl 7895
law 7915
subst 7898 7894 7891 7914 7916
+ 7588 1
+ 17 3461
= 7918 7919
spec 1423 471 1424
spec 7920 3506 7921
subst 7890 7895 7892 7917 7922
subst 7890 7892 7883 7893 7923
+ 3864 112
+ 7588 4105
= 7926 7918
refl 7925
law 7928
subst 7927 112 3506 7100 7929
+ 1 4105
= 7885 7931
refl 7884
law 7933
subst 7932 4118 3864 7715 7934
subst 7887 7925 7888 7930 7935
subst 7887 7888 7883 7924 7936
subst 7886 7884 7883 7937 7934
+ 4454 13
+ 4464 3944
= 7940 1
+ 1 3864
+ 111 7942
+ 5 7588
+ 126 7944
= 7945 1
+ 111 3864
+ 1 7947
+ 126 7588
+ 5 7949
= 7950 8
+ 126 25
= 7952 7494
spec 7110 5 7111
spec 7953 471 7954
refl 7948
law 7956
subst 7951 7947 7882 7955 7957
spec 7110 1 7111
spec 4507 3864 7959
subst 7946 7948 7883 7958 7960
+ 471 13
+ 111 7962
+ 728 3944
+ 126 7964
= 7965 127
= 7964 1
+ 1 4118
+ 5 4130
= 7969 8
refl 7968
law 7971
subst 7970 4118 3864 7715 7972
spec 3463 5 7912
subst 7967 7968 7942 7973 7974
refl 7963
law 7976
subst 7966 7962 7942 7975 7977
+ 4464 1
+ 126 3461
= 7979 7980
= 6027 7107
all 7982
spec 23 111 872
spec 7983 471 7984
spec 7981 13 7985
subst 7941 7963 7943 7978 7986
subst 7941 7943 7883 7961 7987
+ 4454 8
+ 4464 18
= 7990 7979
refl 7989
law 7992
subst 7991 8 13 5979 7993
+ 1 18
= 7878 7995
refl 7875
law 7997
subst 7996 7863 4454 7903 7998
subst 7881 7989 7939 7994 7999
subst 7881 7939 7883 7988 8000
subst 7881 7883 7884 7938 8001
subst 7880 112 17 7577 8002
subst 7879 4118 126 7567 8003
mp 7876 7877 8004
intro 8005
mp 7874 872 8006
intro 8007
gen 8008
mp 115 872 8009
intro 8010
dne 8011
mp 7868 872 8012
intro 8013
gen 8014
mp 130 872 8015
intro 8016
dne 8017
intro 8018
intro 8019
gen 8020
gen 8021
gen 8022
gen 8023
mp 144 7862 8024
intro 8025
= 4505 17
spec 4805 8 872
+ 471 18
= 8029 1
= 8029 13
= 1 4116
refl 4105
law 8033
subst 8032 4105 111 872 8034
refl 111
law 8036
subst 1011 111 4105 8035 8037
+ 1 3857
+ 4116 5
= 1 8040
= 8040 1
+ 3994 5
= 8043 1
+ 5 3799
spec 32 126 7487
+ 17 4118
= 8047 25
spec 3451 1 3452
refl 4506
law 8050
subst 8048 127 3799 8049 8051
+ 17 3449
= 3995 8053
spec 1423 126 1424
spec 8054 1 8055
subst 8044 4506 8045 8052 8056
subst 8044 8045 8039 8046 8057
= 8040 13
spec 3451 5 3452
refl 4523
law 8061
subst 8059 4105 3857 8060 8062
subst 8042 7515 8039 8058 8063
subst 8041 4523 8039 8064 8062
+ 126 13
+ 471 3944
= 8067 1
+ 5 4116
= 8069 8
refl 7931
law 8071
subst 8070 4105 3857 8060 8072
spec 3464 1 3465
spec 7109 5 8074
subst 8068 7931 8039 8073 8075
= 8029 3449
refl 4505
law 8078
subst 8077 8 13 5979 8079
subst 8030 8066 8039 8076 8080
subst 8030 8039 4523 8065 8081
subst 8031 4105 111 8038 8082
subst 8030 112 17 7577 8083
mp 8027 8028 8084
intro 8085
mp 4807 872 8086
intro 8087
gen 8088
mp 115 872 8089
intro 8090
dne 8091
mp 4037 872 8092
intro 8093
gen 8094
mp 115 872 8095
intro 8096
dne 8097
intro 8098
intro 8099
gen 8100
gen 8101
gen 8102
mp 125 8026 8103
intro 8104
= 1358 1
spec 105 0 872
= 1360 1
subst 8108 5 1 872 1364
mp 8106 8107 8109
intro 8110
intro 8111
gen 8112
gen 8113
mp 110 8105 8114
intro 8115
= 1457 192
spec 99 51 872
= 1 6
subst 8119 192 215 6500 7281
subst 6488 215 192 8120 6484
mp 8117 8118 8121
intro 8122
gen 8123
mp 102 8116 8124
intro 8125
spec 94 1 872
mp 3 8127 5046
intro 8128
gen 8129
mp 97 8126 8130
intro 8131
= 2569 1
spec 89 0 872
mp 8133 8134 6492
intro 8135
gen 8136
mp 92 8132 8137
intro 8138
* 1 0
= 8140 0
spec 84 0 872
mul0 1
law 8143
mp 8141 8142 8144
intro 8145
gen 8146
mp 87 8139 8147
intro 8148
* 596 5
= 8150 1
* 1 18
* 5 596
= 8153 1
+ 1479 64
+ 7554 7594
= 8156 1
+ 70 64
+ 147 7594
= 8159 4681
spec 66 1 872
spec 65 5 8161
refl 8158
law 8163
subst 8160 64 59 8162 8164
+ 1 7594
= 8156 8166
spec 65 17 8161
refl 8155
law 8169
subst 8167 1479 70 8168 8170
subst 8157 8158 77 8165 8171
* 5 112
+ 7554 59
= 8173 8174
spec 74 1 872
spec 73 17 8176
spec 8175 5 8177
subst 8154 8155 77 8172 8178
* 596 1
* 1 596
= 8180 8181
spec 66 18 872
spec 8182 1 8183
subst 8151 8152 77 8179 8184
gen 8185
gen 8186
gen 8187
mp 81 8149 8188
intro 8189
* 17 7304
* 17 192
+ 69 8192
= 8191 8193
imp 72 8194
all 8195
* 5 2569
+ 59 2559
= 8197 8198
ind 72
* 17 1358
= 8201 1
= 69 1
+ 59 0
+ 69 0
= 8205 250
= 1 2563
refl 2559
law 8208
subst 8207 2559 0 2572 8209
refl 8204
law 8211
subst 8206 0 2559 8210 8212
= 1 8205
add0 59
law 8215
subst 8214 8204 59 8216 8212
subst 8203 8204 8198 8213 8217
= 8201 70
refl 8197
law 8220
subst 8219 2569 1 6492 8221
subst 8202 59 8198 8218 8222
mp 8199 8200 8223
* 111 7318
= 8225 1
* 17 9
s 18
* 111 8228
= 8229 1
+ 68 17
* 111 18
+ 8232 111
= 8233 1
+ 71 17
+ 275 147
+ 8236 111
= 8237 1
+ 70 17
+ 69 8239
+ 147 111
+ 275 8241
= 8242 276
* 111 6
= 1 8244
mulS 17 1
law 8246
refl 8192
law 8248
subst 8245 8192 8239 8247 8249
refl 8240
law 8251
subst 8243 8239 8192 8250 8252
+ 8236 1
+ 275 4681
= 8254 8255
+ 5092 1
+ 497 8
= 8257 8258
all 8259
spec 23 69 872
spec 8260 70 8261
spec 8256 17 8262
subst 8238 8240 8193 8253 8263
= 8233 3506
refl 8231
law 8266
subst 8265 68 71 872 8267
subst 8234 8235 8193 8264 8268
mulS 17 8
law 8270
subst 8230 8231 8193 8269 8271
= 8225 309
addS 5 1
law 8274
refl 8191
law 8276
subst 8273 7304 9 8275 8277
subst 8226 8227 8193 8272 8278
intro 8279
gen 8280
mp 8196 8224 8281
gen 8282
gen 8283
mp 75 8190 8284
intro 8285
* 5 192
* 192 5
= 8287 8288
imp 65 8289
all 8290
= 8140 48
ind 65
= 2559 1
= 1 675
refl 48
law 8296
subst 8295 48 0 3292 8297
subst 8294 0 48 8298 8144
mp 8292 8293 8299
* 17 6
= 8301 1
+ 59 5
+ 69 17
= 8304 1
+ 64 5
* 6 17
= 1 8307
spec 62 1 872
spec 61 5 8309
refl 8288
law 8311
subst 8308 8288 8306 8310 8312
= 8304 42
refl 8303
law 8315
subst 8314 59 64 872 8316
subst 8305 8306 8288 8313 8317
mulS 5 1
law 8319
subst 8302 8303 8288 8318 8320
intro 8321
gen 8322
mp 8291 8300 8323
gen 8324
mp 67 8286 8325
intro 8326
* 6 192
+ 8287 192
= 8328 8329
imp 61 8330
all 8331
+ 8140 0
= 6866 8333
ind 61
= 6870 1
= 1 2560
add0 8140
law 8338
refl 8333
law 8340
subst 8337 8333 8140 8339 8341
= 1 2559
refl 8140
law 8344
subst 8343 8140 0 8144 8345
subst 1776 8140 8333 8342 8346
subst 8336 0 8333 8347 6874
mp 8334 8335 8348
* 167 6
= 8350 1
+ 5263 167
= 8352 1
+ 60 6
+ 69 5
+ 8355 167
= 8356 1
+ 60 5
s 8358
+ 8355 17
s 8360
= 8361 1
+ 8303 1
s 8363
+ 8304 5
s 8365
= 8366 1
+ 8303 192
+ 8304 6
= 8369 7306
= 1 8301
refl 8287
law 8372
subst 8371 8287 8303 8320 8373
refl 8368
law 8375
subst 8370 8303 8287 8374 8376
= 1 8369
addS 8303 1
law 8379
subst 8378 8368 8364 8380 8376
subst 8367 8368 8329 8377 8381
= 8361 192
+ 8355 1
+ 250 5
= 8384 8385
+ 5044 1
+ 276 5
= 8387 8388
all 8389
spec 29 59 872
spec 8390 1 8391
spec 8386 5 8392
refl 8359
law 8394
subst 8383 8358 8363 8393 8395
subst 8362 8364 8329 8382 8396
addS 60 5
law 8398
subst 8357 8359 8329 8397 8399
= 8352 7310
subst 8401 58 60 872 7001
subst 8353 8354 8329 8400 8402
mulS 6 1
law 8404
subst 8351 6999 8329 8403 8405
intro 8406
gen 8407
mp 8332 8349 8408
gen 8409
mp 63 8327 8410
intro 8411
* 51 192
= 8413 192
imp 56 8414
all 8415
* 51 0
= 8417 0
ind 56
mul0 51
law 8420
mp 8418 8419 8421
* 51 6
= 8423 1
+ 55 51
+ 1296 51
= 8426 1
+ 55 0
s 8428
+ 1296 0
s 8430
= 8431 1
s 55
s 1296
= 8434 192
refl 8433
law 8436
subst 8435 55 1 872 8437
= 8431 192
add0 55
law 8440
refl 8429
law 8442
subst 8439 8428 55 8441 8443
subst 8432 8433 192 8438 8444
addS 55 0
law 8446
subst 8427 8429 192 8445 8447
mulS 51 1
law 8449
subst 8424 8425 192 8448 8450
intro 8451
gen 8452
mp 8416 8422 8453
mp 57 8412 8454
intro 8455
= 4773 1
+ 8140 1
+ 2559 5
= 8459 1
= 8459 13
refl 8458
law 8462
subst 8461 8140 0 8144 8463
subst 8460 2 1 5046 8464
mulS 1 0
law 8466
subst 8457 8458 1 8465 8467
gen 8468
mp 54 8456 8469
intro 8470
* 0 192
= 8472 0
imp 49 8473
all 8474
* 0 0
= 8476 0
ind 49
mul0 0
law 8479
mp 8477 8478 8480
* 0 6
= 8482 1
+ 48 0
+ 675 0
= 8485 1
add0 48
law 8487
subst 8486 48 0 872 8488
mulS 0 1
law 8490
subst 8483 8484 0 8489 8491
intro 8492
gen 8493
mp 8475 8481 8494
mp 50 8471 8495
intro 8496
= 112 25
imp 8498 2600
= 127 8
imp 8500 2679
all 8501
spec 40 17 872
spec 8502 5 8503
spec 8499 1 8504
= 623 1
spec 14 5 6483
subst 8506 13 8 8507 872
subst 4216 42 8 8508 3509
mp 36 8505 8509
intro 8510
gen 8511
gen 8512
gen 8513
mp 47 8497 8514
intro 8515
+ 17 192
= 8517 7304
imp 8518 37
imp 38 8519
all 8520
= 1358 2569
imp 8522 103
ind 38
subst 8108 2569 1 6492 872
subst 513 1358 1 8525 4330
intro 8526
mp 8523 8524 8527
= 7370 9
inj 25 8
law 8530
+ 111 6
= 8532 1
subst 8533 7304 9 8275 872
= 1 8532
addS 17 1
law 8536
refl 8517
law 8538
subst 8535 8517 7370 8537 8539
subst 7373 8517 9 8534 8540
mp 8529 8531 8541
mp 36 872 8542
intro 8543
intro 8544
gen 8545
mp 8521 8528 8546
gen 8547
gen 8548
mp 41 8516 8549
intro 8550
+ 111 18
= 8552 1
+ 596 5
= 8554 1
+ 3944 1
+ 17 112
= 613 8557
spec 1423 17 1424
spec 8558 1 8559
= 8554 13
refl 19
law 8562
subst 8561 18 3944 3954 8563
subst 8555 8556 31 8560 8564
= 1 8554
+ 596 1
+ 111 25
= 8567 8568
spec 4525 5 4526
spec 8569 1 8570
subst 8566 19 20 8571 8563
subst 8553 19 31 8565 8572
gen 8573
gen 8574
gen 8575
mp 35 8551 8576
intro 8577
+ 17 13
+ 134 17
= 1 8580
spec 4525 1 4526
spec 1422 5 8582
refl 26
law 8584
subst 8581 26 8579 8583 8585
= 8552 112
refl 20
law 8588
subst 8587 8 13 5979 8589
subst 8553 8579 26 8586 8590
subst 8555 20 26 8591 8571
gen 8592
gen 8593
gen 8594
mp 30 8578 8595
intro 8596
+ 18 192
+ 17 7304
= 8598 8599
imp 21 8600
all 8601
+ 8 0
+ 5 2569
= 8603 8604
ind 21
+ 18 0
= 8607 1
= 18 25
= 1 1358
refl 2569
law 8611
subst 8610 2569 1 6492 8612
subst 8609 1 2569 8613 4332
add0 8
law 8615
subst 8608 8 8604 8614 8616
mp 8605 8606 8617
+ 596 6
= 8619 1
s 19
s 8554
= 8622 1
s 20
s 8552
= 8625 1
+ 17 9
+ 111 8228
= 8628 112
= 1 7318
subst 8630 7304 9 8275 7347
refl 8627
law 8632
subst 8629 9 7304 8631 8633
= 1 8628
addS 17 8
law 8636
subst 8635 8627 8624 8637 8633
subst 8626 8627 8599 8634 8638
= 8622 192
refl 8621
law 8641
subst 8640 19 20 872 8642
subst 8623 8624 8599 8639 8643
addS 18 1
law 8645
subst 8620 8621 8599 8644 8646
intro 8647
gen 8648
mp 8602 8618 8649
gen 8650
gen 8651
mp 24 8597 8652
intro 8653
+ 192 5
= 7304 8655
imp 14 8656
all 8657
= 2569 2
ind 14
= 1 6017
refl 2
law 8662
subst 8661 2 1 5046 8663
subst 8106 1 2 8664 6492
mp 8659 8660 8665
= 8228 1
s 13
+ 6 17
= 1 8669
spec 11 1 872
spec 10 5 8671
refl 8655
law 8673
subst 8670 8655 8668 8672 8674
= 8228 192
refl 9
law 8677
subst 8676 8 13 872 8678
subst 8667 8668 8655 8675 8679
subst 7319 9 8655 8680 8275
intro 8681
gen 8682
mp 8658 8666 8683
gen 8684
mp 16 8654 8685
intro 8686
+ 6 192
s 7304
= 8688 8689
imp 10 8690
all 8691
+ 192 0
= 8693 6489
ind 10
+ 6 0
= 8696 1
subst 7259 1 2569 8613 7281
add0 192
law 8699
subst 8697 192 6489 8698 8700
mp 8694 8695 8701
+ 167 6
= 8703 1
s 7
s 7320
= 8706 1
s 9
s 8228
= 8709 192
refl 8708
law 8711
subst 8710 9 7304 8631 8712
= 8706 192
refl 8705
law 8715
subst 8714 7 9 872 8716
subst 8707 8708 8689 8713 8717
addS 6 1
law 8719
subst 8704 8705 8689 8718 8720
intro 8721
gen 8722
mp 8692 8702 8723
gen 8724
mp 12 8687 8725
intro 8726
+ 0 192
= 8728 192
imp 3 8729
all 8730
= 2566 0
ind 3
mp 8732 8733 2568
+ 0 6
= 8735 1
s 2
s 6017
= 8738 192
refl 8737
law 8740
subst 8739 2 1 872 8741
addS 0 1
law 8743
subst 8736 8737 192 8742 8744
intro 8745
gen 8746
mp 8731 8734 8747
mp 4 8727 8748"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 5 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((n0 = (Nat.succ (Nat.succ 0))) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → ((∃ n2 : Nat, ((n0 * n2) = n1)) → ((n0 = (Nat.succ (Nat.succ 0))) → False))))) :=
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
