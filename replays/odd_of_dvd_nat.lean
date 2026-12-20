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
= 12 6
imp 18 8
all 19
imp 20 8
imp 17 21
imp 11 22
all 23
all 24"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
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
+ 132 17
+ 138 1
+ 117 5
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
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
= 221 6
imp 228 89
all 229
imp 230 89
all 231
s 117
= 7 233
imp 234 89
all 235
imp 236 89
* 233 1
+ 238 5
= 239 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
imp 246 89
all 247
imp 248 89
all 249
all 250
= 7 117
imp 252 89
all 253
imp 254 89
+ 69 1
= 256 117
imp 257 89
imp 255 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 263 89
all 264
imp 265 89
imp 225 266
all 267
all 268
= 17 0
= 5 0
imp 270 271
= 221 117
imp 273 89
all 274
imp 275 89
= 7 132
imp 277 89
all 278
imp 279 89
* 117 17
+ 281 1
= 282 132
imp 283 89
imp 280 284
imp 285 89
imp 286 89
all 287
imp 288 89
imp 276 289
imp 290 89
imp 272 291
imp 292 89
imp 260 293
all 294
all 295
all 296
all 297
imp 271 196
= 221 17
imp 300 89
all 301
imp 302 89
imp 303 263
imp 304 89
imp 299 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
= 1 117
imp 270 313
* 117 1
+ 315 5
= 316 132
imp 317 89
all 318
imp 319 89
imp 320 89
imp 255 321
imp 322 89
imp 276 323
imp 324 89
imp 314 325
imp 326 89
imp 260 327
all 328
all 329
all 330
all 331
= 1 17
imp 271 333
= 7 17
imp 335 89
all 336
imp 337 89
+ 70 5
= 339 117
imp 340 89
all 341
imp 342 89
imp 343 89
imp 338 344
imp 345 89
imp 303 346
imp 347 89
imp 334 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
imp 178 113
all 356
all 357
s 51
= 359 0
= 1 5
imp 360 361
= 221 359
imp 363 89
all 364
imp 365 89
= 7 359
imp 367 89
all 368
imp 369 89
* 359 1
+ 371 5
= 372 17
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
imp 366 379
imp 380 89
imp 362 381
imp 382 89
= 1 51
imp 197 384
imp 383 385
all 386
all 387
+ 1 1
= 5 389
imp 390 89
all 391
imp 392 89
= 371 5
imp 394 89
all 395
imp 396 89
imp 393 397
imp 397 393
imp 399 89
imp 398 400
imp 401 89
all 402
= 8 0
imp 404 89
all 405
imp 406 89
imp 407 196
all 408
= 315 17
imp 410 89
all 411
imp 412 89
= 315 18
imp 414 89
all 415
imp 416 89
= 315 5
imp 418 89
all 419
imp 420 89
imp 417 421
imp 413 422
all 423
all 424
all 425
imp 417 413
imp 421 427
all 428
all 429
all 430
+ 17 153
+ 0 315
= 432 433
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 70 5
imp 441 89
all 442
imp 443 89
imp 440 444
all 445
all 446
* 132 5
+ 117 448
* 132 1
+ 17 450
= 449 451
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
+ 17 448
+ 117 450
= 459 460
imp 461 89
all 462
imp 463 89
imp 464 89
all 465
imp 466 89
imp 458 467
all 468
all 469
all 470
imp 205 338
all 472
all 473
s 132
+ 475 1
v n5
s 477
= 476 478
imp 479 89
all 480
imp 481 89
* 475 5
+ 483 117
= 484 477
* 475 1
+ 486 17
= 487 477
imp 488 209
imp 485 489
imp 482 490
all 491
all 492
all 493
all 494
all 495
all 496
+ 233 1
= 498 477
imp 499 89
all 500
imp 501 89
* 132 117
+ 503 17
= 504 477
imp 505 89
imp 502 506
imp 507 89
= 7 477
imp 509 89
all 510
imp 511 89
+ 448 1
= 513 477
imp 514 89
imp 512 515
imp 516 89
= 117 5
= 17 1
imp 519 89
imp 518 520
imp 521 89
imp 517 522
imp 508 523
all 524
all 525
all 526
all 527
all 528
all 529
imp 327 260
imp 293 531
imp 276 532
all 533
all 534
all 535
all 536
imp 327 257
imp 293 538
all 539
all 540
all 541
all 542
+ 132 315
= 432 544
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 350 551
all 552
all 553
all 554
= 25 69
imp 556 89
all 557
imp 558 89
imp 225 559
all 560
all 561
imp 197 113
imp 444 563
all 564
all 565
+ 17 132
* 477 5
+ 567 568
+ 17 117
* 477 1
+ 570 571
= 569 572
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
+ 132 568
+ 117 571
= 580 581
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 579 588
all 589
all 590
all 591
all 592
imp 588 579
all 594
all 595
all 596
all 597
imp 444 440
all 599
all 600
+ 117 17
+ 602 450
= 449 603
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 421
imp 421 610
imp 612 89
imp 611 613
imp 614 89
all 615
all 616
all 617
+ 570 1
= 619 5
imp 620 89
all 621
imp 622 89
imp 191 623
imp 458 624
all 625
all 626
all 627
+ 5 117
= 174 629
imp 630 89
all 631
imp 632 89
imp 633 113
imp 458 634
all 635
all 636
all 637
= 174 117
imp 639 89
all 640
imp 641 89
imp 255 109
imp 642 643
imp 458 644
all 645
all 646
all 647
+ 117 568
+ 17 571
= 649 650
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
= 580 650
imp 658 89
all 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 657 664
imp 588 665
all 666
all 667
all 668
all 669
+ 17 315
= 432 671
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
all 678
all 679
* 0 5
+ 117 681
+ 17 48
= 682 683
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 109
imp 109 690
imp 692 89
imp 691 693
imp 694 89
all 695
all 696
= 132 0
= 5 117
imp 698 699
= 221 477
imp 701 89
all 702
imp 703 89
= 174 477
imp 705 89
all 706
imp 707 89
+ 571 17
= 709 132
imp 710 89
all 711
imp 712 89
imp 713 89
imp 708 714
imp 715 89
imp 704 716
imp 717 89
imp 700 718
imp 719 89
imp 698 333
+ 571 5
= 722 117
imp 723 89
all 724
imp 725 89
imp 726 89
imp 512 727
imp 728 89
imp 704 729
imp 730 89
imp 721 731
imp 732 89
v n6
* 734 5
+ 477 735
* 734 1
+ 132 737
= 736 738
imp 739 89
all 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 109
imp 109 745
imp 747 89
imp 746 748
imp 749 89
imp 733 750
imp 720 751
all 752
all 753
all 754
all 755
all 756
imp 270 699
+ 315 17
= 759 132
imp 760 89
all 761
imp 762 89
imp 763 89
imp 642 764
imp 765 89
imp 276 766
imp 767 89
imp 758 768
imp 769 89
imp 327 109
imp 770 771
all 772
all 773
all 774
all 775
= 339 0
imp 777 89
all 778
imp 779 89
imp 780 89
imp 338 781
imp 782 89
imp 303 783
imp 784 89
imp 299 785
imp 786 89
imp 787 196
all 788
all 789
= 70 117
imp 791 89
all 792
imp 793 89
imp 196 794
imp 794 196
imp 796 89
imp 795 797
imp 798 89
imp 350 799
all 800
all 801
all 802
+ 132 69
+ 117 70
= 804 805
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 271 313
= 339 132
imp 814 89
all 815
imp 816 89
imp 817 89
imp 338 818
imp 819 89
imp 303 820
imp 821 89
imp 813 822
imp 823 89
imp 824 333
all 825
imp 191 826
imp 812 827
all 828
all 829
all 830
imp 383 196
all 832
imp 393 833
imp 833 393
imp 835 89
imp 834 836
imp 837 89
all 838
imp 393 89
imp 383 384
all 841
imp 840 842
imp 842 840
imp 844 89
imp 843 845
imp 846 89
all 847
* 359 5
+ 849 51
= 371 850
imp 851 89
all 852
all 853
imp 853 89
imp 855 89
all 856
= 850 389
imp 858 89
all 859
imp 860 89
imp 861 89
all 862
+ 371 51
= 5 864
imp 865 89
all 866
imp 867 89
imp 840 868
imp 868 840
imp 870 89
imp 869 871
imp 872 89
all 873
imp 397 89
imp 868 875
all 876
imp 444 421
imp 413 878
all 879
all 880
all 881
= 17 389
imp 883 89
all 884
imp 885 89
imp 886 89
= 17 864
imp 888 89
all 889
imp 890 89
imp 887 891
imp 891 887
imp 893 89
imp 892 894
hyp
spec 873 5 896
mp 892 896 896
intro 898
intro 899
mp 895 897 900
intro 901
dne 902
spec 876 1 896
mp 868 904 896
= 371 17
imp 906 89
all 907
imp 908 89
= 371 117
imp 910 89
all 911
imp 912 89
imp 421 397
imp 913 914
imp 444 397
imp 909 916
all 917
spec 881 359 896
spec 918 5 919
spec 915 1 920
imp 886 909
imp 909 886
imp 923 89
imp 922 924
spec 402 5 896
mp 922 896 896
intro 927
intro 928
mp 925 926 929
intro 930
dne 931
mp 886 932 896
mp 909 921 933
mp 444 934 896
mp 397 905 935
intro 936
mp 887 903 937
intro 938
intro 939
gen 940
gen 941
intro 942
= 450 17
imp 944 89
all 945
imp 946 89
= 571 117
imp 948 89
all 949
imp 950 89
* 132 59
= 952 17
spec 949 59 896
* 477 69
= 955 1
* 448 1
* 477 17
* 958 5
= 959 1
= 959 64
refl 957
law 962
subst 961 448 117 896 963
subst 960 315 17 896 964
= 1 959
* 958 1
* 477 70
= 967 968
* 735 1
* 734 59
= 970 971
all 972
spec 86 132 896
spec 973 5 974
spec 969 1 975
subst 966 957 952 976 963
subst 956 957 17 965 977
mp 953 954 978
intro 979
mp 951 896 980
intro 981
gen 982
mp 412 896 983
intro 984
dne 985
mp 947 896 986
intro 987
gen 988
mp 412 896 989
intro 990
dne 991
intro 992
intro 993
gen 994
gen 995
gen 996
mp 882 943 997
intro 998
spec 873 1 896
mp 870 896 896
intro 1001
intro 1002
mp 872 1000 1003
intro 1004
dne 1005
mp 868 1006 896
spec 402 1 896
mp 399 896 896
intro 1009
intro 1010
mp 401 1008 1011
intro 1012
dne 1013
mp 397 1014 896
mp 393 1007 1015
intro 1016
intro 1017
gen 1018
mp 877 999 1019
intro 1020
imp 360 196
+ 849 1
= 1023 17
imp 1024 89
imp 370 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 366 1030
imp 1031 89
imp 1022 1032
imp 1033 89
imp 1034 89
all 1035
spec 311 1 896
spec 310 359 1037
imp 360 333
= 372 117
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 370 1044
imp 1045 89
imp 366 1046
imp 1047 89
imp 1039 1048
imp 1049 89
imp 1050 89
all 1051
imp 824 89
all 1053
imp 1054 89
spec 354 5 896
spec 1055 359 1056
= 117 864
imp 1058 89
all 1059
imp 1060 89
= 17 850
spec 1059 5 896
* 359 17
+ 1064 51
= 1 1065
= 1065 1
imp 360 271
+ 1064 1
= 1069 117
imp 1070 89
imp 370 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 366 1076
imp 1077 89
imp 1068 1078
imp 1079 89
imp 360 270
* 359 117
+ 1082 1
= 1083 132
imp 1084 89
imp 370 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 366 1090
imp 1091 89
imp 1081 1092
imp 1093 89
imp 360 313
= 372 132
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 370 1100
imp 1101 89
imp 366 1102
imp 1103 89
imp 1095 1104
imp 1105 89
imp 1106 1070
imp 1094 1107
= 1069 477
imp 1109 89
imp 370 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 366 1115
imp 1116 89
imp 1068 1117
imp 1118 89
= 1 132
imp 360 1120
= 372 477
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 370 1126
imp 1127 89
imp 366 1128
imp 1129 89
imp 1121 1130
imp 1131 89
= 1023 132
imp 1132 1133
imp 1119 1134
all 1135
= 282 734
imp 1137 89
imp 280 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 276 1143
imp 1144 89
imp 272 1145
imp 1146 89
= 1 477
imp 270 1148
= 316 734
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 255 1154
imp 1155 89
imp 276 1156
imp 1157 89
imp 1149 1158
imp 1159 89
= 256 477
imp 1160 1161
imp 1147 1162
all 1163
all 1164
spec 542 17 896
spec 1165 359 1166
spec 1136 5 1167
spec 1108 1 1168
mp 1080 1169 896
mp 1050 1170 896
= 1065 1069
imp 1106 384
= 117 389
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1173
imp 1178 1179
imp 1179 1178
imp 1181 89
imp 1180 1182
spec 847 17 896
mp 1180 896 896
intro 1185
intro 1186
mp 1183 1184 1187
intro 1188
dne 1189
mp 1178 1190 896
spec 1173 1 1191
mp 1050 1192 896
refl 1
law 1194
subst 361 1 51 1193 1195
refl 850
law 1197
subst 1172 51 1 1196 1198
subst 1067 1023 17 1171 1199
subst 1066 850 17 1200 1198
mp 1062 1063 1201
intro 1202
mp 1061 896 1203
intro 1204
gen 1205
mp 1052 1057 1206
intro 1207
dne 1208
mp 891 896 1209
intro 1210
gen 1211
mp 1036 1038 1212
intro 1213
dne 1214
intro 1215
mp 869 896 1216
refl 5
law 1218
subst 333 5 864 896 1219
spec 862 1 896
subst 840 864 5 1220 1221
mp 887 896 1222
intro 1223
gen 1224
mp 867 896 1225
intro 1226
dne 1227
intro 1228
mp 870 1217 1229
intro 1230
gen 1231
mp 874 1021 1232
intro 1233
spec 856 1 896
imp 861 855
imp 855 861
imp 1237 89
imp 1236 1238
spec 402 864 896
mp 1236 896 896
intro 1241
intro 1242
mp 1239 1240 1243
intro 1244
dne 1245
mp 861 1246 896
mp 855 1235 1247
intro 1248
gen 1249
mp 863 1234 1250
intro 1251
= 371 1065
imp 1253 89
spec 853 5 896
spec 1254 1 1255
mp 851 1256 896
mp 89 896 1257
intro 1258
gen 1259
mp 853 896 1260
intro 1261
dne 1262
intro 1263
gen 1264
mp 857 1252 1265
intro 1266
imp 209 89
s 1065
+ 1269 1
= 1270 1065
imp 1271 89
all 1272
imp 1273 89
spec 186 850 896
+ 1065 1
= 1276 1065
imp 1277 89
all 1278
imp 1279 89
+ 1082 51
s 1281
+ 1282 1
= 1283 1281
imp 1284 89
all 1285
imp 1286 89
+ 1281 1
= 1288 5
imp 1289 89
all 1290
imp 1291 89
= 1283 5
imp 1293 89
all 1294
imp 1295 89
imp 1292 1296
imp 1287 1297
* 359 132
+ 1299 51
s 1300
+ 1301 1
= 1302 17
imp 1303 89
all 1304
imp 1305 89
= 1302 5
imp 1307 89
all 1308
imp 1309 89
imp 113 1310
imp 1306 1311
all 1312
s 850
spec 130 1314 896
spec 1313 850 1315
spec 1298 850 1316
* 359 173
+ 1318 1
= 1319 1065
imp 1320 89
all 1321
imp 1322 89
= 1270 1318
imp 1324 89
all 1325
imp 1326 89
* 359 233
= 1283 1328
imp 1329 89
all 1330
imp 1331 89
+ 1328 1
= 1333 5
imp 1334 89
all 1335
imp 1336 89
imp 1337 1296
imp 1332 1338
* 359 6
spec 1313 1340 1315
spec 1339 850 1341
= 1314 1340
= 1269 1
imp 1344 1296
spec 115 1314 896
spec 1345 1340 1346
+ 5 5
+ 51 1348
+ 51 1349
= 1 1318
= 1318 1
+ 51 51
+ 51 5
* 1353 1354
+ 51 17
* 1353 1356
= 1357 1
+ 1354 1354
+ 1356 1356
= 1360 1
+ 5 1354
+ 51 1362
+ 17 1356
+ 51 1364
= 1365 221
+ 17 221
+ 51 25
= 1367 1368
+ 117 8
+ 5 118
= 1370 1371
all 1372
spec 34 5 896
spec 1373 51 1374
spec 1369 5 1375
refl 1363
law 1377
subst 1366 1362 1349 1376 1378
+ 1356 1
= 1380 1368
+ 1354 1
+ 51 8
= 1382 1383
all 1384
spec 23 51 896
spec 1385 5 1386
spec 1381 1354 1387
subst 1361 1363 1350 1379 1388
* 51 1354
+ 1390 1390
* 51 1356
+ 1392 1392
= 1393 1
+ 1354 1390
+ 1356 1392
= 1396 1380
= 1392 1
* 51 51
* 51 5
+ 1399 1400
* 51 17
+ 1399 1402
= 1403 1
+ 51 1400
+ 51 1402
= 1406 221
spec 56 5 896
refl 1405
law 1409
subst 1407 1400 5 1408 1410
+ 1 1402
= 1403 1412
spec 56 51 896
refl 1401
law 1415
subst 1413 1399 51 1414 1416
subst 1404 1405 1354 1411 1417
* 51 221
+ 1399 55
= 1419 1420
* 51 8
+ 1400 55
= 1422 1423
all 1424
spec 74 51 896
spec 1425 51 1426
spec 1421 5 1427
subst 1398 1401 1354 1418 1428
refl 1395
law 1430
subst 1397 1390 1354 1429 1431
+ 1 1392
= 1393 1433
refl 1391
law 1435
subst 1434 1390 1354 1429 1436
subst 1394 1395 1359 1432 1437
* 1353 1
+ 55 55
= 1439 1440
* 1354 1
+ 55 59
= 1442 1443
all 1444
spec 80 51 896
spec 1445 51 1446
spec 1441 1354 1447
subst 1358 1391 1359 1438 1448
subst 1358 1359 1350 1389 1449
* 1353 6
* 1353 173
= 1452 1439
= 173 1
+ 5 51
= 25 42
spec 15 5 896
spec 1456 51 1457
+ 17 51
= 1 1459
= 1459 1
+ 5 0
s 1462
+ 17 0
s 1464
= 1465 198
add0 5
law 1467
refl 1463
law 1469
subst 1466 1462 5 1468 1470
addS 5 0
law 1472
subst 1461 1463 6 1471 1473
refl 1455
law 1475
subst 1460 1455 6 1474 1476
subst 1454 1455 1354 1458 1477
refl 1451
law 1479
subst 1453 6 1354 1478 1480
* 1 173
= 1318 1482
= 1 1353
= 1353 1
+ 51 0
s 1486
= 1487 198
add0 51
law 1489
refl 1487
law 1491
subst 1488 1486 51 1490 1492
addS 51 0
law 1494
subst 1485 1487 359 1493 1495
refl 1353
law 1497
subst 1484 1353 359 1496 1498
refl 1340
law 1500
subst 1483 359 1353 1499 1501
subst 1352 1451 1355 1481 1502
subst 1352 1355 1350 1450 1503
subst 1351 1340 1350 1504 1501
+ 1349 51
+ 17 17
+ 51 1507
+ 1508 51
= 1509 1
+ 1348 51
+ 51 1511
+ 1507 51
+ 51 1513
= 1514 221
= 1513 1
+ 5 1455
+ 17 1459
= 1518 25
refl 1517
law 1520
subst 1519 1455 1354 1458 1521
+ 1507 1
+ 17 25
= 1523 1524
= 164 1370
all 1526
spec 23 5 896
spec 1527 5 1528
spec 1525 51 1529
subst 1516 1517 1362 1522 1530
subst 1516 1362 1349 1376 1531
refl 1512
law 1533
subst 1515 1511 1349 1532 1534
+ 1508 1
+ 51 1523
= 1536 1537
spec 1385 1348 1386
spec 1538 51 1539
subst 1510 1512 1350 1535 1540
s 1349
= 1 1509
+ 1349 0
s 1544
+ 1508 0
s 1546
= 1547 198
add0 1349
law 1549
refl 1545
law 1551
subst 1548 1544 1349 1550 1552
addS 1349 0
law 1554
subst 1510 1545 1542 1553 1555
refl 1506
law 1557
subst 1543 1506 1542 1556 1558
= 1269 198
+ 1 51
= 1065 1561
= 1064 1
* 1353 5
* 1353 17
= 1565 1
+ 1400 1400
+ 1402 1402
= 1568 1
+ 5 1400
+ 17 1402
= 1571 25
refl 1570
law 1573
subst 1572 1400 5 1408 1574
= 1568 1412
refl 1567
law 1577
subst 1576 1400 5 1408 1578
subst 1569 1570 1348 1575 1579
spec 1441 5 1447
subst 1566 1567 1348 1580 1581
* 1 17
= 1064 1583
refl 849
law 1585
subst 1584 359 1353 1499 1586
subst 1563 1564 1348 1582 1587
subst 1562 849 1348 1588 1198
subst 1067 1511 1349 1532 1589
refl 1314
law 1591
subst 1560 850 1349 1590 1592
subst 1344 1542 1506 1559 1593
subst 1344 1506 1350 1541 1594
subst 1344 1350 1340 1505 1595
mp 1343 1347 1596
mp 1327 1342 1597
= 1023 1065
imp 1599 89
all 1600
imp 1601 89
= 1319 849
imp 1603 89
all 1604
imp 1605 89
= 1333 1064
imp 1607 89
all 1608
imp 1609 89
= 1069 5
imp 1611 89
all 1612
imp 1613 89
imp 1614 1337
imp 1610 1615
* 359 475
+ 1617 1
= 1618 17
imp 1619 89
all 1620
imp 1621 89
= 1618 5
imp 1623 89
all 1624
imp 1625 89
imp 113 1626
imp 1622 1627
all 1628
spec 130 1340 896
spec 1629 371 1630
spec 1616 850 1631
+ 359 1
= 1633 359
imp 1634 89
all 1635
imp 1636 89
= 498 5
imp 1638 89
all 1639
imp 1640 89
= 1333 849
imp 1642 89
all 1643
imp 1644 89
imp 1641 1645
imp 1637 1646
= 1069 849
imp 1648 89
all 1649
imp 1650 89
imp 113 1651
imp 1637 1652
all 1653
= 1633 117
imp 1655 89
all 1656
imp 1657 89
= 1069 153
imp 1659 89
all 1660
imp 1661 89
imp 113 1662
imp 1658 1663
all 1664
all 1665
spec 162 359 896
spec 1666 359 1667
spec 1654 6 1668
spec 1647 1 1669
spec 97 359 896
mp 1637 1670 1671
spec 473 1 896
spec 472 5 1673
mp 1268 1674 896
mp 191 1672 1675
mp 1606 1632 1676
= 849 1
imp 1678 1614
spec 115 371 896
spec 1679 850 1680
mp 851 1681 896
mp 1602 1677 1682
mp 1323 1598 1683
mp 1274 1317 1684
spec 97 850 896
mp 1280 1685 1686
mp 1274 1275 1687
mp 89 896 1688
intro 1689
s 1064
+ 1691 1
= 1692 1064
imp 1693 89
all 1694
imp 1695 89
spec 186 849 896
= 1069 1064
imp 1698 89
all 1699
imp 1700 89
s 1082
+ 1702 1
= 1703 1082
imp 1704 89
all 1705
imp 1706 89
= 1083 5
imp 1708 89
all 1709
imp 1710 89
= 1703 5
imp 1712 89
all 1713
imp 1714 89
imp 1711 1715
imp 1707 1716
s 1299
+ 1718 1
= 1719 17
imp 1720 89
all 1721
imp 1722 89
= 1719 5
imp 1724 89
all 1725
imp 1726 89
imp 113 1727
imp 1723 1728
all 1729
s 849
spec 130 1731 896
spec 1730 849 1732
spec 1717 849 1733
= 1023 1064
imp 1735 89
all 1736
imp 1737 89
= 1692 849
imp 1739 89
all 1740
imp 1741 89
= 1703 1064
imp 1743 89
all 1744
imp 1745 89
imp 1614 1715
imp 1746 1747
spec 1730 371 1732
spec 1748 849 1749
= 1731 371
= 1691 1
imp 1752 1715
spec 115 1731 896
spec 1753 371 1754
= 1 849
refl 371
law 1757
subst 1756 371 850 896 1758
subst 1066 850 1349 1590 1198
s 1348
= 1 1513
+ 1348 0
s 1763
+ 1507 0
s 1765
= 1766 198
add0 1348
law 1768
refl 1764
law 1770
subst 1767 1763 1348 1769 1771
addS 1348 0
law 1773
subst 1516 1764 1761 1772 1774
refl 1511
law 1776
subst 1762 1511 1761 1775 1777
= 1691 198
refl 1731
law 1780
subst 1779 849 1348 1588 1781
subst 1752 1761 1511 1778 1782
subst 1752 1511 1349 1532 1783
subst 1752 1349 850 1760 1784
subst 1752 850 371 1759 1785
mp 1751 1755 1786
mp 1742 1750 1787
spec 1654 1 1668
spec 1653 5 1789
mp 1637 1790 1671
mp 209 1791 896
mp 1738 1788 1792
mp 1696 1734 1793
spec 97 849 896
mp 1701 1794 1795
mp 1696 1697 1796
mp 89 896 1797
intro 1798
mp 1268 1690 1799
intro 1800
dne 1801
intro 1802
gen 1803
gen 1804
mp 854 1267 1805
intro 1806
imp 1050 385
spec 387 5 896
spec 1808 1 1809
mp 383 1810 896
mp 923 896 896
intro 1812
intro 1813
mp 925 926 1814
intro 1815
dne 1816
imp 196 909
imp 909 196
imp 1819 89
imp 1818 1820
imp 196 913
imp 913 196
imp 1823 89
imp 1822 1824
imp 1825 89
imp 1050 1826
= 70 132
imp 1828 89
all 1829
imp 1830 89
imp 196 1831
imp 1831 196
imp 1833 89
imp 1832 1834
imp 1835 89
imp 824 1836
all 1837
spec 802 5 896
spec 1838 359 1839
spec 1827 1 1840
mp 383 1841 896
mp 1818 896 896
intro 1843
intro 1844
mp 1821 1842 1845
intro 1846
dne 1847
mp 196 1848 896
mp 909 1817 1849
mp 886 896 1850
intro 1851
mp 197 1811 1852
intro 1853
gen 1854
intro 1855
mp 843 896 1856
imp 383 89
all 1858
spec 354 1 896
spec 353 359 1860
= 0 51
= 221 51
imp 1863 89
all 1864
imp 1865 89
= 0 1
imp 1867 89
imp 225 1868
spec 194 0 896
spec 1869 51 1870
spec 231 0 896
mp 1866 1871 1872
imp 1050 384
spec 1874 1 896
mp 383 1875 896
imp 1050 196
all 1877
imp 886 1878
imp 1878 886
imp 1880 89
imp 1879 1881
spec 838 5 896
mp 1879 896 896
intro 1884
intro 1885
mp 1882 1883 1886
intro 1887
dne 1888
mp 886 1889 896
spec 1877 1 1890
mp 383 1891 896
subst 361 1 0 1892 1195
subst 1867 1 51 1876 1893
mp 1862 1873 1894
mp 89 896 1895
intro 1896
gen 1897
mp 1859 1861 1898
intro 1899
dne 1900
intro 1901
intro 1902
mp 844 1857 1903
intro 1904
gen 1905
mp 848 1807 1906
intro 1907
+ 17 849
+ 0 371
= 1909 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
+ 117 69
+ 0 70
= 1918 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 350 196
all 1927
imp 225 1928
imp 1926 1929
spec 830 1 896
spec 829 0 1931
spec 1930 359 1932
imp 397 1917
spec 600 359 896
spec 1934 1 1935
mp 398 896 896
intro 1937
intro 1938
mp 401 1008 1939
intro 1940
dne 1941
mp 393 1942 896
mp 397 1936 1943
mp 1917 1933 1944
= 1353 359
spec 364 51 896
= 1 359
refl 359
law 1949
subst 1948 359 1353 1499 1950
mp 1946 1947 1951
intro 1952
mp 366 1945 1953
intro 1954
mp 834 896 1955
imp 1917 397
spec 446 359 896
spec 1957 1 1958
+ 117 849
= 1960 1910
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
+ 132 849
+ 17 371
= 1968 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
spec 1877 1 896
mp 383 1977 896
+ 117 371
= 1909 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
= 1960 1969
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 1986
all 1994
spec 470 359 896
spec 1995 1 1996
spec 1994 5 1997
+ 132 371
= 1909 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 1050 2006
+ 477 315
= 432 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 824 2015
all 2016
spec 554 5 896
spec 2017 359 2018
spec 2007 1 2019
mp 383 2020 896
mp 1986 1998 2021
subst 1976 1 0 1978 2022
mp 1967 896 2023
intro 2024
gen 2025
mp 1859 1861 2026
intro 2027
dne 2028
mp 1917 1959 2029
mp 397 1014 2030
intro 2031
mp 835 1956 2032
intro 2033
gen 2034
mp 839 1908 2035
intro 2036
= 498 17
imp 2038 89
all 2039
imp 2040 89
= 174 132
imp 2042 89
all 2043
imp 2044 89
imp 280 109
imp 2045 2046
imp 657 2047
all 2048
spec 647 5 896
spec 2049 1 2050
spec 645 17 2051
+ 477 153
= 2053 544
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
+ 734 450
= 449 2061
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
+ 734 448
= 2069 451
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 458
imp 2068 2077
+ 132 735
+ 117 737
= 2079 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
+ 117 735
+ 17 737
= 2088 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
= 2079 2089
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2096 2103
imp 2087 2104
all 2105
all 2106
spec 669 5 896
spec 2107 1 2108
spec 667 117 2109
spec 2078 17 2110
imp 270 1120
= 316 477
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 255 2117
imp 2118 89
imp 276 2119
imp 2120 89
imp 2112 2121
imp 2122 89
= 459 2061
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2123 2130
imp 271 1148
= 339 734
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 338 2137
imp 2138 89
imp 303 2139
imp 2140 89
imp 2132 2141
imp 2142 89
v n7
+ 2144 315
= 432 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2143 2152
all 2153
spec 554 117 896
spec 2154 5 2155
spec 2131 1 2156
mp 824 2157 896
mp 2015 2111 2158
mp 2060 2159 896
mp 551 2052 2160
mp 821 896 896
intro 2162
intro 2163
mp 823 896 2164
intro 2165
dne 2166
= 221 233
imp 2168 89
all 2169
imp 2170 89
= 221 475
imp 2172 89
all 2173
imp 2174 89
= 476 5
imp 2176 89
all 2177
imp 2178 89
imp 2179 225
imp 2175 2180
imp 113 225
imp 303 2182
all 2183
spec 130 51 896
spec 2184 173 2185
spec 2181 5 2186
= 2 117
imp 2188 89
all 2189
imp 2190 89
imp 102 231
spec 180 0 896
spec 2192 17 2193
spec 102 17 896
mp 2191 2194 2195
mp 2171 2187 2196
mp 2041 2197 896
mp 303 2167 2198
mp 338 896 896
intro 2200
intro 2201
mp 819 2199 2202
intro 2203
dne 2204
mp 338 2161 2205
mp 2041 2206 896
intro 2207
gen 2208
intro 2209
intro 2210
gen 2211
gen 2212
gen 2213
mp 831 2037 2214
intro 2215
+ 132 153
= 2217 433
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
+ 0 450
= 459 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 421
spec 446 5 896
spec 2233 17 2234
+ 477 448
= 2236 451
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
+ 17 568
= 2244 581
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 657 2251
all 2252
spec 470 5 896
spec 2253 1 2254
spec 468 17 2255
+ 477 450
= 459 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 327 2264
imp 271 1120
= 339 477
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 338 2271
imp 2272 89
imp 303 2273
imp 2274 89
imp 2266 2275
imp 2276 89
+ 734 315
= 432 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2277 2285
all 2286
spec 554 17 896
spec 2287 5 2288
spec 2265 1 2289
mp 350 2290 896
mp 551 2256 2291
subst 2243 1 0 896 2292
mp 2224 2235 2293
intro 2294
mp 795 896 2295
imp 270 196
= 316 0
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 255 2302
imp 2303 89
imp 276 2304
imp 2305 89
imp 2297 2306
imp 2307 89
imp 2308 89
all 2309
imp 787 89
all 2311
imp 2312 89
spec 354 0 896
spec 2313 5 2314
= 117 0
imp 2316 196
= 221 132
imp 2318 89
all 2319
imp 2320 89
+ 450 5
= 2322 0
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 280 2327
imp 2328 89
imp 2321 2329
imp 2330 89
imp 2317 2331
imp 2332 89
imp 2333 196
spec 789 17 896
spec 2334 1 2335
mp 2308 2336 896
= 2236 2225
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 109
imp 109 2344
imp 2346 89
imp 2345 2347
= 17 132
imp 2316 2349
= 498 132
imp 2351 89
all 2352
imp 2353 89
+ 450 117
= 2355 477
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2354 2360
imp 2361 89
imp 2321 2362
imp 2363 89
imp 2350 2364
imp 2365 89
+ 734 568
+ 0 571
= 2367 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 519
imp 519 2375
imp 2377 89
imp 2376 2378
imp 2379 89
imp 2333 2380
imp 2366 2381
= 5 477
imp 698 2383
= 709 734
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 708 2389
imp 2390 89
imp 704 2391
imp 2392 89
imp 2384 2393
imp 2394 89
imp 698 196
= 722 0
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 512 2401
imp 2402 89
imp 704 2403
imp 2404 89
imp 2396 2405
imp 2406 89
+ 2144 735
+ 0 737
= 2408 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 109
imp 109 2416
imp 2418 89
imp 2417 2419
imp 2420 89
imp 2407 2421
imp 2395 2422
all 2423
= 477 0
= 5 734
imp 2425 2426
= 221 734
imp 2428 89
all 2429
imp 2430 89
= 174 734
imp 2432 89
all 2433
imp 2434 89
+ 737 17
= 2436 2144
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2435 2441
imp 2442 89
imp 2431 2443
imp 2444 89
imp 2427 2445
imp 2446 89
imp 2425 333
= 7 734
imp 2449 89
all 2450
imp 2451 89
+ 737 5
= 2453 117
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2452 2458
imp 2459 89
imp 2431 2460
imp 2461 89
imp 2448 2462
imp 2463 89
v n8
* 2144 5
+ 2465 2466
* 2144 1
+ 132 2468
= 2467 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 109
imp 109 2476
imp 2478 89
imp 2477 2479
imp 2480 89
imp 2464 2481
imp 2447 2482
all 2483
all 2484
= 734 0
imp 2486 699
= 221 2144
imp 2488 89
all 2489
imp 2490 89
= 174 2144
imp 2492 89
all 2493
imp 2494 89
+ 2468 17
= 2496 132
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2495 2501
imp 2502 89
imp 2491 2503
imp 2504 89
imp 2487 2505
imp 2506 89
imp 2486 333
= 7 2144
imp 2509 89
all 2510
imp 2511 89
+ 2468 5
= 2513 117
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2512 2518
imp 2519 89
imp 2491 2520
imp 2521 89
imp 2508 2522
imp 2523 89
* 2465 5
+ 477 2525
* 2465 1
+ 132 2527
= 2526 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 109
imp 109 2535
imp 2537 89
imp 2536 2538
imp 2539 89
imp 2524 2540
imp 2507 2541
all 2542
all 2543
all 2544
spec 756 17 896
spec 2545 117 2546
spec 2485 0 2547
spec 2424 5 2548
spec 2382 1 2549
mp 770 2550 896
mp 2308 2551 896
mp 2345 896 896
intro 2553
intro 2554
mp 2348 2552 2555
intro 2556
dne 2557
= 315 132
imp 2559 89
all 2560
imp 2561 89
= 450 5
imp 2563 89
all 2564
imp 2565 89
= 2244 2368
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2566 2573
spec 600 17 896
spec 2574 117 2575
mp 2562 2576 896
mp 2344 2558 2577
subst 519 1 0 2337 2578
mp 271 896 2579
intro 2580
gen 2581
mp 2310 2315 2582
intro 2583
dne 2584
intro 2585
mp 796 2296 2586
intro 2587
intro 2588
gen 2589
gen 2590
gen 2591
mp 803 2216 2592
intro 2593
= 0 0
imp 271 2595
+ 70 0
= 2597 0
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 303 2602
imp 2603 89
imp 303 2604
imp 2605 89
imp 2596 2606
imp 2607 89
= 759 0
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 642 2613
imp 2614 89
imp 276 2615
imp 2616 89
imp 272 2617
imp 2618 89
imp 2308 109
imp 2619 2620
imp 2316 271
+ 450 17
= 2623 0
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2045 2628
imp 2629 89
imp 2321 2630
imp 2631 89
imp 2622 2632
imp 2633 89
imp 2333 109
imp 2634 2635
all 2636
all 2621
all 2638
spec 775 0 896
spec 2639 5 2640
spec 2637 1 2641
spec 2621 0 2642
mp 787 2643 896
refl 0
law 2645
intro 2646
mp 2596 896 2647
mp 303 896 896
* 5 0
+ 2650 0
= 2651 0
spec 2599 0 896
* 17 0
+ 2654 0
= 2655 1
+ 0 0
add0 0
law 2658
+ 1 0
= 2655 2660
mul0 5
law 2662
refl 2651
law 2664
subst 2661 2650 0 2663 2665
subst 2656 2657 0 2659 2666
mp 2652 2653 2667
intro 2668
mp 2601 2649 2669
intro 2670
intro 2671
mp 2605 2648 2672
intro 2673
mp 2608 2644 2674
intro 2675
gen 2676
gen 2677
mp 790 2594 2678
intro 2679
imp 270 89
imp 2354 761
imp 2682 89
= 2623 477
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2045 2688
imp 2689 89
= 117 17
imp 502 2685
imp 2692 89
imp 2691 89
imp 109 2694
= 476 477
imp 2696 89
all 2697
imp 2698 89
+ 448 117
= 2700 477
imp 2701 89
imp 2699 2702
imp 2703 89
+ 478 1
= 2705 734
imp 2706 89
all 2707
imp 2708 89
+ 958 132
= 2710 734
imp 2711 89
imp 2709 2712
imp 2713 89
+ 568 1
= 2715 734
imp 2716 89
imp 2452 2717
imp 2718 89
= 132 1
imp 2720 89
imp 37 2721
imp 2722 89
imp 2719 2723
imp 2714 2724
s 734
+ 2726 1
= 2727 2144
imp 2728 89
all 2729
imp 2730 89
* 734 117
+ 2732 477
= 2733 2144
imp 2734 89
imp 2731 2735
imp 2736 89
+ 735 1
= 2738 2144
imp 2739 89
imp 2512 2740
imp 2741 89
= 477 1
imp 2743 89
imp 518 2744
imp 2745 89
imp 2742 2746
imp 2737 2747
all 2748
= 498 2465
imp 2750 89
all 2751
imp 2752 89
* 2144 132
+ 2754 17
= 2755 2465
imp 2756 89
imp 2753 2757
imp 2758 89
= 7 2465
imp 2760 89
all 2761
imp 2762 89
+ 2466 1
= 2764 2465
imp 2765 89
imp 2763 2766
imp 2767 89
= 132 5
imp 2769 520
imp 2770 89
imp 2768 2771
imp 2759 2772
all 2773
all 2774
v n9
= 498 2776
imp 2777 89
all 2778
imp 2779 89
* 2465 117
+ 2781 17
= 2782 2776
imp 2783 89
imp 2780 2784
imp 2785 89
= 7 2776
imp 2787 89
all 2788
imp 2789 89
+ 2525 1
= 2791 2776
imp 2792 89
imp 2790 2793
imp 2794 89
imp 2795 522
imp 2786 2796
all 2797
all 2798
all 2799
v n10
= 504 2801
imp 2802 89
imp 502 2803
imp 2804 89
= 513 2801
imp 2806 89
imp 512 2807
imp 2808 89
imp 2809 522
imp 2805 2810
all 2811
all 2812
all 2813
all 2814
spec 529 477 896
spec 2815 132 2816
spec 2800 5 2817
spec 2775 117 2818
spec 2749 1 2819
spec 2725 17 2820
mp 2704 2821 896
mp 2693 2822 896
mp 2691 896 896
intro 2824
intro 2825
mp 2695 2823 2826
intro 2827
dne 2828
intro 2829
mp 502 896 896
mp 2684 2831 896
intro 2832
mp 2693 2830 2833
mp 2691 896 2834
intro 2835
gen 2836
mp 2686 896 2837
intro 2838
dne 2839
intro 2840
mp 2687 896 896
intro 2842
intro 2843
mp 2689 896 2844
intro 2845
dne 2846
mp 2687 2841 2847
intro 2848
mp 2045 896 896
intro 2850
intro 2851
mp 2689 896 2852
intro 2853
dne 2854
mp 2045 2849 2855
intro 2856
= 5 132
imp 2316 2858
imp 2321 2690
imp 2860 89
imp 2859 2861
mp 2860 896 896
intro 2863
intro 2864
mp 2862 896 2865
intro 2866
dne 2867
= 0 117
imp 2869 89
= 2 132
imp 2871 89
all 2872
imp 2873 89
imp 1868 225
imp 102 2875
spec 215 0 896
spec 2876 117 2877
spec 102 117 896
mp 2874 2878 2879
subst 196 0 117 896 2646
mp 2316 896 2881
intro 2882
mp 2870 2880 2883
mp 2321 2868 2884
mp 2690 2857 2885
intro 2886
mp 2354 896 896
mp 760 2888 896
intro 2889
mp 2683 2887 2890
mp 37 896 2891
intro 2892
gen 2893
mp 762 896 2894
intro 2895
dne 2896
intro 2897
mp 763 896 896
intro 2899
intro 2900
mp 765 896 2901
intro 2902
dne 2903
mp 763 2898 2904
intro 2905
mp 642 896 896
intro 2907
intro 2908
mp 765 896 2909
intro 2910
dne 2911
mp 642 2906 2912
intro 2913
mp 767 896 896
intro 2915
intro 2916
mp 769 896 2917
intro 2918
dne 2919
= 0 17
imp 2921 89
spec 2876 17 2877
mp 2191 2923 2195
subst 196 0 17 896 2646
mp 270 896 2925
intro 2926
mp 2922 2924 2927
mp 276 2920 2928
mp 766 2914 2929
mp 109 896 2930
intro 2931
mp 314 896 896
intro 2933
intro 2934
mp 326 896 2935
intro 2936
dne 2937
mp 270 2938 896
subst 361 1 117 2939 1195
mp 758 896 896
intro 2941
intro 2942
mp 769 896 2943
intro 2944
dne 2945
mp 270 2946 896
subst 519 117 1 2940 2947
mp 109 896 2948
intro 2949
mp 2681 2932 2950
intro 2951
dne 2952
intro 2953
intro 2954
gen 2955
gen 2956
gen 2957
gen 2958
mp 776 2680 2959
intro 2960
imp 698 89
+ 132 2466
+ 17 2468
= 2963 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
= 498 734
imp 2972 89
all 2973
imp 2974 89
imp 2452 519
imp 2975 2976
imp 2971 2977
+ 117 2525
+ 17 2527
= 2979 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2512 109
imp 2495 2988
imp 2987 2989
all 2990
spec 647 132 896
spec 2991 5 2992
spec 2978 1 2993
= 736 2089
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
+ 477 737
= 2088 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
+ 734 2468
= 2963 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
+ 734 2466
= 3018 2964
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 2971
imp 3017 3026
+ 117 2527
= 2526 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
= 2526 2980
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 2987 3042
imp 3035 3043
all 3044
* 2776 5
+ 132 3046
* 2776 1
+ 117 3048
= 3047 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
+ 117 3046
+ 17 3048
= 3057 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
= 3047 3058
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3065 3072
imp 3056 3073
all 3074
all 3075
spec 669 132 896
spec 3076 5 3077
spec 3045 117 3078
spec 3027 1 3079
imp 2425 1120
= 2453 477
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 2452 3086
imp 3087 89
imp 2431 3088
imp 3089 89
imp 3081 3090
imp 3091 89
+ 17 2466
= 3093 3010
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3092 3100
spec 2154 132 2155
spec 3101 5 3102
mp 720 3103 896
mp 3009 3080 3104
+ 477 2468
= 3018 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
+ 477 2466
= 3114 2964
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 3025
imp 3113 3122
+ 2144 2525
= 3124 3028
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
= 3124 2980
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 2987 3138
imp 3131 3139
all 3140
spec 3076 117 3077
spec 3141 17 3142
spec 3123 1 3143
mp 745 3144 896
+ 17 735
= 3146 738
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
+ 117 2466
= 3154 2964
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
+ 117 2468
= 3093 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3161 3169
+ 17 2525
= 3171 3028
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 2987 3178
all 3179
spec 470 132 896
spec 3180 1 3181
spec 3170 17 3182
imp 2425 313
= 2453 132
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 2452 3189
imp 3190 89
imp 2431 3191
imp 3192 89
imp 3184 3193
imp 3194 89
= 3093 3106
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3195 3202
spec 2287 132 2288
spec 3203 1 3204
mp 733 3205 896
mp 3153 3183 3206
mp 2103 3145 3207
mp 3001 3105 3208
mp 2096 2994 3209
mp 717 896 896
intro 3211
intro 3212
mp 719 896 3213
intro 3214
dne 3215
= 0 132
imp 3217 89
= 2 477
imp 3219 89
all 3220
imp 3221 89
spec 2876 132 2877
spec 102 132 896
mp 3222 3223 3224
subst 196 0 132 896 2646
mp 698 896 3226
intro 3227
mp 3218 3225 3228
mp 704 3216 3229
mp 708 896 896
intro 3231
intro 3232
mp 715 3230 3233
intro 3234
dne 3235
mp 708 3210 3236
mp 730 896 896
intro 3238
intro 3239
mp 732 896 3240
intro 3241
dne 3242
mp 704 3243 3229
mp 512 896 896
intro 3245
intro 3246
mp 728 3244 3247
intro 3248
dne 3249
mp 512 3237 3250
mp 109 896 3251
intro 3252
mp 721 896 896
intro 3254
intro 3255
mp 732 896 3256
intro 3257
dne 3258
mp 698 3259 896
subst 361 1 17 3260 1195
+ 477 681
+ 132 48
= 3262 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 2691
imp 2691 3270
imp 3272 89
imp 3271 3273
+ 734 681
= 3275 683
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 2720
imp 2720 3282
imp 3284 89
imp 3283 3285
imp 3286 89
spec 696 117 896
spec 3287 17 3288
mp 3271 896 896
intro 3290
intro 3291
mp 3274 3289 3292
intro 3293
dne 3294
+ 734 69
+ 477 70
= 3296 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
subst 3304 132 0 896 896
mp 3270 3295 3305
subst 2720 17 1 3261 3306
mp 700 896 896
intro 3308
intro 3309
mp 719 896 3310
intro 3311
dne 3312
mp 698 3313 896
subst 519 117 1 3307 3314
mp 109 896 3315
intro 3316
mp 2962 3253 3317
intro 3318
dne 3319
intro 3320
mp 746 896 3321
= 2088 738
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
= 736 2080
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
= 3018 2469
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 2971 3025
imp 3343 3344
spec 3141 5 3142
spec 3345 17 3346
= 3093 2469
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 2971 3354
spec 3180 5 3181
spec 3355 117 3356
mp 3009 3357 3104
mp 3336 3347 3358
subst 333 5 1 896 1219
subst 3202 1 5 3360 3206
mp 3329 3359 3361
intro 3362
mp 747 3322 3363
intro 3364
intro 3365
intro 3366
gen 3367
gen 3368
gen 3369
gen 3370
gen 3371
mp 757 2961 3372
intro 3373
* 0 17
+ 132 3375
= 3376 1
= 682 1
add0 17
law 3379
= 682 118
spec 49 1 896
refl 683
law 3383
subst 3381 48 0 3382 3384
subst 3378 1464 17 3380 3385
subst 3377 683 17 3386 896
= 1 3376
+ 117 0
add0 117
law 3390
= 3376 133
spec 49 5 896
refl 682
law 3394
subst 3392 681 0 3393 3395
subst 3377 3389 117 3391 3396
subst 3388 682 117 3397 3395
subst 2720 682 17 3387 3398
mp 2691 896 3399
intro 3400
gen 3401
mp 686 896 3402
intro 3403
dne 3404
mp 37 896 3405
intro 3406
gen 3407
mp 689 896 3408
intro 3409
dne 3410
intro 3411
mp 691 896 3412
+ 132 681
= 3414 683
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
+ 17 681
= 3422 683
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
spec 679 0 896
spec 3429 5 3430
subst 3421 5 1 896 3431
intro 3432
mp 692 3413 3433
intro 3434
gen 3435
gen 3436
mp 697 3374 3437
intro 3438
+ 5 2654
+ 5 70
= 3440 3441
imp 3442 89
all 3443
imp 3444 89
spec 676 0 896
+ 1 2650
= 3447 3447
spec 3443 0 896
refl 3447
law 3450
mp 3448 3449 3451
intro 3452
mp 3445 3446 3453
intro 3454
gen 3455
gen 3456
mp 680 3439 3457
intro 3458
= 3114 2469
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
+ 477 2527
= 3124 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
+ 2465 3046
+ 734 3048
= 3474 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
* 2465 138
+ 2144 3483
= 3484 3466
imp 3485 89
all 3486
imp 3487 89
spec 3480 140 896
* 2144 140
+ 734 3490
* 2144 25
+ 132 3492
= 3491 3493
spec 3486 25 896
= 3484 1
* 2144 117
+ 734 3497
+ 3498 2466
* 2465 132
+ 2144 3500
* 2465 17
+ 3501 3502
= 3503 1
* 2144 17
+ 477 3505
+ 3506 2466
+ 734 2781
+ 3508 3502
= 3509 1
+ 3114 3505
+ 734 3502
+ 3512 2781
= 3513 1
+ 2469 3505
+ 2526 2781
= 3516 1
* 1 2144
* 17 2144
+ 3519 132
+ 3518 3520
* 2465 140
+ 477 3522
= 1 3523
= 3523 1
+ 3518 3519
+ 132 3526
* 5 2465
* 117 2465
+ 3528 3529
+ 477 3530
= 3531 1
+ 132 3519
+ 3518 3533
+ 477 3529
+ 3528 3535
+ 3528 1
= 3536 3537
+ 477 1
+ 1 477
= 3539 3540
spec 15 132 896
spec 3541 3519 3542
refl 3534
law 3544
subst 3538 3533 3520 3543 3545
+ 477 3537
+ 3528 3539
= 3547 3548
+ 734 8
+ 734 1
+ 5 3551
= 3550 3552
all 3553
spec 34 132 896
spec 3554 3518 3555
spec 3549 3519 3556
subst 3532 3534 3521 3546 3557
= 3523 3539
= 3522 1
* 2144 42
* 2465 629
= 3562 1
+ 2468 3505
+ 2525 2781
= 3565 1
+ 3518 3505
+ 3528 2781
= 3568 3537
* 1 2465
= 2527 3570
spec 66 2144 896
spec 3571 17 3572
refl 3567
law 3574
subst 3569 3505 3519 3573 3575
+ 1 2781
= 3565 3577
spec 3571 1 3572
refl 3564
law 3580
subst 3578 2468 3518 3579 3581
subst 3566 3567 3526 3576 3582
* 2465 8
+ 2525 2527
= 3584 3585
* 2776 8
+ 3046 3048
= 3587 3588
all 3589
spec 74 2144 896
spec 3590 1 3591
spec 3586 17 3592
subst 3563 3564 3526 3583 3593
= 3522 2527
+ 1 117
= 118 3596
spec 15 17 896
spec 3597 1 3598
refl 3492
law 3600
subst 3595 25 42 3599 3601
subst 3560 3561 3526 3594 3602
refl 3493
law 3604
subst 3559 3492 3526 3603 3605
subst 3525 3527 3521 3558 3606
subst 3524 3493 3521 3607 3605
+ 3518 132
+ 3609 3519
+ 3528 477
+ 3611 3529
= 3612 1
+ 3611 1
= 3614 3548
* 17 2776
+ 3616 5
+ 3617 1
+ 3616 8
= 3618 3619
all 3620
spec 23 3518 896
spec 3621 132 3622
spec 3615 3519 3623
subst 3613 3534 3521 3546 3624
+ 3609 3505
+ 3611 2781
= 3627 3614
refl 3626
law 3629
subst 3628 3505 3519 3573 3630
= 3516 3577
= 2526 1
+ 132 3518
spec 3541 3518 3542
= 2526 3539
refl 2469
law 3637
subst 3636 2468 3518 3579 3638
subst 3633 3634 3609 3635 3639
refl 3515
law 3641
subst 3632 2469 3609 3640 3642
subst 3517 3626 3610 3631 3643
subst 3517 3610 3521 3625 3644
subst 3517 3521 3493 3608 3645
= 3513 3577
refl 3511
law 3648
subst 3647 3114 2469 896 3649
subst 3514 3515 3493 3646 3650
* 5 2144
+ 3519 477
+ 3652 3653
= 1 3513
+ 3652 477
+ 3656 3519
* 17 2465
+ 3658 734
+ 3659 3529
= 3660 1
+ 477 3519
+ 3652 3662
+ 734 3529
+ 3658 3664
+ 3658 1
= 3665 3666
+ 1 734
= 3551 3668
spec 15 477 896
spec 3669 3519 3670
refl 3663
law 3672
subst 3667 3662 3653 3671 3673
+ 3659 1
+ 3658 3551
= 3675 3676
* 117 2776
+ 3678 5
+ 3679 1
+ 3678 8
= 3680 3681
all 3682
spec 23 3652 896
spec 3683 477 3684
spec 3677 3519 3685
subst 3661 3663 3654 3674 3686
+ 3656 3505
+ 3659 2781
= 3689 3675
refl 3688
law 3691
subst 3690 3505 3519 3573 3692
= 3512 1
+ 477 3652
spec 3669 3652 3670
= 3512 3551
spec 3571 5 3572
refl 3114
law 3699
subst 3697 2466 3652 3698 3700
subst 3694 3695 3656 3696 3701
subst 3647 3114 3656 3702 3649
subst 3514 3688 3657 3693 3703
subst 3514 3657 3654 3687 3704
subst 3655 3511 3654 3705 3649
+ 3653 3652
+ 3529 734
+ 3708 3658
= 3709 1
+ 3519 3656
+ 3529 3666
+ 3529 1
+ 3658 3713
= 3712 3714
* 132 2776
+ 3716 8
+ 3716 1
+ 5 3718
= 3717 3719
all 3720
spec 34 3519 896
spec 3721 3652 3722
spec 3715 477 3723
+ 3519 3695
+ 734 3658
+ 3529 3726
= 3727 3713
refl 3725
law 3729
subst 3728 3695 3656 3696 3730
+ 3708 1
+ 3529 3551
= 3732 3733
+ 3716 5
+ 3735 1
= 3736 3717
all 3737
spec 23 3519 896
spec 3738 477 3739
spec 3734 3652 3740
subst 3710 3725 3711 3731 3741
subst 3710 3711 3654 3724 3742
+ 3653 2466
+ 3708 3502
= 3745 3732
refl 3744
law 3747
subst 3746 2466 3652 3698 3748
+ 1 3502
= 3509 3750
= 3508 1
= 3508 3551
refl 3506
law 3754
subst 3753 3505 3519 3573 3755
subst 3752 3662 3653 3671 3756
refl 3507
law 3758
subst 3751 3506 3653 3757 3759
subst 3510 3744 3707 3749 3760
subst 3510 3707 3654 3743 3761
subst 3510 3654 3511 3706 3762
subst 3510 3511 3493 3651 3763
= 3503 3750
refl 3499
law 3766
subst 3765 3498 3506 896 3767
subst 3504 3507 3493 3764 3768
* 117 2144
+ 3770 734
+ 3652 3771
= 1 3503
+ 3771 3652
* 132 2465
+ 3775 2144
+ 3776 3658
= 3777 1
+ 3652 734
+ 3770 3779
+ 3775 3666
+ 3775 1
+ 3658 3782
= 3781 3783
* 477 2776
+ 3785 8
+ 3785 1
+ 5 3787
= 3786 3788
all 3789
spec 34 3770 896
spec 3790 3652 3791
spec 3784 734 3792
+ 734 3652
+ 3770 3794
+ 2144 3658
+ 3775 3796
= 3797 3782
+ 2144 1
+ 1 2144
= 3799 3800
spec 15 734 896
spec 3801 3652 3802
refl 3795
law 3804
subst 3798 3794 3779 3803 3805
+ 3776 1
+ 3775 3799
= 3807 3808
+ 3785 5
+ 3810 1
= 3811 3786
all 3812
spec 23 3770 896
spec 3813 734 3814
spec 3809 3652 3815
subst 3778 3795 3780 3806 3816
subst 3778 3780 3772 3793 3817
+ 3771 2466
+ 3776 3502
= 3820 3807
refl 3819
law 3822
subst 3821 2466 3652 3698 3823
= 3501 1
+ 734 3770
spec 3801 3770 3802
= 3501 3799
spec 3571 117 3572
refl 3498
law 3830
subst 3828 3497 3770 3829 3831
subst 3825 3826 3771 3827 3832
subst 3765 3498 3771 3833 3767
subst 3504 3819 3774 3824 3834
subst 3504 3774 3772 3818 3835
subst 3773 3499 3772 3836 3767
+ 3652 3770
+ 734 3838
+ 3658 3775
+ 2144 3840
= 3841 1
+ 3652 3826
+ 2144 3775
+ 3658 3844
= 3845 3666
refl 3843
law 3847
subst 3846 3826 3771 3827 3848
+ 2144 3666
+ 3658 3799
= 3850 3851
+ 2465 8
+ 2465 1
+ 5 3854
= 3853 3855
all 3856
spec 34 734 896
spec 3857 3652 3858
spec 3852 3770 3859
subst 3842 3843 3772 3849 3860
= 3484 3799
= 3483 1
* 2144 629
* 2465 567
= 3865 1
+ 2466 3497
+ 3502 3500
= 3868 1
+ 3652 3497
+ 3658 3500
= 3871 3666
refl 3870
law 3873
subst 3872 3497 3770 3829 3874
+ 1 3500
= 3868 3876
refl 3867
law 3878
subst 3877 2466 3652 3698 3879
subst 3869 3870 3838 3875 3880
* 2465 25
+ 3502 2527
= 3882 3883
spec 3590 5 3591
spec 3884 117 3885
subst 3866 3867 3838 3881 3886
= 3483 2527
+ 1 132
= 133 3889
spec 15 117 896
spec 3890 5 3891
refl 3490
law 3893
subst 3888 140 629 3892 3894
subst 3863 3864 3838 3887 3895
refl 3491
law 3897
subst 3862 3490 3838 3896 3898
subst 3496 3839 3772 3861 3899
subst 3496 3772 3499 3837 3900
subst 3496 3499 3493 3769 3901
mp 3494 3495 3902
intro 3903
mp 3488 3489 3904
intro 3905
mp 3482 896 3906
intro 3907
gen 3908
mp 3462 896 3909
intro 3910
dne 3911
mp 3473 896 3912
intro 3913
gen 3914
mp 3465 896 3915
intro 3916
dne 3917
mp 3343 896 3918
intro 3919
gen 3920
mp 584 896 3921
intro 3922
dne 3923
mp 3336 896 3924
intro 3925
gen 3926
mp 587 896 3927
intro 3928
dne 3929
intro 3930
intro 3931
gen 3932
gen 3933
gen 3934
gen 3935
mp 670 3459 3936
intro 3937
= 8 117
imp 3939 89
all 3940
imp 3941 89
imp 3942 519
imp 126 3943
spec 219 5 896
spec 3944 1 3945
+ 5 132
= 498 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 126
imp 664 3952
+ 5 477
= 174 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 113
imp 2096 3959
all 3960
spec 637 17 896
spec 3961 5 3962
spec 3953 1 3963
mp 458 3964 896
= 118 629
imp 3966 89
all 3967
imp 3968 89
= 133 5
imp 3970 89
all 3971
imp 3972 89
imp 3973 1641
imp 2354 3974
= 476 17
imp 3976 89
all 3977
imp 3978 89
imp 113 2179
imp 3979 3980
all 3981
spec 130 6 896
spec 3982 17 3983
spec 3975 42 3984
mp 642 3985 896
spec 3967 1 896
mp 1456 3987 3599
intro 3988
mp 3969 3986 3989
mp 633 3965 3990
mp 113 3946 3991
= 7 570
imp 3993 89
all 3994
imp 3995 89
= 174 3947
imp 3997 89
all 3998
imp 3999 89
imp 4000 113
imp 657 4001
spec 3961 1 3962
spec 4002 5 4003
+ 132 571
= 2244 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 664 4012
= 3146 2080
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 2096 4020
all 4021
spec 470 17 896
spec 4022 5 4023
spec 4013 1 4024
mp 458 4025 896
mp 467 4004 4026
= 118 570
imp 4028 89
all 4029
imp 4030 89
imp 3973 191
imp 2045 4032
+ 5 17
imp 113 1641
imp 2041 4035
all 4036
spec 130 198 896
spec 4037 17 4038
spec 4033 4034 4039
mp 255 4040 896
= 18 4034
spec 4029 5 896
spec 3597 5 3598
mp 4042 4043 4044
intro 4045
mp 4031 4041 4046
mp 3996 4027 4047
mp 209 3992 4048
intro 4049
intro 4050
intro 4051
gen 4052
gen 4053
gen 4054
mp 648 3938 4055
intro 4056
= 174 17
imp 4058 89
all 4059
imp 4060 89
spec 186 5 896
+ 629 1
= 4063 17
imp 4064 89
all 4065
imp 4066 89
= 498 567
imp 4068 89
all 4069
imp 4070 89
+ 567 1
= 4072 5
imp 4073 89
all 4074
imp 4075 89
imp 4076 1641
imp 4071 4077
spec 3982 42 3983
spec 4078 5 4079
mp 633 4080 896
imp 191 4076
imp 657 4082
+ 17 477
+ 4084 1
= 4085 5
imp 4086 89
all 4087
imp 4088 89
imp 191 4089
imp 2096 4090
all 4091
spec 627 17 896
spec 4092 1 4093
spec 4083 5 4094
mp 467 4095 4026
imp 126 89
imp 4097 255
spec 473 5 896
spec 4098 1 4099
mp 205 4100 896
mp 338 4096 4101
mp 4067 4081 4102
mp 4061 4062 4103
intro 4104
dne 4105
intro 4106
intro 4107
gen 4108
gen 4109
gen 4110
mp 638 4057 4111
intro 4112
= 25 173
imp 4114 89
all 4115
imp 4116 89
= 118 233
imp 4118 89
all 4119
imp 4120 89
imp 1641 126
imp 4121 4122
= 133 17
imp 4124 89
all 4125
imp 4126 89
imp 113 3973
imp 4127 4128
all 4129
spec 130 5 896
spec 4130 6 4131
spec 4123 1 4132
spec 107 5 896
mp 4117 4133 4134
mp 191 4135 896
+ 117 132
+ 4137 1
= 4138 17
imp 4139 89
all 4140
imp 4141 89
= 164 17
imp 4143 89
all 4144
imp 4145 89
= 4138 140
imp 4147 89
all 4148
imp 4149 89
+ 132 477
+ 4151 1
= 4152 138
imp 4153 89
all 4154
imp 4155 89
= 139 5
imp 4157 89
all 4158
imp 4159 89
= 4152 5
imp 4161 89
all 4162
imp 4163 89
imp 4160 4164
imp 4156 4165
+ 477 734
+ 4167 1
= 4168 17
imp 4169 89
all 4170
imp 4171 89
= 4168 5
imp 4173 89
all 4174
imp 4175 89
imp 113 4176
imp 4172 4177
all 4178
spec 130 570 896
spec 4179 25 4180
spec 4166 5 4181
= 118 117
imp 4183 89
all 4184
imp 4185 89
= 133 132
imp 4187 89
all 4188
imp 4189 89
= 3539 5
imp 4191 89
all 4192
imp 4193 89
+ 132 5
= 4152 4195
imp 4196 89
all 4197
imp 4198 89
imp 4194 4199
imp 4190 4200
= 3539 477
imp 4202 89
all 4203
imp 4204 89
+ 477 17
+ 4206 1
+ 477 5
= 4207 4208
imp 4209 89
all 4210
imp 4211 89
imp 113 4212
imp 4205 4213
all 4214
= 3551 117
imp 4216 89
all 4217
imp 4218 89
+ 734 17
+ 4220 1
= 4221 140
imp 4222 89
all 4223
imp 4224 89
imp 113 4225
imp 4219 4226
all 4227
all 4228
spec 149 17 896
spec 4229 17 4230
spec 4215 117 4231
spec 4201 1 4232
spec 97 17 896
mp 4186 4233 4234
= 571 5
imp 4236 89
all 4237
imp 4238 89
imp 197 4194
imp 4239 4240
spec 565 117 896
spec 4241 1 4242
+ 138 571
= 580 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 2566
imp 2566 4251
imp 4253 89
imp 4252 4254
+ 4206 737
= 736 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 4239
imp 4239 4263
imp 4265 89
imp 4264 4266
imp 4267 89
+ 602 2468
= 3154 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
= 737 5
imp 4277 89
all 4278
imp 4279 89
imp 4276 4280
imp 4280 4276
imp 4282 89
imp 4281 4283
imp 4284 89
all 4285
spec 617 117 896
spec 4286 17 4287
spec 4268 1 4288
mp 4252 896 896
intro 4290
intro 4291
mp 4255 4289 4292
intro 4293
dne 4294
= 1 140
refl 25
law 4297
subst 4296 25 5 896 4298
subst 3001 5 25 4299 896
mp 4251 4295 4300
mp 2566 4243 4301
mp 197 4302 896
mp 3973 4235 4303
mp 4150 4182 4304
= 140 1
imp 4306 4160
spec 115 25 896
spec 4307 5 4308
mp 110 4309 896
mp 4146 4305 4310
intro 4311
= 117 1
imp 4313 89
imp 2179 4314
spec 194 17 896
spec 4315 5 4316
mp 2041 4317 896
= 3389 1
= 3389 118
subst 361 1 0 896 1195
refl 1464
law 4322
subst 4320 0 1 4321 4323
subst 4319 25 5 896 4324
= 1 3389
subst 4326 1464 17 3380 4323
subst 4313 1464 5 4325 4327
mp 37 4318 4328
intro 4329
mp 197 4312 4330
mp 4142 896 4331
intro 4332
gen 4333
mp 112 4136 4334
intro 4335
dne 4336
intro 4337
intro 4338
gen 4339
gen 4340
gen 4341
mp 628 4113 4342
intro 4343
imp 2573 2566
spec 446 17 896
spec 4345 1 4346
+ 602 448
+ 3389 450
= 4348 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
+ 570 568
+ 1464 571
= 4357 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
= 649 2368
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4365 4372
+ 567 735
+ 570 737
= 4374 4375
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 2087
all 4383
+ 567 2466
+ 570 2468
= 4385 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
= 2963 3162
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4393 4400
all 4401
all 4402
spec 592 17 896
spec 4403 1 4404
spec 4384 0 4405
spec 4373 5 4406
+ 132 117
+ 4408 568
= 4409 650
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
= 1 1464
refl 1462
law 4418
subst 4417 1462 5 1468 4419
refl 8
law 4421
spec 4013 8 4024
mp 610 4423 896
subst 4012 8 8 4422 4424
subst 4416 5 1462 4420 4425
mp 4356 4407 4426
mp 2232 4347 4427
intro 4428
mp 611 896 4429
= 4348 460
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
+ 4408 571
= 2244 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4416 4445
spec 4022 8 4023
spec 4446 5 4447
+ 132 0
+ 4449 571
= 2244 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4372 4365
imp 2087 4382
all 4459
imp 4400 4393
all 4461
all 4462
spec 597 17 896
spec 4463 1 4464
spec 4460 0 4465
spec 4458 5 4466
spec 2574 1 2575
mp 421 4468 896
mp 2232 4467 4469
subst 4457 8 8 4422 4470
subst 4416 1462 5 1468 4471
mp 4437 4448 4472
intro 4473
mp 612 4430 4474
intro 4475
gen 4476
gen 4477
gen 4478
mp 618 4344 4479
intro 4480
= 449 2225
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
* 117 0
+ 17 4489
= 4490 433
imp 4491 89
all 4492
imp 4493 89
spec 4486 0 896
= 3440 1919
spec 4492 1 896
= 4490 1
= 153 1
+ 0 153
= 1 4500
= 4500 1
+ 0 1583
spec 3 1583 896
= 4500 2
* 1 117
= 315 4506
spec 66 17 896
spec 4507 1 4508
refl 1919
law 4510
subst 4505 70 1583 4509 4511
subst 4502 4503 1583 4504 4512
subst 4501 1919 1583 4513 4511
subst 4499 1583 1919 4514 4509
= 1 153
refl 70
law 4517
subst 4516 70 5 896 4518
subst 519 70 1919 4515 4519
= 4490 25
mul0 17
law 4522
refl 3440
law 4524
subst 4521 2654 0 4523 4525
subst 4498 1462 5 1468 4526
subst 4498 5 1919 4520 4527
mp 4496 4497 4528
intro 4529
mp 4494 4495 4530
intro 4531
mp 4488 896 4532
intro 4533
gen 4534
mp 443 896 4535
intro 4536
dne 4537
intro 4538
gen 4539
gen 4540
mp 601 4481 4541
intro 4542
+ 117 477
+ 4544 735
+ 4137 737
= 4545 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
+ 132 734
+ 4554 2466
+ 4151 2468
= 4555 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
* 734 17
+ 4544 4564
= 4565 4546
imp 4566 89
all 4567
imp 4568 89
spec 4561 5 896
spec 4567 1 896
= 4565 1
+ 17 580
+ 477 4564
+ 117 4574
= 4575 1
+ 17 581
+ 117 2079
= 4578 1
* 1 477
+ 4580 570
+ 4137 735
= 1 4582
= 4582 1
+ 570 4580
* 5 734
+ 4137 4586
= 4587 1
+ 4580 117
+ 17 4589
+ 4586 1
+ 117 4591
+ 4586 118
= 4592 4593
+ 132 8
+ 5 133
= 4595 4596
all 4597
spec 34 17 896
spec 4598 4580 4599
spec 4594 117 4600
+ 117 4580
+ 17 4602
+ 132 4586
+ 117 4604
= 4605 118
spec 3890 4580 3891
refl 4603
law 4608
subst 4606 4602 4589 4607 4609
+ 117 133
= 4138 4611
+ 4195 1
= 4613 4595
all 4614
spec 23 17 896
spec 4615 117 4616
spec 4612 4580 4617
subst 4588 4603 4590 4610 4618
subst 4588 4590 4581 4601 4619
= 4582 4138
* 1 734
= 737 4622
spec 66 477 896
spec 4623 1 4624
refl 572
law 4626
subst 4621 571 4580 4625 4627
subst 4584 4585 4581 4620 4628
subst 4583 572 4581 4629 4627
= 4578 118
= 2079 1
= 2079 133
refl 581
law 4634
subst 4633 571 4580 4625 4635
subst 4632 4602 4589 4607 4636
refl 4577
law 4638
subst 4631 581 4589 4637 4639
subst 4579 4590 4581 4601 4640
subst 4579 4581 572 4630 4641
= 4575 118
refl 4573
law 4644
subst 4643 580 581 896 4645
subst 4576 4577 572 4642 4646
* 5 477
+ 4648 567
= 1 4575
+ 4648 132
+ 17 4651
* 17 734
+ 4653 1
+ 117 4654
+ 4653 118
= 4655 4656
spec 4598 4648 4599
spec 4657 132 4658
= 4574 1
+ 132 4648
spec 3541 4648 3542
= 4574 3539
spec 4623 5 4624
refl 580
law 4665
subst 4663 568 4648 4664 4666
subst 4660 4661 4651 4662 4667
subst 4643 580 4651 4668 4645
subst 4576 4652 4649 4659 4669
subst 4650 4573 4649 4670 4645
+ 567 4648
+ 4544 4653
= 4673 1
+ 17 4661
+ 477 4653
+ 117 4676
= 4677 118
refl 4675
law 4679
subst 4678 4661 4651 4662 4680
+ 4544 1
+ 117 3539
= 4682 4683
spec 4615 132 4616
spec 4684 4648 4685
subst 4674 4675 4652 4681 4686
subst 4674 4652 4649 4659 4687
= 4565 4682
refl 569
law 4690
subst 4689 568 4648 4664 4691
subst 4572 4672 4649 4688 4692
subst 4572 4649 4573 4671 4693
subst 4572 4573 572 4647 4694
mp 573 4571 4695
intro 4696
mp 4569 4570 4697
intro 4698
mp 4563 896 4699
intro 4700
gen 4701
mp 584 896 4702
intro 4703
dne 4704
mp 4553 896 4705
intro 4706
gen 4707
mp 587 896 4708
intro 4709
dne 4710
intro 4711
gen 4712
gen 4713
gen 4714
gen 4715
mp 598 4543 4716
intro 4717
= 4574 738
imp 4719 89
all 4720
imp 4721 89
spec 3111 5 896
spec 4720 1 896
= 4573 4577
+ 1 4574
+ 1 2079
= 4726 4727
= 4574 2079
imp 4728 4729
+ 1 3498
= 4731 13
= 3498 5
imp 4732 4733
all 4734
spec 46 580 896
spec 4735 581 4736
spec 4730 17 4737
= 1 4578
subst 4739 4577 4581 4641 4639
subst 4584 4581 4577 4740 4629
subst 4572 572 4577 4741 896
= 1 4565
subst 4743 569 4649 4693 4691
subst 4576 4649 569 4744 4670
subst 4576 569 4577 4742 4745
mp 4725 4738 4746
mp 582 4724 4747
intro 4748
mp 4722 4723 4749
intro 4750
mp 3113 896 4751
intro 4752
gen 4753
mp 575 896 4754
intro 4755
dne 4756
mp 745 896 4757
intro 4758
gen 4759
mp 578 896 4760
intro 4761
dne 4762
intro 4763
gen 4764
gen 4765
gen 4766
gen 4767
mp 593 4718 4768
intro 4769
+ 153 1
= 4771 17
imp 4772 89
all 4773
imp 4774 89
= 118 153
imp 4776 89
all 4777
imp 4778 89
= 133 151
imp 4780 89
all 4781
imp 4782 89
= 152 5
imp 4784 89
all 4785
imp 4786 89
imp 4787 3973
imp 4783 4788
= 3539 17
imp 4790 89
all 4791
imp 4792 89
imp 113 4194
imp 4793 4794
all 4795
spec 130 17 896
spec 4796 70 4797
spec 4789 5 4798
= 133 448
imp 4800 89
all 4801
imp 4802 89
imp 225 4803
spec 561 17 896
spec 4804 1 4805
spec 2876 1 2877
spec 102 1 896
mp 102 4807 4808
subst 196 0 1 896 2646
mp 196 896 4810
intro 4811
mp 1868 4809 4812
mp 225 4806 4813
mp 4779 4799 4814
imp 4499 4787
spec 115 70 896
spec 4816 5 4817
mp 441 4818 896
mp 4775 4815 4819
intro 4820
= 153 315
subst 4822 1 0 896 4518
subst 4499 2654 0 4523 4823
subst 519 70 0 4824 4519
mp 271 896 4825
intro 4826
mp 197 4821 4827
mp 122 896 4828
intro 4829
gen 4830
mp 443 896 4831
intro 4832
dne 4833
intro 4834
intro 4835
gen 4836
gen 4837
mp 566 4770 4838
intro 4839
* 17 51
+ 4841 1
= 4842 69
imp 4843 89
all 4844
imp 4845 89
= 25 4841
imp 4847 89
all 4848
imp 4849 89
* 117 51
= 118 4851
imp 4852 89
all 4853
imp 4854 89
+ 4851 1
= 4856 5
imp 4857 89
all 4858
imp 4859 89
imp 4860 126
imp 4855 4861
* 5 51
spec 4130 4863 4131
spec 4862 59 4864
= 5 4863
imp 519 126
spec 115 5 896
spec 4867 4863 4868
= 1 4841
spec 53 5 896
refl 4863
law 4872
subst 4870 4863 5 4871 4873
mp 4866 4869 4874
mp 4850 4865 4875
= 25 17
imp 4877 89
all 4878
imp 4879 89
= 4856 153
imp 4881 89
all 4882
imp 4883 89
imp 225 4884
imp 4186 4885
= 152 448
imp 4887 89
all 4888
imp 4889 89
imp 113 4890
imp 4190 4891
all 4892
= 3539 117
imp 4894 89
all 4895
imp 4896 89
+ 958 1
= 4898 153
imp 4899 89
all 4900
imp 4901 89
imp 113 4902
imp 4897 4903
all 4904
all 4905
spec 162 5 896
spec 4906 5 4907
spec 4893 51 4908
spec 4886 1 4909
spec 97 5 896
mp 4880 4910 4911
mp 225 4912 896
mp 4846 4876 4913
intro 4914
gen 4915
gen 4916
mp 562 4840 4917
intro 4918
= 4771 132
imp 4920 89
imp 280 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 276 4926
imp 4927 89
imp 2297 4928
imp 4929 89
imp 4930 89
all 4931
imp 1161 89
imp 255 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 303 4938
imp 4939 89
imp 299 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
spec 311 17 896
spec 4945 5 4946
= 449 2257
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
spec 4952 1 896
+ 117 2654
= 3441 4956
spec 546 0 896
= 432 1
+ 153 17
= 4960 1
+ 132 4489
= 1 4962
= 4962 1
= 4962 133
refl 4956
law 4966
subst 4965 2654 0 4523 4967
subst 4964 3389 117 3391 4968
subst 4963 4956 117 4969 4967
= 152 477
imp 4971 89
imp 512 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 2321 4977
imp 4978 89
imp 2622 4979
imp 4980 89
imp 2316 1120
= 2322 477
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 280 4987
imp 4988 89
imp 2321 4989
imp 4990 89
imp 4982 4991
imp 4992 89
imp 4993 4920
imp 4981 4994
imp 698 271
= 4898 734
imp 4997 89
imp 2452 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 704 5003
imp 5004 89
imp 4996 5005
imp 5006 89
imp 698 1148
= 722 734
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 512 5013
imp 5014 89
imp 704 5015
imp 5016 89
imp 5008 5017
imp 5018 89
imp 5019 514
imp 5007 5020
all 5021
= 282 2144
imp 5023 89
imp 280 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 276 5029
imp 5030 89
imp 272 5031
imp 5032 89
= 1 734
imp 270 5034
= 316 2144
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 255 5040
imp 5041 89
imp 276 5042
imp 5043 89
imp 5035 5044
imp 5045 89
= 256 734
imp 5046 5047
imp 5033 5048
all 5049
all 5050
spec 542 117 896
spec 5051 17 5052
spec 5022 1 5053
spec 4995 5 5054
mp 4930 5055 896
mp 770 5056 896
subst 4961 117 4956 4970 5057
+ 1583 5
= 1 4960
= 4960 42
refl 339
law 5062
subst 5061 70 1583 4509 5063
subst 5060 339 5059 5064 5063
+ 5 1583
spec 1456 1583 1457
= 432 25
refl 3441
law 5069
subst 5068 70 1583 4509 5070
subst 4959 5066 5059 5067 5071
subst 4959 5059 339 5065 5072
subst 4959 339 4956 5058 5073
mp 4957 4958 5074
intro 5075
mp 548 4955 5076
intro 5077
mp 4954 896 5078
intro 5079
gen 5080
mp 4932 4947 5081
intro 5082
dne 5083
intro 5084
gen 5085
gen 5086
gen 5087
mp 555 4919 5088
intro 5089
imp 2316 270
+ 503 1
= 5092 477
imp 5093 89
imp 512 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 2321 5099
imp 5100 89
imp 5091 5101
imp 5102 89
imp 4993 286
imp 5103 5104
imp 2321 5105
imp 5019 517
imp 5007 5107
imp 704 5108
all 5109
imp 5047 89
imp 255 5111
imp 5112 89
imp 5046 5113
imp 5033 5114
imp 276 5115
all 5116
all 5117
spec 536 117 896
spec 5118 17 5119
spec 5110 5 5120
spec 5106 1 5121
mp 276 5122 2928
mp 293 5123 896
mp 327 5124 896
mp 257 896 896
intro 5126
intro 5127
mp 259 5125 5128
intro 5129
dne 5130
mp 257 896 5131
intro 5132
+ 281 5
= 5134 1
spec 3 1 896
= 5134 13
= 281 1
= 281 1583
refl 69
law 5140
subst 5139 17 0 896 5141
subst 5138 681 0 3393 5142
refl 256
law 5144
subst 5137 69 0 5143 5145
subst 5135 2 1 5136 5146
subst 5135 1 117 2939 5147
mp 257 896 5148
intro 5149
mp 2681 5133 5150
intro 5151
dne 5152
intro 5153
intro 5154
gen 5155
gen 5156
gen 5157
gen 5158
mp 543 5090 5159
intro 5160
mp 290 896 896
intro 5162
intro 5163
mp 292 896 5164
intro 5165
dne 5166
mp 276 5167 896
= 5134 132
imp 5169 89
imp 2045 5170
imp 5171 89
* 477 132
+ 5173 1
= 5174 734
imp 5175 89
imp 2452 5176
imp 5177 89
= 5 17
imp 5179 89
imp 4313 5180
+ 503 5
= 5182 477
imp 5183 89
imp 708 5184
imp 5185 89
+ 5173 17
= 5187 734
imp 5188 89
imp 2975 5189
imp 5190 89
imp 2719 2771
imp 5191 5192
= 476 2144
imp 5194 89
all 5195
imp 5196 89
* 734 477
+ 5198 117
= 5199 2144
imp 5200 89
imp 5197 5201
imp 5202 89
= 477 5
imp 5204 4314
imp 5205 89
imp 2742 5206
imp 5203 5207
all 5208
* 2144 734
+ 5210 17
= 5211 2465
imp 5212 89
imp 2753 5213
imp 5214 89
= 734 5
imp 5216 520
imp 5217 89
imp 2768 5218
imp 5215 5219
all 5220
all 5221
spec 2800 117 2817
spec 5222 5 5223
spec 5209 1 5224
spec 5193 17 5225
mp 5186 5226 896
mp 2693 5227 896
mp 5179 896 896
intro 5229
intro 5230
mp 5181 5228 5231
intro 5232
dne 5233
subst 5178 5 17 5234 896
intro 5235
mp 2693 5236 2833
mp 508 896 5237
intro 5238
gen 5239
mp 2686 896 5240
intro 5241
dne 5242
intro 5243
mp 2687 5244 2847
intro 5245
mp 2045 5246 2855
intro 5247
mp 2321 2868 896
mp 2690 5248 5249
intro 5250
mp 283 896 896
intro 5252
intro 5253
mp 285 896 5254
intro 5255
dne 5256
mp 283 5251 5257
intro 5258
mp 280 896 896
intro 5260
intro 5261
mp 285 896 5262
intro 5263
dne 5264
mp 280 5259 5265
intro 5266
mp 286 5267 896
mp 5172 896 5268
intro 5269
gen 5270
mp 288 5168 5271
intro 5272
dne 5273
intro 5274
intro 5275
intro 5276
gen 5277
gen 5278
gen 5279
gen 5280
mp 537 5161 5281
intro 5282
= 477 198
imp 5284 89
all 5285
spec 226 132 896
spec 2181 132 2186
mp 2171 5288 2196
intro 2831
intro 5290
mp 507 896 5291
intro 5292
dne 5293
mp 502 5289 5294
mp 704 5287 5295
= 132 17
imp 518 89
imp 5297 5298
imp 5299 89
= 476 6
imp 5301 89
all 5302
imp 5303 89
* 198 132
+ 5305 117
= 5306 734
imp 5307 89
imp 5304 5308
imp 5309 89
* 198 17
+ 5311 5
= 5312 734
imp 5313 89
imp 178 5314
imp 5315 89
= 118 477
imp 5317 89
all 5318
imp 5319 89
= 3551 5
imp 5321 89
all 5322
imp 5323 89
= 8 734
imp 5325 89
all 5326
imp 5327 89
imp 5328 2743
imp 5324 5329
spec 219 132 896
spec 5330 17 5331
= 498 173
imp 5333 89
all 5334
imp 5335 89
* 6 117
+ 5337 17
= 5338 2144
+ 58 132
= 5340 2144
= 8 132
imp 5342 89
all 5343
imp 5344 89
imp 5341 5345
imp 5339 5346
imp 5336 5347
= 476 233
imp 5349 89
all 5350
imp 5351 89
* 173 5
+ 5353 117
= 5354 2465
* 173 1
+ 5356 477
= 5357 2465
imp 5358 209
imp 5355 5359
imp 5352 5360
all 5361
= 2705 475
imp 5363 89
all 5364
imp 5365 89
* 233 5
+ 5367 132
= 5368 2776
+ 238 17
= 5370 2776
imp 5371 209
imp 5369 5372
imp 5366 5373
all 5374
all 5375
= 484 2801
= 487 2801
imp 5378 209
imp 5377 5379
imp 482 5380
all 5381
all 5382
all 5383
v n11
= 484 5385
= 487 5385
imp 5387 209
imp 5386 5388
imp 482 5389
all 5390
all 5391
all 5392
all 5393
spec 496 734 896
spec 5394 1 5395
spec 5384 5 5396
spec 5376 117 5397
spec 5362 17 5398
spec 5348 132 5399
mp 178 5400 896
mp 5313 5401 896
mp 5307 5402 896
mp 4897 5332 5403
= 2705 173
imp 5405 89
all 5406
imp 5407 89
* 6 477
+ 5409 132
= 5410 2144
+ 58 17
= 5412 2144
imp 5413 5328
imp 5411 5414
imp 5408 5415
= 2727 233
imp 5417 89
all 5418
imp 5419 89
+ 5353 477
= 5421 2465
+ 5356 117
= 5423 2465
imp 5424 209
imp 5422 5425
imp 5420 5426
all 5427
s 2144
+ 5429 1
= 5430 475
imp 5431 89
all 5432
imp 5433 89
+ 5367 734
= 5435 2776
imp 5436 5372
imp 5434 5437
all 5438
all 5439
spec 5384 117 5396
spec 5440 5 5441
spec 5428 132 5442
spec 5416 17 5443
mp 5304 5444 896
mp 5307 5445 896
mp 5313 5446 896
mp 5320 5404 5447
mp 5297 896 5448
+ 5305 5
= 5306 5450
= 3889 42
imp 5452 5297
= 3540 13
imp 5454 5204
all 5455
spec 46 117 896
spec 5456 5 5457
spec 5453 5305 5458
= 5410 1
= 2144 1
= 5338 5412
refl 132
law 5463
subst 1148 132 17 5448 5464
refl 5312
law 5466
subst 5462 17 132 5465 5467
= 1 5338
subst 5469 5312 734 896 5467
subst 5461 5312 5450 5468 5470
subst 5460 734 5450 5471 896
mp 5451 5459 5472
mp 518 5449 5473
intro 5474
intro 5475
mp 5313 896 896
intro 5477
intro 5478
mp 5315 896 5479
intro 5480
dne 5481
mp 5313 5476 5482
intro 5483
mp 178 896 896
intro 5485
intro 5486
mp 5315 896 5487
intro 5488
dne 5489
mp 178 5484 5490
intro 5491
+ 4506 17
= 5493 2144
imp 5494 89
imp 1641 5495
imp 5496 89
subst 5497 477 198 896 896
mp 5316 5492 5498
intro 5499
mp 5307 896 896
intro 5501
intro 5502
mp 5309 896 5503
intro 5504
dne 5505
mp 5307 5500 5506
intro 5507
mp 5304 896 896
intro 5509
intro 5510
mp 5309 896 5511
intro 5512
dne 5513
mp 5304 5508 5514
intro 5515
= 2705 5
imp 5517 89
all 5518
imp 5519 89
+ 4580 132
= 5521 2144
imp 5522 89
imp 5520 5523
imp 5524 89
subst 5525 477 198 896 896
mp 5310 5516 5526
mp 5300 896 5527
intro 5528
gen 5529
mp 5286 5296 5530
intro 5531
dne 5532
intro 5533
intro 5534
gen 5535
gen 5536
gen 5537
gen 5538
gen 5539
gen 5540
mp 530 5283 5541
intro 5542
* 478 17
+ 5544 132
s 5545
+ 5546 1
= 5547 5545
imp 5548 89
all 5549
imp 5550 89
spec 186 484 896
* 478 5
+ 5553 117
+ 5554 1
= 5555 5545
imp 5556 89
all 5557
imp 5558 89
= 5547 5554
imp 5560 89
all 5561
imp 5562 89
* 2726 117
+ 5564 477
s 5565
+ 5566 1
* 2726 17
+ 5568 132
= 5567 5569
imp 5570 89
all 5571
imp 5572 89
+ 5569 1
= 5574 5
imp 5575 89
all 5576
imp 5577 89
= 5567 5
imp 5579 89
all 5580
imp 5581 89
imp 5578 5582
imp 5573 5583
* 5429 132
+ 5585 734
s 5586
+ 5587 1
= 5588 17
imp 5589 89
all 5590
imp 5591 89
= 5588 5
imp 5593 89
all 5594
imp 5595 89
imp 113 5596
imp 5592 5597
all 5598
s 484
spec 130 5600 896
spec 5599 487 5601
spec 5584 484 5602
+ 5544 478
+ 5604 1
= 5605 5554
imp 5606 89
all 5607
imp 5608 89
= 5547 5604
imp 5610 89
all 5611
imp 5612 89
+ 5564 2726
= 5567 5614
imp 5615 89
all 5616
imp 5617 89
+ 5614 1
= 5619 5
imp 5620 89
all 5621
imp 5622 89
imp 5623 5582
imp 5618 5624
+ 483 475
spec 5599 5626 5601
spec 5625 487 5627
+ 5544 475
+ 5629 1
= 5630 5604
imp 5631 89
all 5632
imp 5633 89
= 5547 5629
imp 5635 89
all 5636
imp 5637 89
+ 5564 478
= 5567 5639
imp 5640 89
all 5641
imp 5642 89
+ 5639 1
= 5644 5
imp 5645 89
all 5646
imp 5647 89
imp 5648 5582
imp 5643 5649
+ 483 233
spec 5599 5651 5601
spec 5650 5626 5652
= 5600 5651
= 5546 1
imp 5655 5582
spec 115 5600 896
spec 5656 5651 5657
= 1 5629
addS 483 117
law 5660
refl 5651
law 5662
subst 5659 5651 5600 5661 5663
mp 5654 5658 5664
mp 5638 5653 5665
+ 5544 1
= 5667 5544
imp 5668 89
all 5669
imp 5670 89
+ 5564 1
= 5672 5564
imp 5673 89
all 5674
imp 5675 89
+ 5564 5
= 5644 5677
imp 5678 89
all 5679
imp 5680 89
imp 5520 5681
imp 5676 5682
+ 5585 1
= 5684 5585
imp 5685 89
all 5686
imp 5687 89
+ 5585 17
+ 5689 1
+ 5585 5
= 5690 5691
imp 5692 89
all 5693
imp 5694 89
imp 113 5695
imp 5688 5696
all 5697
s 2465
* 5699 477
+ 5700 1
= 5701 117
imp 5702 89
all 5703
imp 5704 89
+ 5700 17
+ 5706 1
= 5707 140
imp 5708 89
all 5709
imp 5710 89
imp 113 5711
imp 5705 5712
all 5713
all 5714
spec 149 483 896
spec 5715 483 5716
spec 5698 233 5717
spec 5683 475 5718
spec 97 483 896
mp 5671 5719 5720
mp 482 5721 896
mp 5634 5666 5722
mp 5613 5628 5723
+ 5553 1
= 5725 5554
imp 5726 89
all 5727
imp 5728 89
= 5605 5553
imp 5730 89
all 5731
imp 5732 89
= 5619 5568
imp 5734 89
all 5735
imp 5736 89
+ 5568 1
= 5738 5
imp 5739 89
all 5740
imp 5741 89
imp 5742 5623
imp 5737 5743
+ 5585 5429
+ 5745 1
= 5746 17
imp 5747 89
all 5748
imp 5749 89
= 5746 5
imp 5751 89
all 5752
imp 5753 89
imp 113 5754
imp 5750 5755
all 5756
spec 130 5626 896
spec 5757 486 5758
spec 5744 487 5759
* 478 173
+ 5761 1
= 5762 5553
imp 5763 89
all 5764
imp 5765 89
= 5605 5761
imp 5767 89
all 5768
imp 5769 89
* 2726 233
= 5619 5771
imp 5772 89
all 5773
imp 5774 89
+ 5771 1
= 5776 5
imp 5777 89
all 5778
imp 5779 89
imp 5780 5623
imp 5775 5781
* 475 6
spec 5757 5783 5758
spec 5782 486 5784
= 5626 5783
= 5604 1
imp 5787 5623
spec 115 5626 896
spec 5788 5783 5789
= 1 5761
mulS 475 5
law 5792
refl 5783
law 5794
subst 5791 5783 5626 5793 5795
mp 5786 5790 5796
mp 5770 5785 5797
= 2705 478
imp 5799 89
all 5800
imp 5801 89
= 2727 2726
imp 5803 89
all 5804
imp 5805 89
* 2726 5
= 5776 5807
imp 5808 89
all 5809
imp 5810 89
imp 1641 5811
imp 5806 5812
= 5430 5429
imp 5814 89
all 5815
imp 5816 89
* 5429 17
+ 5818 1
* 5429 5
= 5819 5820
imp 5821 89
all 5822
imp 5823 89
imp 113 5824
imp 5817 5825
all 5826
+ 5699 1
= 5828 117
imp 5829 89
all 5830
imp 5831 89
* 5699 17
+ 5833 1
= 5834 153
imp 5835 89
all 5836
imp 5837 89
imp 113 5838
imp 5832 5839
all 5840
all 5841
spec 162 475 896
spec 5842 475 5843
spec 5827 6 5844
spec 5813 1 5845
spec 97 475 896
mp 5802 5846 5847
mp 191 5848 896
mp 5766 5798 5849
mp 5733 5760 5850
= 487 487
spec 5727 17 896
refl 487
law 5854
mp 5852 5853 5855
intro 5856
mp 5729 5851 5857
mp 5609 5724 5858
mp 5563 5603 5859
= 487 484
= 5554 1
imp 5862 5578
spec 115 487 896
spec 5863 484 5864
= 1 5545
refl 484
law 5867
subst 5866 484 477 896 5868
subst 5862 477 484 5869 896
mp 5861 5865 5870
mp 5559 5860 5871
mp 5551 5552 5872
intro 5873
mp 191 5874 1675
intro 5875
dne 5876
intro 5877
intro 5878
intro 5879
gen 5880
gen 5881
gen 5882
gen 5883
gen 5884
gen 5885
mp 497 5543 5886
intro 5887
imp 361 89
spec 215 1 896
spec 214 5 5890
imp 4097 3942
spec 211 5 896
spec 5892 1 5893
mp 205 5894 896
mp 209 5891 5895
spec 4867 1 4868
subst 361 1 5 896 1195
mp 109 5897 5898
mp 113 896 5899
intro 5900
mp 5889 5896 5901
intro 5902
gen 5903
gen 5904
mp 474 5888 5905
intro 5906
= 649 4005
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
= 2079 3002
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
spec 5919 1 896
= 451 449
spec 5909 5 896
+ 132 958
= 1 5925
refl 449
law 5927
subst 5926 449 451 896 5928
mp 5923 5924 5929
intro 5930
mp 5911 5922 5931
intro 5932
mp 5921 896 5933
intro 5934
gen 5935
mp 454 896 5936
intro 5937
dne 5938
mp 5914 896 5939
intro 5940
gen 5941
mp 457 896 5942
intro 5943
dne 5944
intro 5945
gen 5946
gen 5947
gen 5948
mp 471 5907 5949
intro 5950
= 450 117
imp 5952 89
all 5953
imp 5954 89
+ 117 151
= 450 5956
imp 5957 89
all 5958
imp 5959 89
= 450 151
imp 5961 89
all 5962
imp 5963 89
= 571 4195
imp 5965 89
all 5966
imp 5967 89
= 571 132
imp 5969 89
all 5970
imp 5971 89
imp 5968 5972
imp 4239 5973
= 737 18
imp 5975 89
all 5976
imp 5977 89
= 737 17
imp 5979 89
all 5980
imp 5981 89
imp 5978 5982
imp 4280 5983
all 5984
spec 430 117 896
spec 5985 17 5986
spec 5974 153 5987
= 153 153
spec 5962 5 896
refl 153
law 5991
mp 5989 5990 5992
intro 5993
mp 5964 5988 5994
= 315 432
spec 5958 1 896
= 448 1
= 1 5956
refl 432
law 6000
subst 5999 432 433 896 6001
+ 0 448
= 1 6003
= 6003 1
+ 0 4506
spec 3 4506 896
= 6003 2
* 1 132
= 450 6009
spec 66 117 896
spec 6010 1 6011
refl 433
law 6013
subst 6008 315 4506 6012 6014
subst 6005 6006 4506 6007 6015
subst 6004 433 4506 6016 6014
subst 5998 4506 433 6017 6012
subst 5998 433 432 6002 6018
mp 5996 5997 6019
intro 6020
mp 5960 5995 6021
mp 5955 896 6022
intro 6023
gen 6024
mp 436 896 6025
intro 6026
dne 6027
mp 413 896 6028
intro 6029
gen 6030
mp 439 896 6031
intro 6032
dne 6033
intro 6034
gen 6035
gen 6036
mp 447 5951 6037
intro 6038
= 315 4034
imp 6040 89
all 6041
imp 6042 89
= 450 18
imp 6044 89
all 6045
imp 6046 89
imp 6047 2566
imp 947 6048
= 571 17
imp 6050 89
all 6051
imp 6052 89
= 571 18
imp 6054 89
all 6055
imp 6056 89
imp 6057 4239
imp 6053 6058
all 6059
spec 425 17 896
spec 6060 1 6061
spec 6049 5 6062
mp 421 6063 896
spec 1456 1 1457
subst 2566 8 13 6065 896
mp 6043 6064 6066
intro 6067
intro 6068
gen 6069
gen 6070
gen 6071
mp 431 6039 6072
intro 6073
= 450 602
imp 6075 89
all 6076
+ 4408 1
= 6078 132
imp 6079 89
all 6080
imp 6081 89
refl 17
law 6083
subst 313 17 0 896 6084
spec 92 132 896
subst 4280 0 17 6085 6086
intro 6087
= 118 0
imp 6089 89
all 6090
imp 6091 89
spec 408 17 896
+ 0 132
= 4138 6094
imp 6095 89
all 6096
imp 6097 89
+ 0 5
= 4613 6099
imp 6100 89
all 6101
imp 6102 89
= 133 0
imp 6104 89
all 6105
imp 6106 89
imp 6103 6107
+ 4208 1
= 6109 18
imp 6110 89
all 6111
imp 6112 89
imp 6113 4793
all 6114
spec 171 17 896
spec 6115 0 6116
spec 6108 117 6117
= 6078 6094
imp 6119 89
all 6120
imp 6121 89
= 4138 4408
imp 6123 89
all 6124
imp 6125 89
+ 477 132
= 4152 6127
imp 6128 89
all 6129
imp 6130 89
+ 6127 1
= 6132 5
imp 6133 89
all 6134
imp 6135 89
imp 6136 4164
imp 6131 6137
+ 0 117
spec 4179 602 4180
spec 6138 6139 6140
= 570 602
= 4137 1
imp 6143 4164
spec 115 570 896
spec 6144 602 6145
= 1 4408
spec 3890 17 3891
refl 602
law 6149
subst 6147 602 570 6148 6150
mp 6142 6146 6151
mp 6126 6141 6152
= 133 6094
imp 6154 89
all 6155
imp 6156 89
= 6132 477
imp 6158 89
all 6159
imp 6160 89
imp 4194 6136
imp 6161 6162
+ 734 477
+ 6164 1
= 6165 17
imp 6166 89
all 6167
imp 6168 89
= 6165 5
imp 6170 89
all 6171
imp 6172 89
imp 113 6173
imp 6169 6174
all 6175
spec 130 602 896
spec 6176 117 6177
spec 6163 6139 6178
mp 6082 6179 896
= 117 6139
imp 2720 4194
spec 115 117 896
spec 6182 6139 6183
= 1 6094
spec 3 117 896
refl 6139
law 6187
subst 6185 6139 117 6186 6188
mp 6181 6184 6189
mp 6157 6180 6190
mp 6122 6153 6191
mp 6098 6118 6192
mp 6092 6093 6193
mp 270 6088 6194
intro 6195
= 2715 132
imp 6197 89
all 6198
imp 6199 89
= 6078 568
imp 6201 89
all 6202
imp 6203 89
= 6132 4564
imp 6205 89
all 6206
imp 6207 89
+ 4564 1
= 6209 5
imp 6210 89
all 6211
imp 6212 89
imp 6213 6136
imp 6208 6214
spec 6176 450 6177
spec 6215 117 6216
= 602 450
= 4408 1
imp 6219 6136
spec 115 602 896
spec 6220 450 6221
= 1 568
refl 450
law 6224
subst 6223 450 602 896 6225
mp 6218 6222 6226
mp 6204 6217 6227
= 4898 132
imp 6229 89
all 6230
imp 6231 89
= 2715 958
imp 6233 89
all 6234
imp 6235 89
= 6209 2732
imp 6237 89
all 6238
imp 6239 89
+ 2732 1
= 6241 5
imp 6242 89
all 6243
imp 6244 89
imp 6245 6213
imp 6240 6246
+ 3497 1
= 6248 17
imp 6249 89
all 6250
imp 6251 89
= 6248 5
imp 6253 89
all 6254
imp 6255 89
imp 113 6256
imp 6252 6257
all 6258
spec 130 450 896
spec 6259 448 6260
spec 6247 117 6261
= 3551 734
imp 6263 89
all 6264
imp 6265 89
= 6209 735
imp 6267 89
all 6268
imp 6269 89
imp 113 6270
imp 6266 6271
= 3799 2144
imp 6273 89
all 6274
imp 6275 89
+ 3505 1
= 6277 2466
imp 6278 89
all 6279
imp 6280 89
imp 113 6281
imp 6276 6282
all 6283
= 3854 117
imp 6285 89
all 6286
imp 6287 89
+ 3502 1
= 6289 153
imp 6290 89
all 6291
imp 6292 89
imp 113 6293
imp 6288 6294
all 6295
all 6296
spec 162 132 896
spec 6297 132 6298
spec 6284 1 6299
spec 6272 5 6300
spec 97 132 896
mp 4205 6301 6302
mp 209 6303 5895
mp 6236 6262 6304
= 448 117
= 958 1
imp 6307 6245
spec 115 448 896
spec 6308 117 6309
mp 6306 6310 896
mp 6232 6305 6311
mp 6200 6228 6312
mp 6082 6196 6313
mp 951 896 6314
intro 6315
= 737 132
imp 6317 89
all 6318
imp 6319 89
spec 6318 1 896
= 4005 4408
+ 1 735
= 6323 3889
= 735 132
imp 6324 6325
+ 1 3505
= 6327 13
= 3505 5
imp 6328 6329
all 6330
spec 46 571 896
spec 6331 117 6332
spec 6326 132 6333
= 736 1
+ 958 571
+ 2732 735
= 6337 1
* 477 25
* 734 140
= 6340 1
= 6340 737
refl 6339
law 6343
subst 6342 25 5 896 6344
subst 6341 568 4408 896 6345
= 1 6340
* 734 118
+ 2732 737
= 6348 6349
* 2144 8
+ 2466 2468
= 6351 6352
all 6353
spec 74 477 896
spec 6354 17 6355
spec 6350 1 6356
subst 6347 6339 6336 6357 6344
subst 6338 6339 4408 6346 6358
= 736 6323
= 1 2732
refl 958
law 6362
subst 6361 958 132 896 6363
refl 4005
law 6365
subst 6360 132 958 6364 6366
subst 6335 6336 4408 6359 6367
mp 6322 6334 6368
mp 948 6321 6369
intro 6370
mp 6320 896 6371
intro 6372
gen 6373
mp 112 896 6374
intro 6375
dne 6376
mp 951 896 6377
intro 6378
mp 205 6316 6379
intro 6380
dne 6381
mp 951 896 6382
intro 6383
gen 6384
mp 6077 896 6385
intro 6386
dne 6387
mp 947 896 6388
intro 6389
gen 6390
mp 412 896 6391
intro 6392
dne 6393
intro 6394
intro 6395
gen 6396
gen 6397
gen 6398
mp 426 6074 6399
intro 6400
spec 219 1 896
spec 218 0 6402
mp 407 6403 896
mp 102 6404 4808
intro 6405
gen 6406
mp 409 6401 6407
intro 6408
spec 907 1 896
subst 333 5 389 896 1219
= 1564 1
= 1567 1
+ 1 55
= 1570 8
spec 56 1 896
refl 6414
law 6417
subst 6415 55 1 6416 6418
+ 1 1400
= 1567 6420
refl 1440
law 6422
subst 6421 55 1 6416 6423
subst 6413 6414 389 6419 6424
spec 1441 1 1447
subst 6412 1440 389 6425 6426
= 849 64
subst 6428 359 1353 1499 1758
subst 1678 1439 389 6427 6429
subst 1678 389 5 6411 6430
mp 394 6410 6431
intro 6432
mp 909 896 6433
intro 6434
gen 6435
mp 392 896 6436
intro 6437
dne 6438
intro 6439
mp 398 896 6440
spec 884 1 896
subst 1756 371 5 896 1758
subst 519 371 389 6430 6443
mp 390 6442 6444
intro 6445
mp 886 896 6446
intro 6447
gen 6448
mp 396 896 6449
intro 6450
dne 6451
intro 6452
mp 399 6441 6453
intro 6454
gen 6455
mp 403 6409 6456
intro 6457
= 8 51
imp 6459 89
all 6460
imp 6461 89
spec 218 51 6402
spec 357 1 896
spec 356 51 6464
mp 380 896 896
intro 6466
intro 6467
mp 382 896 6468
intro 6469
dne 6470
spec 231 51 896
mp 366 6471 6472
mp 370 896 896
intro 6474
intro 6475
mp 378 6473 6476
intro 6477
dne 6478
mp 370 6465 6479
mp 6462 6463 6480
mp 225 6481 4813
intro 6482
intro 6483
gen 6484
gen 6485
mp 388 6458 6486
intro 6487
+ 1459 1
= 6489 1455
imp 6490 89
all 6491
imp 6492 89
= 4613 18
imp 6494 89
all 6495
imp 6496 89
imp 6497 4127
all 6498
spec 171 5 896
spec 6499 1 6500
spec 169 51 6501
= 174 1455
imp 6503 89
all 6504
imp 6505 89
= 6489 173
imp 6507 89
all 6508
imp 6509 89
+ 117 51
+ 6511 1
= 6512 233
imp 6513 89
all 6514
imp 6515 89
= 6512 5
imp 6517 89
all 6518
imp 6519 89
imp 1641 6520
imp 6516 6521
+ 132 51
+ 6523 1
= 6524 17
imp 6525 89
all 6526
imp 6527 89
= 6524 5
imp 6529 89
all 6530
imp 6531 89
imp 113 6532
imp 6528 6533
all 6534
spec 130 1455 896
spec 6535 6 6536
spec 6522 1561 6537
= 1455 6
imp 1461 6520
spec 115 1455 896
spec 6540 6 6541
= 1 173
refl 6
law 6544
subst 6543 6 1354 1478 6545
subst 1461 1354 6 6546 1458
mp 6539 6542 6547
mp 6510 6538 6548
= 7 1455
imp 6550 89
all 6551
imp 6552 89
imp 191 1641
imp 5336 6554
spec 3982 198 3983
spec 6555 1561 6556
mp 178 6557 896
= 198 1561
= 6 1
imp 6560 191
spec 115 198 896
spec 6561 1561 6562
= 1 1455
spec 15 1 896
spec 14 51 6565
refl 1561
law 6567
subst 6564 1561 221 6566 6568
= 1455 1
s 2660
= 1463 198
add0 1
law 6573
refl 6571
law 6575
subst 6572 2660 1 6574 6576
addS 1 0
law 6578
subst 6570 6571 198 6577 6579
subst 6564 1561 198 6580 6568
subst 6560 1561 221 6566 6581
subst 6560 221 1561 6569 6582
mp 6559 6563 6583
mp 6553 6558 6584
mp 6506 6549 6585
mp 6493 6502 6586
intro 6587
gen 6588
gen 6589
mp 358 6488 6590
intro 6591
= 256 132
imp 6593 89
imp 255 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 225 6602
spec 268 5 896
spec 6603 1 6604
mp 225 6605 4813
imp 327 89
all 6607
imp 6608 89
imp 4993 89
all 6610
imp 6611 89
spec 6610 1 896
imp 286 4993
imp 517 5019
all 6615
imp 5113 5046
all 6617
all 6618
spec 331 117 896
spec 6619 17 6620
spec 6616 5 6621
spec 6614 1 6622
mp 260 6623 896
mp 327 6613 6624
intro 6625
mp 6612 896 6626
intro 6627
gen 6628
mp 262 896 6629
intro 6630
dne 6631
mp 6609 896 6632
intro 6633
gen 6634
mp 265 6606 6635
intro 6636
dne 6637
mp 353 896 6638
intro 6639
= 5 5
imp 196 6641
+ 59 17
= 6643 17
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 191 6648
imp 6649 89
imp 225 6650
imp 6651 89
imp 6642 6652
imp 6653 89
spec 351 5 896
intro 1219
mp 6642 896 6656
spec 1869 1 1870
mp 225 6658 896
mp 1867 6659 4321
intro 6660
dne 6661
intro 6662
mp 6651 6657 6663
intro 6664
mp 6654 6655 6665
intro 6666
mp 353 896 6667
intro 6668
mp 197 6640 6669
intro 6670
dne 6671
gen 6672
gen 6673
mp 355 6592 6674
intro 6675
spec 1869 17 1870
= 221 173
imp 6678 89
all 6679
imp 6680 89
imp 191 225
imp 6681 6682
spec 2184 198 2185
spec 6683 17 6684
spec 2192 1 2193
mp 102 6686 4808
mp 231 6685 6687
mp 255 896 896
intro 6689
intro 6690
mp 259 896 6691
intro 6692
dne 6693
mp 255 6688 6694
mp 276 6677 6695
mp 2921 6696 6085
intro 6697
dne 6698
intro 6699
mp 314 896 6700
mp 255 896 6694
spec 318 5 896
mp 259 896 5128
intro 6704
dne 6705
mp 257 6703 6706
intro 6707
mp 320 6702 6708
intro 6709
intro 6710
mp 324 6701 6711
intro 6712
intro 6713
gen 6714
gen 6715
gen 6716
gen 6717
mp 332 6676 6718
intro 6719
imp 4932 89
imp 517 89
all 6722
imp 6723 89
imp 2321 6724
imp 6725 89
imp 2317 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
spec 6729 5 896
imp 286 5103
imp 517 5007
all 6734
imp 5113 5033
all 6736
all 6737
spec 297 117 896
spec 6738 17 6739
spec 6735 5 6740
spec 6733 1 6741
mp 260 6742 896
mp 293 6732 6743
intro 6744
mp 6731 896 6745
intro 6746
gen 6747
mp 262 896 6748
intro 6749
dne 6750
mp 6721 896 6751
intro 6752
gen 6753
mp 265 6606 6754
intro 6755
dne 6756
mp 310 896 6757
intro 6758
imp 196 2595
+ 2650 1
= 6761 17
imp 6762 89
imp 338 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 225 6768
imp 6769 89
imp 6760 6770
imp 6771 89
spec 308 0 896
mp 6760 896 2647
mp 6769 6774 6663
intro 6775
mp 6772 6773 6776
intro 6777
mp 310 896 6778
intro 6779
mp 197 6759 6780
intro 6781
dne 6782
gen 6783
gen 6784
mp 312 6720 6785
intro 6786
mp 272 896 6700
spec 287 1 896
mp 260 6789 896
intro 6790
intro 6791
mp 290 6788 6792
intro 6793
intro 6794
gen 6795
gen 6796
gen 6797
gen 6798
mp 298 6787 6799
intro 6800
spec 226 1 896
mp 225 6802 896
imp 4926 89
all 6804
imp 6805 89
imp 4938 89
all 6807
imp 6808 89
subst 333 5 198 896 1219
= 7 173
imp 6811 89
all 6812
imp 6813 89
+ 5356 5
= 6815 132
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 6814 6820
imp 6821 89
imp 6822 89
all 6823
spec 250 1 896
spec 249 17 6825
= 7 475
imp 6827 89
all 6828
imp 6829 89
+ 5367 1
= 6831 477
imp 6832 89
imp 6830 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
= 7 478
imp 6842 89
all 6843
imp 6844 89
+ 483 1
= 6846 734
imp 6847 89
imp 6845 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
spec 6854 1 896
= 174 233
imp 6858 89
all 6859
imp 6860 89
imp 6861 6817
imp 6862 89
spec 6836 5 896
mp 6861 896 896
mp 6816 6865 896
intro 6866
mp 6863 6864 6867
intro 6868
mp 6838 6857 6869
intro 6870
mp 6856 896 6871
intro 6872
gen 6873
mp 6818 896 6874
intro 6875
dne 6876
intro 6877
mp 6819 896 896
intro 6879
intro 6880
mp 6821 896 6881
intro 6882
dne 6883
mp 6819 6878 6884
intro 6885
mp 6814 896 896
intro 6887
intro 6888
mp 6821 896 6889
intro 6890
dne 6891
mp 6814 6886 6892
intro 6893
mp 6822 6894 896
mp 6841 896 6895
intro 6896
gen 6897
mp 6824 6826 6898
intro 6899
dne 6900
subst 6809 198 5 6810 6901
mp 6806 896 6902
intro 6903
gen 6904
mp 201 6803 6905
intro 6906
dne 6907
intro 6908
gen 6909
gen 6910
mp 269 6801 6911
intro 6912
= 239 173
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 237 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 249 6923
all 6924
= 6815 0
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6814 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
ind 249
+ 58 0
= 6937 0
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 231 6942
imp 6943 89
spec 6933 0 896
spec 231 1 896
mp 231 896 6946
* 198 0
+ 6948 0
= 6949 0
spec 6939 0 896
* 6 0
+ 6952 0
= 6953 1
mul0 198
law 6955
add0 6948
law 6957
subst 6954 6948 0 6956 6958
mp 6950 6951 6959
intro 6960
mp 6941 6947 6961
intro 6962
mp 6944 6945 6963
intro 6964
mp 6935 6936 6965
+ 486 5
= 6967 233
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 6830 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
mp 243 896 896
intro 6978
intro 6979
mp 245 896 6980
intro 6981
dne 6982
* 478 1
+ 6984 5
= 6985 475
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6845 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
= 6 233
imp 6996 89
s 173
+ 6998 1
= 6999 475
imp 7000 89
all 7001
imp 7002 89
+ 486 173
= 7004 233
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7003 7009
imp 7010 89
spec 6993 6 896
= 174 475
imp 7013 89
all 7014
imp 7015 89
imp 1454 89
s 233
+ 7018 1
= 7019 5
imp 7020 89
all 7021
imp 7022 89
imp 7017 7023
imp 1641 7024
spec 215 6 896
spec 7025 233 7026
mp 7016 7027 896
mp 6997 7028 896
mp 7003 896 7029
+ 238 6
= 7031 173
spec 7006 1 896
+ 483 173
= 7034 1
s 239
+ 483 17
s 7037
= 7038 198
refl 7036
law 7040
subst 7039 239 17 896 7041
addS 238 5
law 7043
subst 7035 7036 173 7042 7044
mp 7032 7033 7045
intro 7046
mp 7008 7030 7047
intro 7048
mp 7011 7012 7049
intro 7050
mp 6995 896 7051
intro 7052
+ 486 0
= 7054 233
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 2175 7059
imp 7060 89
spec 6993 0 896
spec 231 117 896
mp 2175 896 7063
* 233 198
+ 7065 0
= 7066 173
spec 7056 198 896
+ 5783 0
= 7069 1
+ 238 233
= 5626 1
+ 64 1
+ 64 173
= 7073 7074
= 1 475
subst 6543 6 233 896 6545
refl 233
law 7078
subst 7076 233 6 7077 7079
+ 58 6
refl 7081
law 7082
subst 7075 6 233 7080 7083
subst 7072 7031 173 7045 7084
mulS 233 1
law 7086
add0 7065
law 7088
subst 7070 7065 7071 7087 7089
subst 7070 7071 173 7085 7090
mp 7067 7068 7091
intro 7092
mp 7058 7064 7093
intro 7094
mp 7061 7062 7095
intro 7096
mp 6995 896 7097
intro 7098
mp 6997 7053 7099
intro 7100
dne 7101
mp 6995 896 7102
intro 7103
gen 7104
mp 242 6983 7105
intro 7106
dne 7107
intro 7108
mp 237 896 896
intro 7110
intro 7111
mp 245 896 7112
intro 7113
dne 7114
mp 237 7109 7115
mp 6977 896 7116
intro 7117
gen 7118
mp 248 896 7119
intro 7120
dne 7121
intro 7122
gen 7123
mp 6925 6966 7124
gen 7125
mp 251 6913 7126
intro 7127
gen 6687
mp 232 7128 7129
intro 7130
spec 203 1 896
mp 197 7132 6661
intro 7133
gen 7134
mp 227 7131 7135
intro 7136
spec 3982 1 3983
spec 4036 5 7138
imp 520 1641
imp 126 7140
spec 215 5 896
spec 7141 1 7142
mp 113 7143 896
mp 192 7144 896
mp 191 7139 7145
mp 209 7146 896
mp 4061 4062 7147
intro 7148
dne 7149
intro 7150
intro 7151
gen 7152
gen 7153
mp 220 7137 7154
intro 7155
mp 197 7132 896
= 476 117
imp 7158 89
all 7159
imp 7160 89
spec 7159 1 896
+ 475 5
= 7163 1
= 1 138
refl 140
law 7166
subst 7165 140 17 896 7167
subst 313 17 140 7168 6084
= 7163 133
+ 51 3596
+ 117 198
+ 132 6
= 1 7173
= 7173 1
+ 117 221
+ 132 1354
= 7177 1
+ 51 118
+ 51 4195
= 7180 221
spec 3890 1 3891
refl 7179
law 7183
subst 7181 118 3596 7182 7184
+ 132 221
+ 51 133
= 7186 7187
+ 477 8
+ 5 3539
= 7189 7190
all 7191
spec 34 117 896
spec 7192 51 7193
spec 7188 1 7194
subst 7178 7179 7171 7185 7195
= 7173 133
refl 7172
law 7198
subst 7197 198 221 6582 7199
subst 7175 7176 7171 7196 7200
subst 7174 7172 7171 7201 7199
+ 51 117
+ 7203 1
+ 51 132
+ 7205 5
= 7206 1
+ 7205 1
= 7208 7187
spec 1385 117 1386
spec 7209 1 7210
subst 7207 7179 7171 7185 7211
= 7163 13
= 475 1
spec 3890 51 3891
= 1 6523
= 6523 1
s 3389
s 4449
= 7219 198
refl 7218
law 7221
subst 7220 3389 117 3391 7222
addS 117 0
law 7224
subst 7217 7218 233 7223 7225
refl 6511
law 7227
subst 7216 6511 233 7226 7228
subst 7214 6511 7203 7215 7229
refl 498
law 7231
subst 7213 233 7203 7230 7232
subst 7164 7204 7171 7212 7233
subst 7164 7171 7172 7202 7234
subst 7170 198 5 6810 7235
subst 7164 140 17 7169 7236
mp 2038 7162 7237
intro 7238
mp 7161 896 7239
intro 7240
gen 7241
mp 201 7157 7242
intro 7243
dne 7244
mp 2041 896 7245
intro 7246
= 117 118
subst 7248 0 1 4321 4327
subst 4313 25 5 896 7249
mp 37 896 7250
intro 7251
dne 7252
mp 2041 896 7253
intro 7254
mp 197 7247 7255
intro 7256
dne 7257
mp 2041 896 7258
intro 7259
gen 7260
mp 112 896 7261
intro 7262
dne 7263
intro 7264
intro 7265
gen 7266
gen 7267
mp 216 7156 7268
intro 7269
imp 191 89
= 8 173
imp 7272 89
all 7273
imp 7274 89
imp 7271 7275
all 7276
imp 211 7277
all 7278
imp 102 89
imp 7280 407
all 7281
ind 211
mp 102 896 4808
intro 7284
dne 7285
intro 7286
gen 7287
mp 7282 7283 7288
= 25 233
imp 7290 89
all 7291
imp 7292 89
= 8 475
imp 7294 89
all 7295
imp 7296 89
spec 180 1 896
spec 179 17 7298
imp 3973 89
imp 7300 5345
spec 7301 1 896
imp 3973 5304
spec 180 17 896
spec 7303 1 7304
mp 126 7305 896
subst 2179 198 5 6810 7306
mp 2041 896 7307
intro 7308
mp 4097 7302 7309
mp 3942 7299 7310
subst 7297 198 5 6810 7311
mp 7293 896 7312
intro 7313
gen 7314
mp 201 7157 7315
intro 7316
dne 7317
mp 7275 896 7318
intro 7319
= 8 233
imp 7321 89
all 7322
imp 7323 89
spec 102 6 896
subst 7324 0 1 4321 7325
mp 7275 896 7326
intro 7327
mp 197 7320 7328
intro 7329
dne 7330
intro 7331
gen 7332
intro 7333
gen 7334
mp 7279 7289 7335
mp 212 7270 7336
intro 7337
= 198 0
imp 7339 89
= 6 198
imp 7341 89
all 7342
imp 7343 89
imp 7340 7344
imp 203 7345
all 7346
imp 2595 89
= 0 198
imp 7349 89
all 7350
imp 7351 89
imp 7348 7352
ind 203
mp 2595 896 2646
intro 7355
dne 7356
intro 7357
mp 7353 7354 7358
= 198 198
spec 7342 1 896
refl 198
law 7362
mp 7360 7361 7363
intro 7364
intro 7365
intro 7366
gen 7367
mp 7347 7359 7368
mp 204 7338 7369
intro 7370
mp 191 7139 896
spec 115 1 896
spec 114 5 7373
mp 361 7374 3360
mp 209 7372 7375
mp 4061 4062 7376
intro 7377
intro 7378
gen 7379
gen 7380
mp 195 7371 7381
intro 7382
nz 1
law 7384
+ 5 198
= 7386 1462
+ 1 6
= 7388 2660
= 6 0
imp 7389 7390
+ 1 173
= 7392 13
= 173 5
imp 7393 7394
all 7395
spec 46 198 896
spec 7396 0 7397
spec 7391 5 7398
+ 17 6
= 7400 1
+ 173 5
= 7402 1
subst 7403 5 1462 4420 896
+ 51 13
= 1 7402
+ 1356 5
= 7407 1
+ 51 18
= 7409 221
refl 1383
law 7411
subst 7410 8 13 6065 7412
spec 1381 1 1387
subst 7408 1383 7405 7413 7414
= 7402 13
refl 7
law 7417
subst 7416 6 1354 1478 7418
subst 7403 1382 7405 7415 7419
subst 7406 7 7405 7420 7418
+ 5 221
+ 17 1354
= 7423 1
spec 1369 1 1375
subst 7424 1383 7405 7413 7425
= 7400 25
refl 7386
law 7428
subst 7427 198 221 6582 7429
subst 7401 7422 7405 7426 7430
subst 7401 7405 7 7421 7431
subst 7401 7 1462 7404 7432
mp 7387 7399 7433
mp 7339 7385 7434
mp 89 896 7435
intro 7436
gen 7437
mp 184 896 7438
intro 7439
dne 7440
intro 7441
gen 7442
mp 187 7383 7443
intro 7444
spec 5334 1 896
+ 233 5
= 7447 198
subst 333 5 25 4299 1219
= 7447 1
+ 51 42
s 25
s 140
= 1 7453
= 7453 1
+ 42 51
+ 629 51
= 7457 1
+ 1 1356
= 7422 1383
spec 34 1 896
spec 33 51 7461
spec 7460 17 7462
+ 1 1459
+ 5 6511
= 7465 8
spec 3597 51 3598
refl 7464
law 7468
subst 7466 1459 1356 7467 7469
= 4063 1371
spec 23 1 896
spec 22 17 7472
spec 7471 51 7473
subst 7458 7464 7459 7470 7474
subst 7458 7459 7451 7463 7475
s 42
= 1 7457
+ 42 0
s 7479
+ 629 0
s 7481
= 7482 198
add0 42
law 7484
refl 7480
law 7486
subst 7483 7479 42 7485 7487
addS 42 0
law 7489
subst 7458 7480 7477 7488 7490
refl 7456
law 7492
subst 7478 7456 7477 7491 7493
= 7453 198
refl 7452
law 7496
subst 7495 25 42 3599 7497
subst 7455 7477 7456 7494 7498
subst 7455 7456 7451 7476 7499
subst 7454 7452 7451 7500 7497
+ 7203 5
= 7502 1
+ 51 140
= 7504 221
refl 1368
law 7506
subst 7505 25 42 3599 7507
= 7204 7179
spec 1385 17 1386
spec 7509 1 7510
subst 7503 1368 7451 7508 7511
= 7447 13
= 233 1
= 1 6511
= 6511 1
= 7218 198
refl 1465
law 7518
subst 7517 1464 17 3380 7519
addS 17 0
law 7521
subst 7516 1465 173 7520 7522
refl 1459
law 7524
subst 7515 1459 173 7523 7525
subst 7514 1459 1356 7467 7526
refl 174
law 7528
subst 7513 173 1356 7527 7529
subst 7450 1380 7451 7512 7530
subst 7450 7451 7452 7501 7531
subst 7448 25 5 7449 7532
mp 175 7446 7533
intro 7534
mp 5336 896 7535
intro 7536
gen 7537
mp 112 896 7538
intro 7539
dne 7540
intro 7541
gen 7542
gen 7543
mp 181 7445 7544
intro 7545
spec 135 1 896
+ 118 5
= 7548 18
= 4613 118
= 4195 117
imp 7550 7551
= 4207 8
= 4206 5
imp 7553 7554
all 7555
spec 40 118 896
spec 7556 17 7557
spec 7552 5 7558
+ 4195 17
= 7560 1
+ 1 629
+ 138 5
= 1 7563
= 7563 1
+ 567 5
= 7566 1
+ 5 3596
spec 1373 1 1374
spec 32 117 7569
+ 17 4195
= 7571 25
refl 1371
law 7573
subst 7572 118 3596 7182 7574
+ 17 133
= 4072 7576
spec 1527 117 1528
spec 7577 1 7578
subst 7567 1371 7568 7575 7579
subst 7567 7568 7562 7570 7580
= 7563 13
refl 164
law 7583
subst 7582 140 629 3892 7584
subst 7565 4063 7562 7581 7585
subst 7564 164 7562 7586 7584
+ 3596 5
+ 3947 17
= 7589 1
+ 1 140
+ 5 138
= 7592 8
refl 7591
law 7594
subst 7593 140 629 3892 7595
+ 3947 1
= 7597 4596
spec 22 117 7472
spec 7598 5 7599
subst 7590 7591 7562 7596 7600
= 7560 42
refl 7548
law 7603
subst 7602 118 3596 7182 7604
subst 7561 7588 7562 7601 7605
subst 7561 7562 164 7587 7606
subst 7561 164 18 896 7607
mp 7549 7559 7608
mp 119 7547 7609
intro 7610
mp 137 896 7611
intro 7612
gen 7613
mp 167 896 7614
intro 7615
dne 7616
intro 7617
gen 7618
gen 7619
gen 7620
mp 172 7546 7621
intro 7622
* 477 117
+ 7624 1
= 7625 151
imp 7626 89
all 7627
imp 7628 89
* 734 132
+ 7630 1
= 7631 7624
imp 7632 89
all 7633
imp 7634 89
* 5 117
+ 7636 450
+ 7624 7637
= 7638 151
spec 7633 7637 896
* 17 132
+ 7641 64
+ 7630 7642
= 7643 4506
= 1 4220
refl 4208
law 7646
subst 7645 4208 132 896 7647
subst 1148 132 4208 7648 5464
* 4220 5
+ 7641 7650
+ 7630 7651
* 4220 1
= 7652 7653
= 1 4195
refl 118
law 7656
subst 7655 118 17 896 7657
subst 313 17 118 7658 6084
= 7652 1
* 117 477
+ 7636 7661
+ 4580 7662
+ 64 7663
* 4208 118
* 4220 4195
= 1 7666
= 7666 1
* 3954 3596
+ 17 734
* 7670 3947
= 7671 1
+ 64 7636
+ 4580 7661
+ 7673 7674
* 5 17
+ 7676 7641
* 132 734
+ 4586 7678
+ 7677 7679
= 7680 1
+ 7636 7674
+ 64 7682
+ 7641 7679
+ 7676 7684
+ 7676 1
= 7685 7686
+ 7641 4591
+ 7641 1
+ 4586 7689
= 7688 7690
+ 7661 8
+ 7661 1
+ 5 7693
= 7692 7694
all 7695
spec 34 7636 896
spec 7696 4580 7697
spec 7691 7661 7698
refl 7683
law 7700
subst 7687 7682 7663 7699 7701
+ 7677 1
+ 7676 7689
= 7703 7704
* 17 117
+ 7706 5
+ 7707 1
+ 7706 8
= 7708 7709
all 7710
spec 23 64 896
spec 7711 7636 7712
spec 7705 7674 7713
subst 7681 7683 7664 7702 7714
* 5 3596
* 477 3596
+ 7716 7717
* 17 3947
* 734 3947
+ 7719 7720
= 7721 1
+ 7673 7717
+ 7677 7720
= 7724 7703
= 7720 1
+ 571 7624
+ 735 7630
= 7728 1
+ 4580 7624
+ 4586 7630
= 7731 4591
spec 4623 117 4624
refl 7730
law 7734
subst 7732 7624 7661 7733 7735
+ 1 7630
= 7728 7737
refl 7727
law 7739
subst 7738 571 4580 4625 7740
subst 7729 7730 7674 7736 7741
* 734 8
+ 735 737
= 7743 7744
spec 6354 1 6355
spec 7745 117 7746
subst 7726 7727 7674 7742 7747
refl 7723
law 7749
subst 7725 7717 7674 7748 7750
+ 1 7720
= 7721 7752
= 7719 1
+ 59 7636
+ 69 7641
+ 1 7641
= 7756 7757
= 70 1583
spec 66 5 896
spec 7759 1 7760
refl 7755
law 7762
subst 7758 59 64 7761 7763
* 117 8
+ 153 315
= 7765 7766
all 7767
spec 74 5 896
spec 7768 1 7769
spec 72 117 7770
subst 7754 7755 7673 7764 7771
refl 7718
law 7773
subst 7753 7716 7673 7772 7774
subst 7722 7723 7675 7751 7775
* 7670 1
+ 70 737
= 7777 7778
* 140 1
+ 315 59
= 7780 7781
all 7782
spec 80 5 896
spec 7783 477 7784
spec 7779 3596 7785
subst 7672 7718 7675 7776 7786
subst 7672 7675 7664 7715 7787
* 3954 118
* 7670 4195
= 7790 7777
refl 7789
law 7792
subst 7791 118 3596 7182 7793
* 1 4195
= 7666 7795
spec 3669 5 3670
refl 7665
law 7798
subst 7796 4208 3954 7797 7799
subst 7668 7789 7669 7794 7800
subst 7668 7669 7664 7788 7801
subst 7667 7665 7664 7802 7799
+ 4580 7636
+ 64 7804
+ 7661 7805
+ 4586 7641
+ 7676 7807
+ 7678 7808
= 7809 1
+ 7661 7804
+ 64 7811
+ 7678 7807
+ 7676 7813
= 7814 7686
= 7813 1
+ 7661 7636
+ 4580 7817
+ 7678 7641
+ 4586 7819
= 7820 4591
+ 7678 1
+ 1 7678
= 7822 7823
spec 15 7661 896
spec 7824 7636 7825
refl 7818
law 7827
subst 7821 7817 7662 7826 7828
+ 7678 4591
+ 4586 7822
= 7830 7831
* 477 2144
+ 7833 8
+ 7833 1
+ 5 7835
= 7834 7836
all 7837
spec 34 7661 896
spec 7838 4580 7839
spec 7832 7636 7840
subst 7816 7818 7663 7829 7841
refl 7812
law 7843
subst 7815 7811 7663 7842 7844
+ 7678 7686
+ 7676 7822
= 7846 7847
spec 7838 64 7839
spec 7848 7804 7849
subst 7810 7812 7664 7845 7850
* 4208 1
+ 7636 7852
+ 7661 7853
+ 7678 7651
= 7855 7822
= 7651 1
+ 64 4580
+ 7636 7858
+ 7676 4586
+ 7641 7860
= 7861 1
+ 7636 4580
+ 64 7863
+ 7641 4586
+ 7676 7865
= 7866 7686
= 7689 7757
spec 15 7636 896
spec 7868 4580 7869
refl 7864
law 7871
subst 7867 7863 7804 7870 7872
+ 7641 7686
= 7874 7704
spec 7696 64 7697
spec 7875 4580 7876
subst 7862 7864 7805 7873 7877
= 7651 7689
= 7650 1
* 3954 1
* 7670 5
= 7882 1
+ 59 571
+ 69 735
= 7885 1
+ 64 571
+ 7676 735
= 7888 7686
refl 7887
law 7890
subst 7889 571 4580 4625 7891
= 7885 6323
refl 7884
law 7894
subst 7893 59 64 7761 7895
subst 7886 7887 7858 7892 7896
spec 7779 1 7785
subst 7883 7884 7858 7897 7898
= 7650 64
refl 7852
law 7901
subst 7900 4208 3954 7797 7902
subst 7880 7881 7858 7899 7903
refl 7853
law 7905
subst 7879 7852 7858 7904 7906
subst 7857 7859 7805 7878 7907
refl 7854
law 7909
subst 7856 7853 7805 7908 7910
+ 1 7651
= 7652 7912
+ 7624 7853
refl 7914
law 7915
subst 7913 7624 7661 7733 7916
subst 7660 7854 7806 7911 7917
subst 7660 7806 7664 7851 7918
subst 7660 7664 7665 7803 7919
subst 7654 118 17 7659 7920
subst 7644 4208 132 7649 7921
mp 7639 7640 7922
intro 7923
mp 7635 896 7924
intro 7925
gen 7926
mp 121 896 7927
intro 7928
dne 7929
mp 7629 896 7930
intro 7931
gen 7932
mp 136 896 7933
intro 7934
dne 7935
intro 7936
intro 7937
gen 7938
gen 7939
gen 7940
gen 7941
mp 163 7623 7942
intro 7943
+ 477 117
+ 7945 1
= 7946 138
imp 7947 89
all 7948
imp 7949 89
+ 734 132
+ 7951 1
= 7952 7945
imp 7953 89
all 7954
imp 7955 89
+ 7945 8
= 7957 138
spec 7954 8 896
+ 7951 18
= 7960 3596
= 7960 4221
= 7960 1
+ 5 4544
+ 1 7964
+ 4208 118
+ 4220 4195
= 1 7967
= 7967 1
+ 3954 3596
+ 7670 3947
= 7971 1
+ 1 4544
+ 5 7973
spec 32 4544 7569
+ 477 3596
+ 5 7976
+ 734 3947
+ 17 7978
= 7979 25
= 7978 1
+ 1 7945
+ 5 7951
= 7983 8
spec 3669 117 3670
refl 7982
law 7986
subst 7984 7945 4544 7985 7987
+ 2144 8
+ 5 3799
= 7989 7990
all 7991
spec 34 477 896
spec 7992 1 7993
spec 3553 117 7994
subst 7981 7982 7973 7988 7995
refl 7977
law 7997
subst 7980 7976 7973 7996 7998
+ 7670 1
+ 17 3551
= 8000 8001
spec 1527 477 1528
spec 8002 3596 8003
subst 7972 7977 7974 7999 8004
subst 7972 7974 7965 7975 8005
+ 3954 118
+ 7670 4195
= 8008 8000
refl 8007
law 8010
subst 8009 118 3596 7182 8011
+ 1 4195
= 7967 8013
refl 7966
law 8015
subst 8014 4208 3954 7797 8016
subst 7969 8007 7970 8012 8017
subst 7969 7970 7965 8006 8018
subst 7968 7966 7965 8019 8016
+ 4544 13
+ 4554 4034
= 8022 1
+ 1 3954
+ 117 8024
+ 5 7670
+ 132 8026
= 8027 1
+ 117 3954
+ 1 8029
+ 132 7670
+ 5 8031
= 8032 8
+ 132 25
= 8034 7576
spec 7192 5 7193
spec 8035 477 8036
refl 8030
law 8038
subst 8033 8029 7964 8037 8039
spec 7192 1 7193
spec 4597 3954 8041
subst 8028 8030 7965 8040 8042
+ 477 13
+ 117 8044
+ 734 4034
+ 132 8046
= 8047 133
= 8046 1
+ 1 4208
+ 5 4220
= 8051 8
refl 8050
law 8053
subst 8052 4208 3954 7797 8054
spec 3553 5 7994
subst 8049 8050 8024 8055 8056
refl 8045
law 8058
subst 8048 8044 8024 8057 8059
+ 4554 1
+ 132 3551
= 8061 8062
= 6109 7189
all 8064
spec 23 117 896
spec 8065 477 8066
spec 8063 13 8067
subst 8023 8045 8025 8060 8068
subst 8023 8025 7965 8043 8069
+ 4544 8
+ 4554 18
= 8072 8061
refl 8071
law 8074
subst 8073 8 13 6065 8075
+ 1 18
= 7960 8077
refl 7957
law 8079
subst 8078 7945 4544 7985 8080
subst 7963 8071 8021 8076 8081
subst 7963 8021 7965 8070 8082
subst 7963 7965 7966 8020 8083
subst 7962 118 17 7659 8084
subst 7961 4208 132 7649 8085
mp 7958 7959 8086
intro 8087
mp 7956 896 8088
intro 8089
gen 8090
mp 121 896 8091
intro 8092
dne 8093
mp 7950 896 8094
intro 8095
gen 8096
mp 136 896 8097
intro 8098
dne 8099
intro 8100
intro 8101
gen 8102
gen 8103
gen 8104
gen 8105
mp 150 7944 8106
intro 8107
= 4595 17
spec 4895 8 896
+ 477 18
= 8111 1
= 8111 13
= 1 4206
refl 4195
law 8115
subst 8114 4195 117 896 8116
refl 117
law 8118
subst 1120 117 4195 8117 8119
+ 1 3947
+ 4206 5
= 1 8122
= 8122 1
+ 4084 5
= 8125 1
+ 5 3889
spec 32 132 7569
+ 17 4208
= 8129 25
spec 3541 1 3542
refl 4596
law 8132
subst 8130 133 3889 8131 8133
+ 17 3539
= 4085 8135
spec 1527 132 1528
spec 8136 1 8137
subst 8126 4596 8127 8134 8138
subst 8126 8127 8121 8128 8139
= 8122 13
spec 3541 5 3542
refl 4613
law 8143
subst 8141 4195 3947 8142 8144
subst 8124 7597 8121 8140 8145
subst 8123 4613 8121 8146 8144
+ 132 13
+ 477 4034
= 8149 1
+ 5 4206
= 8151 8
refl 8013
law 8153
subst 8152 4195 3947 8142 8154
spec 3554 1 3555
spec 7191 5 8156
subst 8150 8013 8121 8155 8157
= 8111 3539
refl 4595
law 8160
subst 8159 8 13 6065 8161
subst 8112 8148 8121 8158 8162
subst 8112 8121 4613 8147 8163
subst 8113 4195 117 8120 8164
subst 8112 118 17 7659 8165
mp 8109 8110 8166
intro 8167
mp 4897 896 8168
intro 8169
gen 8170
mp 121 896 8171
intro 8172
dne 8173
mp 4127 896 8174
intro 8175
gen 8176
mp 121 896 8177
intro 8178
dne 8179
intro 8180
intro 8181
gen 8182
gen 8183
gen 8184
mp 131 8108 8185
intro 8186
= 1462 1
spec 111 0 896
= 1464 1
subst 8190 5 1 896 1468
mp 8188 8189 8191
intro 8192
intro 8193
gen 8194
gen 8195
mp 116 8187 8196
intro 8197
= 1561 198
spec 105 51 896
= 1 6
subst 8201 198 221 6582 7363
subst 6570 221 198 8202 6566
mp 8199 8200 8203
intro 8204
gen 8205
mp 108 8198 8206
intro 8207
spec 100 1 896
mp 3 8209 5136
intro 8210
gen 8211
mp 103 8208 8212
intro 8213
= 2660 1
spec 95 0 896
mp 8215 8216 6574
intro 8217
gen 8218
mp 98 8214 8219
intro 8220
* 1 0
= 8222 0
spec 90 0 896
mul0 1
law 8225
mp 8223 8224 8226
intro 8227
gen 8228
mp 93 8221 8229
intro 8230
* 69 198
* 5 198
* 17 8233
= 8232 8234
imp 84 8235
all 8236
* 59 0
* 5 8222
= 8238 8239
ind 84
* 69 0
= 8242 1
= 2654 70
= 1 2650
refl 8222
law 8246
subst 8245 8222 0 8226 8247
refl 2650
law 8249
subst 8244 0 8222 8248 8250
= 1 2654
subst 8252 2650 0 2663 8250
subst 1867 2650 8239 8251 8253
mul0 59
law 8255
subst 8243 0 8239 8254 8256
mp 8240 8241 8257
* 281 6
= 8259 1
+ 82 69
* 281 5
+ 8262 281
= 8263 1
+ 83 69
* 117 69
+ 8266 281
= 8267 1
+ 59 5
* 17 8269
+ 69 17
* 117 8271
= 8272 315
* 17 6
= 1 8274
mulS 5 1
law 8276
refl 8233
law 8278
subst 8275 8233 8269 8277 8279
refl 8270
law 8281
subst 8273 8269 8233 8280 8282
= 1 8272
* 117 256
+ 8266 315
= 8285 8286
* 132 8
+ 448 450
= 8288 8289
all 8290
spec 74 17 896
spec 8291 59 8292
spec 8287 5 8293
subst 8284 8270 8265 8294 8282
subst 8268 8270 8234 8283 8295
+ 1 281
= 8263 8297
refl 8261
law 8299
subst 8298 82 83 896 8300
subst 8264 8265 8234 8296 8301
mulS 69 1
law 8303
subst 8260 8261 8234 8302 8304
intro 8305
gen 8306
mp 8237 8258 8307
gen 8308
gen 8309
mp 87 8231 8310
intro 8311
* 602 5
= 8313 1
* 1 18
* 5 602
= 8316 1
+ 1583 64
+ 7636 7676
= 8319 1
+ 70 64
+ 153 7676
= 8322 4771
spec 66 1 896
spec 65 5 8324
refl 8321
law 8326
subst 8323 64 59 8325 8327
+ 1 7676
= 8319 8329
spec 65 17 8324
refl 8318
law 8332
subst 8330 1583 70 8331 8333
subst 8320 8321 77 8328 8334
* 5 118
+ 7636 59
= 8336 8337
spec 74 1 896
spec 73 17 8339
spec 8338 5 8340
subst 8317 8318 77 8335 8341
* 602 1
* 1 602
= 8343 8344
spec 66 18 896
spec 8345 1 8346
subst 8314 8315 77 8342 8347
gen 8348
gen 8349
gen 8350
mp 81 8312 8351
intro 8352
* 17 7386
* 17 198
+ 69 8355
= 8354 8356
imp 72 8357
all 8358
* 5 2660
+ 59 2650
= 8360 8361
ind 72
* 17 1462
= 8364 1
= 69 1
+ 59 0
+ 69 0
= 8368 256
refl 8367
law 8370
subst 8369 0 2650 8253 8371
= 1 8368
add0 59
law 8374
subst 8373 8367 59 8375 8371
subst 8366 8367 8361 8372 8376
= 8364 70
refl 8360
law 8379
subst 8378 2660 1 6574 8380
subst 8365 59 8361 8377 8381
mp 8362 8363 8382
* 117 7400
= 8384 1
* 17 9
s 18
* 117 8387
= 8388 1
+ 68 17
* 117 18
+ 8391 117
= 8392 1
+ 71 17
+ 281 153
+ 8395 117
= 8396 1
+ 70 17
+ 69 8398
+ 153 117
+ 281 8400
= 8401 282
* 117 6
= 1 8403
mulS 17 1
law 8405
refl 8355
law 8407
subst 8404 8355 8398 8406 8408
refl 8399
law 8410
subst 8402 8398 8355 8409 8411
+ 8395 1
+ 281 4771
= 8413 8414
+ 5182 1
+ 503 8
= 8416 8417
all 8418
spec 23 69 896
spec 8419 70 8420
spec 8415 17 8421
subst 8397 8399 8356 8412 8422
= 8392 3596
refl 8390
law 8425
subst 8424 68 71 896 8426
subst 8393 8394 8356 8423 8427
mulS 17 8
law 8429
subst 8389 8390 8356 8428 8430
= 8384 315
addS 5 1
law 8433
refl 8354
law 8435
subst 8432 7386 9 8434 8436
subst 8385 8386 8356 8431 8437
intro 8438
gen 8439
mp 8359 8383 8440
gen 8441
gen 8442
mp 75 8353 8443
intro 8444
* 198 5
= 8233 8446
imp 65 8447
all 8448
= 8222 48
ind 65
= 2650 1
= 1 681
refl 48
law 8454
subst 8453 48 0 3382 8455
subst 8452 0 48 8456 8226
mp 8450 8451 8457
= 8274 1
= 8271 1
+ 64 5
* 6 17
= 1 8462
spec 62 1 896
spec 61 5 8464
refl 8446
law 8466
subst 8463 8446 8461 8465 8467
= 8271 42
refl 8269
law 8470
subst 8469 59 64 896 8471
subst 8460 8461 8446 8468 8472
subst 8459 8269 8446 8473 8277
intro 8474
gen 8475
mp 8449 8458 8476
gen 8477
mp 67 8445 8478
intro 8479
* 6 198
+ 8233 198
= 8481 8482
imp 61 8483
all 8484
+ 8222 0
= 6948 8486
ind 61
= 6952 1
= 1 2651
add0 8222
law 8491
refl 8486
law 8493
subst 8490 8486 8222 8492 8494
subst 1867 8222 8486 8495 8248
subst 8489 0 8486 8496 6956
mp 8487 8488 8497
* 173 6
= 8499 1
+ 5353 173
= 8501 1
+ 60 6
+ 69 5
+ 8504 173
= 8505 1
+ 60 5
s 8507
+ 8504 17
s 8509
= 8510 1
+ 8269 1
s 8512
+ 8271 5
s 8514
= 8515 1
+ 8269 198
+ 8271 6
= 8518 7388
refl 8517
law 8520
subst 8519 8269 8233 8280 8521
= 1 8518
addS 8269 1
law 8524
subst 8523 8517 8513 8525 8521
subst 8516 8517 8482 8522 8526
= 8510 198
+ 8504 1
+ 256 5
= 8529 8530
+ 5134 1
+ 282 5
= 8532 8533
all 8534
spec 29 59 896
spec 8535 1 8536
spec 8531 5 8537
refl 8508
law 8539
subst 8528 8507 8512 8538 8540
subst 8511 8513 8482 8527 8541
addS 60 5
law 8543
subst 8506 8508 8482 8542 8544
= 8501 7392
subst 8546 58 60 896 7083
subst 8502 8503 8482 8545 8547
mulS 6 1
law 8549
subst 8500 7081 8482 8548 8550
intro 8551
gen 8552
mp 8485 8498 8553
gen 8554
mp 63 8480 8555
intro 8556
* 51 198
= 8558 198
imp 56 8559
all 8560
* 51 0
= 8562 0
ind 56
mul0 51
law 8565
mp 8563 8564 8566
* 51 6
= 8568 1
+ 55 51
+ 1400 51
= 8571 1
+ 55 0
s 8573
+ 1400 0
s 8575
= 8576 1
s 55
s 1400
= 8579 198
refl 8578
law 8581
subst 8580 55 1 896 8582
= 8576 198
add0 55
law 8585
refl 8574
law 8587
subst 8584 8573 55 8586 8588
subst 8577 8578 198 8583 8589
addS 55 0
law 8591
subst 8572 8574 198 8590 8592
mulS 51 1
law 8594
subst 8569 8570 198 8593 8595
intro 8596
gen 8597
mp 8561 8567 8598
mp 57 8557 8599
intro 8600
= 4863 1
+ 8222 1
+ 2650 5
= 8604 1
= 8604 13
refl 8603
law 8607
subst 8606 8222 0 8226 8608
subst 8605 2 1 5136 8609
mulS 1 0
law 8611
subst 8602 8603 1 8610 8612
gen 8613
mp 54 8601 8614
intro 8615
* 0 198
= 8617 0
imp 49 8618
all 8619
* 0 0
= 8621 0
ind 49
mul0 0
law 8624
mp 8622 8623 8625
* 0 6
= 8627 1
+ 48 0
+ 681 0
= 8630 1
add0 48
law 8632
subst 8631 48 0 896 8633
mulS 0 1
law 8635
subst 8628 8629 0 8634 8636
intro 8637
gen 8638
mp 8620 8626 8639
mp 50 8616 8640
intro 8641
= 118 25
imp 8643 2691
= 133 8
imp 8645 2769
all 8646
spec 40 17 896
spec 8647 5 8648
spec 8644 1 8649
= 629 1
spec 14 5 6565
subst 8651 13 8 8652 896
subst 4306 42 8 8653 3599
mp 36 8650 8654
intro 8655
gen 8656
gen 8657
gen 8658
mp 47 8642 8659
intro 8660
+ 17 198
= 8662 7386
imp 8663 37
imp 38 8664
all 8665
= 1462 2660
imp 8667 109
ind 38
subst 8190 2660 1 6574 896
subst 519 1462 1 8670 4420
intro 8671
mp 8668 8669 8672
= 7452 9
inj 25 8
law 8675
+ 117 6
= 8677 1
subst 8678 7386 9 8434 896
= 1 8677
addS 17 1
law 8681
refl 8662
law 8683
subst 8680 8662 7452 8682 8684
subst 7455 8662 9 8679 8685
mp 8674 8676 8686
mp 36 896 8687
intro 8688
intro 8689
gen 8690
mp 8666 8673 8691
gen 8692
gen 8693
mp 41 8661 8694
intro 8695
+ 117 18
= 8697 1
+ 602 5
= 8699 1
+ 4034 1
+ 17 118
= 619 8702
spec 1527 17 1528
spec 8703 1 8704
= 8699 13
refl 19
law 8707
subst 8706 18 4034 4044 8708
subst 8700 8701 31 8705 8709
= 1 8699
+ 602 1
+ 117 25
= 8712 8713
spec 4615 5 4616
spec 8714 1 8715
subst 8711 19 20 8716 8708
subst 8698 19 31 8710 8717
gen 8718
gen 8719
gen 8720
mp 35 8696 8721
intro 8722
+ 17 13
+ 140 17
= 1 8725
spec 4615 1 4616
spec 1526 5 8727
refl 26
law 8729
subst 8726 26 8724 8728 8730
= 8697 118
refl 20
law 8733
subst 8732 8 13 6065 8734
subst 8698 8724 26 8731 8735
subst 8700 20 26 8736 8716
gen 8737
gen 8738
gen 8739
mp 30 8723 8740
intro 8741
+ 18 198
+ 17 7386
= 8743 8744
imp 21 8745
all 8746
+ 8 0
+ 5 2660
= 8748 8749
ind 21
+ 18 0
= 8752 1
= 18 25
= 1 1462
refl 2660
law 8756
subst 8755 2660 1 6574 8757
subst 8754 1 2660 8758 4422
add0 8
law 8760
subst 8753 8 8749 8759 8761
mp 8750 8751 8762
+ 602 6
= 8764 1
s 19
s 8699
= 8767 1
s 20
s 8697
= 8770 1
+ 17 9
+ 117 8387
= 8773 118
= 1 7400
subst 8775 7386 9 8434 7429
refl 8772
law 8777
subst 8774 9 7386 8776 8778
= 1 8773
addS 17 8
law 8781
subst 8780 8772 8769 8782 8778
subst 8771 8772 8744 8779 8783
= 8767 198
refl 8766
law 8786
subst 8785 19 20 896 8787
subst 8768 8769 8744 8784 8788
addS 18 1
law 8790
subst 8765 8766 8744 8789 8791
intro 8792
gen 8793
mp 8747 8763 8794
gen 8795
gen 8796
mp 24 8742 8797
intro 8798
+ 198 5
= 7386 8800
imp 14 8801
all 8802
= 2660 2
ind 14
= 1 6099
refl 2
law 8807
subst 8806 2 1 5136 8808
subst 8188 1 2 8809 6574
mp 8804 8805 8810
= 8387 1
s 13
+ 6 17
= 1 8814
spec 11 1 896
spec 10 5 8816
refl 8800
law 8818
subst 8815 8800 8813 8817 8819
= 8387 198
refl 9
law 8822
subst 8821 8 13 896 8823
subst 8812 8813 8800 8820 8824
subst 7401 9 8800 8825 8434
intro 8826
gen 8827
mp 8803 8811 8828
gen 8829
mp 16 8799 8830
intro 8831
+ 6 198
s 7386
= 8833 8834
imp 10 8835
all 8836
+ 198 0
= 8838 6571
ind 10
+ 6 0
= 8841 1
subst 7341 1 2660 8758 7363
add0 198
law 8844
subst 8842 198 6571 8843 8845
mp 8839 8840 8846
+ 173 6
= 8848 1
s 7
s 7402
= 8851 1
s 9
s 8387
= 8854 198
refl 8853
law 8856
subst 8855 9 7386 8776 8857
= 8851 198
refl 8850
law 8860
subst 8859 7 9 896 8861
subst 8852 8853 8834 8858 8862
addS 6 1
law 8864
subst 8849 8850 8834 8863 8865
intro 8866
gen 8867
mp 8837 8847 8868
gen 8869
mp 12 8832 8870
intro 8871
+ 0 198
= 8873 198
imp 3 8874
all 8875
= 2657 0
ind 3
mp 8877 8878 2659
+ 0 6
= 8880 1
s 2
s 6099
= 8883 198
refl 8882
law 8885
subst 8884 2 1 896 8886
addS 0 1
law 8888
subst 8881 8882 198 8887 8889
intro 8890
gen 8891
mp 8876 8879 8892
mp 4 8872 8893"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 6 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))))))) :=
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
