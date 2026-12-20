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
s 2
v n3
v n2
+ 4 5
+ 6 1
v n1
+ 7 8
* 3 9
v n0
+ 10 11
s 3
s 13
s 14
s 15
s 16
s 17
s 18
s 19
s 20
s 21
s 22
s 23
s 24
v n4
* 25 26
+ 27 18
= 12 28
bot
imp 29 30
all 31
imp 32 30
+ 7 11
* 3 8
= 34 35
imp 36 30
all 37
imp 38 30
+ 4 11
* 3 5
= 40 41
imp 42 30
all 43
imp 44 30
s 4
+ 46 11
* 3 26
+ 48 1
= 47 49
imp 50 30
all 51
imp 52 30
imp 45 53
imp 39 54
imp 33 55
all 56
all 57
all 58
all 59"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 8 0
= 28 8
imp 106 95
all 107
imp 108 95
imp 105 109
all 110
all 111
v n3
+ 113 0
= 114 20
imp 115 95
all 116
imp 117 95
= 114 8
imp 119 95
all 120
imp 121 95
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 0
= 129 113
imp 130 95
all 131
imp 132 95
+ 128 20
+ 134 0
+ 113 8
= 135 136
imp 137 95
all 138
imp 139 95
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 20
+ 147 0
* 113 8
= 148 149
imp 150 95
all 151
imp 152 95
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 20
+ 160 0
= 161 9
imp 162 95
all 163
imp 164 95
imp 109 165
all 166
all 167
= 10 8
imp 169 95
all 170
imp 171 95
imp 172 95
all 173
= 0 1
imp 175 95
s 0
= 8 177
imp 178 95
all 179
imp 180 95
imp 176 181
all 182
imp 109 95
= 11 20
imp 185 95
all 186
imp 187 95
imp 184 188
all 189
all 190
imp 105 95
= 161 8
imp 193 95
all 194
imp 195 95
imp 192 196
imp 109 197
all 198
all 199
= 10 20
imp 201 95
all 202
imp 203 95
imp 184 204
all 205
all 206
= 113 8
= 20 0
+ 113 20
= 210 11
imp 209 211
imp 208 212
all 213
all 214
all 215
all 216
+ 57 0
= 177 218
all 219
* 1 20
+ 221 0
= 8 222
imp 105 223
all 224
all 225
all 226
* 113 20
= 228 65
imp 209 229
imp 208 230
all 231
all 232
all 233
all 234
v n5
* 236 128
= 237 20
* 236 113
= 239 8
* 128 0
+ 241 113
* 236 242
+ 76 8
= 243 244
imp 240 245
imp 238 246
all 247
all 248
all 249
all 250
all 251
all 252
v n6
+ 254 236
= 255 20
+ 128 113
= 257 8
* 254 0
+ 259 128
* 236 0
+ 261 113
+ 260 262
= 263 244
imp 258 264
imp 256 265
all 266
all 267
all 268
all 269
all 270
all 271
all 272
s 57
s 274
* 275 128
+ 276 57
+ 277 0
= 278 113
imp 279 95
all 280
imp 281 95
imp 282 95
* 275 236
+ 284 57
+ 285 0
= 286 8
imp 287 95
all 288
imp 289 95
imp 290 95
= 10 285
imp 292 95
all 293
imp 294 95
imp 291 295
* 275 113
+ 297 57
hyp
spec 206 298 299
spec 296 20 300
s 275
s 302
s 303
s 304
s 305
s 306
s 307
s 308
s 309
s 310
s 311
s 312
s 313
* 314 128
+ 315 307
* 316 275
* 275 8
* 318 275
+ 317 319
* 275 20
* 321 302
+ 320 322
* 113 314
+ 323 324
s 325
+ 326 0
= 327 325
imp 328 95
all 329
imp 330 95
* 314 113
+ 332 307
* 333 275
* 275 0
* 335 275
+ 334 336
* 318 302
+ 337 338
* 20 314
+ 339 340
spec 173 341 299
+ 210 57
+ 343 8
* 275 344
* 345 275
* 343 275
+ 346 347
* 113 302
+ 348 349
* 277 314
+ 350 351
+ 352 0
= 353 325
imp 354 95
all 355
imp 356 95
= 327 352
imp 358 95
all 359
imp 360 95
* 314 236
+ 362 307
* 363 275
* 321 275
+ 364 365
* 297 302
+ 366 367
* 128 314
+ 368 369
s 370
+ 371 0
+ 257 57
+ 373 20
* 275 374
* 375 275
* 373 275
+ 376 377
* 128 302
+ 378 379
* 285 314
+ 380 381
= 372 382
imp 383 95
all 384
imp 385 95
+ 382 0
= 387 8
imp 388 95
all 389
imp 390 95
= 372 8
imp 392 95
all 393
imp 394 95
imp 391 395
imp 386 396
* 314 254
+ 398 307
* 399 275
* 297 275
+ 400 401
* 276 302
+ 402 403
* 236 314
+ 404 405
s 406
+ 407 0
= 408 20
imp 409 95
all 410
imp 411 95
= 408 8
imp 413 95
all 414
imp 415 95
imp 109 416
imp 412 417
all 418
+ 21 57
+ 420 0
* 275 421
* 422 275
* 420 275
+ 423 424
* 20 302
+ 425 426
* 298 314
+ 427 428
s 341
spec 126 430 299
spec 419 429 431
spec 397 341 432
+ 430 1
= 434 429
spec 359 1 299
+ 326 1
= 437 0
* 307 0
* 310 8
* 314 20
s 314
s 442
s 443
s 444
s 445
s 446
s 447
s 448
s 449
s 450
s 451
s 452
s 453
s 454
s 455
s 456
s 457
s 458
s 459
s 460
s 461
s 462
s 463
s 464
s 465
s 466
s 467
s 468
s 469
s 470
s 471
s 472
* 473 113
+ 474 453
+ 441 475
+ 440 476
+ 439 477
= 0 352
= 352 0
* 1 113
+ 481 310
+ 441 482
+ 440 483
+ 439 484
* 1 8
+ 474 314
+ 221 487
+ 486 488
+ 54 489
+ 485 490
+ 484 489
= 492 477
+ 307 1
= 494 307
* 310 20
* 1 128
+ 497 310
+ 332 498
+ 496 499
* 473 128
+ 501 314
+ 481 502
+ 221 503
+ 500 504
+ 501 453
+ 332 506
+ 496 507
= 505 508
+ 439 500
+ 54 504
+ 510 511
+ 439 508
= 512 513
imp 509 514
imp 495 515
* 310 113
* 1 236
+ 518 310
+ 315 519
+ 517 520
* 473 236
+ 522 314
+ 497 523
+ 481 524
+ 521 525
= 526 8
+ 439 521
+ 54 525
+ 528 529
+ 439 8
= 530 531
imp 527 532
imp 495 533
all 534
= 494 20
* 310 128
* 1 254
+ 538 310
+ 362 539
+ 537 540
* 473 254
+ 542 314
+ 518 543
+ 497 544
+ 541 545
= 546 8
+ 439 541
+ 54 545
+ 548 549
= 550 244
imp 547 551
imp 536 552
all 553
all 554
* 310 236
v n7
* 1 557
+ 558 310
+ 398 559
+ 556 560
+ 561 113
= 562 8
+ 439 561
+ 54 113
+ 564 565
= 566 244
imp 563 567
imp 536 568
all 569
all 570
all 571
+ 439 128
+ 573 565
= 574 244
imp 258 575
imp 536 576
all 577
all 578
all 579
all 580
+ 307 236
= 582 20
+ 573 262
= 584 244
imp 258 585
imp 583 586
all 587
all 588
all 589
all 590
all 591
spec 272 307 299
spec 592 1 593
spec 581 484 594
spec 572 489 595
spec 555 307 596
spec 535 477 597
spec 516 0 598
spec 3 307 299
mp 495 599 600
+ 483 488
= 602 476
+ 310 1
= 604 310
+ 499 503
= 606 507
* 310 0
+ 608 499
+ 54 503
+ 609 610
+ 608 507
= 611 612
imp 607 613
imp 605 614
+ 520 524
= 616 8
+ 608 520
+ 54 524
+ 618 619
+ 608 8
= 620 621
imp 617 622
imp 605 623
all 624
= 604 20
+ 540 544
= 627 8
+ 608 540
+ 54 544
+ 629 630
= 631 244
imp 628 632
imp 626 633
all 634
all 635
+ 560 113
= 637 8
+ 608 560
+ 639 565
= 640 244
imp 638 641
imp 626 642
all 643
all 644
all 645
+ 608 128
+ 647 565
= 648 244
imp 258 649
imp 626 650
all 651
all 652
all 653
all 654
+ 310 236
= 656 20
+ 647 262
= 658 244
imp 258 659
imp 657 660
all 661
all 662
all 663
all 664
all 665
spec 272 310 299
spec 666 1 667
spec 655 483 668
spec 646 488 669
spec 636 310 670
spec 625 476 671
spec 615 8 672
spec 3 310 299
mp 605 673 674
+ 482 487
= 676 475
+ 314 1
= 678 314
+ 498 502
= 680 506
* 314 0
+ 682 498
+ 54 502
+ 683 684
+ 682 506
= 685 686
imp 681 687
imp 679 688
+ 519 523
= 690 8
+ 682 519
+ 54 523
+ 692 693
+ 682 8
= 694 695
imp 691 696
imp 679 697
all 698
= 678 20
+ 539 543
= 701 8
+ 682 539
+ 54 543
+ 703 704
= 705 244
imp 702 706
imp 700 707
all 708
all 709
+ 559 113
= 711 8
+ 682 559
+ 713 565
= 714 244
imp 712 715
imp 700 716
all 717
all 718
all 719
+ 682 128
+ 721 565
= 722 244
imp 258 723
imp 700 724
all 725
all 726
all 727
all 728
+ 314 236
= 730 20
+ 721 262
= 732 244
imp 258 733
imp 731 734
all 735
all 736
all 737
all 738
all 739
spec 272 314 299
spec 740 1 741
spec 729 482 742
spec 720 487 743
spec 710 314 744
spec 699 475 745
spec 689 20 746
spec 3 314 299
mp 679 747 748
+ 310 314
= 750 453
+ 1 473
= 752 473
+ 54 310
* 473 0
+ 755 314
+ 754 756
+ 755 453
= 757 758
imp 751 759
imp 753 760
= 750 8
+ 755 8
= 757 763
imp 762 764
imp 753 765
all 766
= 752 20
= 757 244
imp 762 769
imp 768 770
all 771
all 772
+ 310 113
= 774 8
+ 755 113
+ 754 776
= 777 244
imp 775 778
imp 768 779
all 780
all 781
all 782
+ 54 128
+ 784 776
= 785 244
imp 258 786
imp 768 787
all 788
all 789
all 790
all 791
+ 1 236
= 793 20
+ 784 262
= 795 244
imp 258 796
imp 794 797
all 798
all 799
all 800
all 801
all 802
spec 272 1 299
spec 803 473 804
spec 792 310 805
spec 783 314 806
spec 773 473 807
spec 767 453 808
spec 761 113 809
spec 6 473 299
mp 753 810 811
= 750 0
+ 314 310
= 814 0
+ 314 309
s 816
= 817 177
= 816 0
+ 314 308
s 820
= 821 177
= 820 0
+ 314 307
s 824
= 825 177
= 824 0
+ 314 306
s 828
= 829 177
= 828 0
+ 314 305
s 832
= 833 177
= 832 0
+ 314 304
s 836
= 837 177
= 836 0
+ 314 303
s 840
= 841 177
= 840 0
+ 314 302
s 844
= 845 177
= 844 0
+ 314 275
s 848
= 849 177
= 848 0
+ 314 274
s 852
= 853 177
= 852 0
+ 314 57
s 856
= 857 177
= 856 0
s 678
= 860 177
refl 860
law 862
subst 861 678 314 748 863
addS 314 1
law 865
subst 859 860 442 864 866
refl 857
law 868
subst 858 856 442 867 869
addS 314 57
law 871
subst 855 857 443 870 872
refl 853
law 874
subst 854 852 443 873 875
addS 314 274
law 877
subst 851 853 444 876 878
refl 849
law 880
subst 850 848 444 879 881
addS 314 275
law 883
subst 847 849 445 882 884
refl 845
law 886
subst 846 844 445 885 887
addS 314 302
law 889
subst 843 845 446 888 890
refl 841
law 892
subst 842 840 446 891 893
addS 314 303
law 895
subst 839 841 447 894 896
refl 837
law 898
subst 838 836 447 897 899
addS 314 304
law 901
subst 835 837 448 900 902
refl 833
law 904
subst 834 832 448 903 905
addS 314 305
law 907
subst 831 833 449 906 908
refl 829
law 910
subst 830 828 449 909 911
addS 314 306
law 913
subst 827 829 450 912 914
refl 825
law 916
subst 826 824 450 915 917
addS 314 307
law 919
subst 823 825 451 918 920
refl 821
law 922
subst 822 820 451 921 923
addS 314 308
law 925
subst 819 821 452 924 926
refl 817
law 928
subst 818 816 452 927 929
addS 314 309
law 931
subst 815 817 453 930 932
+ 310 0
+ 0 310
= 934 935
spec 18 310 299
spec 936 314 937
subst 813 814 453 933 938
mp 751 812 939
mp 677 749 940
mp 603 675 941
mp 493 601 942
= 428 490
= 427 485
* 307 8
+ 946 500
= 350 947
= 351 0
+ 947 0
= 352 950
imp 949 951
imp 948 952
= 380 8
= 381 0
= 382 11
imp 955 956
imp 954 957
all 958
+ 236 128
+ 960 57
+ 961 113
* 275 962
* 963 275
* 961 275
+ 964 965
* 236 302
+ 966 967
= 968 8
+ 968 20
= 970 11
imp 209 971
imp 969 972
all 973
all 974
spec 216 427 299
spec 975 428 976
spec 959 485 977
spec 953 490 978
= 350 0
+ 496 482
+ 440 981
+ 439 982
* 302 20
+ 481 1
+ 984 985
+ 486 986
+ 54 987
+ 983 988
+ 982 987
= 990 484
+ 517 498
+ 496 992
* 302 113
+ 497 1
+ 994 995
+ 221 996
+ 993 997
= 998 500
+ 439 993
+ 54 997
+ 1000 1001
= 1002 510
imp 999 1003
imp 495 1004
+ 537 519
+ 517 1006
* 302 128
+ 518 1
+ 1008 1009
+ 481 1010
+ 1007 1011
= 1012 8
+ 439 1007
+ 54 1011
+ 1014 1015
= 1016 531
imp 1013 1017
imp 495 1018
all 1019
+ 556 539
+ 537 1021
* 302 236
+ 538 1
+ 1023 1024
+ 497 1025
+ 1022 1026
= 1027 8
+ 439 1022
+ 54 1026
+ 1029 1030
= 1031 244
imp 1028 1032
imp 536 1033
all 1034
all 1035
* 310 254
+ 1037 559
+ 556 1038
+ 1039 113
= 1040 8
+ 439 1039
+ 1042 565
= 1043 244
imp 1041 1044
imp 536 1045
all 1046
all 1047
all 1048
spec 581 982 594
spec 1049 987 1050
spec 1036 307 1051
spec 1020 484 1052
spec 1005 0 1053
mp 495 1054 600
+ 981 986
= 1056 483
+ 992 996
= 1058 499
+ 608 992
+ 54 996
+ 1060 1061
= 1062 609
imp 1059 1063
imp 605 1064
+ 1006 1010
= 1066 8
+ 608 1006
+ 54 1010
+ 1068 1069
= 1070 621
imp 1067 1071
imp 605 1072
all 1073
+ 1021 1025
= 1075 8
+ 608 1021
+ 54 1025
+ 1077 1078
= 1079 244
imp 1076 1080
imp 626 1081
all 1082
all 1083
+ 1038 113
= 1085 8
+ 608 1038
+ 1087 565
= 1088 244
imp 1086 1089
imp 626 1090
all 1091
all 1092
all 1093
spec 655 981 668
spec 1094 986 1095
spec 1084 310 1096
spec 1074 483 1097
spec 1065 8 1098
mp 605 1099 674
+ 482 985
= 1101 482
+ 310 302
= 1103 314
+ 498 995
= 1105 498
+ 608 498
* 302 0
+ 1108 995
+ 1107 1109
= 1110 683
imp 1106 1111
imp 1104 1112
+ 519 1009
= 1114 8
+ 608 519
+ 1108 1009
+ 1116 1117
= 1118 695
imp 1115 1119
imp 1104 1120
all 1121
= 1103 20
+ 539 1024
= 1124 8
+ 608 539
+ 1108 1024
+ 1126 1127
= 1128 244
imp 1125 1129
imp 1123 1130
all 1131
all 1132
+ 608 559
+ 1108 113
+ 1134 1135
= 1136 244
imp 712 1137
imp 1123 1138
all 1139
all 1140
all 1141
+ 647 1135
= 1143 244
imp 258 1144
imp 1123 1145
all 1146
all 1147
all 1148
all 1149
spec 666 302 667
spec 1150 482 1151
spec 1142 985 1152
spec 1133 314 1153
spec 1122 482 1154
spec 1113 20 1155
= 1103 0
+ 310 275
s 1158
= 1159 177
= 1158 0
+ 310 274
s 1162
= 1163 177
= 1162 0
+ 310 57
s 1166
= 1167 177
= 1166 0
s 604
= 1170 177
refl 1170
law 1172
subst 1171 604 310 674 1173
addS 310 1
law 1175
subst 1169 1170 311 1174 1176
refl 1167
law 1178
subst 1168 1166 311 1177 1179
addS 310 57
law 1181
subst 1165 1167 312 1180 1182
refl 1163
law 1184
subst 1164 1162 312 1183 1185
addS 310 274
law 1187
subst 1161 1163 313 1186 1188
refl 1159
law 1190
subst 1160 1158 313 1189 1191
addS 310 275
law 1193
subst 1157 1159 314 1192 1194
mp 1104 1156 1195
+ 1 1
= 1197 1
+ 54 1
+ 754 1199
= 1200 754
imp 605 1201
imp 1198 1202
= 604 8
+ 54 8
= 1200 1205
imp 1204 1206
imp 1198 1207
all 1208
= 1197 20
= 1200 244
imp 1204 1211
imp 1210 1212
all 1213
all 1214
+ 754 565
= 1216 244
imp 775 1217
imp 1210 1218
all 1219
all 1220
all 1221
+ 784 565
= 1223 244
imp 258 1224
imp 1210 1225
all 1226
all 1227
all 1228
all 1229
spec 803 1 804
spec 1230 310 1231
spec 1222 1 1232
spec 1215 1 1233
spec 1209 310 1234
spec 1203 113 1235
spec 3 1 299
mp 1198 1236 1237
mp 605 1238 674
mp 1102 1196 1239
mp 1057 1100 1240
mp 991 1055 1241
= 426 988
= 425 983
+ 946 993
= 348 1245
= 349 0
+ 1245 0
= 350 1248
imp 1247 1249
imp 1246 1250
= 378 8
= 379 0
= 380 11
imp 1253 1254
imp 1252 1255
all 1256
= 966 8
+ 966 20
= 1259 11
imp 209 1260
imp 1258 1261
all 1262
all 1263
spec 216 425 299
spec 1264 426 1265
spec 1257 983 1266
spec 1251 988 1267
= 348 0
* 307 20
+ 481 307
+ 1270 1271
+ 946 1272
+ 439 1273
+ 481 275
+ 321 1275
+ 318 1276
+ 54 1277
+ 1274 1278
+ 1273 1277
= 1280 982
* 307 113
+ 497 307
+ 1282 1283
+ 1270 1284
+ 497 275
+ 297 1286
+ 321 1287
+ 1285 1288
= 1289 993
+ 439 1285
+ 54 1288
+ 1291 1292
= 1293 1000
imp 1290 1294
imp 495 1295
* 307 128
+ 518 307
+ 1297 1298
+ 1282 1299
+ 518 275
+ 276 1301
+ 297 1302
+ 1300 1303
= 1304 8
+ 439 1300
+ 54 1303
+ 1306 1307
= 1308 531
imp 1305 1309
imp 495 1310
all 1311
* 307 236
+ 538 307
+ 1313 1314
+ 1297 1315
+ 538 275
+ 284 1317
+ 276 1318
+ 1316 1319
= 1320 8
+ 439 1316
+ 54 1319
+ 1322 1323
= 1324 244
imp 1321 1325
imp 536 1326
all 1327
all 1328
* 307 254
+ 558 307
+ 1330 1331
+ 1313 1332
+ 1333 113
= 1334 8
+ 439 1333
+ 1336 565
= 1337 244
imp 1335 1338
imp 536 1339
all 1340
all 1341
all 1342
spec 581 1273 594
spec 1343 1277 1344
spec 1329 307 1345
spec 1312 982 1346
spec 1296 0 1347
mp 495 1348 600
+ 1272 1276
= 1350 981
+ 307 275
= 1352 310
+ 1284 1287
= 1354 992
+ 439 1284
+ 335 1287
+ 1356 1357
= 1358 1060
imp 1355 1359
imp 1353 1360
+ 1299 1302
= 1362 8
+ 439 1299
+ 335 1302
+ 1364 1365
= 1366 621
imp 1363 1367
imp 1353 1368
all 1369
= 1352 20
+ 1315 1318
= 1372 8
+ 439 1315
+ 335 1318
+ 1374 1375
= 1376 244
imp 1373 1377
imp 1371 1378
all 1379
all 1380
+ 1332 113
= 1382 8
+ 439 1332
+ 335 113
+ 1384 1385
= 1386 244
imp 1383 1387
imp 1371 1388
all 1389
all 1390
all 1391
+ 573 1385
= 1393 244
imp 258 1394
imp 1371 1395
all 1396
all 1397
all 1398
all 1399
spec 592 275 593
spec 1400 1272 1401
spec 1392 1276 1402
spec 1381 310 1403
spec 1370 981 1404
spec 1361 8 1405
= 1352 0
+ 307 274
s 1408
= 1409 177
= 1408 0
+ 307 57
s 1412
= 1413 177
= 1412 0
s 494
= 1416 177
refl 1416
law 1418
subst 1417 494 307 600 1419
addS 307 1
law 1421
subst 1415 1416 308 1420 1422
refl 1413
law 1424
subst 1414 1412 308 1423 1425
addS 307 57
law 1427
subst 1411 1413 309 1426 1428
refl 1409
law 1430
subst 1410 1408 309 1429 1431
addS 307 274
law 1433
subst 1407 1409 310 1432 1434
mp 1353 1406 1435
+ 1271 1275
= 1437 482
+ 1283 1286
= 1439 498
+ 439 1283
+ 335 1286
+ 1441 1442
= 1443 1107
imp 1440 1444
imp 1353 1445
+ 1298 1301
= 1447 8
+ 439 1298
+ 335 1301
+ 1449 1450
= 1451 621
imp 1448 1452
imp 1353 1453
all 1454
+ 1314 1317
= 1456 8
+ 439 1314
+ 335 1317
+ 1458 1459
= 1460 244
imp 1457 1461
imp 1371 1462
all 1463
all 1464
+ 1331 113
= 1466 8
+ 439 1331
+ 1468 1385
= 1469 244
imp 1467 1470
imp 1371 1471
all 1472
all 1473
all 1474
spec 1400 1271 1401
spec 1475 1275 1476
spec 1465 310 1477
spec 1455 482 1478
spec 1446 20 1479
mp 1353 1480 1435
+ 54 307
+ 54 275
+ 1482 1483
= 1484 754
imp 1353 1485
imp 1198 1486
= 1352 8
= 1484 1205
imp 1488 1489
imp 1198 1490
all 1491
= 1484 244
imp 1488 1493
imp 1210 1494
all 1495
all 1496
+ 307 113
= 1498 8
+ 1482 565
= 1500 244
imp 1499 1501
imp 1210 1502
all 1503
all 1504
all 1505
spec 1230 307 1231
spec 1506 275 1507
spec 1497 1 1508
spec 1492 310 1509
spec 1487 113 1510
mp 1198 1511 1237
mp 1353 1512 1435
mp 1438 1481 1513
mp 1351 1436 1514
mp 1281 1349 1515
= 424 1278
= 423 1274
+ 946 1285
= 346 1519
= 347 0
+ 1519 0
= 348 1522
imp 1521 1523
imp 1520 1524
= 376 8
= 377 0
= 378 11
imp 1527 1528
imp 1526 1529
all 1530
= 964 8
+ 964 20
= 1533 11
imp 209 1534
imp 1532 1535
all 1536
all 1537
spec 216 423 299
spec 1538 424 1539
spec 1531 1274 1540
spec 1525 1278 1541
= 346 0
* 275 422
* 275 345
= 1545 0
+ 335 1277
* 275 1547
* 275 1277
= 1549 1273
* 275 275
= 1551 307
* 275 1288
= 1553 1285
+ 335 1288
* 275 1555
= 1556 1291
imp 1554 1557
imp 1552 1558
* 275 1303
= 1560 8
+ 335 1303
* 275 1562
= 1563 531
imp 1561 1564
imp 1552 1565
all 1566
= 1551 20
* 275 1319
= 1569 8
+ 335 1319
* 275 1571
= 1572 244
imp 1570 1573
imp 1568 1574
all 1575
all 1576
= 297 8
* 275 1385
= 1579 244
imp 1578 1580
imp 1568 1581
all 1582
all 1583
all 1584
= 276 20
* 275 242
= 1587 244
imp 1578 1588
imp 1586 1589
all 1590
all 1591
all 1592
all 1593
spec 252 275 299
spec 1594 275 1595
spec 1585 1277 1596
spec 1577 307 1597
spec 1567 1273 1598
spec 1559 0 1599
= 1551 0
* 275 274
+ 1602 275
= 1603 0
+ 304 275
= 1605 0
+ 304 274
s 1607
= 1608 177
= 1607 0
+ 304 57
s 1611
= 1612 177
= 1611 0
+ 304 1
s 1615
= 1616 177
spec 3 304 299
refl 1616
law 1619
subst 1617 1615 304 1618 1620
addS 304 1
law 1622
subst 1614 1616 305 1621 1623
refl 1612
law 1625
subst 1613 1611 305 1624 1626
addS 304 57
law 1628
subst 1610 1612 306 1627 1629
refl 1608
law 1631
subst 1609 1607 306 1630 1632
addS 304 274
law 1634
subst 1606 1608 307 1633 1635
= 275 275
= 1602 304
= 275 0
+ 304 0
= 1603 1640
imp 1639 1641
imp 1638 1642
= 1602 8
= 1603 11
imp 1639 1645
imp 1644 1646
all 1647
+ 1602 20
= 1649 11
imp 209 1650
imp 1644 1651
all 1652
all 1653
spec 216 1602 299
spec 1654 275 1655
spec 1648 304 1656
spec 1643 275 1657
= 1602 0
* 275 57
+ 1660 275
= 1661 0
+ 275 275
= 1663 0
+ 275 274
s 1665
= 1666 177
= 1665 0
+ 275 57
s 1669
= 1670 177
= 1669 0
+ 275 1
s 1673
= 1674 177
spec 3 275 299
refl 1674
law 1677
subst 1675 1673 275 1676 1678
addS 275 1
law 1680
subst 1672 1674 302 1679 1681
refl 1670
law 1683
subst 1671 1669 302 1682 1684
addS 275 57
law 1686
subst 1668 1670 303 1685 1687
refl 1666
law 1689
subst 1667 1665 303 1688 1690
addS 275 274
law 1692
subst 1664 1666 304 1691 1693
= 1660 275
+ 275 0
= 1661 1696
imp 1639 1697
imp 1695 1698
= 1660 8
= 1661 11
imp 1639 1701
imp 1700 1702
all 1703
+ 1660 20
= 1705 11
imp 209 1706
imp 1700 1707
all 1708
all 1709
spec 216 1660 299
spec 1710 275 1711
spec 1704 275 1712
spec 1699 275 1713
spec 59 275 299
mp 1695 1714 1715
refl 275
law 1717
mp 1637 1716 1718
subst 1662 1663 304 1694 1719
mulS 275 57
law 1721
subst 1659 1661 304 1720 1722
mp 1638 1658 1723
mp 1637 1724 1718
subst 1604 1605 307 1636 1725
mulS 275 274
law 1727
subst 1601 1603 307 1726 1728
mp 1552 1600 1729
* 275 1276
= 1731 1272
* 275 1287
= 1733 1284
* 275 1357
= 1735 1356
imp 1734 1736
imp 1552 1737
* 275 1302
= 1739 8
* 275 1365
= 1741 531
imp 1740 1742
imp 1552 1743
all 1744
* 275 1318
= 1746 8
* 275 1375
= 1748 244
imp 1747 1749
imp 1568 1750
all 1751
all 1752
spec 1585 1276 1596
spec 1753 307 1754
spec 1745 1272 1755
spec 1738 8 1756
mp 1552 1757 1729
* 275 1275
= 1759 1271
* 275 1286
= 1761 1283
* 275 1442
= 1763 1441
imp 1762 1764
imp 1552 1765
* 275 1301
= 1767 8
* 275 1450
= 1769 531
imp 1768 1770
imp 1552 1771
all 1772
* 275 1317
= 1774 8
* 275 1459
= 1776 244
imp 1775 1777
imp 1568 1778
all 1779
all 1780
spec 1585 1275 1596
spec 1781 307 1782
spec 1773 1271 1783
spec 1766 20 1784
mp 1552 1785 1729
* 275 1
= 1787 1
* 275 1483
= 1789 1482
imp 1552 1790
imp 1788 1791
= 1551 8
= 1789 1205
imp 1793 1794
imp 1788 1795
all 1796
= 1787 20
= 1789 244
imp 1793 1799
imp 1798 1800
all 1801
all 1802
* 275 565
= 1804 244
imp 1578 1805
imp 1798 1806
all 1807
all 1808
all 1809
spec 1594 1 1595
spec 1810 275 1811
spec 1803 1 1812
spec 1797 307 1813
spec 1792 113 1814
spec 52 275 299
mp 1788 1815 1816
mp 1552 1817 1729
mp 1760 1786 1818
mp 1732 1758 1819
mp 1550 1730 1820
= 422 1547
= 345 0
= 1545 335
imp 1823 1824
imp 1637 1825
= 275 8
= 375 0
* 275 375
= 1829 65
imp 1828 1830
imp 1827 1831
all 1832
= 321 65
imp 209 1834
imp 1827 1835
all 1836
all 1837
spec 234 275 299
spec 1838 422 1839
spec 1833 275 1840
spec 1826 1547 1841
mp 1637 1842 1718
* 57 8
* 57 20
+ 481 57
+ 1845 1846
+ 1844 1847
+ 61 1848
* 275 1849
* 275 1848
= 1851 1277
* 57 113
+ 497 57
+ 1853 1854
+ 1845 1855
* 275 1856
= 1857 1288
+ 61 1856
* 275 1859
= 1860 1555
imp 1858 1861
imp 1695 1862
* 57 128
+ 518 57
+ 1864 1865
+ 1853 1866
* 275 1867
= 1868 8
+ 61 1867
* 275 1870
+ 335 8
= 1871 1872
imp 1869 1873
imp 1695 1874
all 1875
= 1660 20
* 57 236
+ 538 57
+ 1878 1879
+ 1864 1880
* 275 1881
= 1882 8
+ 61 1881
* 275 1884
= 1885 244
imp 1883 1886
imp 1877 1887
all 1888
all 1889
+ 61 113
* 275 1891
= 1892 244
imp 1578 1893
imp 1877 1894
all 1895
all 1896
all 1897
spec 1594 57 1595
spec 1898 1848 1899
spec 1890 275 1900
spec 1876 1277 1901
spec 1863 0 1902
mp 1695 1903 1715
* 275 1847
= 1905 1276
* 275 1855
= 1907 1287
+ 61 1855
* 275 1909
= 1910 1357
imp 1908 1911
imp 1695 1912
* 275 1866
= 1914 8
+ 61 1866
* 275 1916
= 1917 1872
imp 1915 1918
imp 1695 1919
all 1920
* 275 1880
= 1922 8
+ 61 1880
* 275 1924
= 1925 244
imp 1923 1926
imp 1877 1927
all 1928
all 1929
spec 1898 1847 1899
spec 1930 275 1931
spec 1921 1276 1932
spec 1913 8 1933
mp 1695 1934 1715
* 275 1846
= 1936 1275
* 275 1854
= 1938 1286
+ 61 1854
* 275 1940
= 1941 1442
imp 1939 1942
imp 1695 1943
* 275 1865
= 1945 8
+ 61 1865
* 275 1947
= 1948 1872
imp 1946 1949
imp 1695 1950
all 1951
* 275 1879
= 1953 8
+ 61 1879
* 275 1955
= 1956 244
imp 1954 1957
imp 1877 1958
all 1959
all 1960
spec 1898 1846 1899
spec 1961 275 1962
spec 1952 1275 1963
spec 1944 20 1964
mp 1695 1965 1715
+ 54 57
* 275 1967
= 1968 1483
imp 1695 1969
imp 1788 1970
= 1968 1205
imp 1700 1972
imp 1788 1973
all 1974
= 1968 244
imp 1700 1976
imp 1798 1977
all 1978
all 1979
spec 1810 57 1811
spec 1980 1 1981
spec 1975 275 1982
spec 1971 113 1983
mp 1788 1984 1816
mp 1695 1985 1715
mp 1937 1966 1986
mp 1906 1935 1987
mp 1852 1904 1988
= 421 1849
= 344 0
= 345 335
imp 1991 1992
imp 1637 1993
= 374 0
= 375 65
imp 1995 1996
imp 1827 1997
all 1998
spec 1838 421 1839
spec 1999 275 2000
spec 1994 1849 2001
mp 1637 2002 1718
+ 54 1848
+ 221 985
+ 486 2005
+ 61 2006
+ 2004 2007
+ 1848 2006
= 2009 1848
+ 1 57
= 2011 57
+ 481 995
+ 221 2013
+ 1856 2014
= 2015 1856
+ 54 1856
+ 61 2014
+ 2017 2018
= 2019 1859
imp 2016 2020
imp 2012 2021
+ 497 1009
+ 481 2023
+ 1867 2024
= 2025 8
+ 54 1867
+ 61 2024
+ 2027 2028
+ 61 8
= 2029 2030
imp 2026 2031
imp 2012 2032
all 2033
= 2011 20
+ 518 1024
+ 497 2036
+ 1881 2037
= 2038 8
+ 54 1881
+ 61 2037
+ 2040 2041
= 2042 244
imp 2039 2043
imp 2035 2044
all 2045
all 2046
* 57 254
+ 558 57
+ 2048 2049
+ 1878 2050
+ 2051 113
= 2052 8
+ 54 2051
+ 2054 1891
= 2055 244
imp 2053 2056
imp 2035 2057
all 2058
all 2059
all 2060
+ 784 1891
= 2062 244
imp 258 2063
imp 2035 2064
all 2065
all 2066
all 2067
all 2068
spec 803 57 804
spec 2069 1848 2070
spec 2061 2006 2071
spec 2047 57 2072
spec 2034 1848 2073
spec 2022 0 2074
spec 6 57 299
mp 2012 2075 2076
+ 1847 2005
= 2078 1847
+ 57 1
= 2080 57
+ 1855 2013
= 2082 1855
+ 54 2013
+ 1909 2084
= 2085 1909
imp 2083 2086
imp 2081 2087
+ 1866 2023
= 2089 8
+ 54 2023
+ 1916 2091
= 2092 2030
imp 2090 2093
imp 2081 2094
all 2095
= 2080 20
+ 1880 2036
= 2098 8
+ 54 2036
+ 1924 2100
= 2101 244
imp 2099 2102
imp 2097 2103
all 2104
all 2105
+ 2050 113
= 2107 8
+ 61 2050
+ 2109 565
= 2110 244
imp 2108 2111
imp 2097 2112
all 2113
all 2114
all 2115
+ 61 128
+ 2117 565
= 2118 244
imp 258 2119
imp 2097 2120
all 2121
all 2122
all 2123
all 2124
+ 57 236
= 2126 20
+ 2117 262
= 2128 244
imp 258 2129
imp 2127 2130
all 2131
all 2132
all 2133
all 2134
all 2135
spec 272 57 299
spec 2136 1 2137
spec 2125 1847 2138
spec 2116 2005 2139
spec 2106 57 2140
spec 2096 1847 2141
spec 2088 8 2142
spec 3 57 299
mp 2081 2143 2144
+ 1846 985
= 2146 1846
+ 1854 995
= 2148 1854
+ 54 995
+ 1940 2150
= 2151 1940
imp 2149 2152
imp 2081 2153
+ 1865 1009
= 2155 8
+ 54 1009
+ 1947 2157
= 2158 2030
imp 2156 2159
imp 2081 2160
all 2161
+ 1879 1024
= 2163 8
+ 54 1024
+ 1955 2165
= 2166 244
imp 2164 2167
imp 2097 2168
all 2169
all 2170
+ 2049 113
= 2172 8
+ 61 2049
+ 2174 565
= 2175 244
imp 2173 2176
imp 2097 2177
all 2178
all 2179
all 2180
spec 2125 1846 2138
spec 2181 985 2182
spec 2171 57 2183
spec 2162 1846 2184
spec 2154 20 2185
mp 2081 2186 2144
+ 1967 1199
= 2188 1967
imp 2081 2189
imp 1198 2190
= 2080 8
= 2188 1205
imp 2192 2193
imp 1198 2194
all 2195
= 2188 244
imp 2192 2197
imp 1210 2198
all 2199
all 2200
+ 57 113
= 2202 8
+ 1967 565
= 2204 244
imp 2203 2205
imp 1210 2206
all 2207
all 2208
all 2209
spec 1230 57 1231
spec 2210 1 2211
spec 2201 1 2212
spec 2196 57 2213
spec 2191 113 2214
mp 1198 2215 1237
mp 2081 2216 2144
mp 2147 2187 2217
mp 2079 2145 2218
mp 2010 2077 2219
= 0 2007
= 420 2004
+ 486 1856
= 343 2223
+ 2223 0
= 344 2225
imp 105 2226
imp 2224 2227
= 373 8
= 374 11
imp 209 2230
imp 2229 2231
all 2232
= 961 8
+ 961 20
= 2235 11
imp 209 2236
imp 2234 2237
all 2238
all 2239
spec 216 420 299
spec 2240 0 2241
spec 2233 2004 2242
spec 2228 2007 2243
= 343 0
+ 1845 985
+ 1844 2246
+ 54 2247
+ 221 1846
+ 486 2249
+ 54 2250
+ 2248 2251
+ 2247 2250
= 2253 1848
+ 1853 995
+ 1845 2255
+ 481 1854
+ 221 2257
+ 2256 2258
= 2259 1856
+ 54 2256
+ 54 2258
+ 2261 2262
= 2263 2017
imp 2260 2264
imp 1198 2265
+ 1864 1009
+ 1853 2267
+ 497 1865
+ 481 2269
+ 2268 2270
= 2271 8
+ 54 2268
+ 54 2270
+ 2273 2274
= 2275 1205
imp 2272 2276
imp 1198 2277
all 2278
+ 1878 1024
+ 1864 2280
+ 518 1879
+ 497 2282
+ 2281 2283
= 2284 8
+ 54 2281
+ 54 2283
+ 2286 2287
= 2288 244
imp 2285 2289
imp 1210 2290
all 2291
all 2292
+ 558 1
+ 2048 2294
+ 1878 2295
+ 2296 113
= 2297 8
+ 54 2296
+ 2299 565
= 2300 244
imp 2298 2301
imp 1210 2302
all 2303
all 2304
all 2305
spec 1230 2247 1231
spec 2306 2250 2307
spec 2293 1 2308
spec 2279 1848 2309
spec 2266 0 2310
mp 1198 2311 1237
+ 2246 2249
= 2313 1847
+ 2255 2257
= 2315 1855
+ 61 2255
+ 54 2257
+ 2317 2318
= 2319 1909
imp 2316 2320
imp 2081 2321
+ 2267 2269
= 2323 8
+ 61 2267
+ 54 2269
+ 2325 2326
= 2327 2030
imp 2324 2328
imp 2081 2329
all 2330
+ 2280 2282
= 2332 8
+ 61 2280
+ 54 2282
+ 2334 2335
= 2336 244
imp 2333 2337
imp 2097 2338
all 2339
all 2340
+ 2295 113
= 2342 8
+ 61 2295
+ 2344 565
= 2345 244
imp 2343 2346
imp 2097 2347
all 2348
all 2349
all 2350
spec 2125 2246 2138
spec 2351 2249 2352
spec 2341 57 2353
spec 2331 1847 2354
spec 2322 8 2355
mp 2081 2356 2144
+ 985 1846
= 2358 1846
+ 995 1854
= 2360 1854
+ 61 995
+ 54 1854
+ 2362 2363
= 2364 1940
imp 2361 2365
imp 2081 2366
+ 1009 1865
= 2368 8
+ 61 1009
+ 54 1865
+ 2370 2371
= 2372 2030
imp 2369 2373
imp 2081 2374
all 2375
+ 1024 1879
= 2377 8
+ 61 1024
+ 54 1879
+ 2379 2380
= 2381 244
imp 2378 2382
imp 2097 2383
all 2384
all 2385
+ 2294 113
= 2387 8
+ 61 2294
+ 2389 565
= 2390 244
imp 2388 2391
imp 2097 2392
all 2393
all 2394
all 2395
spec 2125 985 2138
spec 2396 1846 2397
spec 2386 57 2398
spec 2376 1846 2399
spec 2367 20 2400
mp 2081 2401 2144
+ 1199 1967
= 2403 1967
imp 2012 2404
imp 1198 2405
= 2011 8
= 2403 1205
imp 2407 2408
imp 1198 2409
all 2410
= 2403 244
imp 2407 2412
imp 1210 2413
all 2414
all 2415
+ 1 113
= 2417 8
+ 1199 565
= 2419 244
imp 2418 2420
imp 1210 2421
all 2422
all 2423
all 2424
spec 1230 1 1231
spec 2425 57 2426
spec 2416 1 2427
spec 2411 57 2428
spec 2406 113 2429
mp 1198 2430 1237
mp 2012 2431 2076
mp 2359 2402 2432
mp 2314 2357 2433
mp 2254 2312 2434
= 57 2251
= 21 2248
+ 486 2256
= 210 2438
= 57 0
+ 2438 0
= 343 2441
imp 2440 2442
imp 2439 2443
= 373 11
imp 2440 2445
imp 258 2446
all 2447
= 960 8
+ 960 20
= 2450 11
imp 209 2451
imp 2449 2452
all 2453
all 2454
spec 216 21 299
spec 2455 57 2456
spec 2448 2248 2457
spec 2444 2251 2458
= 210 0
+ 486 2246
+ 54 2461
+ 1844 2005
+ 54 2463
+ 2462 2464
+ 2461 2463
= 2466 2247
+ 221 2255
+ 1845 2013
+ 2468 2469
= 2470 2256
+ 54 2468
+ 54 2469
+ 2472 2473
= 2474 2261
imp 2471 2475
imp 1198 2476
+ 481 2267
+ 1853 2023
+ 2478 2479
= 2480 8
+ 54 2478
+ 54 2479
+ 2482 2483
= 2484 1205
imp 2481 2485
imp 1198 2486
all 2487
+ 497 2280
+ 1864 2036
+ 2489 2490
= 2491 8
+ 54 2489
+ 54 2490
+ 2493 2494
= 2495 244
imp 2492 2496
imp 1210 2497
all 2498
all 2499
+ 518 2295
+ 2501 113
= 2502 8
+ 54 2501
+ 2504 565
= 2505 244
imp 2503 2506
imp 1210 2507
all 2508
all 2509
all 2510
spec 1230 2461 1231
spec 2511 2463 2512
spec 2500 1 2513
spec 2488 2247 2514
spec 2477 0 2515
mp 1198 2516 1237
+ 2246 2005
= 2518 2246
+ 2255 2013
= 2520 2255
+ 54 2255
+ 61 2013
+ 2522 2523
= 2524 2317
imp 2521 2525
imp 2012 2526
+ 2267 2023
= 2528 8
+ 54 2267
+ 61 2023
+ 2530 2531
= 2532 2030
imp 2529 2533
imp 2012 2534
all 2535
+ 2280 2036
= 2537 8
+ 54 2280
+ 61 2036
+ 2539 2540
= 2541 244
imp 2538 2542
imp 2035 2543
all 2544
all 2545
+ 54 2295
+ 2547 1891
= 2548 244
imp 2343 2549
imp 2035 2550
all 2551
all 2552
all 2553
spec 2069 2246 2070
spec 2554 2005 2555
spec 2546 57 2556
spec 2536 2246 2557
spec 2527 8 2558
mp 2012 2559 2076
+ 985 985
= 2561 985
+ 995 995
= 2563 995
+ 2362 2150
= 2565 2362
imp 2564 2566
imp 2081 2567
+ 1009 1009
= 2569 8
+ 2370 2157
= 2571 2030
imp 2570 2572
imp 2081 2573
all 2574
+ 1024 1024
= 2576 8
+ 2379 2165
= 2578 244
imp 2577 2579
imp 2097 2580
all 2581
all 2582
spec 2396 985 2397
spec 2583 57 2584
spec 2575 985 2585
spec 2568 20 2586
mp 2081 2587 2144
+ 1199 1199
= 2589 1199
imp 1198 2590
imp 1198 2591
= 1197 8
= 2589 1205
imp 2593 2594
imp 1198 2595
all 2596
= 2589 244
imp 2593 2598
imp 1210 2599
all 2600
all 2601
spec 2425 1 2426
spec 2602 1 2603
spec 2597 1 2604
spec 2592 113 2605
mp 1198 2606 1237
mp 1198 2607 1237
mp 2562 2588 2608
mp 2519 2560 2609
mp 2467 2517 2610
= 8 2464
= 20 2462
+ 486 2468
= 113 2614
+ 2614 0
= 210 2616
imp 209 2617
imp 2615 2618
= 128 8
= 113 0
= 257 11
imp 2621 2622
imp 2620 2623
all 2624
= 236 8
+ 236 20
= 2627 11
imp 209 2628
imp 2626 2629
all 2630
all 2631
spec 216 20 299
spec 2632 8 2633
spec 2625 2462 2634
spec 2619 2464 2635
= 0 2614
= 2614 0
+ 1 20
spec 6 20 299
+ 1 2461
+ 1 2468
= 2642 5
= 2468 0
+ 1 2246
+ 1 2255
= 2646 5
= 2255 0
+ 20 1
add0 20
law 2650
+ 20 985
+ 113 995
= 2653 114
= 995 0
add0 1
law 2656
= 995 2
spec 55 113 299
refl 985
law 2660
subst 2658 481 1 2659 2661
subst 2655 1197 1 2657 2662
refl 2652
law 2664
subst 2654 985 1 2663 2665
+ 0 995
= 2255 2667
spec 62 20 299
refl 2246
law 2670
subst 2668 1845 20 2669 2671
subst 2648 2652 2649 2666 2672
subst 2648 2649 20 2651 2673
refl 2645
law 2675
subst 2647 2246 20 2674 2676
+ 0 2255
= 2468 2678
spec 55 8 299
refl 2461
law 2681
subst 2679 486 1 2680 2682
subst 2644 2645 2639 2677 2683
subst 2644 2639 20 2640 2684
refl 2641
law 2686
subst 2643 2461 20 2685 2687
+ 0 2468
= 2614 2689
spec 55 0 299
refl 2462
law 2692
subst 2690 54 1 2691 2693
subst 2638 2641 2639 2688 2694
subst 2638 2639 20 2640 2695
subst 2637 2462 20 2696 2693
mp 2613 2636 2697
+ 486 2469
= 0 2699
= 2699 0
+ 1 8
spec 6 8 299
+ 1 2463
+ 1 2469
= 2705 5
= 2469 0
+ 8 1
add0 8
law 2709
+ 8 2005
+ 20 2013
= 2712 28
= 2013 0
+ 1 985
+ 1 995
= 2716 5
refl 2715
law 2718
subst 2717 985 1 2663 2719
= 2013 2667
spec 55 20 299
refl 2005
law 2723
subst 2721 221 1 2722 2724
subst 2714 2715 1197 2720 2725
subst 2714 1197 1 2657 2726
refl 2711
law 2728
subst 2713 2005 1 2727 2729
+ 0 2013
= 2469 2731
spec 62 8 299
refl 2463
law 2734
subst 2732 1844 8 2733 2735
subst 2707 2711 2708 2730 2736
subst 2707 2708 8 2710 2737
refl 2704
law 2739
subst 2706 2463 8 2738 2740
+ 0 2469
= 2699 2742
refl 2464
law 2744
subst 2743 54 1 2691 2745
subst 2701 2704 2702 2741 2746
subst 2701 2702 8 2703 2747
subst 2700 2464 8 2748 2745
mp 2612 2698 2749
subst 2460 2465 2248 2611 2750
mp 2437 2459 2751
= 57 2250
+ 486 0
= 57 2754
imp 2440 2755
spec 226 0 299
spec 225 57 2757
spec 2756 2250 2758
= 57 2249
= 57 222
imp 2440 2761
+ 481 0
= 8 2763
imp 105 2764
all 2765
spec 226 8 299
spec 2766 57 2767
spec 2762 2249 2768
= 57 1846
= 57 2763
imp 2440 2771
+ 497 0
= 8 2773
imp 105 2774
all 2775
spec 226 20 299
spec 2776 57 2777
spec 2772 1846 2778
= 57 57
= 57 2773
imp 2440 2781
+ 518 0
= 8 2783
imp 105 2784
all 2785
spec 226 113 299
spec 2786 57 2787
spec 2782 57 2788
refl 57
law 2790
mp 2780 2789 2791
mp 2770 2779 2792
mp 2760 2769 2793
mp 2753 2759 2794
mp 2436 2752 2795
subst 2245 2252 2004 2435 2796
mp 2222 2244 2797
+ 1844 2014
= 0 2799
= 2799 0
add0 0
law 2802
+ 0 2006
+ 8 2014
= 2805 11
= 2014 0
+ 1 2005
+ 1 2013
= 2809 5
refl 2808
law 2811
subst 2810 2005 1 2727 2812
= 2014 2731
refl 2006
law 2815
subst 2814 486 1 2680 2816
subst 2807 2808 1197 2813 2817
subst 2807 1197 1 2657 2818
refl 2804
law 2820
subst 2806 2006 1 2819 2821
+ 0 2014
= 2799 2823
spec 62 0 299
refl 2007
law 2826
subst 2824 61 0 2825 2827
subst 2801 2804 2 2822 2828
subst 2801 2 0 2803 2829
subst 2800 2007 0 2830 2827
mp 2221 2798 2831
subst 1991 2008 1849 2220 2832
mp 1990 2003 2833
subst 1823 1850 1547 1989 2834
mp 1822 1843 2835
subst 1546 1548 1274 1821 2836
* 345 0
* 0 345
= 2838 2839
spec 72 422 299
spec 2840 275 2841
subst 1543 1544 1274 2837 2842
mp 1518 1542 2843
* 275 420
* 275 343
= 2846 0
* 275 2004
* 275 2017
= 2849 1292
imp 1858 2850
imp 1788 2851
* 275 2027
= 2853 1205
imp 1869 2854
imp 1788 2855
all 2856
* 275 2040
= 2858 244
imp 1883 2859
imp 1798 2860
all 2861
all 2862
spec 1810 1848 1811
spec 2863 1 2864
spec 2857 1277 2865
spec 2852 0 2866
mp 1788 2867 1816
mp 1852 2868 1988
= 2846 335
imp 2245 2870
imp 1637 2871
= 373 0
* 275 373
= 2874 65
imp 2873 2875
imp 1827 2876
all 2877
spec 1838 420 1839
spec 2878 275 2879
spec 2872 2004 2880
mp 1637 2881 1718
mp 2222 2882 2797
subst 2847 2848 1278 2869 2883
* 343 0
* 0 343
= 2885 2886
spec 72 420 299
spec 2887 275 2888
subst 1521 2845 1278 2884 2889
mp 1517 2844 2890
subst 1269 1279 983 1516 2891
mp 1244 1268 2892
= 994 0
* 302 2462
* 302 2461
= 2896 987
* 302 1
= 2898 1
* 302 2468
= 2900 997
* 302 2472
= 2902 1001
imp 2901 2903
imp 2899 2904
* 302 2478
= 2906 8
* 302 2482
= 2908 1205
imp 2907 2909
imp 2899 2910
all 2911
= 2898 20
* 302 2489
= 2914 8
* 302 2493
= 2916 244
imp 2915 2917
imp 2913 2918
all 2919
all 2920
= 994 8
* 302 565
= 2923 244
imp 2922 2924
imp 2913 2925
all 2926
all 2927
all 2928
= 1008 20
* 302 242
= 2931 244
imp 2922 2932
imp 2930 2933
all 2934
all 2935
all 2936
all 2937
spec 252 302 299
spec 2938 1 2939
spec 2929 2461 2940
spec 2921 1 2941
spec 2912 987 2942
spec 2905 0 2943
spec 52 302 299
mp 2899 2944 2945
* 302 2246
= 2947 986
* 302 2255
= 2949 996
* 302 2522
= 2951 1061
imp 2950 2952
imp 2899 2953
* 302 2267
= 2955 8
* 302 2530
= 2957 1205
imp 2956 2958
imp 2899 2959
all 2960
* 302 2280
= 2962 8
* 302 2539
= 2964 244
imp 2963 2965
imp 2913 2966
all 2967
all 2968
spec 2929 2246 2940
spec 2969 1 2970
spec 2961 986 2971
spec 2954 8 2972
mp 2899 2973 2945
* 302 985
= 2975 985
* 302 57
= 2977 302
* 302 995
= 2979 995
* 302 2362
= 2981 1109
imp 2980 2982
imp 2978 2983
* 302 1009
= 2985 8
* 302 2370
+ 1108 8
= 2987 2988
imp 2986 2989
imp 2978 2990
all 2991
= 2977 20
* 302 1024
= 2994 8
* 302 2379
= 2996 244
imp 2995 2997
imp 2993 2998
all 2999
all 3000
* 302 1891
= 3002 244
imp 2922 3003
imp 2993 3004
all 3005
all 3006
all 3007
spec 2938 57 2939
spec 3008 985 3009
spec 3001 302 3010
spec 2992 985 3011
spec 2984 20 3012
spec 59 302 299
mp 2978 3013 3014
* 302 1199
= 3016 1199
imp 2899 3017
imp 2899 3018
= 2898 8
= 3016 1205
imp 3020 3021
imp 2899 3022
all 3023
= 3016 244
imp 3020 3025
imp 2913 3026
all 3027
all 3028
spec 2929 1 2940
spec 3029 1 3030
spec 3024 1 3031
spec 3019 113 3032
mp 2899 3033 2945
mp 2899 3034 2945
mp 2976 3015 3035
mp 2948 2974 3036
mp 2897 2946 3037
= 302 302
= 994 1108
imp 2621 3040
imp 3039 3041
= 302 8
= 128 0
= 1008 65
imp 3044 3045
imp 3043 3046
all 3047
= 984 65
imp 209 3049
imp 3043 3050
all 3051
all 3052
spec 234 302 299
spec 3053 20 3054
spec 3048 302 3055
spec 3042 2462 3056
refl 302
law 3058
mp 3039 3057 3059
mp 2613 3060 2697
subst 2894 2895 988 3038 3061
* 113 0
* 0 113
= 3063 3064
spec 72 20 299
spec 3065 302 3066
subst 1247 984 988 3062 3067
mp 1243 2893 3068
subst 980 989 485 1242 3069
mp 945 979 3070
* 314 298
* 314 277
= 3073 0
+ 221 298
+ 486 3075
+ 54 3076
* 314 3077
* 314 3076
= 3079 489
* 314 1
= 3081 1
+ 481 277
+ 221 3083
* 314 3084
= 3085 504
+ 54 3084
* 314 3087
= 3088 511
imp 3086 3089
imp 3082 3090
+ 497 285
+ 481 3092
* 314 3093
= 3094 8
+ 54 3093
* 314 3096
= 3097 1205
imp 3095 3098
imp 3082 3099
all 3100
= 3081 20
* 275 254
+ 3103 57
+ 518 3104
+ 497 3105
* 314 3106
= 3107 8
+ 54 3106
* 314 3109
= 3110 244
imp 3108 3111
imp 3102 3112
all 3113
all 3114
= 332 8
* 314 565
= 3117 244
imp 3116 3118
imp 3102 3119
all 3120
all 3121
all 3122
= 315 20
* 314 242
= 3125 244
imp 3116 3126
imp 3124 3127
all 3128
all 3129
all 3130
all 3131
spec 252 314 299
spec 3132 1 3133
spec 3123 3076 3134
spec 3115 1 3135
spec 3101 489 3136
spec 3091 0 3137
spec 52 314 299
mp 3082 3138 3139
* 314 3075
= 3141 488
* 314 3083
= 3143 503
+ 54 3083
* 314 3145
= 3146 610
imp 3144 3147
imp 3082 3148
* 314 3092
= 3150 8
+ 54 3092
* 314 3152
= 3153 1205
imp 3151 3154
imp 3082 3155
all 3156
* 314 3105
= 3158 8
+ 54 3105
* 314 3160
= 3161 244
imp 3159 3162
imp 3102 3163
all 3164
all 3165
spec 3123 3075 3134
spec 3166 1 3167
spec 3157 488 3168
spec 3149 8 3169
mp 3082 3170 3139
= 3072 487
= 3073 502
+ 54 277
* 314 3174
= 3175 684
imp 3173 3176
imp 3082 3177
* 314 285
= 3179 8
+ 54 285
* 314 3181
= 3182 1205
imp 3180 3183
imp 3082 3184
all 3185
* 314 3104
= 3187 8
+ 54 3104
* 314 3189
= 3190 244
imp 3188 3191
imp 3102 3192
all 3193
all 3194
spec 3123 298 3134
spec 3195 1 3196
spec 3186 487 3197
spec 3178 20 3198
mp 3082 3199 3139
* 314 57
= 3201 314
* 314 275
= 3203 473
+ 335 57
* 314 3205
= 3206 756
imp 3202 3207
imp 3204 3208
= 3201 8
= 3206 763
imp 3210 3211
imp 3204 3212
all 3213
= 3203 20
= 3206 244
imp 3210 3216
imp 3215 3217
all 3218
all 3219
* 314 1385
= 3221 244
imp 3116 3222
imp 3215 3223
all 3224
all 3225
all 3226
spec 3132 275 3133
spec 3227 57 3228
spec 3220 473 3229
spec 3214 314 3230
spec 3209 113 3231
= 3203 0
* 314 274
+ 3234 314
= 3235 0
+ 457 314
= 3237 0
+ 457 313
s 3239
= 3240 177
= 3239 0
+ 457 312
s 3243
= 3244 177
= 3243 0
+ 457 311
s 3247
= 3248 177
= 3247 0
+ 457 310
s 3251
= 3252 177
= 3251 0
+ 457 309
s 3255
= 3256 177
= 3255 0
+ 457 308
s 3259
= 3260 177
= 3259 0
+ 457 307
s 3263
= 3264 177
= 3263 0
+ 457 306
s 3267
= 3268 177
= 3267 0
+ 457 305
s 3271
= 3272 177
= 3271 0
+ 457 304
s 3275
= 3276 177
= 3275 0
+ 457 303
s 3279
= 3280 177
= 3279 0
+ 457 302
s 3283
= 3284 177
= 3283 0
+ 457 275
s 3287
= 3288 177
= 3287 0
+ 457 274
s 3291
= 3292 177
= 3291 0
+ 457 57
s 3295
= 3296 177
= 3295 0
+ 457 1
s 3299
= 3300 177
spec 3 457 299
refl 3300
law 3303
subst 3301 3299 457 3302 3304
addS 457 1
law 3306
subst 3298 3300 458 3305 3307
refl 3296
law 3309
subst 3297 3295 458 3308 3310
addS 457 57
law 3312
subst 3294 3296 459 3311 3313
refl 3292
law 3315
subst 3293 3291 459 3314 3316
addS 457 274
law 3318
subst 3290 3292 460 3317 3319
refl 3288
law 3321
subst 3289 3287 460 3320 3322
addS 457 275
law 3324
subst 3286 3288 461 3323 3325
refl 3284
law 3327
subst 3285 3283 461 3326 3328
addS 457 302
law 3330
subst 3282 3284 462 3329 3331
refl 3280
law 3333
subst 3281 3279 462 3332 3334
addS 457 303
law 3336
subst 3278 3280 463 3335 3337
refl 3276
law 3339
subst 3277 3275 463 3338 3340
addS 457 304
law 3342
subst 3274 3276 464 3341 3343
refl 3272
law 3345
subst 3273 3271 464 3344 3346
addS 457 305
law 3348
subst 3270 3272 465 3347 3349
refl 3268
law 3351
subst 3269 3267 465 3350 3352
addS 457 306
law 3354
subst 3266 3268 466 3353 3355
refl 3264
law 3357
subst 3265 3263 466 3356 3358
addS 457 307
law 3360
subst 3262 3264 467 3359 3361
refl 3260
law 3363
subst 3261 3259 467 3362 3364
addS 457 308
law 3366
subst 3258 3260 468 3365 3367
refl 3256
law 3369
subst 3257 3255 468 3368 3370
addS 457 309
law 3372
subst 3254 3256 469 3371 3373
refl 3252
law 3375
subst 3253 3251 469 3374 3376
addS 457 310
law 3378
subst 3250 3252 470 3377 3379
refl 3248
law 3381
subst 3249 3247 470 3380 3382
addS 457 311
law 3384
subst 3246 3248 471 3383 3385
refl 3244
law 3387
subst 3245 3243 471 3386 3388
addS 457 312
law 3390
subst 3242 3244 472 3389 3391
refl 3240
law 3393
subst 3241 3239 472 3392 3394
addS 457 313
law 3396
subst 3238 3240 473 3395 3397
= 314 314
= 3234 457
= 314 0
+ 457 0
= 3235 3402
imp 3401 3403
imp 3400 3404
= 3234 8
= 3235 11
imp 3401 3407
imp 3406 3408
all 3409
+ 3234 20
= 3411 11
imp 209 3412
imp 3406 3413
all 3414
all 3415
spec 216 3234 299
spec 3416 314 3417
spec 3410 457 3418
spec 3405 314 3419
= 3234 0
+ 3201 314
= 3422 0
+ 314 314
= 3424 0
+ 314 313
s 3426
= 3427 177
= 3426 0
+ 314 312
s 3430
= 3431 177
= 3430 0
+ 314 311
s 3434
= 3435 177
= 3434 0
s 814
= 3438 177
refl 3438
law 3440
subst 3439 814 453 933 3441
addS 314 310
law 3443
subst 3437 3438 454 3442 3444
refl 3435
law 3446
subst 3436 3434 454 3445 3447
addS 314 311
law 3449
subst 3433 3435 455 3448 3450
refl 3431
law 3452
subst 3432 3430 455 3451 3453
addS 314 312
law 3455
subst 3429 3431 456 3454 3456
refl 3427
law 3458
subst 3428 3426 456 3457 3459
addS 314 313
law 3461
subst 3425 3427 457 3460 3462
+ 314 0
= 3422 3464
imp 3401 3465
imp 3202 3466
= 3422 11
imp 3401 3468
imp 3210 3469
all 3470
+ 3201 20
= 3472 11
imp 209 3473
imp 3210 3474
all 3475
all 3476
spec 216 3201 299
spec 3477 314 3478
spec 3471 314 3479
spec 3467 314 3480
spec 59 314 299
mp 3202 3481 3482
refl 314
law 3484
mp 3399 3483 3485
subst 3423 3424 457 3463 3486
mulS 314 57
law 3488
subst 3421 3422 457 3487 3489
mp 3400 3420 3490
mp 3399 3491 3485
subst 3236 3237 473 3398 3492
mulS 314 274
law 3494
subst 3233 3235 473 3493 3495
mp 3204 3232 3496
mp 3202 3497 3482
mp 3172 3200 3498
mp 3142 3171 3499
mp 3080 3140 3500
= 298 3077
= 277 0
= 3073 682
imp 3503 3504
imp 3399 3505
= 314 8
= 285 0
= 3179 65
imp 3508 3509
imp 3507 3510
all 3511
= 441 65
imp 209 3513
imp 3507 3514
all 3515
all 3516
spec 234 314 299
spec 3517 298 3518
spec 3512 314 3519
spec 3506 3077 3520
mp 3399 3521 3485
+ 297 1
+ 221 3523
+ 486 3524
+ 54 3525
+ 3526 2251
+ 3525 2250
= 3528 3076
+ 276 1
+ 481 3530
+ 221 3531
+ 3532 2258
= 3533 3084
+ 54 3532
+ 3535 2262
= 3536 3087
imp 3534 3537
imp 1198 3538
+ 284 1
+ 497 3540
+ 481 3541
+ 3542 2270
= 3543 8
+ 54 3542
+ 3545 2274
= 3546 1205
imp 3544 3547
imp 1198 3548
all 3549
+ 3103 1
+ 518 3551
+ 497 3552
+ 3553 2283
= 3554 8
+ 54 3553
+ 3556 2287
= 3557 244
imp 3555 3558
imp 1210 3559
all 3560
all 3561
* 275 557
+ 3563 1
+ 538 3564
+ 518 3565
+ 3566 113
= 3567 8
+ 54 3566
+ 3569 565
= 3570 244
imp 3568 3571
imp 1210 3572
all 3573
all 3574
all 3575
spec 1230 3525 1231
spec 3576 2250 3577
spec 3562 1 3578
spec 3550 3076 3579
spec 3539 0 3580
mp 1198 3581 1237
+ 3524 2249
= 3583 3075
+ 3531 2257
= 3585 3083
+ 54 3531
+ 3587 2318
= 3588 3145
imp 3586 3589
imp 1198 3590
+ 3541 2269
= 3592 8
+ 54 3541
+ 3594 2326
= 3595 1205
imp 3593 3596
imp 1198 3597
all 3598
+ 3552 2282
= 3600 8
+ 54 3552
+ 3602 2335
= 3603 244
imp 3601 3604
imp 1210 3605
all 3606
all 3607
+ 3565 113
= 3609 8
+ 54 3565
+ 3611 565
= 3612 244
imp 3610 3613
imp 1210 3614
all 3615
all 3616
all 3617
spec 1230 3524 1231
spec 3618 2249 3619
spec 3608 1 3620
spec 3599 3075 3621
spec 3591 8 3622
mp 1198 3623 1237
+ 3523 1846
= 3625 298
+ 3530 1854
= 3627 277
+ 54 3530
+ 3629 2363
= 3630 3174
imp 3628 3631
imp 1198 3632
+ 3540 1865
= 3634 8
+ 54 3540
+ 3636 2371
= 3637 1205
imp 3635 3638
imp 1198 3639
all 3640
+ 3551 1879
= 3642 8
+ 54 3551
+ 3644 2380
= 3645 244
imp 3643 3646
imp 1210 3647
all 3648
all 3649
+ 3564 113
= 3651 8
+ 54 3564
+ 3653 565
= 3654 244
imp 3652 3655
imp 1210 3656
all 3657
all 3658
all 3659
spec 1230 3523 1231
spec 3660 1846 3661
spec 3650 1 3662
spec 3641 298 3663
spec 3633 20 3664
mp 1198 3665 1237
= 1673 275
+ 335 1
+ 3668 1967
= 3669 3205
imp 2012 3670
imp 3667 3671
= 3669 1872
imp 2407 3673
imp 3667 3674
all 3675
= 1673 20
= 3669 244
imp 2407 3678
imp 3677 3679
all 3680
all 3681
+ 3668 565
= 3683 244
imp 2418 3684
imp 3677 3685
all 3686
all 3687
all 3688
+ 335 128
+ 3690 565
= 3691 244
imp 258 3692
imp 3677 3693
all 3694
all 3695
all 3696
all 3697
+ 275 236
= 3699 20
+ 3690 262
= 3701 244
imp 258 3702
imp 3700 3703
all 3704
all 3705
all 3706
all 3707
all 3708
spec 272 275 299
spec 3709 1 3710
spec 3698 1 3711
spec 3689 57 3712
spec 3682 275 3713
spec 3676 57 3714
spec 3672 113 3715
mp 3667 3716 1676
mp 2012 3717 2076
mp 3626 3666 3718
mp 3584 3624 3719
mp 3529 3582 3720
= 297 3526
+ 486 3532
= 276 3723
+ 3723 0
= 277 3725
imp 2440 3726
imp 3724 3727
= 284 8
= 285 11
imp 2440 3730
imp 3729 3731
all 3732
= 3103 8
+ 3103 20
= 3735 11
imp 209 3736
imp 3734 3737
all 3738
all 3739
spec 216 297 299
spec 3740 57 3741
spec 3733 3526 3742
spec 3728 2251 3743
= 276 0
+ 1853 1
+ 221 3746
+ 486 3747
+ 54 3748
* 275 3749
* 275 3748
= 3751 3525
+ 1864 1
+ 481 3753
+ 221 3754
* 275 3755
= 3756 3532
+ 54 3755
* 275 3758
= 3759 3535
imp 3757 3760
imp 1788 3761
+ 1878 1
+ 497 3763
+ 481 3764
* 275 3765
= 3766 8
+ 54 3765
* 275 3768
= 3769 1205
imp 3767 3770
imp 1788 3771
all 3772
+ 2048 1
+ 518 3774
+ 497 3775
* 275 3776
= 3777 8
+ 54 3776
* 275 3779
= 3780 244
imp 3778 3781
imp 1798 3782
all 3783
all 3784
spec 1810 3748 1811
spec 3785 1 3786
spec 3773 3525 3787
spec 3762 0 3788
mp 1788 3789 1816
* 275 3747
= 3791 3524
* 275 3754
= 3793 3531
+ 54 3754
* 275 3795
= 3796 3587
imp 3794 3797
imp 1788 3798
* 275 3764
= 3800 8
+ 54 3764
* 275 3802
= 3803 1205
imp 3801 3804
imp 1788 3805
all 3806
* 275 3775
= 3808 8
+ 54 3775
* 275 3810
= 3811 244
imp 3809 3812
imp 1798 3813
all 3814
all 3815
spec 1810 3747 1811
spec 3816 1 3817
spec 3807 3524 3818
spec 3799 8 3819
mp 1788 3820 1816
* 275 3746
= 3822 3523
* 275 3753
= 3824 3530
+ 54 3753
* 275 3826
= 3827 3629
imp 3825 3828
imp 1788 3829
* 275 3763
= 3831 8
+ 54 3763
* 275 3833
= 3834 1205
imp 3832 3835
imp 1788 3836
all 3837
* 275 3774
= 3839 8
+ 54 3774
* 275 3841
= 3842 244
imp 3840 3843
imp 1798 3844
all 3845
all 3846
spec 1810 3746 1811
spec 3847 1 3848
spec 3838 3523 3849
spec 3830 20 3850
mp 1788 3851 1816
+ 61 1
* 275 3853
= 3854 3668
imp 1788 3855
imp 1695 3856
= 1787 8
= 3854 1872
imp 3858 3859
imp 1695 3860
all 3861
= 3854 244
imp 3858 3863
imp 1877 3864
all 3865
all 3866
spec 1898 1 1899
spec 3867 275 3868
spec 3862 1 3869
spec 3857 113 3870
mp 1695 3871 1715
mp 1788 3872 1816
mp 3823 3852 3873
mp 3792 3821 3874
mp 3752 3790 3875
= 113 3749
= 276 335
imp 3044 3878
imp 1637 3879
= 236 0
= 284 65
imp 3881 3882
imp 1827 3883
all 3884
spec 1838 113 1839
spec 3885 275 3886
spec 3880 3749 3887
mp 1637 3888 1718
+ 486 3755
= 0 3890
= 3890 0
spec 6 113 299
+ 1 3748
+ 1 3755
= 3895 5
= 3755 0
+ 1 3747
+ 1 3754
= 3899 5
= 3754 0
+ 1 3746
+ 1 3753
= 3903 5
= 3753 0
+ 113 1
add0 113
law 3907
= 3753 2
spec 62 113 299
refl 3746
law 3911
subst 3909 1853 113 3910 3912
subst 3905 3906 113 3908 3913
refl 3902
law 3915
subst 3904 3746 113 3914 3916
+ 0 3753
= 3754 3918
refl 3747
law 3920
subst 3919 221 1 2722 3921
subst 3901 3902 2417 3917 3922
subst 3901 2417 113 3893 3923
refl 3898
law 3925
subst 3900 3747 113 3924 3926
+ 0 3754
= 3755 3928
refl 3748
law 3930
subst 3929 486 1 2680 3931
subst 3897 3898 2417 3927 3932
subst 3897 2417 113 3893 3933
refl 3894
law 3935
subst 3896 3748 113 3934 3936
+ 0 3755
= 3890 3938
refl 3749
law 3940
subst 3939 54 1 2691 3941
subst 3892 3894 2417 3937 3942
subst 3892 2417 113 3893 3943
subst 3891 3749 113 3944 3941
mp 3877 3889 3945
subst 3745 3750 3526 3876 3946
mp 3722 3744 3947
mp 2436 3948 2795
subst 3503 3527 3077 3721 3949
mp 3502 3522 3950
subst 3074 3078 490 3501 3951
* 277 0
* 0 277
= 3953 3954
spec 72 298 299
spec 3955 314 3956
subst 949 3072 490 3952 3957
mp 944 3071 3958
subst 480 491 478 943 3959
refl 429
law 3961
subst 479 429 478 3960 3962
+ 54 2006
+ 478 3964
+ 477 2006
= 3966 477
+ 508 2014
= 3968 508
+ 54 2014
+ 513 3970
= 3971 513
imp 3969 3972
imp 495 3973
+ 522 453
+ 315 3975
+ 517 3976
+ 3977 2024
= 3978 8
+ 439 3977
+ 54 2024
+ 3980 3981
= 3982 531
imp 3979 3983
imp 495 3984
all 3985
+ 542 453
+ 362 3987
+ 537 3988
+ 3989 2037
= 3990 8
+ 439 3989
+ 54 2037
+ 3992 3993
= 3994 244
imp 3991 3995
imp 536 3996
all 3997
all 3998
* 473 557
+ 4000 453
+ 398 4001
+ 556 4002
+ 4003 113
= 4004 8
+ 439 4003
+ 4006 565
= 4007 244
imp 4005 4008
imp 536 4009
all 4010
all 4011
all 4012
spec 581 477 594
spec 4013 2006 4014
spec 3999 307 4015
spec 3986 477 4016
spec 3974 0 4017
mp 495 4018 600
+ 476 2005
= 4020 476
+ 507 2013
= 4022 507
+ 612 2084
= 4024 612
imp 4023 4025
imp 605 4026
+ 3976 2023
= 4028 8
+ 608 3976
+ 4030 2091
= 4031 621
imp 4029 4032
imp 605 4033
all 4034
+ 3988 2036
= 4036 8
+ 608 3988
+ 4038 2100
= 4039 244
imp 4037 4040
imp 626 4041
all 4042
all 4043
+ 4002 113
= 4045 8
+ 608 4002
+ 4047 565
= 4048 244
imp 4046 4049
imp 626 4050
all 4051
all 4052
all 4053
spec 655 476 668
spec 4054 2005 4055
spec 4044 310 4056
spec 4035 476 4057
spec 4027 8 4058
mp 605 4059 674
+ 475 985
= 4061 475
+ 506 995
= 4063 506
+ 686 2150
= 4065 686
imp 4064 4066
imp 679 4067
+ 3975 1009
= 4069 8
+ 682 3975
+ 4071 2157
= 4072 695
imp 4070 4073
imp 679 4074
all 4075
+ 3987 1024
= 4077 8
+ 682 3987
+ 4079 2165
= 4080 244
imp 4078 4081
imp 700 4082
all 4083
all 4084
+ 4001 113
= 4086 8
+ 682 4001
+ 4088 565
= 4089 244
imp 4087 4090
imp 700 4091
all 4092
all 4093
all 4094
spec 729 475 742
spec 4095 985 4096
spec 4085 314 4097
spec 4076 475 4098
spec 4068 20 4099
mp 679 4100 748
+ 453 1
= 4102 453
+ 473 1
= 4104 473
+ 758 1199
= 4106 758
imp 4103 4107
imp 4105 4108
= 4102 8
= 4106 763
imp 4110 4111
imp 4105 4112
all 4113
= 4104 20
= 4106 244
imp 4110 4116
imp 4115 4117
all 4118
all 4119
+ 453 113
= 4121 8
+ 758 565
= 4123 244
imp 4122 4124
imp 4115 4125
all 4126
all 4127
all 4128
+ 755 128
+ 4130 565
= 4131 244
imp 258 4132
imp 4115 4133
all 4134
all 4135
all 4136
all 4137
+ 473 236
= 4139 20
+ 4130 262
= 4141 244
imp 258 4142
imp 4140 4143
all 4144
all 4145
all 4146
all 4147
all 4148
spec 272 473 299
spec 4149 1 4150
spec 4138 453 4151
spec 4129 1 4152
spec 4120 473 4153
spec 4114 453 4154
spec 4109 113 4155
spec 3 473 299
mp 4105 4156 4157
spec 3 453 299
mp 4103 4158 4159
mp 4062 4101 4160
mp 4021 4060 4161
mp 3967 4019 4162
= 1 3964
= 430 478
+ 946 508
= 326 4166
= 1 0
+ 4166 0
= 437 4169
imp 4168 4170
imp 4167 4171
= 371 8
+ 371 1
= 4174 11
imp 4168 4175
imp 4173 4176
all 4177
= 407 8
+ 407 20
= 4180 11
imp 209 4181
imp 4179 4182
all 4183
all 4184
spec 216 430 299
spec 4185 1 4186
spec 4178 478 4187
spec 4172 3964 4188
= 326 0
+ 57 341
+ 57 325
= 4192 0
+ 474 452
+ 441 4194
+ 440 4195
+ 439 4196
+ 2251 4197
+ 2250 4196
= 4199 477
+ 1 307
= 4201 307
+ 501 452
+ 332 4203
+ 496 4204
+ 2258 4205
= 4206 508
+ 439 4205
+ 2262 4208
= 4209 513
imp 4207 4210
imp 4202 4211
+ 522 452
+ 315 4213
+ 517 4214
+ 2270 4215
= 4216 8
+ 439 4215
+ 2274 4218
= 4219 531
imp 4217 4220
imp 4202 4221
all 4222
= 4201 20
+ 542 452
+ 362 4225
+ 537 4226
+ 2283 4227
= 4228 8
+ 439 4227
+ 2287 4230
= 4231 244
imp 4229 4232
imp 4224 4233
all 4234
all 4235
+ 538 2049
+ 518 4237
+ 4238 113
= 4239 8
+ 54 4238
+ 439 113
+ 4241 4242
= 4243 244
imp 4240 4244
imp 4224 4245
all 4246
all 4247
all 4248
+ 784 4242
= 4250 244
imp 258 4251
imp 4224 4252
all 4253
all 4254
all 4255
all 4256
spec 803 307 804
spec 4257 2250 4258
spec 4249 4196 4259
spec 4236 307 4260
spec 4223 477 4261
spec 4212 0 4262
spec 6 307 299
mp 4202 4263 4264
+ 2249 4195
= 4266 476
+ 1 310
= 4268 310
+ 2257 4204
= 4270 507
+ 608 4204
+ 2318 4272
= 4273 612
imp 4271 4274
imp 4269 4275
+ 2269 4214
= 4277 8
+ 608 4214
+ 2326 4279
= 4280 621
imp 4278 4281
imp 4269 4282
all 4283
= 4268 20
+ 2282 4226
= 4286 8
+ 608 4226
+ 2335 4288
= 4289 244
imp 4287 4290
imp 4285 4291
all 4292
all 4293
+ 4237 113
= 4295 8
+ 54 4237
+ 608 113
+ 4297 4298
= 4299 244
imp 4296 4300
imp 4285 4301
all 4302
all 4303
all 4304
+ 784 4298
= 4306 244
imp 258 4307
imp 4285 4308
all 4309
all 4310
all 4311
all 4312
spec 803 310 804
spec 4313 2249 4314
spec 4305 4195 4315
spec 4294 310 4316
spec 4284 476 4317
spec 4276 8 4318
spec 6 310 299
mp 4269 4319 4320
+ 1846 4194
= 4322 475
+ 1 314
= 4324 314
+ 1854 4203
= 4326 506
+ 682 4203
+ 2363 4328
= 4329 686
imp 4327 4330
imp 4325 4331
+ 1865 4213
= 4333 8
+ 682 4213
+ 2371 4335
= 4336 695
imp 4334 4337
imp 4325 4338
all 4339
= 4324 20
+ 1879 4225
= 4342 8
+ 682 4225
+ 2380 4344
= 4345 244
imp 4343 4346
imp 4341 4347
all 4348
all 4349
+ 54 2049
+ 682 113
+ 4351 4352
= 4353 244
imp 2173 4354
imp 4341 4355
all 4356
all 4357
all 4358
+ 784 4352
= 4360 244
imp 258 4361
imp 4341 4362
all 4363
all 4364
all 4365
all 4366
spec 803 314 804
spec 4367 1846 4368
spec 4359 4194 4369
spec 4350 314 4370
spec 4340 475 4371
spec 4332 20 4372
spec 6 314 299
mp 4325 4373 4374
+ 57 452
= 4376 453
+ 755 452
+ 1967 4378
= 4379 758
imp 4377 4380
imp 753 4381
= 4376 8
= 4379 763
imp 4383 4384
imp 753 4385
all 4386
= 4379 244
imp 4383 4388
imp 768 4389
all 4390
all 4391
+ 1967 776
= 4393 244
imp 2203 4394
imp 768 4395
all 4396
all 4397
all 4398
spec 792 57 805
spec 4399 452 4400
spec 4392 473 4401
spec 4387 453 4402
spec 4382 113 4403
mp 753 4404 811
= 4376 0
+ 452 57
= 4407 0
+ 452 1
s 4409
= 4410 177
spec 3 452 299
refl 4410
law 4413
subst 4411 4409 452 4412 4414
addS 452 1
law 4416
subst 4408 4410 453 4415 4417
+ 0 57
= 218 4419
spec 18 57 299
spec 4420 452 4421
subst 4406 4407 453 4418 4422
mp 4377 4405 4423
mp 4323 4375 4424
mp 4267 4321 4425
mp 4200 4265 4426
= 341 4197
+ 486 2258
= 57 4429
= 325 0
+ 4429 0
= 4192 4432
imp 4431 4433
imp 4430 4434
= 57 8
= 370 0
+ 57 370
= 4438 11
imp 4437 4439
imp 4436 4440
all 4441
+ 57 20
= 4443 11
imp 209 4444
imp 4436 4445
all 4446
all 4447
spec 216 57 299
spec 4448 341 4449
spec 4442 2251 4450
spec 4435 4197 4451
mp 2436 4452 2795
+ 221 4194
+ 440 4454
+ 439 4455
+ 441 985
+ 486 4457
+ 54 4458
+ 4456 4459
+ 4455 4458
= 4461 4196
+ 481 4203
+ 496 4463
+ 332 995
+ 221 4465
+ 4464 4466
= 4467 4205
+ 439 4464
+ 54 4466
+ 4469 4470
= 4471 4208
imp 4468 4472
imp 495 4473
+ 497 4213
+ 517 4475
+ 315 1009
+ 481 4477
+ 4476 4478
= 4479 8
+ 439 4476
+ 54 4478
+ 4481 4482
= 4483 531
imp 4480 4484
imp 495 4485
all 4486
+ 518 4225
+ 537 4488
+ 362 1024
+ 497 4490
+ 4489 4491
= 4492 8
+ 439 4489
+ 54 4491
+ 4494 4495
= 4496 244
imp 4493 4497
imp 536 4498
all 4499
all 4500
+ 4000 452
+ 538 4502
+ 556 4503
+ 4504 113
= 4505 8
+ 439 4504
+ 4507 565
= 4508 244
imp 4506 4509
imp 536 4510
all 4511
all 4512
all 4513
spec 581 4455 594
spec 4514 4458 4515
spec 4501 307 4516
spec 4487 4196 4517
spec 4474 0 4518
mp 495 4519 600
+ 4454 4457
= 4521 4195
+ 4463 4465
= 4523 4204
+ 608 4463
+ 54 4465
+ 4525 4526
= 4527 4272
imp 4524 4528
imp 605 4529
+ 4475 4477
= 4531 8
+ 608 4475
+ 54 4477
+ 4533 4534
= 4535 621
imp 4532 4536
imp 605 4537
all 4538
+ 4488 4490
= 4540 8
+ 608 4488
+ 54 4490
+ 4542 4543
= 4544 244
imp 4541 4545
imp 626 4546
all 4547
all 4548
+ 4503 113
= 4550 8
+ 608 4503
+ 4552 565
= 4553 244
imp 4551 4554
imp 626 4555
all 4556
all 4557
all 4558
spec 655 4454 668
spec 4559 4457 4560
spec 4549 310 4561
spec 4539 4195 4562
spec 4530 8 4563
mp 605 4564 674
+ 4194 985
= 4566 4194
+ 4203 995
= 4568 4203
+ 54 4203
+ 682 995
+ 4570 4571
= 4572 4328
imp 4569 4573
imp 4325 4574
+ 4213 1009
= 4576 8
+ 54 4213
+ 682 1009
+ 4578 4579
= 4580 695
imp 4577 4581
imp 4325 4582
all 4583
+ 4225 1024
= 4585 8
+ 54 4225
+ 682 1024
+ 4587 4588
= 4589 244
imp 4586 4590
imp 4341 4591
all 4592
all 4593
+ 4502 113
= 4595 8
+ 54 4502
+ 4597 4352
= 4598 244
imp 4596 4599
imp 4341 4600
all 4601
all 4602
all 4603
spec 4367 4194 4368
spec 4604 985 4605
spec 4594 314 4606
spec 4584 4194 4607
spec 4575 20 4608
mp 4325 4609 4374
= 4409 452
+ 4378 1199
= 4612 4378
imp 4611 4613
imp 4105 4614
= 4409 8
= 4612 763
imp 4616 4617
imp 4105 4618
all 4619
= 4612 244
imp 4616 4621
imp 4115 4622
all 4623
all 4624
+ 452 113
= 4626 8
+ 4378 565
= 4628 244
imp 4627 4629
imp 4115 4630
all 4631
all 4632
all 4633
spec 4138 452 4151
spec 4634 1 4635
spec 4625 473 4636
spec 4620 452 4637
spec 4615 113 4638
mp 4105 4639 4157
mp 4611 4640 4412
mp 4567 4610 4641
mp 4522 4565 4642
mp 4462 4520 4643
= 340 4459
= 339 4456
+ 946 4464
= 323 4647
= 324 0
+ 4647 0
= 325 4650
imp 4649 4651
imp 4648 4652
= 368 8
= 369 0
= 370 11
imp 4655 4656
imp 4654 4657
all 4658
= 404 8
+ 404 20
= 4661 11
imp 209 4662
imp 4660 4663
all 4664
all 4665
spec 216 339 299
spec 4666 340 4667
spec 4659 4456 4668
spec 4653 4459 4669
= 323 0
+ 486 4454
+ 439 4672
+ 440 2005
+ 54 4674
+ 4673 4675
+ 4672 4674
= 4677 4455
+ 221 4463
+ 496 2013
+ 4679 4680
= 4681 4464
+ 439 4679
+ 54 4680
+ 4683 4684
= 4685 4469
imp 4682 4686
imp 495 4687
+ 481 4475
+ 517 2023
+ 4689 4690
= 4691 8
+ 439 4689
+ 54 4690
+ 4693 4694
= 4695 531
imp 4692 4696
imp 495 4697
all 4698
+ 497 4488
+ 537 2036
+ 4700 4701
= 4702 8
+ 439 4700
+ 54 4701
+ 4704 4705
= 4706 244
imp 4703 4707
imp 536 4708
all 4709
all 4710
+ 518 4503
+ 4712 113
= 4713 8
+ 439 4712
+ 4715 565
= 4716 244
imp 4714 4717
imp 536 4718
all 4719
all 4720
all 4721
spec 581 4672 594
spec 4722 4674 4723
spec 4711 307 4724
spec 4699 4455 4725
spec 4688 0 4726
mp 495 4727 600
+ 4454 2005
= 4729 4454
+ 4463 2013
= 4731 4463
+ 54 4463
+ 608 2013
+ 4733 4734
= 4735 4525
imp 4732 4736
imp 4269 4737
+ 4475 2023
= 4739 8
+ 54 4475
+ 608 2023
+ 4741 4742
= 4743 621
imp 4740 4744
imp 4269 4745
all 4746
+ 4488 2036
= 4748 8
+ 54 4488
+ 608 2036
+ 4750 4751
= 4752 244
imp 4749 4753
imp 4285 4754
all 4755
all 4756
+ 54 4503
+ 4758 4298
= 4759 244
imp 4551 4760
imp 4285 4761
all 4762
all 4763
all 4764
spec 4313 4454 4314
spec 4765 2005 4766
spec 4757 310 4767
spec 4747 4454 4768
spec 4738 8 4769
mp 4269 4770 4320
+ 4570 2150
= 4772 4570
imp 4569 4773
imp 1198 4774
+ 4578 2157
= 4776 1205
imp 4577 4777
imp 1198 4778
all 4779
+ 4587 2165
= 4781 244
imp 4586 4782
imp 1210 4783
all 4784
all 4785
+ 4597 565
= 4787 244
imp 4596 4788
imp 1210 4789
all 4790
all 4791
all 4792
spec 1230 4194 1231
spec 4793 985 4794
spec 4786 1 4795
spec 4780 4194 4796
spec 4775 20 4797
mp 1198 4798 1237
mp 4567 4799 4641
mp 4730 4771 4800
mp 4678 4728 4801
= 338 4675
= 337 4673
+ 946 4679
= 320 4805
= 322 0
+ 4805 0
= 323 4808
imp 4807 4809
imp 4806 4810
= 366 8
= 367 0
= 368 11
imp 4813 4814
imp 4812 4815
all 4816
= 402 8
+ 402 20
= 4819 11
imp 209 4820
imp 4818 4821
all 4822
all 4823
spec 216 337 299
spec 4824 338 4825
spec 4817 4673 4826
spec 4811 4675 4827
= 320 0
+ 54 4672
+ 439 2006
+ 4830 4831
+ 4672 2006
= 4833 4672
+ 4679 2014
= 4835 4679
+ 54 4679
+ 439 2014
+ 4837 4838
= 4839 4683
imp 4836 4840
imp 4202 4841
+ 4689 2024
= 4843 8
+ 54 4689
+ 439 2024
+ 4845 4846
= 4847 531
imp 4844 4848
imp 4202 4849
all 4850
+ 4700 2037
= 4852 8
+ 54 4700
+ 439 2037
+ 4854 4855
= 4856 244
imp 4853 4857
imp 4224 4858
all 4859
all 4860
+ 54 4712
+ 4862 4242
= 4863 244
imp 4714 4864
imp 4224 4865
all 4866
all 4867
all 4868
spec 4257 4672 4258
spec 4869 2006 4870
spec 4861 307 4871
spec 4851 4672 4872
spec 4842 0 4873
mp 4202 4874 4264
+ 4733 2084
= 4876 4733
imp 4732 4877
imp 1198 4878
+ 4741 2091
= 4880 1205
imp 4740 4881
imp 1198 4882
all 4883
+ 4750 2100
= 4885 244
imp 4749 4886
imp 1210 4887
all 4888
all 4889
+ 4758 565
= 4891 244
imp 4551 4892
imp 1210 4893
all 4894
all 4895
all 4896
spec 1230 4454 1231
spec 4897 2005 4898
spec 4890 1 4899
spec 4884 4454 4900
spec 4879 8 4901
mp 1198 4902 1237
mp 4730 4903 4800
mp 4834 4875 4904
= 336 4831
= 334 4830
+ 486 4679
= 317 4908
= 319 0
+ 4908 0
= 320 4911
imp 4910 4912
imp 4909 4913
= 364 8
= 365 0
= 366 11
imp 4916 4917
imp 4915 4918
all 4919
= 400 8
+ 400 20
= 4922 11
imp 209 4923
imp 4921 4924
all 4925
all 4926
spec 216 334 299
spec 4927 336 4928
spec 4920 4830 4929
spec 4914 4831 4930
= 317 0
* 275 333
* 275 316
= 4934 0
+ 221 333
+ 486 4936
+ 54 4937
* 275 4938
* 275 4937
= 4940 4672
+ 481 316
+ 221 4942
* 275 4943
= 4944 4679
+ 54 4943
* 275 4946
= 4947 4837
imp 4945 4948
imp 1788 4949
+ 497 363
+ 481 4951
* 275 4952
= 4953 8
+ 54 4952
* 275 4955
= 4956 1205
imp 4954 4957
imp 1788 4958
all 4959
+ 518 399
+ 497 4961
* 275 4962
= 4963 8
+ 54 4962
* 275 4965
= 4966 244
imp 4964 4967
imp 1798 4968
all 4969
all 4970
spec 1810 4937 1811
spec 4971 1 4972
spec 4960 4672 4973
spec 4950 0 4974
mp 1788 4975 1816
* 275 4936
= 4977 4454
* 275 4942
= 4979 4463
+ 54 4942
* 275 4981
= 4982 4733
imp 4980 4983
imp 1788 4984
* 275 4951
= 4986 8
+ 54 4951
* 275 4988
= 4989 1205
imp 4987 4990
imp 1788 4991
all 4992
* 275 4961
= 4994 8
+ 54 4961
* 275 4996
= 4997 244
imp 4995 4998
imp 1798 4999
all 5000
all 5001
spec 1810 4936 1811
spec 5002 1 5003
spec 4993 4454 5004
spec 4985 8 5005
mp 1788 5006 1816
= 4933 4194
= 4934 4203
+ 54 316
* 275 5010
= 5011 4570
imp 5009 5012
imp 1788 5013
* 275 363
= 5015 8
+ 54 363
* 275 5017
= 5018 1205
imp 5016 5019
imp 1788 5020
all 5021
* 275 399
= 5023 8
+ 54 399
* 275 5025
= 5026 244
imp 5024 5027
imp 1798 5028
all 5029
all 5030
spec 1810 333 1811
spec 5031 1 5032
spec 5022 4194 5033
spec 5014 20 5034
mp 1788 5035 1816
* 275 307
= 5037 452
* 275 314
= 5039 473
+ 682 307
* 275 5041
= 5042 4378
imp 5038 5043
imp 5040 5044
= 5037 8
= 5042 763
imp 5046 5047
imp 5040 5048
all 5049
= 5039 20
= 5042 244
imp 5046 5052
imp 5051 5053
all 5054
all 5055
* 275 4352
= 5057 244
imp 1578 5058
imp 5051 5059
all 5060
all 5061
all 5062
spec 1594 314 1595
spec 5063 307 5064
spec 5056 473 5065
spec 5050 452 5066
spec 5045 113 5067
= 5039 0
* 0 275
= 335 5070
spec 72 275 299
spec 5071 314 5072
subst 5069 3203 473 3496 5073
mp 5040 5068 5074
= 5037 0
* 307 275
= 5077 0
* 307 274
+ 5079 307
= 5080 0
+ 443 307
= 5082 0
+ 443 306
s 5084
= 5085 177
= 5084 0
+ 443 305
s 5088
= 5089 177
= 5088 0
+ 443 304
s 5092
= 5093 177
= 5092 0
+ 443 303
s 5096
= 5097 177
= 5096 0
+ 443 302
s 5100
= 5101 177
= 5100 0
+ 443 275
s 5104
= 5105 177
= 5104 0
+ 443 274
s 5108
= 5109 177
= 5108 0
+ 443 57
s 5112
= 5113 177
= 5112 0
+ 443 1
s 5116
= 5117 177
spec 3 443 299
refl 5117
law 5120
subst 5118 5116 443 5119 5121
addS 443 1
law 5123
subst 5115 5117 444 5122 5124
refl 5113
law 5126
subst 5114 5112 444 5125 5127
addS 443 57
law 5129
subst 5111 5113 445 5128 5130
refl 5109
law 5132
subst 5110 5108 445 5131 5133
addS 443 274
law 5135
subst 5107 5109 446 5134 5136
refl 5105
law 5138
subst 5106 5104 446 5137 5139
addS 443 275
law 5141
subst 5103 5105 447 5140 5142
refl 5101
law 5144
subst 5102 5100 447 5143 5145
addS 443 302
law 5147
subst 5099 5101 448 5146 5148
refl 5097
law 5150
subst 5098 5096 448 5149 5151
addS 443 303
law 5153
subst 5095 5097 449 5152 5154
refl 5093
law 5156
subst 5094 5092 449 5155 5157
addS 443 304
law 5159
subst 5091 5093 450 5158 5160
refl 5089
law 5162
subst 5090 5088 450 5161 5163
addS 443 305
law 5165
subst 5087 5089 451 5164 5166
refl 5085
law 5168
subst 5086 5084 451 5167 5169
addS 443 306
law 5171
subst 5083 5085 452 5170 5172
= 307 307
= 5079 443
= 307 0
+ 443 0
= 5080 5177
imp 5176 5178
imp 5175 5179
= 5079 8
= 5080 11
imp 5176 5182
imp 5181 5183
all 5184
+ 5079 20
= 5186 11
imp 209 5187
imp 5181 5188
all 5189
all 5190
spec 216 5079 299
spec 5191 307 5192
spec 5185 443 5193
spec 5180 307 5194
= 5079 0
* 307 57
+ 5197 307
= 5198 0
+ 307 307
= 5200 0
+ 307 306
s 5202
= 5203 177
= 5202 0
+ 307 305
s 5206
= 5207 177
= 5206 0
+ 307 304
s 5210
= 5211 177
= 5210 0
+ 307 303
s 5214
= 5215 177
= 5214 0
+ 307 302
s 5218
= 5219 177
= 5218 0
s 1352
= 5222 177
refl 5222
law 5224
subst 5223 1352 310 1435 5225
addS 307 275
law 5227
subst 5221 5222 311 5226 5228
refl 5219
law 5230
subst 5220 5218 311 5229 5231
addS 307 302
law 5233
subst 5217 5219 312 5232 5234
refl 5215
law 5236
subst 5216 5214 312 5235 5237
addS 307 303
law 5239
subst 5213 5215 313 5238 5240
refl 5211
law 5242
subst 5212 5210 313 5241 5243
addS 307 304
law 5245
subst 5209 5211 314 5244 5246
refl 5207
law 5248
subst 5208 5206 314 5247 5249
addS 307 305
law 5251
subst 5205 5207 442 5250 5252
refl 5203
law 5254
subst 5204 5202 442 5253 5255
addS 307 306
law 5257
subst 5201 5203 443 5256 5258
= 5197 307
+ 307 0
= 5198 5261
imp 5176 5262
imp 5260 5263
= 5197 8
= 5198 11
imp 5176 5266
imp 5265 5267
all 5268
+ 5197 20
= 5270 11
imp 209 5271
imp 5265 5272
all 5273
all 5274
spec 216 5197 299
spec 5275 307 5276
spec 5269 307 5277
spec 5264 307 5278
spec 59 307 299
mp 5260 5279 5280
refl 307
law 5282
mp 5174 5281 5283
subst 5199 5200 443 5259 5284
mulS 307 57
law 5286
subst 5196 5198 443 5285 5287
mp 5175 5195 5288
mp 5174 5289 5283
subst 5081 5082 452 5173 5290
mulS 307 274
law 5292
subst 5078 5080 452 5291 5293
spec 5071 307 5072
subst 5076 5077 452 5294 5295
mp 5038 5075 5296
mp 5008 5036 5297
mp 4978 5007 5298
mp 4941 4976 5299
= 333 4938
= 316 0
= 4934 335
imp 5302 5303
imp 1637 5304
= 363 0
= 5015 65
imp 5306 5307
imp 1827 5308
all 5309
spec 1838 333 1839
spec 5310 275 5311
spec 5305 4938 5312
mp 1637 5313 1718
+ 332 1
+ 221 5315
+ 486 5316
+ 54 5317
+ 221 1271
+ 486 5319
+ 54 5320
+ 5318 5321
+ 5317 5320
= 5323 4937
+ 315 1
+ 481 5325
+ 221 5326
+ 481 1283
+ 221 5328
+ 5327 5329
= 5330 4943
+ 54 5327
+ 54 5329
+ 5332 5333
= 5334 4946
imp 5331 5335
imp 1198 5336
+ 362 1
+ 497 5338
+ 481 5339
+ 497 1298
+ 481 5341
+ 5340 5342
= 5343 8
+ 54 5340
+ 54 5342
+ 5345 5346
= 5347 1205
imp 5344 5348
imp 1198 5349
all 5350
+ 398 1
+ 518 5352
+ 497 5353
+ 518 1314
+ 497 5355
+ 5354 5356
= 5357 8
+ 54 5354
+ 54 5356
+ 5359 5360
= 5361 244
imp 5358 5362
imp 1210 5363
all 5364
all 5365
* 314 557
+ 5367 1
+ 538 5368
+ 518 5369
+ 5370 113
= 5371 8
+ 54 5370
+ 5373 565
= 5374 244
imp 5372 5375
imp 1210 5376
all 5377
all 5378
all 5379
spec 1230 5317 1231
spec 5380 5320 5381
spec 5366 1 5382
spec 5351 4937 5383
spec 5337 0 5384
mp 1198 5385 1237
+ 5316 5319
= 5387 4936
+ 5326 5328
= 5389 4942
+ 54 5326
+ 54 5328
+ 5391 5392
= 5393 4981
imp 5390 5394
imp 1198 5395
+ 5339 5341
= 5397 8
+ 54 5339
+ 54 5341
+ 5399 5400
= 5401 1205
imp 5398 5402
imp 1198 5403
all 5404
+ 5353 5355
= 5406 8
+ 54 5353
+ 54 5355
+ 5408 5409
= 5410 244
imp 5407 5411
imp 1210 5412
all 5413
all 5414
+ 5369 113
= 5416 8
+ 54 5369
+ 5418 565
= 5419 244
imp 5417 5420
imp 1210 5421
all 5422
all 5423
all 5424
spec 1230 5316 1231
spec 5425 5319 5426
spec 5415 1 5427
spec 5405 4936 5428
spec 5396 8 5429
mp 1198 5430 1237
+ 5315 1271
= 5432 333
+ 5325 1283
= 5434 316
+ 54 5325
+ 54 1283
+ 5436 5437
= 5438 5010
imp 5435 5439
imp 1198 5440
+ 5338 1298
= 5442 8
+ 54 5338
+ 54 1298
+ 5444 5445
= 5446 1205
imp 5443 5447
imp 1198 5448
all 5449
+ 5352 1314
= 5451 8
+ 54 5352
+ 54 1314
+ 5453 5454
= 5455 244
imp 5452 5456
imp 1210 5457
all 5458
all 5459
+ 5368 113
= 5461 8
+ 54 5368
+ 5463 565
= 5464 244
imp 5462 5465
imp 1210 5466
all 5467
all 5468
all 5469
spec 1230 5315 1231
spec 5470 1271 5471
spec 5460 1 5472
spec 5450 333 5473
spec 5441 20 5474
mp 1198 5475 1237
+ 682 1
+ 5477 1482
= 5478 5041
imp 4202 5479
imp 679 5480
= 4201 8
= 5478 695
imp 5482 5483
imp 679 5484
all 5485
= 5478 244
imp 5482 5487
imp 700 5488
all 5489
all 5490
+ 5477 565
= 5492 244
imp 2418 5493
imp 700 5494
all 5495
all 5496
all 5497
spec 729 1 742
spec 5498 307 5499
spec 5491 314 5500
spec 5486 307 5501
spec 5481 113 5502
mp 679 5503 748
mp 4202 5504 4264
mp 5433 5476 5505
mp 5388 5431 5506
mp 5324 5386 5507
= 307 5321
= 332 5318
+ 486 5327
= 315 5511
+ 5511 0
= 316 5513
imp 5176 5514
imp 5512 5515
= 362 8
= 363 11
imp 5176 5518
imp 5517 5519
all 5520
= 398 8
+ 398 20
= 5523 11
imp 209 5524
imp 5522 5525
all 5526
all 5527
spec 216 332 299
spec 5528 307 5529
spec 5521 5318 5530
spec 5516 5321 5531
= 315 0
* 314 3749
* 314 3748
= 5535 5317
* 314 3755
= 5537 5327
* 314 3758
= 5539 5332
imp 5538 5540
imp 3082 5541
* 314 3765
= 5543 8
* 314 3768
= 5545 1205
imp 5544 5546
imp 3082 5547
all 5548
* 314 3776
= 5550 8
* 314 3779
= 5552 244
imp 5551 5553
imp 3102 5554
all 5555
all 5556
spec 3123 3748 3134
spec 5557 1 5558
spec 5549 5317 5559
spec 5542 0 5560
mp 3082 5561 3139
* 314 3747
= 5563 5316
* 314 3754
= 5565 5326
* 314 3795
= 5567 5391
imp 5566 5568
imp 3082 5569
* 314 3764
= 5571 8
* 314 3802
= 5573 1205
imp 5572 5574
imp 3082 5575
all 5576
* 314 3775
= 5578 8
* 314 3810
= 5580 244
imp 5579 5581
imp 3102 5582
all 5583
all 5584
spec 3123 3747 3134
spec 5585 1 5586
spec 5577 5316 5587
spec 5570 8 5588
mp 3082 5589 3139
* 314 3746
= 5591 5315
* 314 3753
= 5593 5325
* 314 3826
= 5595 5436
imp 5594 5596
imp 3082 5597
* 314 3763
= 5599 8
* 314 3833
= 5601 1205
imp 5600 5602
imp 3082 5603
all 5604
* 314 3774
= 5606 8
* 314 3841
= 5608 244
imp 5607 5609
imp 3102 5610
all 5611
all 5612
spec 3123 3746 3134
spec 5613 1 5614
spec 5605 5315 5615
spec 5598 20 5616
mp 3082 5617 3139
* 314 3853
= 5619 5477
imp 3082 5620
imp 3202 5621
= 3081 8
= 5619 695
imp 5623 5624
imp 3202 5625
all 5626
= 3201 20
= 5619 244
imp 5623 5629
imp 5628 5630
all 5631
all 5632
* 314 1891
= 5634 244
imp 3116 5635
imp 5628 5636
all 5637
all 5638
all 5639
spec 3132 57 3133
spec 5640 1 5641
spec 5633 314 5642
spec 5627 1 5643
spec 5622 113 5644
mp 3202 5645 3482
mp 3082 5646 3139
mp 5592 5618 5647
mp 5564 5590 5648
mp 5536 5562 5649
= 315 682
imp 3044 5651
imp 3399 5652
= 362 65
imp 3881 5654
imp 3507 5655
all 5656
spec 3517 113 3518
spec 5657 314 5658
spec 5653 3749 5659
mp 3399 5660 3485
mp 3877 5661 3945
subst 5533 5534 5318 5650 5662
mp 5510 5532 5663
= 307 5320
= 307 2754
imp 5176 5666
spec 225 307 2757
spec 5667 5320 5668
= 307 5319
= 307 222
imp 5176 5671
spec 2766 307 2767
spec 5672 5319 5673
= 307 1271
= 307 2763
imp 5176 5676
spec 2776 307 2777
spec 5677 1271 5678
= 307 2773
imp 5176 5680
spec 2786 307 2787
spec 5681 307 5682
mp 5174 5683 5283
mp 5675 5679 5684
mp 5670 5674 5685
mp 5665 5669 5686
mp 5509 5664 5687
subst 5302 5322 4938 5508 5688
mp 5301 5314 5689
subst 4935 4939 4830 5300 5690
* 316 0
* 0 316
= 5692 5693
spec 72 333 299
spec 5694 275 5695
subst 4932 4933 4830 5691 5696
mp 4907 4931 5697
* 275 335
* 275 318
= 5700 0
+ 335 2006
* 275 5702
* 275 2006
= 5704 2006
* 275 2014
= 5706 2014
+ 335 2014
* 275 5708
= 5709 4838
imp 5707 5710
imp 1552 5711
* 275 2024
= 5713 8
+ 335 2024
* 275 5715
= 5716 531
imp 5714 5717
imp 1552 5718
all 5719
* 275 2037
= 5721 8
+ 335 2037
* 275 5723
= 5724 244
imp 5722 5725
imp 1568 5726
all 5727
all 5728
spec 1585 2006 1596
spec 5729 307 5730
spec 5720 2006 5731
spec 5712 0 5732
mp 1552 5733 1729
* 275 2005
= 5735 2005
* 275 2013
= 5737 2013
* 275 2084
= 5739 2084
imp 5738 5740
imp 1788 5741
* 275 2023
= 5743 8
* 275 2091
= 5745 1205
imp 5744 5746
imp 1788 5747
all 5748
* 275 2036
= 5750 8
* 275 2100
= 5752 244
imp 5751 5753
imp 1798 5754
all 5755
all 5756
spec 1810 2005 1811
spec 5757 1 5758
spec 5749 2005 5759
spec 5742 8 5760
mp 1788 5761 1816
* 275 985
= 5763 985
* 275 995
= 5765 995
* 275 2150
= 5767 2150
imp 5766 5768
imp 1788 5769
* 275 1009
= 5771 8
* 275 2157
= 5773 1205
imp 5772 5774
imp 1788 5775
all 5776
* 275 1024
= 5778 8
* 275 2165
= 5780 244
imp 5779 5781
imp 1798 5782
all 5783
all 5784
spec 1810 985 1811
spec 5785 1 5786
spec 5777 985 5787
spec 5770 20 5788
mp 1788 5789 1816
* 275 1199
= 5791 1199
imp 1788 5792
imp 1788 5793
= 5791 1205
imp 3858 5795
imp 1788 5796
all 5797
= 5791 244
imp 3858 5799
imp 1798 5800
all 5801
all 5802
spec 1810 1 1811
spec 5803 1 5804
spec 5798 1 5805
spec 5794 113 5806
mp 1788 5807 1816
mp 1788 5808 1816
mp 5764 5790 5809
mp 5736 5762 5810
mp 5705 5734 5811
= 335 5702
= 318 0
= 5700 335
imp 5814 5815
imp 1637 5816
= 321 0
* 275 321
= 5819 65
imp 5818 5820
imp 1827 5821
all 5822
spec 1838 335 1839
spec 5823 275 5824
spec 5817 5702 5825
mp 1637 5826 1718
* 275 2007
* 275 2018
= 5829 5708
imp 5707 5830
imp 1695 5831
* 275 2028
= 5833 1872
imp 5714 5834
imp 1695 5835
all 5836
* 275 2041
= 5838 244
imp 5722 5839
imp 1877 5840
all 5841
all 5842
spec 1898 2006 1899
spec 5843 275 5844
spec 5837 2006 5845
spec 5832 0 5846
mp 1695 5847 1715
mp 5705 5848 5811
= 318 335
imp 105 5850
imp 1637 5851
spec 1838 0 1839
spec 1837 275 5853
spec 5852 2007 5854
mp 1637 5855 1718
mp 2221 5856 2831
subst 5814 5828 5702 5849 5857
mp 5813 5827 5858
subst 5701 5703 4831 5812 5859
* 318 0
* 0 318
= 5861 5862
spec 72 335 299
spec 5863 275 5864
subst 4910 5699 4831 5860 5865
mp 4906 5698 5866
subst 4829 4832 4673 4905 5867
mp 4804 4828 5868
* 302 318
* 302 321
= 5871 0
+ 318 2005
+ 54 5873
* 302 5874
* 302 5873
= 5876 4674
+ 321 2013
* 302 5878
= 5879 4680
+ 54 5878
* 302 5881
= 5882 4684
imp 5880 5883
imp 2899 5884
+ 297 2023
* 302 5886
= 5887 8
+ 54 5886
* 302 5889
= 5890 1205
imp 5888 5891
imp 2899 5892
all 5893
+ 276 2036
* 302 5895
= 5896 8
+ 54 5895
* 302 5898
= 5899 244
imp 5897 5900
imp 2913 5901
all 5902
all 5903
spec 2929 5873 2940
spec 5904 1 5905
spec 5894 4674 5906
spec 5885 0 5907
mp 2899 5908 2945
* 302 2005
= 5910 2005
* 302 275
= 5912 310
* 302 2013
= 5914 2013
+ 335 2013
* 302 5916
= 5917 4734
imp 5915 5918
imp 5913 5919
* 302 2023
= 5921 8
+ 335 2023
* 302 5923
= 5924 621
imp 5922 5925
imp 5913 5926
all 5927
= 5912 20
* 302 2036
= 5930 8
+ 335 2036
* 302 5932
= 5933 244
imp 5931 5934
imp 5929 5935
all 5936
all 5937
* 302 1385
= 5939 244
imp 2922 5940
imp 5929 5941
all 5942
all 5943
all 5944
spec 2938 275 2939
spec 5945 2005 5946
spec 5938 310 5947
spec 5928 2005 5948
spec 5920 8 5949
= 5912 0
* 302 274
+ 5952 302
= 5953 0
+ 306 302
= 5955 0
+ 306 275
s 5957
= 5958 177
= 5957 0
+ 306 274
s 5961
= 5962 177
= 5961 0
+ 306 57
s 5965
= 5966 177
= 5965 0
+ 306 1
s 5969
= 5970 177
spec 3 306 299
refl 5970
law 5973
subst 5971 5969 306 5972 5974
addS 306 1
law 5976
subst 5968 5970 307 5975 5977
refl 5966
law 5979
subst 5967 5965 307 5978 5980
addS 306 57
law 5982
subst 5964 5966 308 5981 5983
refl 5962
law 5985
subst 5963 5961 308 5984 5986
addS 306 274
law 5988
subst 5960 5962 309 5987 5989
refl 5958
law 5991
subst 5959 5957 309 5990 5992
addS 306 275
law 5994
subst 5956 5958 310 5993 5995
= 5952 306
= 302 0
+ 306 0
= 5953 5999
imp 5998 6000
imp 5997 6001
= 5952 8
= 5953 11
imp 5998 6004
imp 6003 6005
all 6006
+ 5952 20
= 6008 11
imp 209 6009
imp 6003 6010
all 6011
all 6012
spec 216 5952 299
spec 6013 302 6014
spec 6007 306 6015
spec 6002 302 6016
= 5952 0
+ 2977 302
= 6019 0
+ 302 302
= 6021 0
+ 302 275
s 6023
= 6024 177
= 6023 0
+ 302 274
s 6027
= 6028 177
= 6027 0
+ 302 57
s 6031
= 6032 177
= 6031 0
+ 302 1
s 6035
= 6036 177
spec 3 302 299
refl 6036
law 6039
subst 6037 6035 302 6038 6040
addS 302 1
law 6042
subst 6034 6036 303 6041 6043
refl 6032
law 6045
subst 6033 6031 303 6044 6046
addS 302 57
law 6048
subst 6030 6032 304 6047 6049
refl 6028
law 6051
subst 6029 6027 304 6050 6052
addS 302 274
law 6054
subst 6026 6028 305 6053 6055
refl 6024
law 6057
subst 6025 6023 305 6056 6058
addS 302 275
law 6060
subst 6022 6024 306 6059 6061
+ 302 0
= 6019 6063
imp 5998 6064
imp 2978 6065
= 2977 8
= 6019 11
imp 5998 6068
imp 6067 6069
all 6070
+ 2977 20
= 6072 11
imp 209 6073
imp 6067 6074
all 6075
all 6076
spec 216 2977 299
spec 6077 302 6078
spec 6071 302 6079
spec 6066 302 6080
mp 2978 6081 3014
mp 3039 6082 3059
subst 6020 6021 306 6062 6083
mulS 302 57
law 6085
subst 6018 6019 306 6084 6086
mp 5997 6017 6087
mp 3039 6088 3059
subst 5954 5955 310 5996 6089
mulS 302 274
law 6091
subst 5951 5953 310 6090 6092
mp 5913 5950 6093
* 302 2150
= 6095 2150
imp 2980 6096
imp 2899 6097
* 302 2157
= 6099 1205
imp 2986 6100
imp 2899 6101
all 6102
* 302 2165
= 6104 244
imp 2995 6105
imp 2913 6106
all 6107
all 6108
spec 2929 985 2940
spec 6109 1 6110
spec 6103 985 6111
spec 6098 20 6112
mp 2899 6113 2945
mp 2976 6114 3035
mp 5911 6094 6115
mp 5877 5909 6116
= 318 5874
= 5871 1108
imp 5818 6119
imp 3039 6120
= 297 0
* 302 297
= 6123 65
imp 6122 6124
imp 3043 6125
all 6126
spec 3053 318 3054
spec 6127 302 6128
spec 6121 5874 6129
mp 3039 6130 3059
* 275 2464
* 275 2463
= 6133 5873
* 275 2469
= 6135 5878
* 275 2473
= 6137 5881
imp 6136 6138
imp 1788 6139
* 275 2479
= 6141 8
* 275 2483
= 6143 1205
imp 6142 6144
imp 1788 6145
all 6146
* 275 2490
= 6148 8
* 275 2494
= 6150 244
imp 6149 6151
imp 1798 6152
all 6153
all 6154
spec 1810 2463 1811
spec 6155 1 6156
spec 6147 5873 6157
spec 6140 0 6158
mp 1788 6159 1816
* 275 2523
= 6161 5916
imp 5738 6162
imp 1695 6163
* 275 2531
= 6165 1872
imp 5744 6166
imp 1695 6167
all 6168
* 275 2540
= 6170 244
imp 5751 6171
imp 1877 6172
all 6173
all 6174
spec 1898 2005 1899
spec 6175 275 6176
spec 6169 2005 6177
spec 6164 8 6178
mp 1695 6179 1715
mp 5736 6180 5810
mp 6134 6160 6181
= 321 335
imp 209 6183
imp 1637 6184
= 297 65
imp 2621 6186
imp 1827 6187
all 6188
spec 1838 8 1839
spec 6189 275 6190
spec 6185 2464 6191
mp 1637 6192 1718
mp 2612 6193 2749
subst 5818 6132 5874 6182 6194
mp 6118 6131 6195
subst 5872 5875 4675 6117 6196
* 321 0
* 0 321
= 6198 6199
spec 72 318 299
spec 6200 302 6201
subst 4807 5870 4675 6197 6202
mp 4803 5869 6203
subst 4671 4676 4456 4802 6204
mp 4646 4670 6205
= 332 0
* 314 2462
* 314 2461
= 6209 4458
* 314 2468
= 6211 4466
* 314 2472
= 6213 4470
imp 6212 6214
imp 3082 6215
* 314 2478
= 6217 8
* 314 2482
= 6219 1205
imp 6218 6220
imp 3082 6221
all 6222
* 314 2489
= 6224 8
* 314 2493
= 6226 244
imp 6225 6227
imp 3102 6228
all 6229
all 6230
spec 3123 2461 3134
spec 6231 1 6232
spec 6223 4458 6233
spec 6216 0 6234
mp 3082 6235 3139
* 314 2246
= 6237 4457
* 314 2255
= 6239 4465
* 314 2522
= 6241 4526
imp 6240 6242
imp 3082 6243
* 314 2267
= 6245 8
* 314 2530
= 6247 1205
imp 6246 6248
imp 3082 6249
all 6250
* 314 2280
= 6252 8
* 314 2539
= 6254 244
imp 6253 6255
imp 3102 6256
all 6257
all 6258
spec 3123 2246 3134
spec 6259 1 6260
spec 6251 4457 6261
spec 6244 8 6262
mp 3082 6263 3139
* 314 985
= 6265 985
* 314 995
= 6267 995
* 314 2362
= 6269 4571
imp 6268 6270
imp 3202 6271
* 314 1009
= 6273 8
* 314 2370
= 6275 695
imp 6274 6276
imp 3202 6277
all 6278
* 314 1024
= 6280 8
* 314 2379
= 6282 244
imp 6281 6283
imp 5628 6284
all 6285
all 6286
spec 5640 985 5641
spec 6287 314 6288
spec 6279 985 6289
spec 6272 20 6290
mp 3202 6291 3482
* 314 1199
= 6293 1199
imp 3082 6294
imp 3082 6295
= 6293 1205
imp 5623 6297
imp 3082 6298
all 6299
= 6293 244
imp 5623 6301
imp 3102 6302
all 6303
all 6304
spec 3123 1 3134
spec 6305 1 6306
spec 6300 1 6307
spec 6296 113 6308
mp 3082 6309 3139
mp 3082 6310 3139
mp 6266 6292 6311
mp 6238 6264 6312
mp 6210 6236 6313
= 332 682
imp 2621 6315
imp 3399 6316
= 315 65
imp 3044 6318
imp 3507 6319
all 6320
spec 3517 20 3518
spec 6321 314 6322
spec 6317 2462 6323
mp 3399 6324 3485
mp 2613 6325 2697
subst 6207 6208 4459 6314 6326
spec 3065 314 3066
subst 4649 441 4459 6327 6328
mp 4645 6206 6329
subst 4431 4460 4197 4644 6330
mp 4428 4453 6331
subst 4193 4198 478 4427 6332
spec 219 341 299
subst 4190 4191 478 6333 6334
mp 4165 4189 6335
= 1 2006
= 1 2754
imp 4168 6338
spec 225 1 2757
spec 6339 2006 6340
= 1 2005
= 1 222
imp 4168 6343
spec 2766 1 2767
spec 6344 2005 6345
= 1 985
= 1 2763
imp 4168 6348
spec 2776 1 2777
spec 6349 985 6350
= 1 1
= 1 2773
imp 4168 6353
spec 2786 1 2787
spec 6354 1 6355
refl 1
law 6357
mp 6352 6356 6358
mp 6347 6351 6359
mp 6342 6346 6360
mp 6337 6341 6361
mp 4164 6336 6362
subst 438 3965 478 4163 6363
subst 438 478 429 3963 6364
mp 435 436 6365
intro 6366
mp 361 433 6367
+ 351 0
= 6369 324
imp 6370 95
all 6371
imp 6372 95
+ 350 0
= 6374 323
imp 6375 95
all 6376
imp 6377 95
+ 380 0
= 6379 368
imp 6380 95
all 6381
imp 6382 95
+ 381 0
= 6384 8
imp 6385 95
all 6386
imp 6387 95
+ 368 8
= 387 6389
imp 6390 95
all 6391
imp 6392 95
imp 6388 6393
imp 6383 6394
+ 968 0
= 6396 404
imp 6397 95
all 6398
imp 6399 95
+ 970 0
+ 404 8
= 6401 6402
imp 6403 95
all 6404
imp 6405 95
imp 109 6406
imp 6400 6407
all 6408
+ 255 57
+ 6410 128
* 275 6411
* 6412 275
* 6410 275
+ 6413 6414
* 254 302
+ 6415 6416
+ 6417 0
= 6418 113
imp 6419 95
all 6420
imp 6421 95
+ 6417 20
+ 6423 0
= 6424 136
imp 6425 95
all 6426
imp 6427 95
imp 109 6428
imp 6422 6429
all 6430
all 6431
spec 145 427 299
spec 6432 339 6433
spec 6409 428 6434
spec 6395 340 6435
+ 349 0
= 6437 322
imp 6438 95
all 6439
imp 6440 95
+ 348 0
= 6442 320
imp 6443 95
all 6444
imp 6445 95
+ 378 0
= 6447 366
imp 6448 95
all 6449
imp 6450 95
+ 379 0
= 6452 8
imp 6453 95
all 6454
imp 6455 95
+ 366 8
= 6379 6457
imp 6458 95
all 6459
imp 6460 95
imp 6456 6461
imp 6451 6462
+ 966 0
= 6464 402
imp 6465 95
all 6466
imp 6467 95
+ 1259 0
+ 402 8
= 6469 6470
imp 6471 95
all 6472
imp 6473 95
imp 109 6474
imp 6468 6475
all 6476
+ 6415 0
= 6478 113
imp 6479 95
all 6480
imp 6481 95
+ 6415 20
+ 6483 0
= 6484 136
imp 6485 95
all 6486
imp 6487 95
imp 109 6488
imp 6482 6489
all 6490
all 6491
spec 145 425 299
spec 6492 337 6493
spec 6477 426 6494
spec 6463 338 6495
+ 347 0
= 6497 319
imp 6498 95
all 6499
imp 6500 95
+ 346 0
= 6502 317
imp 6503 95
all 6504
imp 6505 95
+ 376 0
= 6507 364
imp 6508 95
all 6509
imp 6510 95
+ 377 0
= 6512 8
imp 6513 95
all 6514
imp 6515 95
+ 364 8
= 6447 6517
imp 6518 95
all 6519
imp 6520 95
imp 6516 6521
imp 6511 6522
+ 964 0
= 6524 400
imp 6525 95
all 6526
imp 6527 95
+ 1533 0
+ 400 8
= 6529 6530
imp 6531 95
all 6532
imp 6533 95
imp 109 6534
imp 6528 6535
all 6536
+ 6413 0
= 6538 113
imp 6539 95
all 6540
imp 6541 95
+ 6413 20
+ 6543 0
= 6544 136
imp 6545 95
all 6546
imp 6547 95
imp 109 6548
imp 6542 6549
all 6550
all 6551
spec 145 423 299
spec 6552 334 6553
spec 6537 424 6554
spec 6523 336 6555
= 1696 275
imp 6557 95
all 6558
imp 6559 95
+ 345 0
= 6561 316
imp 6562 95
all 6563
imp 6564 95
+ 375 0
= 6566 363
imp 6567 95
all 6568
imp 6569 95
= 1696 8
imp 6571 95
all 6572
imp 6573 95
* 363 8
= 6507 6575
imp 6576 95
all 6577
imp 6578 95
imp 6574 6579
imp 6570 6580
+ 963 0
= 6582 399
imp 6583 95
all 6584
imp 6585 95
* 963 20
+ 6587 0
* 399 8
= 6588 6589
imp 6590 95
all 6591
imp 6592 95
imp 109 6593
imp 6586 6594
all 6595
+ 6412 0
= 6597 113
imp 6598 95
all 6599
imp 6600 95
* 6412 20
+ 6602 0
= 6603 149
imp 6604 95
all 6605
imp 6606 95
imp 109 6607
imp 6601 6608
all 6609
all 6610
spec 158 422 299
spec 6611 333 6612
spec 6596 275 6613
spec 6581 275 6614
mp 6565 6615 299
spec 98 275 299
mp 6560 6616 6617
mp 6506 6556 6618
+ 343 0
= 6620 318
imp 6621 95
all 6622
imp 6623 95
+ 373 0
= 6625 321
imp 6626 95
all 6627
imp 6628 95
* 321 8
= 6512 6630
imp 6631 95
all 6632
imp 6633 95
imp 6574 6634
imp 6629 6635
+ 961 0
= 6637 297
imp 6638 95
all 6639
imp 6640 95
* 961 20
+ 6642 0
* 297 8
= 6643 6644
imp 6645 95
all 6646
imp 6647 95
imp 109 6648
imp 6641 6649
all 6650
+ 6410 0
= 6652 113
imp 6653 95
all 6654
imp 6655 95
* 6410 20
+ 6657 0
= 6658 149
imp 6659 95
all 6660
imp 6661 95
imp 109 6662
imp 6656 6663
all 6664
all 6665
spec 158 420 299
spec 6666 335 6667
spec 6651 275 6668
spec 6636 275 6669
mp 6624 6670 299
mp 6560 6671 6617
mp 6501 6619 6672
mp 6446 6496 6673
= 6063 302
imp 6675 95
all 6676
imp 6677 95
= 114 321
imp 6679 95
all 6680
imp 6681 95
= 129 297
imp 6683 95
all 6684
imp 6685 95
= 6063 8
imp 6687 95
all 6688
imp 6689 95
= 6452 6644
imp 6691 95
all 6692
imp 6693 95
imp 6690 6694
imp 6686 6695
+ 236 0
= 6697 276
imp 6698 95
all 6699
imp 6700 95
* 236 20
+ 6702 0
* 276 8
= 6703 6704
imp 6705 95
all 6706
imp 6707 95
imp 109 6708
imp 6701 6709
all 6710
+ 254 0
= 6712 113
imp 6713 95
all 6714
imp 6715 95
* 254 20
+ 6717 0
= 6718 149
imp 6719 95
all 6720
imp 6721 95
imp 109 6722
imp 6716 6723
all 6724
all 6725
spec 158 20 299
spec 6726 318 6727
spec 6711 302 6728
spec 6696 302 6729
mp 6682 6730 299
spec 98 302 299
mp 6678 6731 6732
mp 6441 6674 6733
mp 6378 6436 6734
= 3464 314
imp 6736 95
all 6737
imp 6738 95
= 286 128
imp 6740 95
all 6741
imp 6742 95
= 3464 8
imp 6744 95
all 6745
imp 6746 95
* 128 8
= 6384 6748
imp 6749 95
all 6750
imp 6751 95
imp 6747 6752
imp 6743 6753
+ 3104 0
= 6755 236
imp 6756 95
all 6757
imp 6758 95
* 3104 20
+ 6760 0
* 236 8
= 6761 6762
imp 6763 95
all 6764
imp 6765 95
imp 109 6766
imp 6759 6767
all 6768
+ 3563 57
+ 6770 0
= 6771 113
imp 6772 95
all 6773
imp 6774 95
* 6770 20
+ 6776 0
= 6777 149
imp 6778 95
all 6779
imp 6780 95
imp 109 6781
imp 6775 6782
all 6783
all 6784
spec 158 298 299
spec 6785 20 6786
spec 6769 314 6787
spec 6754 314 6788
mp 282 6789 299
spec 98 314 299
mp 6739 6790 6791
mp 6373 6735 6792
mp 357 6368 6793
mp 331 342 6794
intro 6795
mp 283 301 6796
intro 6797
intro 6798
intro 6799
gen 6800
gen 6801
gen 6802
gen 6803
intro 6804
* 557 8
+ 6806 236
* 254 8
+ 6808 128
+ 6807 6809
= 6810 0
* 255 0
+ 6812 257
+ 557 254
* 6814 8
+ 6815 960
= 6816 0
+ 76 257
+ 149 960
+ 149 0
= 6819 6820
refl 6818
law 6822
subst 6821 257 8 299 6823
+ 70 960
= 6816 6825
refl 6813
law 6827
subst 6826 255 20 299 6828
subst 6817 6818 244 6824 6829
* 0 236
* 0 254
+ 113 128
+ 6832 6833
+ 6831 6834
= 0 6816
+ 6831 6832
+ 6837 6833
* 8 254
* 8 557
+ 6839 6840
+ 6841 0
+ 6840 0
+ 6839 6843
= 6842 6844
* 20 557
+ 6846 8
+ 6847 0
+ 6846 11
= 6848 6849
all 6850
spec 26 6831 299
spec 6851 6832 6852
spec 6845 6833 6853
+ 6837 257
+ 6841 960
= 6856 6842
+ 0 236
= 6697 6858
spec 18 128 299
spec 6859 113 6860
refl 6855
law 6862
subst 6857 257 6833 6861 6863
+ 0 960
= 6816 6865
= 6815 0
+ 236 254
* 6868 0
+ 254 557
* 6870 8
= 6871 0
+ 261 259
+ 6808 6806
= 6874 0
+ 6831 259
+ 6839 6806
+ 6839 0
= 6877 6878
* 557 0
* 0 557
= 6880 6881
spec 72 254 299
spec 6882 0 6883
refl 6876
law 6885
subst 6879 259 6832 6884 6886
+ 0 6806
= 6874 6888
= 259 6832
spec 72 236 299
spec 6890 0 6891
refl 6873
law 6893
subst 6889 261 6831 6892 6894
subst 6875 6876 6837 6887 6895
* 6870 0
+ 259 6880
= 6897 6898
+ 557 8
* 6900 0
+ 6880 65
= 6901 6902
all 6903
spec 86 236 299
spec 6904 254 6905
spec 6899 0 6906
subst 6872 6873 6837 6896 6907
= 6815 70
+ 557 0
+ 0 557
= 6910 6911
spec 18 254 299
spec 6912 236 6913
refl 6812
law 6915
subst 6909 255 6868 6914 6916
subst 6867 6869 6837 6908 6917
subst 6866 6812 6837 6918 6828
subst 6817 6855 6838 6864 6919
subst 6817 6838 6835 6854 6920
subst 6836 6813 6835 6921 6828
+ 6832 128
+ 6831 113
+ 6923 6924
+ 6840 236
+ 6839 128
+ 6926 6927
= 6928 0
+ 6831 6833
+ 6832 6930
+ 6840 6878
= 6932 6844
v n8
* 20 6934
+ 6935 11
+ 6935 0
+ 8 6937
= 6936 6938
all 6939
spec 37 6832 299
spec 6940 6831 6941
spec 6933 6833 6942
+ 128 6924
+ 6832 6944
+ 236 6927
+ 6840 6946
= 6947 6843
= 6946 0
+ 6831 257
+ 6839 960
= 6951 6878
refl 6950
law 6953
subst 6952 257 6833 6861 6954
+ 236 6878
+ 6839 6697
= 6956 6957
+ 254 11
+ 8 6712
= 6959 6960
all 6961
spec 37 128 299
spec 6962 6831 6963
spec 6958 113 6964
subst 6949 6950 6930 6955 6965
refl 6945
law 6967
subst 6948 6944 6930 6966 6968
+ 6926 0
+ 6840 6697
= 6970 6971
+ 6935 8
+ 6973 0
= 6974 6936
all 6975
spec 26 6832 299
spec 6976 128 6977
spec 6972 6924 6978
subst 6929 6945 6931 6969 6979
subst 6929 6931 6835 6943 6980
+ 6923 262
+ 6926 6809
= 6983 6970
+ 0 128
= 6809 6985
refl 262
law 6987
subst 6986 261 6831 6892 6988
refl 6982
law 6990
subst 6984 262 6924 6989 6991
+ 0 6809
= 6810 6993
= 6807 6858
refl 260
law 6996
subst 6995 259 6832 6884 6997
refl 263
law 6999
subst 6994 260 6923 6998 7000
subst 6811 6982 6925 6992 7001
subst 6811 6925 6835 6981 7002
subst 6811 6835 6813 6922 7003
subst 6811 6813 244 6830 7004
intro 7005
intro 7006
gen 7007
gen 7008
gen 7009
gen 7010
gen 7011
gen 7012
gen 7013
mp 273 6805 7014
intro 7015
+ 6762 128
* 254 7017
= 7018 0
* 237 0
+ 7020 239
* 254 236
* 7022 8
* 254 128
+ 7023 7024
= 7025 0
+ 76 239
+ 149 7024
= 7028 6820
refl 7027
law 7030
subst 7029 239 8 299 7031
+ 70 7024
= 7025 7033
refl 7021
law 7035
subst 7034 237 20 299 7036
subst 7026 7027 244 7032 7037
* 128 236
* 0 7039
* 113 236
+ 7040 7041
= 0 7025
+ 7040 239
* 236 254
* 8 7045
+ 7046 7024
+ 7046 0
= 7047 7048
spec 6890 113 6891
refl 7044
law 7051
subst 7049 239 7041 7050 7052
+ 0 7024
= 7025 7054
= 7023 0
* 7039 0
* 7045 8
= 7058 0
* 128 6831
* 236 6839
= 7061 0
* 0 128
* 7063 236
* 8 236
* 7065 0
* 8 261
= 7066 7067
spec 92 0 299
spec 91 128 7069
spec 7068 236 7070
* 241 236
* 6762 254
= 7073 6832
= 261 6831
spec 72 128 299
spec 7075 0 7076
refl 7072
law 7078
subst 7074 241 7063 7077 7079
= 0 7073
* 6762 0
* 236 65
= 7082 7083
* 6808 0
* 254 65
= 7085 7086
all 7087
spec 92 128 299
spec 7088 0 7089
spec 7084 236 7090
subst 7081 7072 7060 7091 7079
subst 7062 7072 7064 7080 7092
subst 7062 7064 7040 7071 7093
* 128 261
* 236 6808
= 7096 261
refl 7095
law 7098
subst 7097 261 6831 6892 7099
* 7045 0
* 236 259
= 7101 7102
spec 7088 236 7089
spec 7103 0 7104
subst 7059 7095 7060 7100 7105
subst 7059 7060 7040 7094 7106
= 7023 70
spec 6890 128 6891
refl 7020
law 7110
subst 7108 237 7039 7109 7111
subst 7056 7057 7040 7107 7112
subst 7055 7020 7040 7113 7036
subst 7026 7044 7042 7053 7114
subst 7043 7021 7042 7115 7036
+ 7063 113
* 236 7117
+ 7065 128
* 254 7119
= 7120 0
* 236 7063
+ 7122 239
* 254 7065
+ 7124 7024
= 7125 0
= 7125 7054
= 7124 0
* 0 237
* 8 7022
= 7130 65
refl 7129
law 7132
subst 7131 237 7039 7109 7133
* 6831 128
* 6839 0
* 8 259
= 7136 7137
spec 91 236 7069
spec 7138 128 7139
* 261 128
* 6808 236
= 7142 6831
refl 7141
law 7144
subst 7143 261 6831 6892 7145
= 0 7142
* 6806 0
* 557 65
= 7148 7149
all 7150
spec 92 236 299
spec 7151 0 7152
spec 7087 128 7153
subst 7147 7141 7122 7154 7145
subst 7128 7141 7135 7146 7155
subst 7128 7135 7129 7140 7156
subst 7128 7129 7040 7134 7157
refl 7123
law 7159
subst 7127 7122 7040 7158 7160
subst 7126 7044 7042 7053 7161
+ 7065 0
* 254 7163
+ 7124 259
= 7164 7165
* 557 11
+ 6806 6880
= 7167 7168
all 7169
spec 80 236 299
spec 7170 7063 7171
spec 7166 113 7172
subst 7121 7123 7042 7162 7173
= 7018 259
= 7017 6985
refl 242
law 7177
subst 7176 241 7063 7077 7178
refl 243
law 7180
subst 7175 242 7117 7179 7181
subst 7019 7118 7042 7174 7182
subst 7019 7042 7021 7116 7183
subst 7019 7021 244 7038 7184
intro 7185
intro 7186
gen 7187
gen 7188
gen 7189
gen 7190
gen 7191
gen 7192
mp 253 7016 7193
intro 7194
* 128 113
= 7196 0
* 8 20
* 20 113
= 7199 76
refl 7198
law 7201
subst 7200 20 0 299 7202
= 7196 3064
refl 228
law 7205
subst 7204 113 8 299 7206
subst 7197 7198 65 7203 7207
intro 7208
intro 7209
gen 7210
gen 7211
gen 7212
gen 7213
mp 235 7195 7214
intro 7215
+ 481 8
= 0 7217
= 7217 0
spec 6 0 299
= 7217 16
refl 222
law 7222
subst 7221 221 1 2722 7223
subst 7219 5 0 7220 7224
subst 7218 222 0 7225 7223
subst 209 0 222 7226 299
intro 7227
gen 7228
gen 7229
gen 7230
mp 227 7216 7231
intro 7232
= 9 0
spec 18 0 299
spec 17 57 7235
+ 8 57
= 0 7237
= 7237 0
s 2
s 2708
= 7241 177
refl 7240
law 7243
subst 7242 2 0 2803 7244
addS 0 1
law 7246
subst 7239 7240 177 7245 7247
refl 4419
law 7249
subst 7238 4419 177 7248 7250
subst 7234 4419 218 7236 7251
gen 7252
mp 220 7233 7253
intro 7254
= 257 0
+ 8 20
+ 20 113
= 7258 28
refl 7257
law 7260
subst 7259 20 0 299 7261
+ 0 113
= 257 7263
refl 210
law 7265
subst 7264 113 8 299 7266
subst 7256 7257 11 7262 7267
intro 7268
intro 7269
gen 7270
gen 7271
gen 7272
gen 7273
mp 217 7255 7274
intro 7275
= 0 8
imp 7277 95
spec 199 0 299
spec 198 8 7279
imp 122 95
= 11 113
imp 7282 95
all 7283
imp 7284 95
imp 7281 7285
spec 190 8 299
spec 7286 0 7287
mp 184 7288 299
mp 188 7280 7289
imp 209 122
spec 111 8 299
spec 7291 0 7292
refl 0
law 7294
subst 7277 0 8 299 7295
mp 105 7293 7296
mp 109 299 7297
intro 7298
mp 7278 7290 7299
intro 7300
gen 7301
gen 7302
mp 207 7276 7303
intro 7304
s 113
+ 7306 0
= 7307 20
imp 7308 95
all 7309
imp 7310 95
spec 182 0 299
mp 176 7312 299
s 128
+ 7314 0
= 7315 113
imp 7316 95
all 7317
imp 7318 95
spec 7317 0 299
+ 7314 8
= 7321 0
= 0 113
= 0 134
refl 136
law 7325
subst 7324 136 20 299 7326
refl 20
law 7328
subst 7323 20 136 7327 7329
= 7321 129
= 0 20
refl 8
law 7333
subst 7332 8 177 299 7334
+ 57 7263
+ 113 177
+ 128 9
= 0 7338
= 7338 0
+ 113 218
+ 57 8
+ 128 7342
= 7343 0
+ 57 114
+ 128 8
+ 57 7346
= 7347 218
= 129 6985
spec 18 113 299
spec 7349 0 7350
refl 7345
law 7352
subst 7348 114 7263 7351 7353
+ 128 218
+ 57 129
= 7355 7356
+ 236 11
+ 8 6697
= 7358 7359
all 7360
spec 37 113 299
spec 7361 57 7362
spec 7357 0 7363
subst 7344 7345 7336 7354 7364
= 7338 129
refl 7337
law 7367
subst 7366 177 218 7252 7368
subst 7340 7341 7336 7365 7369
subst 7339 7337 7336 7370 7368
+ 2202 0
+ 57 128
+ 7373 8
= 7374 0
+ 7373 0
= 7376 7356
+ 7342 0
+ 57 11
= 7378 7379
all 7380
spec 26 57 299
spec 7381 113 7382
spec 7377 0 7383
subst 7375 7345 7336 7354 7384
= 7321 16
= 7314 0
+ 113 57
spec 7349 57 7350
+ 128 57
= 0 7390
= 7390 0
s 3906
+ 128 1
s 7394
= 7395 177
refl 7393
law 7397
subst 7396 3906 113 3908 7398
addS 113 1
law 7400
subst 7392 7393 7306 7399 7401
refl 7388
law 7403
subst 7391 7388 7306 7402 7404
subst 7387 7388 2202 7389 7405
refl 7307
law 7407
subst 7386 7306 2202 7406 7408
subst 7322 7372 7336 7385 7409
subst 7322 7336 7337 7371 7410
subst 7331 177 8 7335 7411
subst 7322 136 20 7330 7412
mp 7308 7320 7413
intro 7414
mp 7319 299 7415
intro 7416
gen 7417
mp 180 7313 7418
intro 7419
dne 7420
mp 7311 299 7421
intro 7422
= 113 114
subst 7277 0 1 299 7295
= 0 3906
refl 2649
law 7427
subst 7426 2649 20 2651 7428
subst 7424 1 0 7425 7429
subst 2621 28 8 299 7430
mp 40 299 7431
intro 7432
dne 7433
mp 7311 299 7434
intro 7435
mp 176 7423 7436
intro 7437
dne 7438
mp 7311 299 7439
intro 7440
gen 7441
mp 108 299 7442
intro 7443
dne 7444
intro 7445
intro 7446
gen 7447
gen 7448
mp 200 7305 7449
intro 7450
imp 196 95
= 11 160
imp 7453 95
all 7454
imp 7455 95
imp 7452 7456
all 7457
imp 190 7458
all 7459
imp 103 95
= 11 1
imp 7462 95
all 7463
imp 7464 95
imp 7461 7465
all 7466
ind 190
spec 103 0 299
mp 103 299 7469
intro 7470
dne 7471
intro 7472
gen 7473
mp 7467 7468 7474
= 28 7306
imp 7476 95
all 7477
imp 7478 95
= 11 7314
imp 7480 95
all 7481
imp 7482 95
spec 167 0 299
spec 166 20 7484
= 129 8
imp 7486 95
all 7487
imp 7488 95
imp 7489 95
= 11 128
imp 7491 95
all 7492
imp 7493 95
imp 7490 7494
spec 7495 0 299
= 7315 8
imp 7497 95
all 7498
imp 7499 95
= 7315 9
imp 7501 95
all 7502
imp 7503 95
imp 7489 7504
spec 167 20 299
spec 7505 0 7506
mp 122 7507 299
subst 7500 177 8 7335 7508
mp 7311 299 7509
intro 7510
mp 7281 7496 7511
mp 7285 7485 7512
subst 7483 177 8 7335 7513
mp 7479 299 7514
intro 7515
gen 7516
mp 180 7313 7517
intro 7518
dne 7519
mp 7456 299 7520
intro 7521
= 11 7306
imp 7523 95
all 7524
imp 7525 95
spec 103 9 299
subst 7526 1 0 7425 7527
mp 7456 299 7528
intro 7529
mp 176 7522 7530
intro 7531
dne 7532
intro 7533
gen 7534
intro 7535
gen 7536
mp 7460 7475 7537
mp 191 7451 7538
intro 7539
= 177 1
imp 7541 95
= 9 177
imp 7543 95
all 7544
imp 7545 95
imp 7542 7546
imp 182 7547
all 7548
imp 6352 95
= 1 177
imp 7551 95
all 7552
imp 7553 95
imp 7550 7554
ind 182
mp 6352 299 6358
intro 7557
dne 7558
intro 7559
mp 7555 7556 7560
= 177 177
spec 7544 0 299
refl 177
law 7564
mp 7562 7563 7565
intro 7566
intro 7567
intro 7568
gen 7569
mp 7549 7561 7570
mp 183 7540 7571
intro 7572
nz 0
law 7574
+ 8 177
= 7576 2708
+ 0 9
= 7578 2
= 9 1
imp 7579 7580
+ 0 160
= 7582 16
= 160 8
imp 7583 7584
all 7585
spec 49 177 299
spec 7586 1 7587
spec 7581 8 7588
+ 20 9
= 7590 0
+ 160 8
= 7592 0
= 0 2649
refl 2708
law 7595
subst 7594 2708 8 2710 7596
subst 7593 8 2708 7597 299
+ 57 16
= 0 7592
+ 4443 8
= 7601 0
+ 57 21
= 7603 218
= 28 45
spec 18 8 299
spec 7605 0 7606
refl 7379
law 7608
subst 7604 11 16 7607 7609
+ 4443 0
+ 57 28
= 7611 7612
spec 7381 8 7382
spec 7613 0 7614
subst 7602 7379 7599 7610 7615
= 7592 16
= 160 0
spec 7605 57 7606
+ 20 57
= 0 7620
= 7620 0
s 2649
= 7623 177
refl 7241
law 7625
subst 7624 2708 8 2710 7626
addS 8 1
law 7628
subst 7622 7241 9 7627 7629
refl 7237
law 7631
subst 7621 7237 9 7630 7632
subst 7618 7237 7342 7619 7633
refl 10
law 7635
subst 7617 9 7342 7634 7636
subst 7593 7378 7599 7616 7637
subst 7600 10 7599 7638 7636
+ 8 218
+ 20 7342
= 7641 0
+ 20 218
= 7643 7612
+ 113 11
+ 8 114
= 7645 7646
all 7647
spec 37 8 299
spec 7648 57 7649
spec 7644 0 7650
subst 7642 7379 7599 7610 7651
= 7590 28
refl 7576
law 7654
subst 7653 177 218 7252 7655
subst 7591 7640 7599 7652 7656
subst 7591 7599 10 7639 7657
subst 7591 10 2708 7598 7658
mp 7577 7589 7659
mp 7541 7575 7660
mp 95 299 7661
intro 7662
gen 7663
mp 171 299 7664
intro 7665
dne 7666
intro 7667
gen 7668
mp 174 7573 7669
intro 7670
= 7307 160
imp 7672 95
all 7673
imp 7674 95
spec 7673 0 299
+ 7306 8
= 7677 177
= 0 136
refl 28
law 7680
subst 7679 28 8 299 7681
subst 7332 8 28 7682 7334
= 7677 0
+ 57 45
s 28
s 136
= 0 7687
= 7687 0
+ 45 57
+ 8 113
+ 7691 57
= 7692 0
+ 0 4443
= 7640 7379
spec 37 0 299
spec 36 57 7696
spec 7695 20 7697
+ 0 7620
+ 8 7388
= 7700 11
= 114 7263
spec 18 20 299
spec 7702 57 7703
refl 7699
law 7705
subst 7701 7620 4443 7704 7706
+ 7691 0
= 7708 7646
spec 26 0 299
spec 25 20 7710
spec 7709 57 7711
subst 7693 7699 7694 7707 7712
subst 7693 7694 7685 7698 7713
s 45
= 0 7692
+ 45 1
s 7717
+ 7691 1
s 7719
= 7720 177
add0 45
law 7722
refl 7718
law 7724
subst 7721 7717 45 7723 7725
addS 45 1
law 7727
subst 7693 7718 7715 7726 7728
refl 7690
law 7730
subst 7716 7690 7715 7729 7731
= 7687 177
spec 7702 0 7703
refl 7686
law 7735
subst 7733 28 45 7734 7736
subst 7689 7715 7690 7732 7737
subst 7689 7690 7685 7714 7738
subst 7688 7686 7685 7739 7736
+ 2202 8
= 7741 0
+ 57 136
= 7743 218
refl 7612
law 7745
subst 7744 28 45 7734 7746
= 7372 7345
spec 7381 20 7382
spec 7748 0 7749
subst 7742 7612 7685 7747 7750
= 7677 16
= 7306 0
= 0 7388
= 7388 0
= 7393 177
refl 7623
law 7757
subst 7756 2649 20 2651 7758
addS 20 1
law 7760
subst 7755 7623 160 7759 7761
refl 7620
law 7763
subst 7754 7620 160 7762 7764
subst 7753 7620 4443 7704 7765
refl 161
law 7767
subst 7752 160 4443 7766 7768
subst 7684 7611 7685 7751 7769
subst 7684 7685 7686 7740 7770
subst 7678 28 8 7683 7771
mp 162 7676 7772
intro 7773
mp 7675 299 7774
intro 7775
gen 7776
mp 108 299 7777
intro 7778
dne 7779
intro 7780
gen 7781
gen 7782
mp 168 7671 7783
intro 7784
+ 239 0
= 7786 147
imp 7787 95
all 7788
imp 7789 95
+ 7024 0
= 7791 239
imp 7792 95
all 7793
imp 7794 95
* 8 113
+ 7796 241
+ 239 7797
= 7798 147
spec 7793 7797 299
* 20 128
+ 7801 70
+ 7024 7802
= 7803 3064
+ 236 8
= 0 236
+ 254 20
= 0 7807
refl 7805
law 7809
subst 7808 7805 128 299 7810
refl 128
law 7812
subst 7806 128 7805 7811 7813
* 7807 8
+ 7801 7815
+ 7024 7816
* 7807 0
= 7817 7818
= 0 7346
refl 114
law 7821
subst 7820 114 20 299 7822
subst 7323 20 114 7823 7329
= 7817 0
+ 7796 7041
+ 6831 7826
+ 70 7827
* 7805 114
* 7807 7346
= 0 7830
= 7830 0
+ 8 236
* 7833 7263
+ 20 254
+ 8 128
* 7835 7836
= 7837 0
+ 70 7796
+ 6831 7041
+ 7839 7840
+ 7198 7801
* 128 254
+ 6839 7843
+ 7842 7844
= 7845 0
+ 7796 7840
+ 70 7847
+ 7801 7844
+ 7198 7849
+ 7198 0
= 7850 7851
+ 7801 6878
+ 7801 0
+ 6839 7854
= 7853 7855
+ 7041 11
+ 7041 0
+ 8 7858
= 7857 7859
all 7860
spec 37 7796 299
spec 7861 6831 7862
spec 7856 7041 7863
refl 7848
law 7865
subst 7852 7847 7827 7864 7866
+ 7842 0
+ 7198 7854
= 7868 7869
+ 7199 8
+ 7871 0
+ 7199 11
= 7872 7873
all 7874
spec 26 70 299
spec 7875 7796 7876
spec 7870 7840 7877
subst 7846 7848 7828 7867 7878
* 8 7263
* 236 7263
+ 7880 7881
* 20 7836
* 254 7836
+ 7883 7884
= 7885 0
+ 7839 7881
+ 7842 7884
= 7888 7868
= 7884 0
+ 261 239
+ 6808 7024
= 7892 0
+ 6831 239
+ 6839 7024
= 7895 6878
refl 7894
law 7897
subst 7896 239 7041 7050 7898
= 7892 7054
refl 7891
law 7901
subst 7900 261 6831 6892 7902
subst 7893 7894 7840 7899 7903
* 254 11
+ 6808 259
= 7905 7906
spec 7170 0 7171
spec 7907 113 7908
subst 7890 7891 7840 7904 7909
refl 7887
law 7911
subst 7889 7881 7840 7910 7912
+ 0 7884
= 7885 7914
= 7883 0
+ 65 7796
+ 75 7801
+ 0 7801
= 7918 7919
* 0 20
= 76 7921
spec 72 8 299
spec 7922 0 7923
refl 7917
law 7925
subst 7920 65 70 7924 7926
* 113 11
+ 149 3063
= 7928 7929
all 7930
spec 80 8 299
spec 7931 0 7932
spec 78 113 7933
subst 7916 7917 7839 7927 7934
refl 7882
law 7936
subst 7915 7880 7839 7935 7937
subst 7886 7887 7841 7913 7938
* 7835 0
+ 76 259
= 7940 7941
* 136 0
+ 3063 65
= 7943 7944
all 7945
spec 86 8 299
spec 7946 236 7947
spec 7942 7263 7948
subst 7838 7882 7841 7939 7949
subst 7838 7841 7828 7879 7950
* 7833 114
* 7835 7346
= 7953 7940
refl 7952
law 7955
subst 7954 114 7263 7351 7956
* 0 7346
= 7830 7958
+ 0 254
= 6712 7960
spec 18 236 299
spec 7961 8 7962
refl 7829
law 7964
subst 7959 7805 7833 7963 7965
subst 7832 7952 7834 7957 7966
subst 7832 7834 7828 7951 7967
subst 7831 7829 7828 7968 7965
+ 6831 7796
+ 70 7970
+ 7041 7971
+ 6839 7801
+ 7198 7973
+ 7843 7974
= 7975 0
+ 7041 7970
+ 70 7977
+ 7843 7973
+ 7198 7979
= 7980 7851
= 7979 0
+ 7041 7796
+ 6831 7983
+ 7843 7801
+ 6839 7985
= 7986 6878
+ 7843 0
+ 0 7843
= 7988 7989
spec 18 7041 299
spec 7990 7796 7991
refl 7984
law 7993
subst 7987 7983 7826 7992 7994
+ 7843 6878
+ 6839 7988
= 7996 7997
* 236 557
+ 7999 11
+ 7999 0
+ 8 8001
= 8000 8002
all 8003
spec 37 7041 299
spec 8004 6831 8005
spec 7998 7796 8006
subst 7982 7984 7827 7995 8007
refl 7978
law 8009
subst 7981 7977 7827 8008 8010
+ 7843 7851
+ 7198 7988
= 8012 8013
spec 8004 70 8005
spec 8014 7970 8015
subst 7976 7978 7828 8011 8016
* 7805 0
+ 7796 8018
+ 7041 8019
+ 7843 7816
= 8021 7988
= 7816 0
+ 70 6831
+ 7796 8024
+ 7198 6839
+ 7801 8026
= 8027 0
+ 7796 6831
+ 70 8029
+ 7801 6839
+ 7198 8031
= 8032 7851
= 7854 7919
spec 18 7796 299
spec 8034 6831 8035
refl 8030
law 8037
subst 8033 8029 7970 8036 8038
+ 7801 7851
= 8040 7869
spec 7861 70 7862
spec 8041 6831 8042
subst 8028 8030 7971 8039 8043
= 7816 7854
= 7815 0
* 7833 0
* 7835 8
= 8048 0
+ 65 261
+ 75 6808
= 8051 0
+ 70 261
+ 7198 6808
= 8054 7851
refl 8053
law 8056
subst 8055 261 6831 6892 8057
+ 0 6808
= 8051 8059
refl 8050
law 8061
subst 8060 65 70 7924 8062
subst 8052 8053 8024 8058 8063
spec 7942 0 7948
subst 8049 8050 8024 8064 8065
= 7815 70
refl 8018
law 8068
subst 8067 7805 7833 7963 8069
subst 8046 8047 8024 8066 8070
refl 8019
law 8072
subst 8045 8018 8024 8071 8073
subst 8023 8025 7971 8044 8074
refl 8020
law 8076
subst 8022 8019 7971 8075 8077
+ 0 7816
= 7817 8079
+ 239 8019
refl 8081
law 8082
subst 8080 239 7041 7050 8083
subst 7825 8020 7972 8078 8084
subst 7825 7972 7828 8017 8085
subst 7825 7828 7829 7969 8086
subst 7819 114 20 7824 8087
subst 7804 7805 128 7814 8088
mp 7799 7800 8089
intro 8090
mp 7795 299 8091
intro 8092
gen 8093
mp 117 299 8094
intro 8095
dne 8096
mp 7790 299 8097
intro 8098
gen 8099
mp 132 299 8100
intro 8101
dne 8102
intro 8103
intro 8104
gen 8105
gen 8106
gen 8107
gen 8108
mp 159 7785 8109
intro 8110
+ 236 113
+ 8112 0
= 8113 134
imp 8114 95
all 8115
imp 8116 95
+ 254 128
+ 8118 0
= 8119 8112
imp 8120 95
all 8121
imp 8122 95
+ 8112 11
= 8124 134
spec 8121 11 299
+ 8118 21
= 8127 7263
+ 7807 0
= 8127 8129
= 8127 0
+ 113 236
+ 8 8132
+ 0 8133
+ 7805 114
+ 7807 7346
= 0 8136
= 8136 0
+ 7833 7263
+ 7835 7836
= 8140 0
+ 0 8132
+ 8 8142
spec 7648 0 7649
spec 35 8132 8144
+ 236 7263
+ 8 8146
+ 254 7836
+ 20 8148
= 8149 28
= 8148 0
+ 0 8112
+ 8 8118
= 8153 11
spec 7961 113 7962
refl 8152
law 8156
subst 8154 8112 8132 8155 8157
+ 557 11
+ 8 6910
= 8159 8160
all 8161
spec 37 236 299
spec 8162 0 8163
spec 6961 113 8164
subst 8151 8152 8142 8158 8165
refl 8147
law 8167
subst 8150 8146 8142 8166 8168
+ 7835 0
+ 20 6712
= 8170 8171
+ 136 0
= 8173 7645
all 8174
spec 26 8 299
spec 8175 236 8176
spec 8172 7263 8177
subst 8141 8147 8143 8169 8178
subst 8141 8143 8134 8145 8179
+ 7833 114
+ 7835 7346
= 8182 8170
refl 8181
law 8184
subst 8183 114 7263 7351 8185
+ 0 7346
= 8136 8187
refl 8135
law 8189
subst 8188 7805 7833 7963 8190
subst 8138 8181 8139 8186 8191
subst 8138 8139 8134 8180 8192
subst 8137 8135 8134 8193 8190
+ 8132 16
+ 128 254
+ 8196 7257
= 8197 0
+ 0 7833
+ 113 8199
+ 8 7835
+ 128 8201
= 8202 0
+ 113 7833
+ 0 8204
+ 128 7835
+ 8 8206
= 8207 11
+ 128 28
+ 20 129
= 8209 8210
spec 7361 8 7362
spec 8211 236 8212
refl 8205
law 8214
subst 8208 8204 8133 8213 8215
+ 128 11
+ 8 129
= 8217 8218
spec 7361 0 7362
spec 8219 7833 8220
subst 8203 8205 8134 8216 8221
+ 236 16
+ 113 8223
+ 254 7257
+ 128 8225
= 8226 129
= 8225 0
+ 0 7805
+ 8 7807
= 8230 11
refl 8229
law 8232
subst 8231 7805 7833 7963 8233
spec 6961 8 8164
subst 8228 8229 8199 8234 8235
refl 8224
law 8237
subst 8227 8223 8199 8236 8238
+ 8196 0
+ 128 6712
= 8240 8241
+ 7805 0
= 8243 7358
all 8244
spec 26 113 299
spec 8245 236 8246
spec 8242 16 8247
subst 8198 8224 8200 8239 8248
subst 8198 8200 8134 8222 8249
+ 8132 11
+ 8196 21
= 8252 8240
refl 8251
law 8254
subst 8253 11 16 7607 8255
+ 0 21
= 8127 8257
refl 8124
law 8259
subst 8258 8112 8132 8155 8260
subst 8131 8251 8195 8256 8261
subst 8131 8195 8134 8250 8262
subst 8131 8134 8135 8194 8263
subst 8130 114 20 7824 8264
subst 8128 7805 128 7814 8265
mp 8125 8126 8266
intro 8267
mp 8123 299 8268
intro 8269
gen 8270
mp 117 299 8271
intro 8272
dne 8273
mp 8117 299 8274
intro 8275
gen 8276
mp 132 299 8277
intro 8278
dne 8279
intro 8280
intro 8281
gen 8282
gen 8283
gen 8284
gen 8285
mp 146 8111 8286
intro 8287
= 129 20
imp 8289 95
all 8290
imp 8291 95
= 6697 113
imp 8293 95
all 8294
imp 8295 95
= 8217 20
spec 8294 11 299
+ 236 21
= 8299 0
= 8299 16
= 0 128
= 0 2627
refl 7346
law 8304
subst 8303 7346 113 299 8305
refl 113
law 8307
subst 8302 113 7346 8306 8308
+ 0 7836
+ 7346 0
+ 2627 8
= 0 8312
= 8312 0
+ 7836 0
+ 20 236
+ 8316 8
= 8317 0
+ 8 6985
spec 35 128 8144
+ 20 7805
= 8321 28
spec 6859 0 6860
refl 8218
law 8324
subst 8322 129 6985 8323 8325
+ 8316 0
+ 20 6697
= 8327 8328
spec 8175 128 8176
spec 8329 0 8330
subst 8318 8218 8319 8326 8331
subst 8318 8319 8310 8320 8332
= 8312 16
spec 6859 8 6860
refl 8311
law 8336
subst 8334 7346 7836 8335 8337
subst 8314 8315 8310 8333 8338
subst 8313 8311 8310 8339 8337
+ 128 16
+ 236 7257
= 8342 0
+ 8 2627
= 8344 11
refl 8187
law 8346
subst 8345 7346 7836 8335 8347
spec 6962 0 6963
spec 7360 8 8349
subst 8343 8187 8310 8348 8350
= 8299 6697
refl 8217
law 8353
subst 8352 11 16 7607 8354
subst 8300 8341 8310 8351 8355
subst 8300 8310 8311 8340 8356
subst 8301 7346 113 8309 8357
subst 8300 114 20 7824 8358
mp 8297 8298 8359
intro 8360
mp 8296 299 8361
intro 8362
gen 8363
mp 117 299 8364
intro 8365
dne 8366
mp 8292 299 8367
intro 8368
gen 8369
mp 117 299 8370
intro 8371
dne 8372
intro 8373
intro 8374
gen 8375
gen 8376
gen 8377
mp 127 8288 8378
intro 8379
= 2708 0
spec 107 1 299
= 2649 0
subst 8383 8 0 299 2710
mp 8381 8382 8384
intro 8385
intro 8386
gen 8387
gen 8388
mp 112 8380 8389
intro 8390
spec 101 0 299
mp 6 8392 7220
intro 8393
gen 8394
mp 104 8391 8395
intro 8396
spec 96 1 299
mp 3 8398 2803
intro 8399
gen 8400
mp 99 8397 8401
intro 8402
* 75 177
* 8 177
* 20 8405
= 8404 8406
imp 90 8407
all 8408
* 65 1
* 8 51
= 8410 8411
ind 90
* 75 1
= 8414 0
* 8 1
* 20 1
= 8417 76
= 0 8416
mul0 0
law 8420
refl 51
law 8422
subst 8419 51 1 8421 8423
refl 8416
law 8425
subst 8418 1 51 8424 8426
= 0 8417
mul0 8
law 8429
subst 8428 8416 1 8430 8426
subst 4168 8416 8411 8427 8431
mul0 65
law 8433
subst 8415 1 8411 8432 8434
mp 8412 8413 8435
* 228 9
= 8437 0
+ 88 75
* 228 8
+ 8440 228
= 8441 0
+ 89 75
* 113 75
+ 8444 228
= 8445 0
+ 65 8
* 20 8447
+ 75 20
* 113 8449
= 8450 3063
* 20 9
= 0 8452
mulS 8 0
law 8454
refl 8405
law 8456
subst 8453 8405 8447 8455 8457
refl 8448
law 8459
subst 8451 8447 8405 8458 8460
= 0 8450
+ 75 0
* 113 8463
+ 8444 3063
= 8464 8465
* 128 11
+ 6748 241
= 8467 8468
all 8469
spec 80 20 299
spec 8470 65 8471
spec 8466 8 8472
subst 8462 8448 8443 8473 8460
subst 8446 8448 8406 8461 8474
+ 0 228
= 8441 8476
refl 8439
law 8478
subst 8477 88 89 299 8479
subst 8442 8443 8406 8475 8480
mulS 75 0
law 8482
subst 8438 8439 8406 8481 8483
intro 8484
gen 8485
mp 8409 8436 8486
gen 8487
gen 8488
mp 93 8403 8489
intro 8490
* 210 8
= 8492 0
* 0 21
* 8 210
= 8495 0
+ 7921 70
+ 7796 7198
= 8498 0
+ 76 70
+ 149 7198
= 8501 6820
spec 72 0 299
spec 71 8 8503
refl 8500
law 8505
subst 8502 70 65 8504 8506
+ 0 7198
= 8498 8508
spec 71 20 8503
refl 8497
law 8511
subst 8509 7921 76 8510 8512
subst 8499 8500 83 8507 8513
* 8 114
+ 7796 65
= 8515 8516
spec 80 0 299
spec 79 20 8518
spec 8517 8 8519
subst 8496 8497 83 8514 8520
* 210 0
* 0 210
= 8522 8523
spec 72 21 299
spec 8524 0 8525
subst 8493 8494 83 8521 8526
gen 8527
gen 8528
gen 8529
mp 87 8491 8530
intro 8531
* 20 7576
* 20 177
+ 75 8534
= 8533 8535
imp 78 8536
all 8537
* 8 2
+ 65 8416
= 8539 8540
ind 78
* 20 2708
= 8543 0
= 75 0
+ 65 1
+ 75 1
= 8547 8463
refl 8546
law 8549
subst 8548 1 8416 8431 8550
= 0 8547
add0 65
law 8553
subst 8552 8546 65 8554 8550
subst 8545 8546 8540 8551 8555
= 8543 76
refl 8539
law 8558
subst 8557 2 0 2803 8559
subst 8544 65 8540 8556 8560
mp 8541 8542 8561
* 113 7590
= 8563 0
* 20 12
s 21
* 113 8566
= 8567 0
+ 74 20
* 113 21
+ 8570 113
= 8571 0
+ 77 20
+ 228 149
+ 8574 113
= 8575 0
+ 76 20
+ 75 8577
+ 149 113
+ 228 8579
+ 228 0
= 8580 8581
* 113 9
= 0 8583
mulS 20 0
law 8585
refl 8534
law 8587
subst 8584 8534 8577 8586 8588
refl 8578
law 8590
subst 8582 8577 8534 8589 8591
+ 8574 0
+ 228 6820
= 8593 8594
+ 7196 8
+ 8596 0
+ 7196 11
= 8597 8598
all 8599
spec 26 75 299
spec 8600 76 8601
spec 8595 20 8602
subst 8576 8578 8535 8592 8603
= 8571 7263
refl 8569
law 8606
subst 8605 74 77 299 8607
subst 8572 8573 8535 8604 8608
mulS 20 11
law 8610
subst 8568 8569 8535 8609 8611
= 8563 3063
addS 8 0
law 8614
refl 8533
law 8616
subst 8613 7576 12 8615 8617
subst 8564 8565 8535 8612 8618
intro 8619
gen 8620
mp 8538 8562 8621
gen 8622
gen 8623
mp 81 8532 8624
intro 8625
* 177 8
= 8405 8627
imp 71 8628
all 8629
= 51 54
ind 71
= 8416 0
= 0 486
refl 54
law 8635
subst 8634 54 1 2691 8636
subst 8633 1 54 8637 8421
mp 8631 8632 8638
= 8452 0
= 8449 0
+ 70 8
* 9 20
= 0 8643
spec 68 0 299
spec 67 8 8645
refl 8627
law 8647
subst 8644 8627 8642 8646 8648
= 8449 45
refl 8447
law 8651
subst 8650 65 70 299 8652
subst 8641 8642 8627 8649 8653
subst 8640 8447 8627 8654 8455
intro 8655
gen 8656
mp 8630 8639 8657
gen 8658
mp 73 8626 8659
intro 8660
* 9 177
+ 8405 177
= 8662 8663
imp 67 8664
all 8665
* 177 1
+ 51 1
= 8667 8668
ind 67
* 9 1
= 8671 0
+ 8416 1
= 0 8673
add0 51
law 8675
refl 8668
law 8677
subst 8674 8668 51 8676 8678
subst 4168 51 8668 8679 8424
mul0 177
law 8681
subst 8672 1 8668 8680 8682
mp 8669 8670 8683
* 160 9
= 8685 0
+ 64 9
* 160 8
+ 8688 160
= 8689 0
+ 66 9
+ 75 8
+ 8692 160
= 8693 0
+ 66 8
s 8695
+ 8692 20
s 8697
= 8698 0
+ 8447 0
s 8700
+ 8449 8
s 8702
= 8703 0
+ 8447 177
+ 8449 9
= 8706 7578
refl 8705
law 8708
subst 8707 8447 8405 8458 8709
= 0 8706
addS 8447 0
law 8712
subst 8711 8705 8701 8713 8709
subst 8704 8705 8663 8710 8714
= 8698 177
+ 8692 0
+ 8463 8
= 8717 8718
+ 228 8
+ 8720 0
+ 8581 8
= 8721 8722
all 8723
spec 32 65 299
spec 8724 0 8725
spec 8719 8 8726
refl 8696
law 8728
subst 8716 8695 8700 8727 8729
subst 8699 8701 8663 8715 8730
addS 66 8
law 8732
subst 8694 8696 8663 8731 8733
= 8689 7582
refl 8687
law 8736
subst 8735 64 66 299 8737
subst 8690 8691 8663 8734 8738
mulS 9 0
law 8740
subst 8686 8687 8663 8739 8741
intro 8742
gen 8743
mp 8666 8684 8744
gen 8745
mp 69 8661 8746
intro 8747
* 57 177
= 8749 177
imp 62 8750
all 8751
* 57 1
= 8753 1
ind 62
mul0 57
law 8756
mp 8754 8755 8757
* 57 9
= 8759 0
+ 61 57
+ 1844 57
= 8762 0
s 3853
+ 1844 1
s 8765
= 8766 0
s 61
s 1844
= 8769 177
refl 8768
law 8771
subst 8770 61 0 299 8772
= 8766 177
add0 61
law 8775
refl 8764
law 8777
subst 8774 3853 61 8776 8778
subst 8767 8768 177 8773 8779
addS 61 1
law 8781
subst 8763 8764 177 8780 8782
mulS 57 0
law 8784
subst 8760 8761 177 8783 8785
intro 8786
gen 8787
mp 8752 8758 8788
mp 63 8748 8789
intro 8790
* 8 57
= 8792 0
+ 51 0
+ 8416 8
= 8795 0
= 8795 16
refl 8794
law 8798
subst 8797 51 1 8421 8799
subst 8796 5 0 7220 8800
mulS 0 1
law 8802
subst 8793 8794 0 8801 8803
gen 8804
mp 60 8791 8805
intro 8806
* 1 177
= 8808 1
imp 55 8809
all 8810
* 1 1
= 8812 1
ind 55
mul0 1
law 8815
mp 8813 8814 8816
* 1 9
= 8818 0
+ 486 1
= 8820 0
add0 54
law 8822
subst 8821 54 1 299 8823
mulS 1 0
law 8825
subst 8819 1199 1 8824 8826
intro 8827
gen 8828
mp 8811 8817 8829
mp 56 8807 8830
intro 8831
gen 8421
mp 53 8832 8833
intro 8834
= 114 28
= 113 20
imp 8836 8837
= 129 11
imp 8839 2620
all 8840
spec 43 20 299
spec 8841 8 8842
spec 8838 0 8843
= 136 0
= 7691 0
spec 17 8 7235
subst 8846 16 11 8847 299
subst 8845 45 11 8848 7734
mp 39 8844 8849
intro 8850
gen 8851
gen 8852
gen 8853
mp 50 8835 8854
intro 8855
+ 20 177
= 8857 7576
imp 8858 40
imp 41 8859
all 8860
= 2708 2
imp 8862 105
ind 41
subst 8383 2 0 2803 299
subst 209 2708 0 8865 7597
intro 8866
mp 8863 8864 8867
= 7686 12
inj 28 11
law 8870
+ 113 9
= 8872 0
subst 8873 7576 12 8615 299
= 0 8872
addS 20 0
law 8876
refl 8857
law 8878
subst 8875 8857 7686 8877 8879
subst 7689 8857 12 8874 8880
mp 8869 8871 8881
mp 39 299 8882
intro 8883
intro 8884
gen 8885
mp 8861 8868 8886
gen 8887
gen 8888
mp 44 8856 8889
intro 8890
+ 113 21
= 8892 0
+ 210 8
= 8894 0
+ 7257 0
+ 7258 0
+ 20 114
= 8897 8898
spec 8175 20 8176
spec 8899 0 8900
= 8894 16
spec 7702 8 7703
refl 22
law 8904
subst 8902 21 7257 8903 8905
subst 8895 8896 34 8901 8906
= 0 8894
+ 210 0
+ 113 28
= 8909 8910
= 8311 8217
all 8912
spec 26 20 299
spec 8913 8 8914
spec 8911 0 8915
subst 8908 22 23 8916 8905
subst 8893 22 34 8907 8917
gen 8918
gen 8919
gen 8920
mp 38 8891 8921
intro 8922
+ 20 16
+ 136 20
= 0 8925
spec 8913 0 8914
spec 8174 8 8927
refl 29
law 8929
subst 8926 29 8924 8928 8930
= 8892 114
refl 23
law 8933
subst 8932 11 16 7607 8934
subst 8893 8924 29 8931 8935
subst 8895 23 29 8936 8916
gen 8937
gen 8938
gen 8939
mp 33 8923 8940
intro 8941
+ 21 177
+ 20 7576
= 8943 8944
imp 24 8945
all 8946
+ 11 1
+ 8 2
= 8948 8949
ind 24
+ 21 1
= 8952 0
= 21 28
= 0 2708
refl 2
law 8956
subst 8955 2 0 2803 8957
refl 11
law 8959
subst 8954 0 2 8958 8960
add0 11
law 8962
subst 8953 11 8949 8961 8963
mp 8950 8951 8964
+ 210 9
= 8966 0
s 22
s 8894
= 8969 0
s 23
s 8892
= 8972 0
+ 20 12
+ 113 8566
= 8975 114
= 0 7590
subst 8977 7576 12 8615 7655
refl 8974
law 8979
subst 8976 12 7576 8978 8980
= 0 8975
addS 20 11
law 8983
subst 8982 8974 8971 8984 8980
subst 8973 8974 8944 8981 8985
= 8969 177
refl 8968
law 8988
subst 8987 22 23 299 8989
subst 8970 8971 8944 8986 8990
addS 21 0
law 8992
subst 8967 8968 8944 8991 8993
intro 8994
gen 8995
mp 8947 8965 8996
gen 8997
gen 8998
mp 27 8942 8999
intro 9000
+ 177 8
= 7576 9002
imp 17 9003
all 9004
= 2 5
ind 17
= 0 2702
refl 5
law 9009
subst 9008 5 0 7220 9010
subst 8381 0 5 9011 2803
mp 9006 9007 9012
= 8566 0
s 16
+ 9 20
= 0 9016
spec 14 0 299
spec 13 8 9018
refl 9002
law 9020
subst 9017 9002 9015 9019 9021
= 8566 177
refl 12
law 9024
subst 9023 11 16 299 9025
subst 9014 9015 9002 9022 9026
subst 7591 12 9002 9027 8615
intro 9028
gen 9029
mp 9005 9013 9030
gen 9031
mp 19 9001 9032
intro 9033
+ 9 177
s 7576
= 9035 9036
imp 13 9037
all 9038
+ 177 1
= 9040 7240
ind 13
+ 9 1
= 9043 0
subst 7543 0 2 8958 7565
add0 177
law 9046
subst 9044 177 7240 9045 9047
mp 9041 9042 9048
+ 160 9
= 9050 0
s 10
s 7592
= 9053 0
s 12
s 8566
= 9056 177
refl 9055
law 9058
subst 9057 12 7576 8978 9059
= 9053 177
refl 9052
law 9062
subst 9061 10 12 299 9063
subst 9054 9055 9036 9060 9064
addS 9 0
law 9066
subst 9051 9052 9036 9065 9067
intro 9068
gen 9069
mp 9039 9049 9070
gen 9071
mp 15 9034 9072
intro 9073
+ 1 177
= 9075 177
imp 6 9076
all 9077
ind 6
mp 1198 9079 2657
+ 1 9
= 9081 0
s 5
s 2702
= 9084 177
refl 9083
law 9086
subst 9085 5 0 299 9087
addS 1 0
law 9089
subst 9082 9083 177 9088 9090
intro 9091
gen 9092
mp 9078 9080 9093
mp 7 9074 9094
intro 9095
gen 2803
mp 4 9096 9097"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((((Nat.succ (Nat.succ (Nat.succ 0))) * (((n1 + n2) + (Nat.succ 0)) + n3)) + n4) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))) → False)) → False) → (((∀ n4 : Nat, (((((n1 + n2) + (Nat.succ 0)) + n4) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)) → False)) → False) → (((∀ n4 : Nat, (((n1 + n4) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ 0))) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * (((n1 + n2) + (Nat.succ 0)) + n3)) + n4) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) → ((∃ n4 : Nat, ((((n1 + n2) + (Nat.succ 0)) + n4) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → ((∃ n4 : Nat, ((n1 + n4) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → (∃ n4 : Nat, (((Nat.succ n1) + n4) = (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ 0))))))))))) :=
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
