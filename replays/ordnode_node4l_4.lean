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
v n4
* 3 4
v n0
+ 5 6
v n3
v n2
+ 8 9
+ 10 1
v n1
+ 11 12
= 7 13
bot
imp 14 15
all 16
imp 17 15
+ 11 6
* 3 12
= 19 20
imp 21 15
all 22
imp 23 15
+ 8 6
* 3 9
= 25 26
imp 27 15
all 28
imp 29 15
+ 4 8
+ 31 1
+ 32 6
+ 9 12
+ 34 1
* 3 35
= 33 36
imp 37 15
all 38
imp 39 15
imp 30 40
imp 24 41
imp 18 42
all 43
all 44
all 45
all 46"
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
imp 196 95
imp 208 188
all 209
all 210
= 113 8
= 20 0
+ 113 20
= 214 11
imp 213 215
imp 212 216
all 217
all 218
all 219
all 220
+ 57 0
= 177 222
all 223
* 1 20
+ 225 0
= 8 226
imp 105 227
all 228
all 229
all 230
* 113 20
= 232 65
imp 213 233
imp 212 234
all 235
all 236
all 237
all 238
v n6
v n5
+ 240 241
= 242 20
+ 128 113
= 244 8
* 240 0
+ 246 128
* 241 0
+ 248 113
+ 247 249
+ 76 8
= 250 251
imp 245 252
imp 243 253
all 254
all 255
all 256
all 257
all 258
all 259
all 260
* 241 128
= 262 20
* 241 113
= 264 8
* 128 0
+ 266 113
* 241 267
= 268 251
imp 265 269
imp 263 270
all 271
all 272
all 273
all 274
all 275
all 276
s 57
s 278
+ 21 57
* 279 280
s 281
+ 282 0
+ 244 57
= 283 284
imp 285 95
all 286
imp 287 95
imp 288 95
+ 214 57
* 279 290
s 291
+ 292 0
= 293 8
imp 294 95
all 295
imp 296 95
imp 297 95
= 11 291
imp 299 95
all 300
imp 301 95
imp 298 302
+ 11 57
* 279 304
hyp
spec 210 305 306
spec 303 290 307
+ 290 8
* 309 279
* 279 8
s 279
s 312
s 313
s 314
s 315
* 311 316
+ 310 317
* 279 20
* 319 312
+ 318 320
s 316
* 284 322
+ 321 323
s 324
+ 325 0
= 326 324
imp 327 95
all 328
imp 329 95
+ 280 0
* 331 279
* 279 0
* 333 316
+ 332 334
* 311 312
+ 335 336
* 290 322
+ 337 338
spec 173 339 306
* 279 128
* 341 279
* 290 316
+ 342 343
* 113 312
+ 344 345
* 282 322
+ 346 347
+ 348 0
= 349 324
imp 350 95
all 351
imp 352 95
= 326 348
imp 354 95
all 355
imp 356 95
+ 284 20
* 358 279
* 319 316
+ 359 360
* 279 113
* 362 312
+ 361 363
+ 241 128
+ 365 57
* 366 322
+ 364 367
s 368
+ 369 0
* 279 241
* 371 279
* 284 316
+ 372 373
* 128 312
+ 374 375
* 292 322
+ 376 377
= 370 378
imp 379 95
all 380
imp 381 95
+ 378 0
= 383 8
imp 384 95
all 385
imp 386 95
= 370 8
imp 388 95
all 389
imp 390 95
imp 387 391
imp 382 392
+ 366 113
* 394 279
* 362 316
+ 395 396
* 341 312
+ 397 398
+ 242 57
* 400 322
+ 399 401
s 402
+ 403 0
= 404 20
imp 405 95
all 406
imp 407 95
= 404 8
imp 409 95
all 410
imp 411 95
imp 109 412
imp 408 413
all 414
* 362 279
* 280 316
+ 416 417
* 20 312
+ 418 419
s 305
* 421 322
+ 420 422
s 339
spec 126 424 306
spec 415 423 425
spec 393 339 426
s 322
s 428
s 429
s 430
s 431
s 432
s 433
s 434
s 435
s 436
s 437
s 438
s 439
s 440
s 441
s 442
s 443
s 444
s 445
s 446
s 447
s 448
* 438 8
+ 449 450
+ 424 451
= 452 423
spec 355 451 306
* 438 20
+ 449 455
+ 325 456
= 457 0
* 445 0
s 449
s 460
s 461
s 462
* 463 8
* 430 20
* 322 113
s 463
s 467
s 468
s 469
s 470
s 471
s 472
s 473
s 474
+ 466 475
+ 465 476
+ 464 477
+ 459 478
= 0 348
= 348 0
* 316 8
+ 466 316
+ 465 483
+ 482 484
+ 54 485
* 445 8
* 1 113
+ 488 467
+ 225 489
+ 487 490
+ 459 491
+ 486 492
+ 485 491
= 494 478
+ 1 445
= 496 445
* 316 20
* 430 113
* 322 128
+ 500 316
+ 499 501
+ 498 502
* 445 20
* 1 128
+ 505 467
+ 488 506
+ 504 507
+ 503 508
* 463 20
+ 500 475
+ 499 511
+ 510 512
= 509 513
+ 54 503
+ 459 508
+ 515 516
+ 459 513
= 517 518
imp 514 519
imp 497 520
* 316 113
* 430 128
* 322 241
+ 524 316
+ 523 525
+ 522 526
* 445 113
* 1 241
+ 529 467
+ 505 530
+ 528 531
+ 527 532
= 533 8
+ 54 527
+ 459 532
+ 535 536
+ 459 8
= 537 538
imp 534 539
imp 497 540
all 541
= 496 20
* 316 128
* 430 241
* 322 240
+ 546 316
+ 545 547
+ 544 548
* 445 128
* 1 240
+ 551 467
+ 529 552
+ 550 553
+ 549 554
= 555 8
+ 54 549
+ 459 554
+ 557 558
= 559 251
imp 556 560
imp 543 561
all 562
all 563
* 316 241
* 430 240
v n7
* 322 567
+ 568 316
+ 566 569
+ 565 570
+ 571 113
= 572 8
+ 54 571
+ 459 113
+ 574 575
= 576 251
imp 573 577
imp 543 578
all 579
all 580
all 581
+ 54 128
+ 583 575
= 584 251
imp 245 585
imp 543 586
all 587
all 588
all 589
all 590
+ 1 241
= 592 20
+ 583 249
= 594 251
imp 245 595
imp 593 596
all 597
all 598
all 599
all 600
all 601
spec 260 1 306
spec 602 445 603
spec 591 485 604
spec 582 491 605
spec 564 445 606
spec 542 478 607
spec 521 0 608
spec 6 445 306
mp 497 609 610
+ 484 490
= 612 477
+ 316 445
= 614 463
+ 502 507
= 616 512
* 316 0
+ 618 502
+ 459 507
+ 619 620
* 463 0
+ 622 512
= 621 623
imp 617 624
imp 615 625
+ 526 531
= 627 8
+ 618 526
+ 459 531
+ 629 630
+ 622 8
= 631 632
imp 628 633
imp 615 634
all 635
= 614 20
+ 548 553
= 638 8
+ 618 548
+ 459 553
+ 640 641
= 642 251
imp 639 643
imp 637 644
all 645
all 646
+ 570 113
= 648 8
+ 618 570
+ 650 575
= 651 251
imp 649 652
imp 637 653
all 654
all 655
all 656
+ 618 128
+ 658 575
= 659 251
imp 245 660
imp 637 661
all 662
all 663
all 664
all 665
+ 316 241
= 667 20
+ 658 249
= 669 251
imp 245 670
imp 668 671
all 672
all 673
all 674
all 675
all 676
spec 260 316 306
spec 677 445 678
spec 666 484 679
spec 657 490 680
spec 647 463 681
spec 636 477 682
spec 626 8 683
= 614 0
+ 445 316
= 686 0
+ 445 315
s 688
= 689 177
= 688 0
+ 445 314
s 692
= 693 177
= 692 0
+ 445 313
s 696
= 697 177
= 696 0
+ 445 312
s 700
= 701 177
= 700 0
+ 445 279
s 704
= 705 177
= 704 0
+ 445 278
s 708
= 709 177
= 708 0
+ 445 57
s 712
= 713 177
= 712 0
+ 445 1
s 716
= 717 177
spec 3 445 306
refl 717
law 720
subst 718 716 445 719 721
addS 445 1
law 723
subst 715 717 446 722 724
refl 713
law 726
subst 714 712 446 725 727
addS 445 57
law 729
subst 711 713 447 728 730
refl 709
law 732
subst 710 708 447 731 733
addS 445 278
law 735
subst 707 709 448 734 736
refl 705
law 738
subst 706 704 448 737 739
addS 445 279
law 741
subst 703 705 449 740 742
refl 701
law 744
subst 702 700 449 743 745
addS 445 312
law 747
subst 699 701 460 746 748
refl 697
law 750
subst 698 696 460 749 751
addS 445 313
law 753
subst 695 697 461 752 754
refl 693
law 756
subst 694 692 461 755 757
addS 445 314
law 759
subst 691 693 462 758 760
refl 689
law 762
subst 690 688 462 761 763
addS 445 315
law 765
subst 687 689 463 764 766
+ 316 0
+ 0 316
= 768 769
spec 18 316 306
spec 770 445 771
subst 685 686 463 767 772
mp 615 684 773
+ 483 489
= 775 476
+ 430 1
= 777 430
+ 501 506
= 779 511
* 430 0
+ 781 501
+ 54 506
+ 782 783
+ 781 511
= 784 785
imp 780 786
imp 778 787
+ 525 530
= 789 8
+ 781 525
+ 54 530
+ 791 792
+ 781 8
= 793 794
imp 790 795
imp 778 796
all 797
= 777 20
+ 547 552
= 800 8
+ 781 547
+ 54 552
+ 802 803
= 804 251
imp 801 805
imp 799 806
all 807
all 808
+ 569 113
= 810 8
+ 781 569
+ 54 113
+ 812 813
= 814 251
imp 811 815
imp 799 816
all 817
all 818
all 819
+ 781 128
+ 821 813
= 822 251
imp 245 823
imp 799 824
all 825
all 826
all 827
all 828
+ 430 241
= 830 20
+ 821 249
= 832 251
imp 245 833
imp 831 834
all 835
all 836
all 837
all 838
all 839
spec 260 430 306
spec 840 1 841
spec 829 483 842
spec 820 489 843
spec 809 430 844
spec 798 476 845
spec 788 20 846
spec 3 430 306
mp 778 847 848
+ 316 467
= 850 475
+ 322 1
= 852 322
* 322 0
+ 854 316
+ 54 467
+ 855 856
+ 854 475
= 857 858
imp 851 859
imp 853 860
= 850 8
+ 854 8
= 857 863
imp 862 864
imp 853 865
all 866
= 852 20
= 857 251
imp 862 869
imp 868 870
all 871
all 872
+ 316 113
= 874 8
+ 855 813
= 876 251
imp 875 877
imp 868 878
all 879
all 880
all 881
+ 854 128
+ 883 813
= 884 251
imp 245 885
imp 868 886
all 887
all 888
all 889
all 890
+ 322 241
= 892 20
+ 883 249
= 894 251
imp 245 895
imp 893 896
all 897
all 898
all 899
all 900
all 901
spec 260 322 306
spec 902 1 903
spec 891 316 904
spec 882 467 905
spec 873 322 906
spec 867 475 907
spec 861 113 908
spec 3 322 306
mp 853 909 910
= 850 0
+ 467 316
= 913 0
+ 467 315
s 915
= 916 177
= 915 0
+ 467 314
s 919
= 920 177
= 919 0
+ 467 313
s 923
= 924 177
= 923 0
+ 467 312
s 927
= 928 177
= 927 0
+ 467 279
s 931
= 932 177
= 931 0
+ 467 278
s 935
= 936 177
= 935 0
+ 467 57
s 939
= 940 177
= 939 0
+ 467 1
s 943
= 944 177
spec 3 467 306
refl 944
law 947
subst 945 943 467 946 948
addS 467 1
law 950
subst 942 944 468 949 951
refl 940
law 953
subst 941 939 468 952 954
addS 467 57
law 956
subst 938 940 469 955 957
refl 936
law 959
subst 937 935 469 958 960
addS 467 278
law 962
subst 934 936 470 961 963
refl 932
law 965
subst 933 931 470 964 966
addS 467 279
law 968
subst 930 932 471 967 969
refl 928
law 971
subst 929 927 471 970 972
addS 467 312
law 974
subst 926 928 472 973 975
refl 924
law 977
subst 925 923 472 976 978
addS 467 313
law 980
subst 922 924 473 979 981
refl 920
law 983
subst 921 919 473 982 984
addS 467 314
law 986
subst 918 920 474 985 987
refl 916
law 989
subst 917 915 474 988 990
addS 467 315
law 992
subst 914 916 475 991 993
spec 770 467 771
subst 912 913 475 994 995
mp 851 911 996
mp 776 849 997
mp 613 774 998
mp 495 611 999
= 422 492
= 420 486
* 1 8
+ 1003 503
= 346 1004
= 347 0
+ 1004 0
= 348 1007
imp 1006 1008
imp 1005 1009
= 376 8
= 377 0
= 378 11
imp 1012 1013
imp 1011 1014
all 1015
* 279 240
* 1017 279
* 366 316
+ 1018 1019
* 241 312
+ 1020 1021
= 1022 8
+ 1022 20
= 1024 11
imp 213 1025
imp 1023 1026
all 1027
all 1028
spec 220 420 306
spec 1029 422 1030
spec 1016 486 1031
spec 1010 492 1032
= 346 0
+ 498 483
+ 482 1035
+ 54 1036
* 312 20
+ 488 1
+ 1038 1039
+ 1003 1040
+ 54 1041
+ 1037 1042
+ 1036 1041
= 1044 485
+ 1 1
= 1046 1
+ 522 501
+ 498 1048
* 312 113
+ 505 1
+ 1050 1051
+ 225 1052
+ 1049 1053
= 1054 503
+ 54 1049
+ 54 1053
+ 1056 1057
= 1058 515
imp 1055 1059
imp 1047 1060
+ 544 525
+ 522 1062
* 312 128
+ 529 1
+ 1064 1065
+ 488 1066
+ 1063 1067
= 1068 8
+ 54 1063
+ 54 1067
+ 1070 1071
+ 54 8
= 1072 1073
imp 1069 1074
imp 1047 1075
all 1076
= 1046 20
+ 565 547
+ 544 1079
* 312 241
+ 551 1
+ 1081 1082
+ 505 1083
+ 1080 1084
= 1085 8
+ 54 1080
+ 54 1084
+ 1087 1088
= 1089 251
imp 1086 1090
imp 1078 1091
all 1092
all 1093
* 316 240
+ 1095 569
+ 565 1096
+ 1097 113
= 1098 8
+ 54 1097
+ 1100 813
= 1101 251
imp 1099 1102
imp 1078 1103
all 1104
all 1105
all 1106
+ 583 813
= 1108 251
imp 245 1109
imp 1078 1110
all 1111
all 1112
all 1113
all 1114
spec 602 1 603
spec 1115 1036 1116
spec 1107 1041 1117
spec 1094 1 1118
spec 1077 485 1119
spec 1061 0 1120
spec 3 1 306
mp 1047 1121 1122
+ 1035 1040
= 1124 484
+ 316 1
= 1126 316
+ 1048 1052
= 1128 502
+ 618 1048
+ 54 1052
+ 1130 1131
= 1132 619
imp 1129 1133
imp 1127 1134
+ 1062 1066
= 1136 8
+ 618 1062
+ 54 1066
+ 1138 1139
+ 618 8
= 1140 1141
imp 1137 1142
imp 1127 1143
all 1144
= 1126 20
+ 1079 1083
= 1147 8
+ 618 1079
+ 54 1083
+ 1149 1150
= 1151 251
imp 1148 1152
imp 1146 1153
all 1154
all 1155
+ 1096 113
= 1157 8
+ 618 1096
+ 1159 813
= 1160 251
imp 1158 1161
imp 1146 1162
all 1163
all 1164
all 1165
+ 658 813
= 1167 251
imp 245 1168
imp 1146 1169
all 1170
all 1171
all 1172
all 1173
spec 677 1 678
spec 1174 1035 1175
spec 1166 1040 1176
spec 1156 316 1177
spec 1145 484 1178
spec 1135 8 1179
spec 3 316 306
mp 1127 1180 1181
+ 483 1039
= 1183 483
+ 316 312
= 1185 430
+ 501 1051
= 1187 501
+ 618 501
* 312 0
+ 1190 1051
+ 1189 1191
= 1192 782
imp 1188 1193
imp 1186 1194
+ 525 1065
= 1196 8
+ 618 525
+ 1190 1065
+ 1198 1199
= 1200 794
imp 1197 1201
imp 1186 1202
all 1203
= 1185 20
+ 547 1082
= 1206 8
+ 618 547
+ 1190 1082
+ 1208 1209
= 1210 251
imp 1207 1211
imp 1205 1212
all 1213
all 1214
+ 618 569
+ 1190 113
+ 1216 1217
= 1218 251
imp 811 1219
imp 1205 1220
all 1221
all 1222
all 1223
+ 658 1217
= 1225 251
imp 245 1226
imp 1205 1227
all 1228
all 1229
all 1230
all 1231
spec 677 312 678
spec 1232 483 1233
spec 1224 1039 1234
spec 1215 430 1235
spec 1204 483 1236
spec 1195 20 1237
= 1185 0
+ 316 279
s 1240
= 1241 177
= 1240 0
+ 316 278
s 1244
= 1245 177
= 1244 0
+ 316 57
s 1248
= 1249 177
= 1248 0
s 1126
= 1252 177
refl 1252
law 1254
subst 1253 1126 316 1181 1255
addS 316 1
law 1257
subst 1251 1252 322 1256 1258
refl 1249
law 1260
subst 1250 1248 322 1259 1261
addS 316 57
law 1263
subst 1247 1249 428 1262 1264
refl 1245
law 1266
subst 1246 1244 428 1265 1267
addS 316 278
law 1269
subst 1243 1245 429 1268 1270
refl 1241
law 1272
subst 1242 1240 429 1271 1273
addS 316 279
law 1275
subst 1239 1241 430 1274 1276
mp 1186 1238 1277
+ 54 1
+ 855 1279
= 1280 855
imp 1127 1281
imp 853 1282
= 1126 8
= 1280 863
imp 1284 1285
imp 853 1286
all 1287
= 1280 251
imp 1284 1289
imp 868 1290
all 1291
all 1292
spec 882 1 905
spec 1293 322 1294
spec 1288 316 1295
spec 1283 113 1296
mp 853 1297 910
mp 1127 1298 1181
mp 1184 1278 1299
mp 1125 1182 1300
mp 1045 1123 1301
= 419 1042
= 418 1037
+ 1003 1049
= 344 1305
= 345 0
+ 1305 0
= 346 1308
imp 1307 1309
imp 1306 1310
= 374 8
= 375 0
= 376 11
imp 1313 1314
imp 1312 1315
all 1316
= 1020 8
+ 1020 20
= 1319 11
imp 213 1320
imp 1318 1321
all 1322
all 1323
spec 220 418 306
spec 1324 419 1325
spec 1317 1037 1326
spec 1311 1042 1327
= 344 0
+ 466 1
+ 225 1330
+ 1003 1331
+ 54 1332
+ 488 316
+ 498 1334
+ 482 1335
+ 54 1336
+ 1333 1337
+ 1332 1336
= 1339 1036
+ 500 1
+ 488 1341
+ 225 1342
+ 505 316
+ 522 1344
+ 498 1345
+ 1343 1346
= 1347 1049
+ 54 1343
+ 54 1346
+ 1349 1350
= 1351 1056
imp 1348 1352
imp 1047 1353
+ 524 1
+ 505 1355
+ 488 1356
+ 529 316
+ 544 1358
+ 522 1359
+ 1357 1360
= 1361 8
+ 54 1357
+ 54 1360
+ 1363 1364
= 1365 1073
imp 1362 1366
imp 1047 1367
all 1368
+ 546 1
+ 529 1370
+ 505 1371
+ 551 316
+ 565 1373
+ 544 1374
+ 1372 1375
= 1376 8
+ 54 1372
+ 54 1375
+ 1378 1379
= 1380 251
imp 1377 1381
imp 1078 1382
all 1383
all 1384
+ 568 1
+ 551 1386
+ 529 1387
+ 1388 113
= 1389 8
+ 54 1388
+ 1391 813
= 1392 251
imp 1390 1393
imp 1078 1394
all 1395
all 1396
all 1397
spec 1115 1332 1116
spec 1398 1336 1399
spec 1385 1 1400
spec 1369 1036 1401
spec 1354 0 1402
mp 1047 1403 1122
+ 1331 1335
= 1405 1035
+ 1 316
= 1407 316
+ 1342 1345
= 1409 1048
+ 54 1342
+ 618 1345
+ 1411 1412
= 1413 1130
imp 1410 1414
imp 1408 1415
+ 1356 1359
= 1417 8
+ 54 1356
+ 618 1359
+ 1419 1420
= 1421 1141
imp 1418 1422
imp 1408 1423
all 1424
= 1407 20
+ 1371 1374
= 1427 8
+ 54 1371
+ 618 1374
+ 1429 1430
= 1431 251
imp 1428 1432
imp 1426 1433
all 1434
all 1435
+ 1387 113
= 1437 8
+ 54 1387
+ 618 113
+ 1439 1440
= 1441 251
imp 1438 1442
imp 1426 1443
all 1444
all 1445
all 1446
+ 583 1440
= 1448 251
imp 245 1449
imp 1426 1450
all 1451
all 1452
all 1453
all 1454
spec 602 316 603
spec 1455 1331 1456
spec 1447 1335 1457
spec 1436 316 1458
spec 1425 1035 1459
spec 1416 8 1460
spec 6 316 306
mp 1408 1461 1462
+ 1330 1334
= 1464 483
+ 1341 1344
= 1466 501
+ 54 1341
+ 618 1344
+ 1468 1469
= 1470 1189
imp 1467 1471
imp 1408 1472
+ 1355 1358
= 1474 8
+ 54 1355
+ 618 1358
+ 1476 1477
= 1478 1141
imp 1475 1479
imp 1408 1480
all 1481
+ 1370 1373
= 1483 8
+ 54 1370
+ 618 1373
+ 1485 1486
= 1487 251
imp 1484 1488
imp 1426 1489
all 1490
all 1491
+ 1386 113
= 1493 8
+ 54 1386
+ 1495 1440
= 1496 251
imp 1494 1497
imp 1426 1498
all 1499
all 1500
all 1501
spec 1455 1330 1456
spec 1502 1334 1503
spec 1492 316 1504
spec 1482 483 1505
spec 1473 20 1506
mp 1408 1507 1462
+ 854 1
+ 54 316
+ 1509 1510
= 1511 855
imp 1408 1512
imp 853 1513
= 1407 8
= 1511 863
imp 1515 1516
imp 853 1517
all 1518
= 1511 251
imp 1515 1520
imp 868 1521
all 1522
all 1523
+ 1 113
= 1525 8
+ 1509 813
= 1527 251
imp 1526 1528
imp 868 1529
all 1530
all 1531
all 1532
spec 891 1 904
spec 1533 316 1534
spec 1524 322 1535
spec 1519 316 1536
spec 1514 113 1537
mp 853 1538 910
mp 1408 1539 1462
mp 1465 1508 1540
mp 1406 1463 1541
mp 1340 1404 1542
= 417 1337
= 416 1333
+ 1003 1343
= 342 1546
= 343 0
+ 1546 0
= 344 1549
imp 1548 1550
imp 1547 1551
= 372 8
= 373 0
= 374 11
imp 1554 1555
imp 1553 1556
all 1557
= 1018 8
+ 1018 20
= 1560 11
imp 213 1561
imp 1559 1562
all 1563
all 1564
spec 220 416 306
spec 1565 417 1566
spec 1558 1333 1567
spec 1552 1337 1568
= 342 0
* 279 362
* 279 341
= 1572 0
+ 362 1
+ 225 1574
+ 1003 1575
+ 54 1576
* 279 1577
* 279 1576
= 1579 1332
* 279 1
= 1581 1
+ 341 1
+ 488 1583
+ 225 1584
* 279 1585
= 1586 1343
+ 54 1585
* 279 1588
= 1589 1349
imp 1587 1590
imp 1582 1591
+ 371 1
+ 505 1593
+ 488 1594
* 279 1595
= 1596 8
+ 54 1595
* 279 1598
= 1599 1073
imp 1597 1600
imp 1582 1601
all 1602
= 1581 20
+ 1017 1
+ 529 1605
+ 505 1606
* 279 1607
= 1608 8
+ 54 1607
* 279 1610
= 1611 251
imp 1609 1612
imp 1604 1613
all 1614
all 1615
= 362 8
* 279 813
= 1618 251
imp 1617 1619
imp 1604 1620
all 1621
all 1622
all 1623
= 341 20
* 279 267
= 1626 251
imp 1617 1627
imp 1625 1628
all 1629
all 1630
all 1631
all 1632
spec 276 279 306
spec 1633 1 1634
spec 1624 1576 1635
spec 1616 1 1636
spec 1603 1332 1637
spec 1592 0 1638
spec 52 279 306
mp 1582 1639 1640
* 279 1575
= 1642 1331
* 279 1584
= 1644 1342
+ 54 1584
* 279 1646
= 1647 1411
imp 1645 1648
imp 1582 1649
* 279 1594
= 1651 8
+ 54 1594
* 279 1653
= 1654 1073
imp 1652 1655
imp 1582 1656
all 1657
* 279 1606
= 1659 8
+ 54 1606
* 279 1661
= 1662 251
imp 1660 1663
imp 1604 1664
all 1665
all 1666
spec 1624 1575 1635
spec 1667 1 1668
spec 1658 1331 1669
spec 1650 8 1670
mp 1582 1671 1640
* 279 1574
= 1673 1330
* 279 1583
= 1675 1341
+ 54 1583
* 279 1677
= 1678 1468
imp 1676 1679
imp 1582 1680
* 279 1593
= 1682 8
+ 54 1593
* 279 1684
= 1685 1073
imp 1683 1686
imp 1582 1687
all 1688
* 279 1605
= 1690 8
+ 54 1605
* 279 1692
= 1693 251
imp 1691 1694
imp 1604 1695
all 1696
all 1697
spec 1624 1574 1635
spec 1698 1 1699
spec 1689 1330 1700
spec 1681 20 1701
mp 1582 1702 1640
* 279 279
= 1704 322
+ 333 1
* 279 1706
= 1707 1509
imp 1582 1708
imp 1705 1709
= 1581 8
= 1707 863
imp 1711 1712
imp 1705 1713
all 1714
= 1704 20
= 1707 251
imp 1711 1717
imp 1716 1718
all 1719
all 1720
+ 333 113
* 279 1722
= 1723 251
imp 1617 1724
imp 1716 1725
all 1726
all 1727
all 1728
spec 1633 279 1634
spec 1729 1 1730
spec 1721 322 1731
spec 1715 1 1732
spec 1710 113 1733
= 1704 0
* 279 278
+ 1736 279
= 1737 0
+ 314 279
= 1739 0
+ 314 278
s 1741
= 1742 177
= 1741 0
+ 314 57
s 1745
= 1746 177
= 1745 0
+ 314 1
s 1749
= 1750 177
spec 3 314 306
refl 1750
law 1753
subst 1751 1749 314 1752 1754
addS 314 1
law 1756
subst 1748 1750 315 1755 1757
refl 1746
law 1759
subst 1747 1745 315 1758 1760
addS 314 57
law 1762
subst 1744 1746 316 1761 1763
refl 1742
law 1765
subst 1743 1741 316 1764 1766
addS 314 278
law 1768
subst 1740 1742 322 1767 1769
= 279 279
= 1736 314
= 279 0
+ 314 0
= 1737 1774
imp 1773 1775
imp 1772 1776
= 1736 8
= 1737 11
imp 1773 1779
imp 1778 1780
all 1781
+ 1736 20
= 1783 11
imp 213 1784
imp 1778 1785
all 1786
all 1787
spec 220 1736 306
spec 1788 279 1789
spec 1782 314 1790
spec 1777 279 1791
= 1736 0
* 279 57
+ 1794 279
= 1795 0
+ 279 279
= 1797 0
+ 279 278
s 1799
= 1800 177
= 1799 0
+ 279 57
s 1803
= 1804 177
= 1803 0
+ 279 1
s 1807
= 1808 177
spec 3 279 306
refl 1808
law 1811
subst 1809 1807 279 1810 1812
addS 279 1
law 1814
subst 1806 1808 312 1813 1815
refl 1804
law 1817
subst 1805 1803 312 1816 1818
addS 279 57
law 1820
subst 1802 1804 313 1819 1821
refl 1800
law 1823
subst 1801 1799 313 1822 1824
addS 279 278
law 1826
subst 1798 1800 314 1825 1827
= 1794 279
+ 279 0
= 1795 1830
imp 1773 1831
imp 1829 1832
= 1794 8
= 1795 11
imp 1773 1835
imp 1834 1836
all 1837
+ 1794 20
= 1839 11
imp 213 1840
imp 1834 1841
all 1842
all 1843
spec 220 1794 306
spec 1844 279 1845
spec 1838 279 1846
spec 1833 279 1847
spec 59 279 306
mp 1829 1848 1849
refl 279
law 1851
mp 1771 1850 1852
subst 1796 1797 314 1828 1853
mulS 279 57
law 1855
subst 1793 1795 314 1854 1856
mp 1772 1792 1857
mp 1771 1858 1852
subst 1738 1739 322 1770 1859
mulS 279 278
law 1861
subst 1735 1737 322 1860 1862
mp 1705 1734 1863
mp 1582 1864 1640
mp 1674 1703 1865
mp 1643 1672 1866
mp 1580 1641 1867
= 362 1577
= 341 0
= 1572 333
imp 1870 1871
imp 1771 1872
= 279 8
= 371 0
* 279 371
= 1876 65
imp 1875 1877
imp 1874 1878
all 1879
= 319 65
imp 213 1881
imp 1874 1882
all 1883
all 1884
spec 238 279 306
spec 1885 362 1886
spec 1880 279 1887
spec 1873 1577 1888
mp 1771 1889 1852
* 57 113
+ 1891 1
+ 225 1892
+ 1003 1893
+ 54 1894
* 279 1895
* 279 1894
= 1897 1576
* 57 128
+ 1899 1
+ 488 1900
+ 225 1901
* 279 1902
= 1903 1585
+ 54 1902
* 279 1905
= 1906 1588
imp 1904 1907
imp 1582 1908
* 57 241
+ 1910 1
+ 505 1911
+ 488 1912
* 279 1913
= 1914 8
+ 54 1913
* 279 1916
= 1917 1073
imp 1915 1918
imp 1582 1919
all 1920
* 57 240
+ 1922 1
+ 529 1923
+ 505 1924
* 279 1925
= 1926 8
+ 54 1925
* 279 1928
= 1929 251
imp 1927 1930
imp 1604 1931
all 1932
all 1933
spec 1624 1894 1635
spec 1934 1 1935
spec 1921 1576 1936
spec 1909 0 1937
mp 1582 1938 1640
* 279 1893
= 1940 1575
* 279 1901
= 1942 1584
+ 54 1901
* 279 1944
= 1945 1646
imp 1943 1946
imp 1582 1947
* 279 1912
= 1949 8
+ 54 1912
* 279 1951
= 1952 1073
imp 1950 1953
imp 1582 1954
all 1955
* 279 1924
= 1957 8
+ 54 1924
* 279 1959
= 1960 251
imp 1958 1961
imp 1604 1962
all 1963
all 1964
spec 1624 1893 1635
spec 1965 1 1966
spec 1956 1575 1967
spec 1948 8 1968
mp 1582 1969 1640
* 279 1892
= 1971 1574
* 279 1900
= 1973 1583
+ 54 1900
* 279 1975
= 1976 1677
imp 1974 1977
imp 1582 1978
* 279 1911
= 1980 8
+ 54 1911
* 279 1982
= 1983 1073
imp 1981 1984
imp 1582 1985
all 1986
* 279 1923
= 1988 8
+ 54 1923
* 279 1990
= 1991 251
imp 1989 1992
imp 1604 1993
all 1994
all 1995
spec 1624 1892 1635
spec 1996 1 1997
spec 1987 1574 1998
spec 1979 20 1999
mp 1582 2000 1640
+ 61 1
* 279 2002
= 2003 1706
imp 1582 2004
imp 1829 2005
+ 333 8
= 2003 2007
imp 1711 2008
imp 1829 2009
all 2010
= 1794 20
= 2003 251
imp 1711 2013
imp 2012 2014
all 2015
all 2016
+ 61 113
* 279 2018
= 2019 251
imp 1617 2020
imp 2012 2021
all 2022
all 2023
all 2024
spec 1633 57 1634
spec 2025 1 2026
spec 2017 279 2027
spec 2011 1 2028
spec 2006 113 2029
mp 1829 2030 1849
mp 1582 2031 1640
mp 1972 2001 2032
mp 1941 1970 2033
mp 1898 1939 2034
= 113 1895
= 128 0
= 341 333
imp 2037 2038
imp 1771 2039
= 241 0
= 371 65
imp 2041 2042
imp 1874 2043
all 2044
spec 1885 113 1886
spec 2045 279 2046
spec 2040 1895 2047
mp 1771 2048 1852
+ 1003 1902
= 0 2050
= 2050 0
spec 6 113 306
+ 1 1894
+ 1 1902
= 2055 5
= 1902 0
+ 1 1893
+ 1 1901
= 2059 5
= 1901 0
+ 1 1892
+ 1 1900
= 2063 5
= 1900 0
+ 113 1
add0 113
law 2067
= 1900 2
spec 62 113 306
refl 1892
law 2071
subst 2069 1891 113 2070 2072
subst 2065 2066 113 2068 2073
refl 2062
law 2075
subst 2064 1892 113 2074 2076
+ 0 1900
= 1901 2078
spec 55 20 306
refl 1893
law 2081
subst 2079 225 1 2080 2082
subst 2061 2062 1525 2077 2083
subst 2061 1525 113 2053 2084
refl 2058
law 2086
subst 2060 1893 113 2085 2087
+ 0 1901
= 1902 2089
spec 55 8 306
refl 1894
law 2092
subst 2090 1003 1 2091 2093
subst 2057 2058 1525 2088 2094
subst 2057 1525 113 2053 2095
refl 2054
law 2097
subst 2056 1894 113 2096 2098
+ 0 1902
= 2050 2100
spec 55 0 306
refl 1895
law 2103
subst 2101 54 1 2102 2104
subst 2052 2054 1525 2099 2105
subst 2052 1525 113 2053 2106
subst 2051 1895 113 2107 2104
mp 2036 2049 2108
subst 1870 1896 1577 2035 2109
mp 1869 1890 2110
subst 1573 1578 1333 1868 2111
* 341 0
* 0 341
= 2113 2114
spec 72 362 306
spec 2115 279 2116
subst 1570 1571 1333 2112 2117
mp 1545 1569 2118
* 316 280
* 316 290
= 2121 0
* 57 8
* 57 20
+ 488 57
+ 2124 2125
+ 2123 2126
+ 54 2127
* 316 2128
* 316 2127
= 2130 1336
* 316 1
= 2132 1
+ 505 57
+ 1891 2134
+ 2124 2135
* 316 2136
= 2137 1346
+ 54 2136
* 316 2139
= 2140 1350
imp 2138 2141
imp 2133 2142
+ 529 57
+ 1899 2144
+ 1891 2145
* 316 2146
= 2147 8
+ 54 2146
* 316 2149
= 2150 1073
imp 2148 2151
imp 2133 2152
all 2153
= 2132 20
+ 551 57
+ 1910 2156
+ 1899 2157
* 316 2158
= 2159 8
+ 54 2158
* 316 2161
= 2162 251
imp 2160 2163
imp 2155 2164
all 2165
all 2166
= 522 8
* 316 813
= 2169 251
imp 2168 2170
imp 2155 2171
all 2172
all 2173
all 2174
= 544 20
* 316 267
= 2177 251
imp 2168 2178
imp 2176 2179
all 2180
all 2181
all 2182
all 2183
spec 276 316 306
spec 2184 1 2185
spec 2175 2127 2186
spec 2167 1 2187
spec 2154 1336 2188
spec 2143 0 2189
spec 52 316 306
mp 2133 2190 2191
* 316 2126
= 2193 1335
* 316 57
= 2195 316
* 316 2135
= 2197 1345
+ 61 2135
* 316 2199
= 2200 1412
imp 2198 2201
imp 2196 2202
* 316 2145
= 2204 8
+ 61 2145
* 316 2206
= 2207 1141
imp 2205 2208
imp 2196 2209
all 2210
= 2195 20
* 316 2157
= 2213 8
+ 61 2157
* 316 2215
= 2216 251
imp 2214 2217
imp 2212 2218
all 2219
all 2220
* 316 2018
= 2222 251
imp 2168 2223
imp 2212 2224
all 2225
all 2226
all 2227
spec 2184 57 2185
spec 2228 2126 2229
spec 2221 316 2230
spec 2211 1335 2231
spec 2203 8 2232
spec 59 316 306
mp 2196 2233 2234
* 316 2125
= 2236 1334
* 316 2134
= 2238 1344
+ 61 2134
* 316 2240
= 2241 1469
imp 2239 2242
imp 2196 2243
* 316 2144
= 2245 8
+ 61 2144
* 316 2247
= 2248 1141
imp 2246 2249
imp 2196 2250
all 2251
* 316 2156
= 2253 8
+ 61 2156
* 316 2255
= 2256 251
imp 2254 2257
imp 2212 2258
all 2259
all 2260
spec 2228 2125 2229
spec 2261 316 2262
spec 2252 1334 2263
spec 2244 20 2264
mp 2196 2265 2234
+ 54 57
* 316 2267
= 2268 1510
imp 2196 2269
imp 2133 2270
= 2195 8
= 2268 1073
imp 2272 2273
imp 2133 2274
all 2275
= 2268 251
imp 2272 2277
imp 2155 2278
all 2279
all 2280
spec 2175 57 2186
spec 2281 1 2282
spec 2276 316 2283
spec 2271 113 2284
mp 2133 2285 2191
mp 2196 2286 2234
mp 2237 2266 2287
mp 2194 2235 2288
mp 2131 2192 2289
= 280 2128
= 316 316
= 290 0
= 2121 618
imp 2293 2294
imp 2292 2295
= 316 8
= 284 0
* 316 284
= 2299 65
imp 2298 2300
imp 2297 2301
all 2302
= 498 65
imp 213 2304
imp 2297 2305
all 2306
all 2307
spec 238 316 306
spec 2308 280 2309
spec 2303 316 2310
spec 2296 2128 2311
refl 316
law 2313
mp 2292 2312 2314
+ 2124 1039
+ 2123 2316
+ 54 2317
+ 225 2125
+ 1003 2319
+ 54 2320
+ 2318 2321
+ 2317 2320
= 2323 2127
+ 1891 1051
+ 2124 2325
+ 488 2134
+ 225 2327
+ 2326 2328
= 2329 2136
+ 54 2326
+ 54 2328
+ 2331 2332
= 2333 2139
imp 2330 2334
imp 1047 2335
+ 1899 1065
+ 1891 2337
+ 505 2144
+ 488 2339
+ 2338 2340
= 2341 8
+ 54 2338
+ 54 2340
+ 2343 2344
= 2345 1073
imp 2342 2346
imp 1047 2347
all 2348
+ 1910 1082
+ 1899 2350
+ 529 2156
+ 505 2352
+ 2351 2353
= 2354 8
+ 54 2351
+ 54 2353
+ 2356 2357
= 2358 251
imp 2355 2359
imp 1078 2360
all 2361
all 2362
* 1 567
+ 2364 1
+ 1922 2365
+ 1910 2366
+ 2367 113
= 2368 8
+ 54 2367
+ 2370 813
= 2371 251
imp 2369 2372
imp 1078 2373
all 2374
all 2375
all 2376
spec 1115 2317 1116
spec 2377 2320 2378
spec 2363 1 2379
spec 2349 2127 2380
spec 2336 0 2381
mp 1047 2382 1122
+ 2316 2319
= 2384 2126
+ 57 1
= 2386 57
+ 2325 2327
= 2388 2135
+ 61 2325
+ 54 2327
+ 2390 2391
= 2392 2199
imp 2389 2393
imp 2387 2394
+ 2337 2339
= 2396 8
+ 61 2337
+ 54 2339
+ 2398 2399
+ 61 8
= 2400 2401
imp 2397 2402
imp 2387 2403
all 2404
= 2386 20
+ 2350 2352
= 2407 8
+ 61 2350
+ 54 2352
+ 2409 2410
= 2411 251
imp 2408 2412
imp 2406 2413
all 2414
all 2415
+ 2366 113
= 2417 8
+ 61 2366
+ 2419 813
= 2420 251
imp 2418 2421
imp 2406 2422
all 2423
all 2424
all 2425
+ 61 128
+ 2427 813
= 2428 251
imp 245 2429
imp 2406 2430
all 2431
all 2432
all 2433
all 2434
+ 57 241
= 2436 20
+ 2427 249
= 2438 251
imp 245 2439
imp 2437 2440
all 2441
all 2442
all 2443
all 2444
all 2445
spec 260 57 306
spec 2446 1 2447
spec 2435 2316 2448
spec 2426 2319 2449
spec 2416 57 2450
spec 2405 2126 2451
spec 2395 8 2452
spec 3 57 306
mp 2387 2453 2454
+ 1039 2125
= 2456 2125
+ 1051 2134
= 2458 2134
+ 61 1051
+ 54 2134
+ 2460 2461
= 2462 2240
imp 2459 2463
imp 2387 2464
+ 1065 2144
= 2466 8
+ 61 1065
+ 54 2144
+ 2468 2469
= 2470 2401
imp 2467 2471
imp 2387 2472
all 2473
+ 1082 2156
= 2475 8
+ 61 1082
+ 54 2156
+ 2477 2478
= 2479 251
imp 2476 2480
imp 2406 2481
all 2482
all 2483
+ 2365 113
= 2485 8
+ 61 2365
+ 2487 813
= 2488 251
imp 2486 2489
imp 2406 2490
all 2491
all 2492
all 2493
spec 2435 1039 2448
spec 2494 2125 2495
spec 2484 57 2496
spec 2474 2125 2497
spec 2465 20 2498
mp 2387 2499 2454
+ 1 57
= 2501 57
+ 1279 2267
= 2503 2267
imp 2502 2504
imp 1047 2505
= 2501 8
= 2503 1073
imp 2507 2508
imp 1047 2509
all 2510
= 2503 251
imp 2507 2512
imp 1078 2513
all 2514
all 2515
+ 1279 813
= 2517 251
imp 1526 2518
imp 1078 2519
all 2520
all 2521
all 2522
spec 1115 1 1116
spec 2523 57 2524
spec 2516 1 2525
spec 2511 57 2526
spec 2506 113 2527
mp 1047 2528 1122
spec 6 57 306
mp 2502 2529 2530
mp 2457 2500 2531
mp 2385 2455 2532
mp 2324 2383 2533
= 57 2321
= 21 2318
+ 1003 2326
= 214 2537
= 57 0
+ 2537 0
= 290 2540
imp 2539 2541
imp 2538 2542
= 284 11
imp 2539 2544
imp 245 2545
all 2546
= 365 8
+ 365 20
= 2549 11
imp 213 2550
imp 2548 2551
all 2552
all 2553
spec 220 21 306
spec 2554 57 2555
spec 2547 2318 2556
spec 2543 2321 2557
= 214 0
+ 1003 2316
+ 54 2560
+ 225 1039
+ 2123 2562
+ 54 2563
+ 2561 2564
+ 2560 2563
= 2566 2317
+ 225 2325
+ 488 1051
+ 2124 2569
+ 2568 2570
= 2571 2326
+ 54 2568
+ 54 2570
+ 2573 2574
= 2575 2331
imp 2572 2576
imp 1047 2577
+ 488 2337
+ 505 1065
+ 1891 2580
+ 2579 2581
= 2582 8
+ 54 2579
+ 54 2581
+ 2584 2585
= 2586 1073
imp 2583 2587
imp 1047 2588
all 2589
+ 505 2350
+ 529 1082
+ 1899 2592
+ 2591 2593
= 2594 8
+ 54 2591
+ 54 2593
+ 2596 2597
= 2598 251
imp 2595 2599
imp 1078 2600
all 2601
all 2602
+ 529 2366
+ 2604 113
= 2605 8
+ 54 2604
+ 2607 813
= 2608 251
imp 2606 2609
imp 1078 2610
all 2611
all 2612
all 2613
spec 1115 2560 1116
spec 2614 2563 2615
spec 2603 1 2616
spec 2590 2317 2617
spec 2578 0 2618
mp 1047 2619 1122
+ 2316 2562
= 2621 2316
+ 2325 2569
= 2623 2325
+ 54 2325
+ 61 2569
+ 2625 2626
= 2627 2390
imp 2624 2628
imp 2502 2629
+ 2337 2580
= 2631 8
+ 54 2337
+ 61 2580
+ 2633 2634
= 2635 2401
imp 2632 2636
imp 2502 2637
all 2638
= 2501 20
+ 2350 2592
= 2641 8
+ 54 2350
+ 61 2592
+ 2643 2644
= 2645 251
imp 2642 2646
imp 2640 2647
all 2648
all 2649
+ 54 2366
+ 2651 2018
= 2652 251
imp 2418 2653
imp 2640 2654
all 2655
all 2656
all 2657
+ 583 2018
= 2659 251
imp 245 2660
imp 2640 2661
all 2662
all 2663
all 2664
all 2665
spec 602 57 603
spec 2666 2316 2667
spec 2658 2562 2668
spec 2650 57 2669
spec 2639 2316 2670
spec 2630 8 2671
mp 2502 2672 2530
+ 1039 1039
= 2674 1039
+ 1051 1051
= 2676 1051
+ 54 1051
+ 2460 2678
= 2679 2460
imp 2677 2680
imp 2387 2681
+ 1065 1065
= 2683 8
+ 54 1065
+ 2468 2685
= 2686 2401
imp 2684 2687
imp 2387 2688
all 2689
+ 1082 1082
= 2691 8
+ 54 1082
+ 2477 2693
= 2694 251
imp 2692 2695
imp 2406 2696
all 2697
all 2698
spec 2494 1039 2495
spec 2699 57 2700
spec 2690 1039 2701
spec 2682 20 2702
mp 2387 2703 2454
+ 1279 1279
= 2705 1279
imp 1047 2706
imp 1047 2707
= 1046 8
= 2705 1073
imp 2709 2710
imp 1047 2711
all 2712
= 2705 251
imp 2709 2714
imp 1078 2715
all 2716
all 2717
spec 2523 1 2524
spec 2718 1 2719
spec 2713 1 2720
spec 2708 113 2721
mp 1047 2722 1122
mp 1047 2723 1122
mp 2675 2704 2724
mp 2622 2673 2725
mp 2567 2620 2726
= 8 2564
= 20 2561
+ 1003 2568
= 113 2730
+ 2730 0
= 214 2732
imp 213 2733
imp 2731 2734
= 128 8
= 113 0
= 244 11
imp 2737 2738
imp 2736 2739
all 2740
= 241 8
+ 241 20
= 2743 11
imp 213 2744
imp 2742 2745
all 2746
all 2747
spec 220 20 306
spec 2748 8 2749
spec 2741 2561 2750
spec 2735 2564 2751
= 0 2730
= 2730 0
+ 1 20
spec 6 20 306
+ 1 2560
+ 1 2568
= 2758 5
= 2568 0
+ 1 2316
+ 1 2325
= 2762 5
= 2325 0
+ 20 1
add0 20
law 2766
+ 20 1039
+ 113 1051
= 2769 114
= 1051 0
add0 1
law 2772
= 1051 2
spec 55 113 306
refl 1039
law 2776
subst 2774 488 1 2775 2777
subst 2771 1046 1 2773 2778
refl 2768
law 2780
subst 2770 1039 1 2779 2781
+ 0 1051
= 2325 2783
spec 62 20 306
refl 2316
law 2786
subst 2784 2124 20 2785 2787
subst 2764 2768 2765 2782 2788
subst 2764 2765 20 2767 2789
refl 2761
law 2791
subst 2763 2316 20 2790 2792
+ 0 2325
= 2568 2794
refl 2560
law 2796
subst 2795 1003 1 2091 2797
subst 2760 2761 2755 2793 2798
subst 2760 2755 20 2756 2799
refl 2757
law 2801
subst 2759 2560 20 2800 2802
+ 0 2568
= 2730 2804
refl 2561
law 2806
subst 2805 54 1 2102 2807
subst 2754 2757 2755 2803 2808
subst 2754 2755 20 2756 2809
subst 2753 2561 20 2810 2807
mp 2729 2752 2811
+ 1003 2570
= 0 2813
= 2813 0
+ 1 8
spec 6 8 306
+ 1 2563
+ 1 2570
= 2819 5
= 2570 0
+ 8 1
add0 8
law 2823
+ 8 2562
+ 20 2569
= 2826 28
= 2569 0
+ 1 1039
+ 1 1051
= 2830 5
refl 2829
law 2832
subst 2831 1039 1 2779 2833
= 2569 2783
refl 2562
law 2836
subst 2835 225 1 2080 2837
subst 2828 2829 1046 2834 2838
subst 2828 1046 1 2773 2839
refl 2825
law 2841
subst 2827 2562 1 2840 2842
+ 0 2569
= 2570 2844
spec 62 8 306
refl 2563
law 2847
subst 2845 2123 8 2846 2848
subst 2821 2825 2822 2843 2849
subst 2821 2822 8 2824 2850
refl 2818
law 2852
subst 2820 2563 8 2851 2853
+ 0 2570
= 2813 2855
refl 2564
law 2857
subst 2856 54 1 2102 2858
subst 2815 2818 2816 2854 2859
subst 2815 2816 8 2817 2860
subst 2814 2564 8 2861 2858
mp 2728 2812 2862
subst 2559 2565 2318 2727 2863
mp 2536 2558 2864
= 57 2320
+ 1003 0
= 57 2867
imp 2539 2868
spec 230 0 306
spec 229 57 2870
spec 2869 2320 2871
= 57 2319
= 57 226
imp 2539 2874
+ 488 0
= 8 2876
imp 105 2877
all 2878
spec 230 8 306
spec 2879 57 2880
spec 2875 2319 2881
= 57 2125
= 57 2876
imp 2539 2884
+ 505 0
= 8 2886
imp 105 2887
all 2888
spec 230 20 306
spec 2889 57 2890
spec 2885 2125 2891
= 57 57
= 57 2886
imp 2539 2894
+ 529 0
= 8 2896
imp 105 2897
all 2898
spec 230 113 306
spec 2899 57 2900
spec 2895 57 2901
refl 57
law 2903
mp 2893 2902 2904
mp 2883 2892 2905
mp 2873 2882 2906
mp 2866 2872 2907
mp 2535 2865 2908
subst 2293 2322 2128 2534 2909
mp 2291 2315 2910
subst 2122 2129 1337 2290 2911
* 290 0
* 0 290
= 2913 2914
spec 72 280 306
spec 2915 316 2916
subst 1548 2120 1337 2912 2917
mp 1544 2119 2918
subst 1329 1338 1037 1543 2919
mp 1304 1328 2920
= 1050 0
* 312 2561
* 312 2560
= 2924 1041
* 312 1
= 2926 1
* 312 2568
= 2928 1053
* 312 2573
= 2930 1057
imp 2929 2931
imp 2927 2932
* 312 2579
= 2934 8
* 312 2584
= 2936 1073
imp 2935 2937
imp 2927 2938
all 2939
= 2926 20
* 312 2591
= 2942 8
* 312 2596
= 2944 251
imp 2943 2945
imp 2941 2946
all 2947
all 2948
= 1050 8
* 312 813
= 2951 251
imp 2950 2952
imp 2941 2953
all 2954
all 2955
all 2956
= 1064 20
* 312 267
= 2959 251
imp 2950 2960
imp 2958 2961
all 2962
all 2963
all 2964
all 2965
spec 276 312 306
spec 2966 1 2967
spec 2957 2560 2968
spec 2949 1 2969
spec 2940 1041 2970
spec 2933 0 2971
spec 52 312 306
mp 2927 2972 2973
* 312 2316
= 2975 1040
* 312 2325
= 2977 1052
* 312 2625
= 2979 1131
imp 2978 2980
imp 2927 2981
* 312 2337
= 2983 8
* 312 2633
= 2985 1073
imp 2984 2986
imp 2927 2987
all 2988
* 312 2350
= 2990 8
* 312 2643
= 2992 251
imp 2991 2993
imp 2941 2994
all 2995
all 2996
spec 2957 2316 2968
spec 2997 1 2998
spec 2989 1040 2999
spec 2982 8 3000
mp 2927 3001 2973
* 312 1039
= 3003 1039
* 312 57
= 3005 312
* 312 1051
= 3007 1051
* 312 2460
= 3009 1191
imp 3008 3010
imp 3006 3011
* 312 1065
= 3013 8
* 312 2468
+ 1190 8
= 3015 3016
imp 3014 3017
imp 3006 3018
all 3019
= 3005 20
* 312 1082
= 3022 8
* 312 2477
= 3024 251
imp 3023 3025
imp 3021 3026
all 3027
all 3028
* 312 2018
= 3030 251
imp 2950 3031
imp 3021 3032
all 3033
all 3034
all 3035
spec 2966 57 2967
spec 3036 1039 3037
spec 3029 312 3038
spec 3020 1039 3039
spec 3012 20 3040
spec 59 312 306
mp 3006 3041 3042
* 312 1279
= 3044 1279
imp 2927 3045
imp 2927 3046
= 2926 8
= 3044 1073
imp 3048 3049
imp 2927 3050
all 3051
= 3044 251
imp 3048 3053
imp 2941 3054
all 3055
all 3056
spec 2957 1 2968
spec 3057 1 3058
spec 3052 1 3059
spec 3047 113 3060
mp 2927 3061 2973
mp 2927 3062 2973
mp 3004 3043 3063
mp 2976 3002 3064
mp 2925 2974 3065
= 312 312
= 1050 1190
imp 2737 3068
imp 3067 3069
= 312 8
= 1064 65
imp 2037 3072
imp 3071 3073
all 3074
= 1038 65
imp 213 3076
imp 3071 3077
all 3078
all 3079
spec 238 312 306
spec 3080 20 3081
spec 3075 312 3082
spec 3070 2561 3083
refl 312
law 3085
mp 3067 3084 3086
mp 2729 3087 2811
subst 2922 2923 1042 3066 3088
* 113 0
* 0 113
= 3090 3091
spec 72 20 306
spec 3092 312 3093
subst 1307 1038 1042 3089 3094
mp 1303 2921 3095
subst 1034 1043 486 1302 3096
mp 1002 1033 3097
* 322 421
* 322 282
= 3100 0
+ 488 312
+ 225 3102
+ 311 3103
+ 333 3104
* 322 3105
* 322 3104
= 3107 491
* 322 279
= 3109 445
+ 505 312
+ 488 3111
+ 319 3112
* 322 3113
= 3114 508
+ 333 3113
* 322 3116
= 3117 516
imp 3115 3118
imp 3110 3119
+ 529 312
+ 505 3121
+ 362 3122
* 322 3123
= 3124 8
+ 333 3123
* 322 3126
= 3127 538
imp 3125 3128
imp 3110 3129
all 3130
= 3109 20
+ 551 312
+ 529 3133
+ 341 3134
* 322 3135
= 3136 8
+ 333 3135
* 322 3138
= 3139 251
imp 3137 3140
imp 3132 3141
all 3142
all 3143
= 466 8
* 322 1722
= 3146 251
imp 3145 3147
imp 3132 3148
all 3149
all 3150
all 3151
= 500 20
* 322 267
= 3154 251
imp 3145 3155
imp 3153 3156
all 3157
all 3158
all 3159
all 3160
spec 276 322 306
spec 3161 279 3162
spec 3152 3104 3163
spec 3144 445 3164
spec 3131 491 3165
spec 3120 0 3166
= 3109 0
* 322 278
+ 3169 322
= 3170 0
+ 436 322
= 3172 0
+ 436 316
s 3174
= 3175 177
= 3174 0
+ 436 315
s 3178
= 3179 177
= 3178 0
+ 436 314
s 3182
= 3183 177
= 3182 0
+ 436 313
s 3186
= 3187 177
= 3186 0
+ 436 312
s 3190
= 3191 177
= 3190 0
+ 436 279
s 3194
= 3195 177
= 3194 0
+ 436 278
s 3198
= 3199 177
= 3198 0
+ 436 57
s 3202
= 3203 177
= 3202 0
+ 436 1
s 3206
= 3207 177
spec 3 436 306
refl 3207
law 3210
subst 3208 3206 436 3209 3211
addS 436 1
law 3213
subst 3205 3207 437 3212 3214
refl 3203
law 3216
subst 3204 3202 437 3215 3217
addS 436 57
law 3219
subst 3201 3203 438 3218 3220
refl 3199
law 3222
subst 3200 3198 438 3221 3223
addS 436 278
law 3225
subst 3197 3199 439 3224 3226
refl 3195
law 3228
subst 3196 3194 439 3227 3229
addS 436 279
law 3231
subst 3193 3195 440 3230 3232
refl 3191
law 3234
subst 3192 3190 440 3233 3235
addS 436 312
law 3237
subst 3189 3191 441 3236 3238
refl 3187
law 3240
subst 3188 3186 441 3239 3241
addS 436 313
law 3243
subst 3185 3187 442 3242 3244
refl 3183
law 3246
subst 3184 3182 442 3245 3247
addS 436 314
law 3249
subst 3181 3183 443 3248 3250
refl 3179
law 3252
subst 3180 3178 443 3251 3253
addS 436 315
law 3255
subst 3177 3179 444 3254 3256
refl 3175
law 3258
subst 3176 3174 444 3257 3259
addS 436 316
law 3261
subst 3173 3175 445 3260 3262
= 322 322
= 3169 436
= 322 0
+ 436 0
= 3170 3267
imp 3266 3268
imp 3265 3269
= 3169 8
= 3170 11
imp 3266 3272
imp 3271 3273
all 3274
+ 3169 20
= 3276 11
imp 213 3277
imp 3271 3278
all 3279
all 3280
spec 220 3169 306
spec 3281 322 3282
spec 3275 436 3283
spec 3270 322 3284
= 3169 0
* 322 57
+ 3287 322
= 3288 0
+ 322 322
= 3290 0
+ 322 316
s 3292
= 3293 177
= 3292 0
+ 322 315
s 3296
= 3297 177
= 3296 0
+ 322 314
s 3300
= 3301 177
= 3300 0
+ 322 313
s 3304
= 3305 177
= 3304 0
+ 322 312
s 3308
= 3309 177
= 3308 0
+ 322 279
s 3312
= 3313 177
= 3312 0
+ 322 278
s 3316
= 3317 177
= 3316 0
+ 322 57
s 3320
= 3321 177
= 3320 0
s 852
= 3324 177
refl 3324
law 3326
subst 3325 852 322 910 3327
addS 322 1
law 3329
subst 3323 3324 428 3328 3330
refl 3321
law 3332
subst 3322 3320 428 3331 3333
addS 322 57
law 3335
subst 3319 3321 429 3334 3336
refl 3317
law 3338
subst 3318 3316 429 3337 3339
addS 322 278
law 3341
subst 3315 3317 430 3340 3342
refl 3313
law 3344
subst 3314 3312 430 3343 3345
addS 322 279
law 3347
subst 3311 3313 431 3346 3348
refl 3309
law 3350
subst 3310 3308 431 3349 3351
addS 322 312
law 3353
subst 3307 3309 432 3352 3354
refl 3305
law 3356
subst 3306 3304 432 3355 3357
addS 322 313
law 3359
subst 3303 3305 433 3358 3360
refl 3301
law 3362
subst 3302 3300 433 3361 3363
addS 322 314
law 3365
subst 3299 3301 434 3364 3366
refl 3297
law 3368
subst 3298 3296 434 3367 3369
addS 322 315
law 3371
subst 3295 3297 435 3370 3372
refl 3293
law 3374
subst 3294 3292 435 3373 3375
addS 322 316
law 3377
subst 3291 3293 436 3376 3378
= 3287 322
+ 322 0
= 3288 3381
imp 3266 3382
imp 3380 3383
= 3287 8
= 3288 11
imp 3266 3386
imp 3385 3387
all 3388
+ 3287 20
= 3390 11
imp 213 3391
imp 3385 3392
all 3393
all 3394
spec 220 3287 306
spec 3395 322 3396
spec 3389 322 3397
spec 3384 322 3398
spec 59 322 306
mp 3380 3399 3400
refl 322
law 3402
mp 3264 3401 3403
subst 3289 3290 436 3379 3404
mulS 322 57
law 3406
subst 3286 3288 436 3405 3407
mp 3265 3285 3408
mp 3264 3409 3403
subst 3171 3172 445 3263 3410
mulS 322 278
law 3412
subst 3168 3170 445 3411 3413
mp 3110 3167 3414
* 322 3103
= 3416 490
* 322 3112
= 3418 507
+ 333 3112
* 322 3420
= 3421 620
imp 3419 3422
imp 3110 3423
* 322 3122
= 3425 8
+ 333 3122
* 322 3427
= 3428 538
imp 3426 3429
imp 3110 3430
all 3431
* 322 3134
= 3433 8
+ 333 3134
* 322 3435
= 3436 251
imp 3434 3437
imp 3132 3438
all 3439
all 3440
spec 3152 3103 3163
spec 3441 445 3442
spec 3432 490 3443
spec 3424 8 3444
mp 3110 3445 3414
* 322 3102
= 3447 489
* 322 1
= 3449 1
* 322 3111
= 3451 506
+ 54 3111
* 322 3453
= 3454 783
imp 3452 3455
imp 3450 3456
* 322 3121
= 3458 8
+ 54 3121
* 322 3460
= 3461 1073
imp 3459 3462
imp 3450 3463
all 3464
= 3449 20
* 322 3133
= 3467 8
+ 54 3133
* 322 3469
= 3470 251
imp 3468 3471
imp 3466 3472
all 3473
all 3474
* 322 813
= 3476 251
imp 3145 3477
imp 3466 3478
all 3479
all 3480
all 3481
spec 3161 1 3162
spec 3482 3102 3483
spec 3475 1 3484
spec 3465 489 3485
spec 3457 20 3486
spec 52 322 306
mp 3450 3487 3488
* 322 312
= 3490 467
+ 54 312
* 322 3492
= 3493 856
imp 3491 3494
imp 3450 3495
= 3490 8
= 3493 1073
imp 3497 3498
imp 3450 3499
all 3500
= 3493 251
imp 3497 3502
imp 3466 3503
all 3504
all 3505
spec 3482 312 3483
spec 3506 1 3507
spec 3501 467 3508
spec 3496 113 3509
mp 3450 3510 3488
= 3490 0
+ 3109 322
= 3513 0
+ 445 322
= 3515 0
s 686
= 3517 177
refl 3517
law 3519
subst 3518 686 463 767 3520
addS 445 316
law 3522
subst 3516 3517 467 3521 3523
+ 445 0
= 3513 3525
imp 3266 3526
imp 3110 3527
= 3109 8
= 3513 11
imp 3266 3530
imp 3529 3531
all 3532
+ 3109 20
= 3534 11
imp 213 3535
imp 3529 3536
all 3537
all 3538
spec 220 3109 306
spec 3539 322 3540
spec 3533 445 3541
spec 3528 322 3542
mp 3110 3543 3414
mp 3264 3544 3403
subst 3514 3515 467 3524 3545
mulS 322 279
law 3547
subst 3512 3513 467 3546 3548
mp 3491 3511 3549
mp 3448 3489 3550
mp 3417 3446 3551
mp 3108 3415 3552
= 421 3105
= 282 0
= 3100 854
imp 3555 3556
imp 3264 3557
= 322 8
= 292 0
* 322 292
= 3561 65
imp 3560 3562
imp 3559 3563
all 3564
* 322 20
= 3566 65
imp 213 3567
imp 3559 3568
all 3569
all 3570
spec 238 322 306
spec 3571 421 3572
spec 3565 322 3573
spec 3558 3105 3574
mp 3264 3575 3403
+ 57 305
+ 57 281
= 3578 0
+ 488 279
+ 225 3580
+ 311 3581
+ 333 3582
+ 2321 3583
+ 2320 3582
= 3585 3104
+ 1 279
= 3587 279
+ 505 279
+ 488 3589
+ 319 3590
+ 2328 3591
= 3592 3113
+ 333 3591
+ 2332 3594
= 3595 3116
imp 3593 3596
imp 3588 3597
+ 529 279
+ 505 3599
+ 362 3600
+ 2340 3601
= 3602 8
+ 333 3601
+ 2344 3604
= 3605 2007
imp 3603 3606
imp 3588 3607
all 3608
= 3587 20
+ 551 279
+ 529 3611
+ 341 3612
+ 2353 3613
= 3614 8
+ 333 3613
+ 2357 3616
= 3617 251
imp 3615 3618
imp 3610 3619
all 3620
all 3621
+ 2364 57
+ 551 3623
+ 529 3624
+ 3625 113
= 3626 8
+ 54 3625
+ 3628 1722
= 3629 251
imp 3627 3630
imp 3610 3631
all 3632
all 3633
all 3634
+ 583 1722
= 3636 251
imp 245 3637
imp 3610 3638
all 3639
all 3640
all 3641
all 3642
spec 602 279 603
spec 3643 2320 3644
spec 3635 3582 3645
spec 3622 279 3646
spec 3609 3104 3647
spec 3598 0 3648
spec 6 279 306
mp 3588 3649 3650
+ 2319 3581
= 3652 3103
+ 2327 3590
= 3654 3112
+ 333 3590
+ 2391 3656
= 3657 3420
imp 3655 3658
imp 3588 3659
+ 2339 3600
= 3661 8
+ 333 3600
+ 2399 3663
= 3664 2007
imp 3662 3665
imp 3588 3666
all 3667
+ 2352 3612
= 3669 8
+ 333 3612
+ 2410 3671
= 3672 251
imp 3670 3673
imp 3610 3674
all 3675
all 3676
+ 3624 113
= 3678 8
+ 54 3624
+ 3680 1722
= 3681 251
imp 3679 3682
imp 3610 3683
all 3684
all 3685
all 3686
spec 3643 2319 3644
spec 3687 3581 3688
spec 3677 279 3689
spec 3668 3103 3690
spec 3660 8 3691
mp 3588 3692 3650
+ 2125 3580
= 3694 3102
+ 2134 3589
= 3696 3111
+ 54 3589
+ 2461 3698
= 3699 3453
imp 3697 3700
imp 1047 3701
+ 2144 3599
= 3703 8
+ 54 3599
+ 2469 3705
= 3706 1073
imp 3704 3707
imp 1047 3708
all 3709
+ 2156 3611
= 3711 8
+ 54 3611
+ 2478 3713
= 3714 251
imp 3712 3715
imp 1078 3716
all 3717
all 3718
+ 3623 113
= 3720 8
+ 54 3623
+ 3722 813
= 3723 251
imp 3721 3724
imp 1078 3725
all 3726
all 3727
all 3728
spec 1115 2125 1116
spec 3729 3580 3730
spec 3719 1 3731
spec 3710 3102 3732
spec 3702 20 3733
mp 1047 3734 1122
+ 57 279
= 3736 312
+ 54 279
+ 2267 3738
= 3739 3492
imp 3737 3740
imp 1047 3741
= 3736 8
= 3739 1073
imp 3743 3744
imp 1047 3745
all 3746
= 3739 251
imp 3743 3748
imp 1078 3749
all 3750
all 3751
+ 57 113
= 3753 8
+ 2267 813
= 3755 251
imp 3754 3756
imp 1078 3757
all 3758
all 3759
all 3760
spec 1115 57 1116
spec 3761 279 3762
spec 3752 1 3763
spec 3747 312 3764
spec 3742 113 3765
mp 1047 3766 1122
= 3736 0
+ 0 57
= 222 3769
spec 18 57 306
spec 3770 279 3771
subst 3768 1803 312 1816 3772
mp 3737 3767 3773
mp 3695 3735 3774
mp 3653 3693 3775
mp 3586 3651 3776
= 305 3583
+ 1003 2328
= 57 3779
= 281 0
+ 3779 0
= 3578 3782
imp 3781 3783
imp 3780 3784
= 57 8
= 291 0
+ 57 291
= 3788 11
imp 3787 3789
imp 3786 3790
all 3791
+ 57 20
= 3793 11
imp 213 3794
imp 3786 3795
all 3796
all 3797
spec 220 57 306
spec 3798 305 3799
spec 3792 2321 3800
spec 3785 3583 3801
mp 2535 3802 2908
+ 2123 2319
+ 61 3804
* 279 3805
* 279 3804
= 3807 3582
+ 2124 2327
* 279 3809
= 3810 3591
+ 61 3809
* 279 3812
= 3813 3594
imp 3811 3814
imp 1829 3815
+ 1891 2339
* 279 3817
= 3818 8
+ 61 3817
* 279 3820
= 3821 2007
imp 3819 3822
imp 1829 3823
all 3824
+ 1899 2352
* 279 3826
= 3827 8
+ 61 3826
* 279 3829
= 3830 251
imp 3828 3831
imp 2012 3832
all 3833
all 3834
spec 2025 3804 2026
spec 3835 279 3836
spec 3825 3582 3837
spec 3816 0 3838
mp 1829 3839 1849
* 279 2319
= 3841 3581
* 279 2327
= 3843 3590
+ 61 2327
* 279 3845
= 3846 3656
imp 3844 3847
imp 1829 3848
* 279 2339
= 3850 8
+ 61 2339
* 279 3852
= 3853 2007
imp 3851 3854
imp 1829 3855
all 3856
* 279 2352
= 3858 8
+ 61 2352
* 279 3860
= 3861 251
imp 3859 3862
imp 2012 3863
all 3864
all 3865
spec 2025 2319 2026
spec 3866 279 3867
spec 3857 3581 3868
spec 3849 8 3869
mp 1829 3870 1849
* 279 2125
= 3872 3580
* 279 2134
= 3874 3589
* 279 2461
= 3876 3698
imp 3875 3877
imp 1582 3878
* 279 2144
= 3880 8
* 279 2469
= 3882 1073
imp 3881 3883
imp 1582 3884
all 3885
* 279 2156
= 3887 8
* 279 2478
= 3889 251
imp 3888 3890
imp 1604 3891
all 3892
all 3893
spec 1624 2125 1635
spec 3894 1 3895
spec 3886 3580 3896
spec 3879 20 3897
mp 1582 3898 1640
* 279 2267
= 3900 3738
imp 1829 3901
imp 1582 3902
= 3900 1073
imp 1834 3904
imp 1582 3905
all 3906
= 3900 251
imp 1834 3908
imp 1604 3909
all 3910
all 3911
spec 1624 57 1635
spec 3912 1 3913
spec 3907 279 3914
spec 3903 113 3915
mp 1582 3916 1640
mp 1829 3917 1849
mp 3873 3899 3918
mp 3842 3871 3919
mp 3808 3840 3920
= 304 3805
= 280 0
= 281 333
imp 3923 3924
imp 1771 3925
= 291 65
imp 2293 3927
imp 1874 3928
all 3929
spec 1885 304 1886
spec 3930 279 3931
spec 3926 3805 3932
mp 1771 3933 1852
+ 61 2563
+ 3935 2321
+ 2563 2320
= 3937 3804
+ 2570 2328
= 3939 3809
+ 61 2570
+ 3941 2332
= 3942 3812
imp 3940 3943
imp 2387 3944
+ 2581 2340
= 3946 8
+ 61 2581
+ 3948 2344
= 3949 2401
imp 3947 3950
imp 2387 3951
all 3952
+ 2593 2353
= 3954 8
+ 61 2593
+ 3956 2357
= 3957 251
imp 3955 3958
imp 2406 3959
all 3960
all 3961
+ 551 2365
+ 1910 3963
+ 3964 113
= 3965 8
+ 61 3964
+ 3967 813
= 3968 251
imp 3966 3969
imp 2406 3970
all 3971
all 3972
all 3973
spec 2435 2563 2448
spec 3974 2320 3975
spec 3962 57 3976
spec 3953 3804 3977
spec 3945 0 3978
mp 2387 3979 2454
+ 2562 2319
= 3981 2319
+ 2569 2327
= 3983 2327
+ 2626 2391
= 3985 3845
imp 3984 3986
imp 2387 3987
+ 2580 2339
= 3989 8
+ 2634 2399
= 3991 2401
imp 3990 3992
imp 2387 3993
all 3994
+ 2592 2352
= 3996 8
+ 2644 2410
= 3998 251
imp 3997 3999
imp 2406 4000
all 4001
all 4002
+ 3963 113
= 4004 8
+ 61 3963
+ 4006 813
= 4007 251
imp 4005 4008
imp 2406 4009
all 4010
all 4011
all 4012
spec 2435 2562 2448
spec 4013 2319 4014
spec 4003 57 4015
spec 3995 2319 4016
spec 3988 8 4017
mp 2387 4018 2454
+ 2678 2461
= 4020 2461
imp 2459 4021
imp 1047 4022
+ 2685 2469
= 4024 1073
imp 2467 4025
imp 1047 4026
all 4027
+ 2693 2478
= 4029 251
imp 2476 4030
imp 1078 4031
all 4032
all 4033
+ 54 2365
+ 4035 813
= 4036 251
imp 2486 4037
imp 1078 4038
all 4039
all 4040
all 4041
spec 1115 1039 1116
spec 4042 2125 4043
spec 4034 1 4044
spec 4028 2125 4045
spec 4023 20 4046
mp 1047 4047 1122
mp 2457 4048 2531
mp 3982 4019 4049
mp 3938 3980 4050
= 11 3935
+ 2123 2570
= 21 4053
+ 4053 0
= 280 4055
imp 2539 4056
imp 4054 4057
= 214 8
= 290 11
imp 2539 4060
imp 4059 4061
all 4062
+ 244 20
= 4064 11
imp 213 4065
imp 245 4066
all 4067
all 4068
spec 220 11 306
spec 4069 57 4070
spec 4063 3935 4071
spec 4058 2321 4072
= 21 0
+ 1003 2562
+ 61 4075
+ 2564 4076
+ 2563 4075
= 4078 2563
+ 225 2569
+ 2570 4080
= 4081 2570
+ 61 4080
+ 2574 4083
= 4084 3941
imp 4082 4085
imp 2502 4086
+ 488 2580
+ 2581 4088
= 4089 8
+ 61 4088
+ 2585 4091
= 4092 2401
imp 4090 4093
imp 2502 4094
all 4095
+ 505 2592
+ 2593 4097
= 4098 8
+ 61 4097
+ 2597 4100
= 4101 251
imp 4099 4102
imp 2640 4103
all 4104
all 4105
+ 54 3964
+ 4107 2018
= 4108 251
imp 3966 4109
imp 2640 4110
all 4111
all 4112
all 4113
spec 2666 2563 2667
spec 4114 4075 4115
spec 4106 57 4116
spec 4096 2563 4117
spec 4087 0 4118
mp 2502 4119 2530
+ 2562 2562
= 4121 2562
+ 2569 2569
= 4123 2569
+ 54 2569
+ 2626 4125
= 4126 2626
imp 4124 4127
imp 2387 4128
+ 2580 2580
= 4130 8
+ 54 2580
+ 2634 4132
= 4133 2401
imp 4131 4134
imp 2387 4135
all 4136
+ 2592 2592
= 4138 8
+ 54 2592
+ 2644 4140
= 4141 251
imp 4139 4142
imp 2406 4143
all 4144
all 4145
spec 4013 2562 4014
spec 4146 57 4147
spec 4137 2562 4148
spec 4129 8 4149
mp 2387 4150 2454
+ 2678 2678
= 4152 2678
imp 2677 4153
imp 1047 4154
+ 2685 2685
= 4156 1073
imp 2684 4157
imp 1047 4158
all 4159
+ 2693 2693
= 4161 251
imp 2692 4162
imp 1078 4163
all 4164
all 4165
spec 4042 1039 4043
spec 4166 1 4167
spec 4160 1039 4168
spec 4155 20 4169
mp 1047 4170 1122
mp 2675 4171 2724
mp 4122 4151 4172
mp 4079 4120 4173
= 0 4076
= 20 2813
+ 2813 0
= 21 4177
imp 105 4178
imp 4176 4179
= 134 11
imp 213 4181
imp 2736 4182
all 4183
all 4184
spec 220 8 306
spec 4185 0 4186
spec 218 2564 4187
spec 4180 4076 4188
mp 2728 4189 2862
+ 2123 4080
= 0 4191
= 4191 0
add0 0
law 4194
+ 0 4075
+ 8 4080
= 4197 11
= 4080 0
+ 1 2562
+ 1 2569
= 4201 5
refl 4200
law 4203
subst 4202 2562 1 2840 4204
= 4080 2844
refl 4075
law 4207
subst 4206 1003 1 2091 4208
subst 4199 4200 1046 4205 4209
subst 4199 1046 1 2773 4210
refl 4196
law 4212
subst 4198 4075 1 4211 4213
+ 0 4080
= 4191 4215
spec 62 0 306
refl 4076
law 4218
subst 4216 61 0 4217 4219
subst 4193 4196 2 4214 4220
subst 4193 2 0 4195 4221
subst 4192 4076 0 4222 4219
mp 4175 4190 4223
subst 4074 4077 3935 4174 4224
mp 4052 4073 4225
mp 2535 4226 2908
subst 3923 3936 3805 4051 4227
mp 3922 3934 4228
subst 3781 3806 3583 3921 4229
mp 3778 3803 4230
subst 3579 3584 3105 3777 4231
spec 223 305 306
subst 3555 3577 3105 4232 4233
mp 3554 3576 4234
subst 3101 3106 492 3553 4235
* 282 0
* 0 282
= 4237 4238
spec 72 421 306
spec 4239 322 4240
subst 1006 3099 492 4236 4241
mp 1001 3098 4242
subst 481 493 479 1000 4243
refl 423
law 4245
subst 480 423 479 4244 4246
* 433 8
+ 466 431
+ 465 4249
+ 4248 4250
+ 459 4251
+ 488 449
+ 225 4253
+ 450 4254
+ 54 4255
+ 4252 4256
+ 4251 4255
= 4258 478
= 716 445
* 433 20
+ 500 431
+ 499 4262
+ 4261 4263
+ 505 449
+ 488 4265
+ 455 4266
+ 4264 4267
= 4268 513
+ 459 4264
+ 54 4267
+ 4270 4271
= 4272 518
imp 4269 4273
imp 4260 4274
* 433 113
+ 524 431
+ 523 4277
+ 4276 4278
* 438 113
+ 529 449
+ 505 4281
+ 4280 4282
+ 4279 4283
= 4284 8
+ 459 4279
+ 54 4283
+ 4286 4287
= 4288 538
imp 4285 4289
imp 4260 4290
all 4291
= 716 20
* 433 128
+ 546 431
+ 545 4295
+ 4294 4296
* 438 128
+ 551 449
+ 529 4299
+ 4298 4300
+ 4297 4301
= 4302 8
+ 459 4297
+ 54 4301
+ 4304 4305
= 4306 251
imp 4303 4307
imp 4293 4308
all 4309
all 4310
* 433 241
+ 568 431
+ 566 4313
+ 4312 4314
+ 4315 113
= 4316 8
+ 459 4315
+ 4318 813
= 4319 251
imp 4317 4320
imp 4293 4321
all 4322
all 4323
all 4324
+ 459 128
+ 4326 813
= 4327 251
imp 245 4328
imp 4293 4329
all 4330
all 4331
all 4332
all 4333
+ 445 241
= 4335 20
+ 4326 249
= 4337 251
imp 245 4338
imp 4336 4339
all 4340
all 4341
all 4342
all 4343
all 4344
spec 260 445 306
spec 4345 1 4346
spec 4334 4251 4347
spec 4325 4255 4348
spec 4311 445 4349
spec 4292 478 4350
spec 4275 0 4351
mp 4260 4352 719
+ 4250 4254
= 4354 477
+ 433 438
= 4356 463
+ 4263 4266
= 4358 512
* 433 0
+ 4360 4263
* 438 0
+ 4362 4266
+ 4361 4363
= 4364 623
imp 4359 4365
imp 4357 4366
+ 4278 4282
= 4368 8
+ 4360 4278
+ 4362 4282
+ 4370 4371
= 4372 632
imp 4369 4373
imp 4357 4374
all 4375
= 4356 20
+ 4296 4300
= 4378 8
+ 4360 4296
+ 4362 4300
+ 4380 4381
= 4382 251
imp 4379 4383
imp 4377 4384
all 4385
all 4386
+ 4314 113
= 4388 8
+ 4360 4314
+ 4362 113
+ 4390 4391
= 4392 251
imp 4389 4393
imp 4377 4394
all 4395
all 4396
all 4397
+ 4360 128
+ 4399 4391
= 4400 251
imp 245 4401
imp 4377 4402
all 4403
all 4404
all 4405
all 4406
+ 433 241
= 4408 20
+ 4399 249
= 4410 251
imp 245 4411
imp 4409 4412
all 4413
all 4414
all 4415
all 4416
all 4417
spec 260 433 306
spec 4418 438 4419
spec 4407 4250 4420
spec 4398 4254 4421
spec 4387 463 4422
spec 4376 477 4423
spec 4367 8 4424
= 4356 0
+ 438 433
= 4427 0
+ 438 432
s 4429
= 4430 177
= 4429 0
+ 438 431
s 4433
= 4434 177
= 4433 0
+ 438 430
s 4437
= 4438 177
= 4437 0
+ 438 429
s 4441
= 4442 177
= 4441 0
+ 438 428
s 4445
= 4446 177
= 4445 0
+ 438 322
s 4449
= 4450 177
= 4449 0
+ 438 316
s 4453
= 4454 177
= 4453 0
+ 438 315
s 4457
= 4458 177
= 4457 0
+ 438 314
s 4461
= 4462 177
= 4461 0
+ 438 313
s 4465
= 4466 177
= 4465 0
+ 438 312
s 4469
= 4470 177
= 4469 0
+ 438 279
s 4473
= 4474 177
= 4473 0
+ 438 278
s 4477
= 4478 177
= 4477 0
+ 438 57
s 4481
= 4482 177
= 4481 0
+ 438 1
s 4485
= 4486 177
spec 3 438 306
refl 4486
law 4489
subst 4487 4485 438 4488 4490
addS 438 1
law 4492
subst 4484 4486 439 4491 4493
refl 4482
law 4495
subst 4483 4481 439 4494 4496
addS 438 57
law 4498
subst 4480 4482 440 4497 4499
refl 4478
law 4501
subst 4479 4477 440 4500 4502
addS 438 278
law 4504
subst 4476 4478 441 4503 4505
refl 4474
law 4507
subst 4475 4473 441 4506 4508
addS 438 279
law 4510
subst 4472 4474 442 4509 4511
refl 4470
law 4513
subst 4471 4469 442 4512 4514
addS 438 312
law 4516
subst 4468 4470 443 4515 4517
refl 4466
law 4519
subst 4467 4465 443 4518 4520
addS 438 313
law 4522
subst 4464 4466 444 4521 4523
refl 4462
law 4525
subst 4463 4461 444 4524 4526
addS 438 314
law 4528
subst 4460 4462 445 4527 4529
refl 4458
law 4531
subst 4459 4457 445 4530 4532
addS 438 315
law 4534
subst 4456 4458 446 4533 4535
refl 4454
law 4537
subst 4455 4453 446 4536 4538
addS 438 316
law 4540
subst 4452 4454 447 4539 4541
refl 4450
law 4543
subst 4451 4449 447 4542 4544
addS 438 322
law 4546
subst 4448 4450 448 4545 4547
refl 4446
law 4549
subst 4447 4445 448 4548 4550
addS 438 428
law 4552
subst 4444 4446 449 4551 4553
refl 4442
law 4555
subst 4443 4441 449 4554 4556
addS 438 429
law 4558
subst 4440 4442 460 4557 4559
refl 4438
law 4561
subst 4439 4437 460 4560 4562
addS 438 430
law 4564
subst 4436 4438 461 4563 4565
refl 4434
law 4567
subst 4435 4433 461 4566 4568
addS 438 431
law 4570
subst 4432 4434 462 4569 4571
refl 4430
law 4573
subst 4431 4429 462 4572 4574
addS 438 432
law 4576
subst 4428 4430 463 4575 4577
+ 433 0
+ 0 433
= 4579 4580
spec 18 433 306
spec 4581 438 4582
subst 4426 4427 463 4578 4583
mp 4357 4425 4584
+ 4249 4253
= 4586 476
+ 4262 4265
= 4588 511
+ 781 4262
+ 54 4265
+ 4590 4591
= 4592 785
imp 4589 4593
imp 778 4594
+ 4277 4281
= 4596 8
+ 781 4277
+ 54 4281
+ 4598 4599
= 4600 794
imp 4597 4601
imp 778 4602
all 4603
+ 4295 4299
= 4605 8
+ 781 4295
+ 54 4299
+ 4607 4608
= 4609 251
imp 4606 4610
imp 799 4611
all 4612
all 4613
+ 4313 113
= 4615 8
+ 781 4313
+ 4617 813
= 4618 251
imp 4616 4619
imp 799 4620
all 4621
all 4622
all 4623
spec 829 4249 842
spec 4624 4253 4625
spec 4614 430 4626
spec 4604 476 4627
spec 4595 20 4628
mp 778 4629 848
+ 431 449
= 4631 475
+ 854 431
+ 54 449
+ 4633 4634
= 4635 858
imp 4632 4636
imp 853 4637
= 4631 8
= 4635 863
imp 4639 4640
imp 853 4641
all 4642
= 4635 251
imp 4639 4644
imp 868 4645
all 4646
all 4647
+ 431 113
= 4649 8
+ 4633 813
= 4651 251
imp 4650 4652
imp 868 4653
all 4654
all 4655
all 4656
spec 891 431 904
spec 4657 449 4658
spec 4648 322 4659
spec 4643 475 4660
spec 4638 113 4661
mp 853 4662 910
= 4631 0
+ 449 431
= 4665 0
+ 449 430
s 4667
= 4668 177
= 4667 0
+ 449 429
s 4671
= 4672 177
= 4671 0
+ 449 428
s 4675
= 4676 177
= 4675 0
+ 449 322
s 4679
= 4680 177
= 4679 0
+ 449 316
s 4683
= 4684 177
= 4683 0
+ 449 315
s 4687
= 4688 177
= 4687 0
+ 449 314
s 4691
= 4692 177
= 4691 0
+ 449 313
s 4695
= 4696 177
= 4695 0
+ 449 312
s 4699
= 4700 177
= 4699 0
+ 449 279
s 4703
= 4704 177
= 4703 0
+ 449 278
s 4707
= 4708 177
= 4707 0
+ 449 57
s 4711
= 4712 177
= 4711 0
+ 449 1
s 4715
= 4716 177
spec 3 449 306
refl 4716
law 4719
subst 4717 4715 449 4718 4720
addS 449 1
law 4722
subst 4714 4716 460 4721 4723
refl 4712
law 4725
subst 4713 4711 460 4724 4726
addS 449 57
law 4728
subst 4710 4712 461 4727 4729
refl 4708
law 4731
subst 4709 4707 461 4730 4732
addS 449 278
law 4734
subst 4706 4708 462 4733 4735
refl 4704
law 4737
subst 4705 4703 462 4736 4738
addS 449 279
law 4740
subst 4702 4704 463 4739 4741
refl 4700
law 4743
subst 4701 4699 463 4742 4744
addS 449 312
law 4746
subst 4698 4700 467 4745 4747
refl 4696
law 4749
subst 4697 4695 467 4748 4750
addS 449 313
law 4752
subst 4694 4696 468 4751 4753
refl 4692
law 4755
subst 4693 4691 468 4754 4756
addS 449 314
law 4758
subst 4690 4692 469 4757 4759
refl 4688
law 4761
subst 4689 4687 469 4760 4762
addS 449 315
law 4764
subst 4686 4688 470 4763 4765
refl 4684
law 4767
subst 4685 4683 470 4766 4768
addS 449 316
law 4770
subst 4682 4684 471 4769 4771
refl 4680
law 4773
subst 4681 4679 471 4772 4774
addS 449 322
law 4776
subst 4678 4680 472 4775 4777
refl 4676
law 4779
subst 4677 4675 472 4778 4780
addS 449 428
law 4782
subst 4674 4676 473 4781 4783
refl 4672
law 4785
subst 4673 4671 473 4784 4786
addS 449 429
law 4788
subst 4670 4672 474 4787 4789
refl 4668
law 4791
subst 4669 4667 474 4790 4792
addS 449 430
law 4794
subst 4666 4668 475 4793 4795
+ 431 0
+ 0 431
= 4797 4798
spec 18 431 306
spec 4799 449 4800
subst 4664 4665 475 4796 4801
mp 4632 4663 4802
mp 4587 4630 4803
mp 4355 4585 4804
mp 4259 4353 4805
= 451 4256
= 424 4252
+ 487 4264
= 325 4809
= 456 0
+ 4809 0
= 457 4812
imp 4811 4813
imp 4810 4814
= 369 8
+ 449 4280
= 4817 0
+ 369 4817
= 4819 11
imp 4818 4820
imp 4816 4821
all 4822
= 403 8
+ 403 20
= 4825 11
imp 213 4826
imp 4824 4827
all 4828
all 4829
spec 220 424 306
spec 4830 451 4831
spec 4823 4252 4832
spec 4815 4256 4833
= 325 0
+ 57 339
+ 57 324
= 4837 0
+ 466 430
+ 465 4839
+ 4248 4840
+ 459 4841
+ 2321 4842
+ 2320 4841
= 4844 4251
+ 500 430
+ 499 4846
+ 4261 4847
+ 2328 4848
= 4849 4264
+ 459 4848
+ 2332 4851
= 4852 4270
imp 4850 4853
imp 497 4854
+ 524 430
+ 523 4856
+ 4276 4857
+ 2340 4858
= 4859 8
+ 459 4858
+ 2344 4861
= 4862 538
imp 4860 4863
imp 497 4864
all 4865
+ 546 430
+ 545 4867
+ 4294 4868
+ 2353 4869
= 4870 8
+ 459 4869
+ 2357 4872
= 4873 251
imp 4871 4874
imp 543 4875
all 4876
all 4877
+ 3628 575
= 4879 251
imp 3627 4880
imp 543 4881
all 4882
all 4883
all 4884
spec 591 2320 604
spec 4885 4841 4886
spec 4878 445 4887
spec 4866 4251 4888
spec 4855 0 4889
mp 497 4890 610
+ 2319 4840
= 4892 4250
+ 1 433
= 4894 433
+ 2327 4847
= 4896 4263
+ 4360 4847
+ 2391 4898
= 4899 4361
imp 4897 4900
imp 4895 4901
+ 2339 4857
= 4903 8
+ 4360 4857
+ 2399 4905
+ 4360 8
= 4906 4907
imp 4904 4908
imp 4895 4909
all 4910
= 4894 20
+ 2352 4868
= 4913 8
+ 4360 4868
+ 2410 4915
= 4916 251
imp 4914 4917
imp 4912 4918
all 4919
all 4920
+ 4360 113
+ 3680 4922
= 4923 251
imp 3679 4924
imp 4912 4925
all 4926
all 4927
all 4928
+ 583 4922
= 4930 251
imp 245 4931
imp 4912 4932
all 4933
all 4934
all 4935
all 4936
spec 602 433 603
spec 4937 2319 4938
spec 4929 4840 4939
spec 4921 433 4940
spec 4911 4250 4941
spec 4902 8 4942
spec 6 433 306
mp 4895 4943 4944
+ 2125 4839
= 4946 4249
+ 1 430
= 4948 430
+ 2134 4846
= 4950 4262
+ 781 4846
+ 2461 4952
= 4953 4590
imp 4951 4954
imp 4949 4955
+ 2144 4856
= 4957 8
+ 781 4856
+ 2469 4959
= 4960 794
imp 4958 4961
imp 4949 4962
all 4963
= 4948 20
+ 2156 4867
= 4966 8
+ 781 4867
+ 2478 4968
= 4969 251
imp 4967 4970
imp 4965 4971
all 4972
all 4973
+ 781 113
+ 3722 4975
= 4976 251
imp 3721 4977
imp 4965 4978
all 4979
all 4980
all 4981
+ 583 4975
= 4983 251
imp 245 4984
imp 4965 4985
all 4986
all 4987
all 4988
all 4989
spec 602 430 603
spec 4990 2125 4991
spec 4982 4839 4992
spec 4974 430 4993
spec 4964 4249 4994
spec 4956 20 4995
spec 6 430 306
mp 4949 4996 4997
+ 57 430
= 4999 431
+ 1 322
= 5001 322
+ 854 430
+ 2267 5003
= 5004 4633
imp 5000 5005
imp 5002 5006
= 4999 8
= 5004 863
imp 5008 5009
imp 5002 5010
all 5011
= 5001 20
= 5004 251
imp 5008 5014
imp 5013 5015
all 5016
all 5017
+ 854 113
+ 2267 5019
= 5020 251
imp 3754 5021
imp 5013 5022
all 5023
all 5024
all 5025
+ 583 5019
= 5027 251
imp 245 5028
imp 5013 5029
all 5030
all 5031
all 5032
all 5033
spec 602 322 603
spec 5034 57 5035
spec 5026 430 5036
spec 5018 322 5037
spec 5012 431 5038
spec 5007 113 5039
spec 6 322 306
mp 5002 5040 5041
= 4999 0
+ 430 57
= 5044 0
s 777
= 5046 177
refl 5046
law 5048
subst 5047 777 430 848 5049
addS 430 1
law 5051
subst 5045 5046 431 5050 5052
spec 3770 430 3771
subst 5043 5044 431 5053 5054
mp 5000 5042 5055
mp 4947 4998 5056
mp 4893 4945 5057
mp 4845 4891 5058
= 339 4842
= 324 0
= 4837 3782
imp 5061 5062
imp 3780 5063
= 368 0
+ 57 368
= 5066 11
imp 5065 5067
imp 3786 5068
all 5069
spec 3798 339 3799
spec 5070 2321 5071
spec 5064 4842 5072
mp 2535 5073 2908
+ 319 3580
+ 4248 5075
+ 459 5076
+ 466 322
+ 3566 5078
+ 1003 5079
+ 54 5080
+ 5077 5081
+ 5076 5080
= 5083 4841
+ 362 3589
+ 4261 5085
+ 500 322
+ 466 5087
+ 225 5088
+ 5086 5089
= 5090 4848
+ 459 5086
+ 54 5089
+ 5092 5093
= 5094 4851
imp 5091 5095
imp 4260 5096
+ 341 3599
+ 4276 5098
+ 524 322
+ 500 5100
+ 488 5101
+ 5099 5102
= 5103 8
+ 459 5099
+ 54 5102
+ 5105 5106
= 5107 538
imp 5104 5108
imp 4260 5109
all 5110
+ 371 3611
+ 4294 5112
+ 546 322
+ 524 5114
+ 505 5115
+ 5113 5116
= 5117 8
+ 459 5113
+ 54 5116
+ 5119 5120
= 5121 251
imp 5118 5122
imp 4293 5123
all 5124
all 5125
+ 2364 279
+ 1017 5127
+ 4312 5128
+ 5129 113
= 5130 8
+ 459 5129
+ 5132 813
= 5133 251
imp 5131 5134
imp 4293 5135
all 5136
all 5137
all 5138
spec 4334 5076 4347
spec 5139 5080 5140
spec 5126 445 5141
spec 5111 4841 5142
spec 5097 0 5143
mp 4260 5144 719
+ 5075 5079
= 5146 4840
+ 433 1
= 5148 433
+ 5085 5088
= 5150 4847
+ 4360 5085
+ 54 5088
+ 5152 5153
= 5154 4898
imp 5151 5155
imp 5149 5156
+ 5098 5101
= 5158 8
+ 4360 5098
+ 54 5101
+ 5160 5161
= 5162 4907
imp 5159 5163
imp 5149 5164
all 5165
= 5148 20
+ 5112 5115
= 5168 8
+ 4360 5112
+ 54 5115
+ 5170 5171
= 5172 251
imp 5169 5173
imp 5167 5174
all 5175
all 5176
+ 5128 113
= 5178 8
+ 4360 5128
+ 5180 813
= 5181 251
imp 5179 5182
imp 5167 5183
all 5184
all 5185
all 5186
+ 4399 813
= 5188 251
imp 245 5189
imp 5167 5190
all 5191
all 5192
all 5193
all 5194
spec 4418 1 4419
spec 5195 5075 5196
spec 5187 5079 5197
spec 5177 433 5198
spec 5166 4840 5199
spec 5157 8 5200
spec 3 433 306
mp 5149 5201 5202
+ 3580 5078
= 5204 4839
+ 279 322
= 5206 430
+ 3589 5087
= 5208 4846
+ 333 3589
+ 854 5087
+ 5210 5211
= 5212 4952
imp 5209 5213
imp 5207 5214
+ 3599 5100
= 5216 8
+ 333 3599
+ 854 5100
+ 5218 5219
= 5220 794
imp 5217 5221
imp 5207 5222
all 5223
= 5206 20
+ 3611 5114
= 5226 8
+ 333 3611
+ 854 5114
+ 5228 5229
= 5230 251
imp 5227 5231
imp 5225 5232
all 5233
all 5234
+ 5127 113
= 5236 8
+ 333 5127
+ 5238 5019
= 5239 251
imp 5237 5240
imp 5225 5241
all 5242
all 5243
all 5244
+ 333 128
+ 5246 5019
= 5247 251
imp 245 5248
imp 5225 5249
all 5250
all 5251
all 5252
all 5253
+ 279 241
= 5255 20
+ 5246 249
= 5257 251
imp 245 5258
imp 5256 5259
all 5260
all 5261
all 5262
all 5263
all 5264
spec 260 279 306
spec 5265 322 5266
spec 5254 3580 5267
spec 5245 5078 5268
spec 5235 430 5269
spec 5224 4839 5270
spec 5215 20 5271
= 5206 0
+ 0 279
= 1830 5274
spec 18 279 306
spec 5275 322 5276
subst 5273 3312 430 3343 5277
mp 5207 5272 5278
+ 854 322
+ 3738 5280
= 5281 5003
imp 5207 5282
imp 5002 5283
= 5206 8
= 5281 863
imp 5285 5286
imp 5002 5287
all 5288
= 5281 251
imp 5285 5290
imp 5013 5291
all 5292
all 5293
+ 279 113
= 5295 8
+ 3738 5019
= 5297 251
imp 5296 5298
imp 5013 5299
all 5300
all 5301
all 5302
spec 5034 279 5035
spec 5303 322 5304
spec 5294 322 5305
spec 5289 430 5306
spec 5284 113 5307
mp 5002 5308 5041
mp 5207 5309 5278
mp 5205 5279 5310
mp 5147 5203 5311
mp 5084 5145 5312
= 338 5081
= 337 5077
+ 487 5086
= 321 5316
= 323 0
+ 5316 0
= 324 5319
imp 5318 5320
imp 5317 5321
= 364 8
= 367 0
= 368 11
imp 5324 5325
imp 5323 5326
all 5327
= 399 8
+ 399 20
= 5330 11
imp 213 5331
imp 5329 5332
all 5333
all 5334
spec 220 337 306
spec 5335 338 5336
spec 5328 5077 5337
spec 5322 5081 5338
= 321 0
+ 311 5075
+ 459 5341
* 430 8
+ 5343 2562
+ 54 5344
+ 5342 5345
+ 5341 5344
= 5347 5076
+ 319 5085
+ 465 2569
+ 5349 5350
= 5351 5086
+ 459 5349
+ 54 5350
+ 5353 5354
= 5355 5092
imp 5352 5356
imp 4260 5357
+ 362 5098
+ 499 2580
+ 5359 5360
= 5361 8
+ 459 5359
+ 54 5360
+ 5363 5364
= 5365 538
imp 5362 5366
imp 4260 5367
all 5368
+ 341 5112
+ 523 2592
+ 5370 5371
= 5372 8
+ 459 5370
+ 54 5371
+ 5374 5375
= 5376 251
imp 5373 5377
imp 4293 5378
all 5379
all 5380
+ 371 5128
+ 5382 113
= 5383 8
+ 459 5382
+ 5385 813
= 5386 251
imp 5384 5387
imp 4293 5388
all 5389
all 5390
all 5391
spec 4334 5341 4347
spec 5392 5344 5393
spec 5381 445 5394
spec 5369 5076 5395
spec 5358 0 5396
mp 4260 5397 719
+ 5075 2562
= 5399 5075
+ 279 430
= 5401 433
+ 5085 2569
= 5403 5085
+ 333 5085
+ 781 2569
+ 5405 5406
= 5407 5152
imp 5404 5408
imp 5402 5409
+ 5098 2580
= 5411 8
+ 333 5098
+ 781 2580
+ 5413 5414
= 5415 4907
imp 5412 5416
imp 5402 5417
all 5418
= 5401 20
+ 5112 2592
= 5421 8
+ 333 5112
+ 781 2592
+ 5423 5424
= 5425 251
imp 5422 5426
imp 5420 5427
all 5428
all 5429
+ 333 5128
+ 5431 4975
= 5432 251
imp 5179 5433
imp 5420 5434
all 5435
all 5436
all 5437
+ 5246 4975
= 5439 251
imp 245 5440
imp 5420 5441
all 5442
all 5443
all 5444
all 5445
spec 5265 430 5266
spec 5446 5075 5447
spec 5438 2562 5448
spec 5430 433 5449
spec 5419 5075 5450
spec 5410 8 5451
= 5401 0
+ 430 279
= 5454 0
+ 430 278
s 5456
= 5457 177
= 5456 0
s 5044
= 5460 177
refl 5460
law 5462
subst 5461 5044 431 5053 5463
addS 430 57
law 5465
subst 5459 5460 432 5464 5466
refl 5457
law 5468
subst 5458 5456 432 5467 5469
addS 430 278
law 5471
subst 5455 5457 433 5470 5472
spec 5275 430 5276
subst 5453 5454 433 5473 5474
mp 5402 5452 5475
+ 3580 1039
= 5477 3580
= 1807 279
+ 3589 1051
= 5480 3589
+ 5210 2678
= 5482 5210
imp 5481 5483
imp 5479 5484
+ 3599 1065
= 5486 8
+ 5218 2685
= 5488 2007
imp 5487 5489
imp 5479 5490
all 5491
= 1807 20
+ 3611 1082
= 5494 8
+ 5228 2693
= 5496 251
imp 5495 5497
imp 5493 5498
all 5499
all 5500
+ 5238 813
= 5502 251
imp 5237 5503
imp 5493 5504
all 5505
all 5506
all 5507
+ 5246 813
= 5509 251
imp 245 5510
imp 5493 5511
all 5512
all 5513
all 5514
all 5515
spec 5265 1 5266
spec 5516 3580 5517
spec 5508 1039 5518
spec 5501 279 5519
spec 5492 3580 5520
spec 5485 20 5521
mp 5479 5522 1810
+ 3738 1279
= 5524 3738
imp 5479 5525
imp 1047 5526
= 1807 8
= 5524 1073
imp 5528 5529
imp 1047 5530
all 5531
= 5524 251
imp 5528 5533
imp 1078 5534
all 5535
all 5536
+ 3738 813
= 5538 251
imp 5296 5539
imp 1078 5540
all 5541
all 5542
all 5543
spec 1115 279 1116
spec 5544 1 5545
spec 5537 1 5546
spec 5532 279 5547
spec 5527 113 5548
mp 1047 5549 1122
mp 5479 5550 1810
mp 5478 5523 5551
mp 5400 5476 5552
mp 5348 5398 5553
= 336 5345
= 335 5342
+ 487 5349
= 318 5557
= 320 0
+ 5557 0
= 321 5560
imp 5559 5561
imp 5558 5562
= 361 8
= 363 0
= 364 11
imp 5565 5566
imp 5564 5567
all 5568
= 397 8
+ 397 20
= 5571 11
imp 213 5572
imp 5570 5573
all 5574
all 5575
spec 220 335 306
spec 5576 336 5577
spec 5569 5342 5578
spec 5563 5345 5579
= 318 0
+ 333 5341
* 442 0
+ 5583 4075
+ 5582 5584
+ 5341 4075
= 5586 5341
+ 279 442
= 5588 445
+ 5349 4080
= 5590 5349
+ 333 5349
+ 5583 4080
+ 5592 5593
= 5594 5353
imp 5591 5595
imp 5589 5596
+ 5359 4088
= 5598 8
+ 333 5359
+ 5583 4088
+ 5600 5601
= 5602 538
imp 5599 5603
imp 5589 5604
all 5605
= 5588 20
+ 5370 4097
= 5608 8
+ 333 5370
+ 5583 4097
+ 5610 5611
= 5612 251
imp 5609 5613
imp 5607 5614
all 5615
all 5616
+ 333 5382
+ 5583 113
+ 5618 5619
= 5620 251
imp 5384 5621
imp 5607 5622
all 5623
all 5624
all 5625
+ 5246 5619
= 5627 251
imp 245 5628
imp 5607 5629
all 5630
all 5631
all 5632
all 5633
spec 5265 442 5266
spec 5634 5341 5635
spec 5626 4075 5636
spec 5617 445 5637
spec 5606 5341 5638
spec 5597 0 5639
= 5588 0
+ 442 279
= 5642 0
+ 442 278
s 5644
= 5645 177
= 5644 0
+ 442 57
s 5648
= 5649 177
= 5648 0
+ 442 1
s 5652
= 5653 177
spec 3 442 306
refl 5653
law 5656
subst 5654 5652 442 5655 5657
addS 442 1
law 5659
subst 5651 5653 443 5658 5660
refl 5649
law 5662
subst 5650 5648 443 5661 5663
addS 442 57
law 5665
subst 5647 5649 444 5664 5666
refl 5645
law 5668
subst 5646 5644 444 5667 5669
addS 442 278
law 5671
subst 5643 5645 445 5670 5672
spec 5275 442 5276
subst 5641 5642 445 5673 5674
mp 5589 5640 5675
+ 5405 4125
= 5677 5405
imp 5404 5678
imp 5479 5679
+ 5413 4132
= 5681 2007
imp 5412 5682
imp 5479 5683
all 5684
+ 5423 4140
= 5686 251
imp 5422 5687
imp 5493 5688
all 5689
all 5690
+ 5431 813
= 5692 251
imp 5179 5693
imp 5493 5694
all 5695
all 5696
all 5697
spec 5516 5075 5517
spec 5698 2562 5699
spec 5691 279 5700
spec 5685 5075 5701
spec 5680 8 5702
mp 5479 5703 1810
mp 5400 5704 5552
mp 5587 5676 5705
= 334 5584
= 332 5582
+ 311 5349
= 310 5709
= 317 0
+ 5709 0
= 318 5712
imp 5711 5713
imp 5710 5714
= 359 8
= 360 0
= 361 11
imp 5717 5718
imp 5716 5719
all 5720
= 395 8
+ 395 20
= 5723 11
imp 213 5724
imp 5722 5725
all 5726
all 5727
spec 220 332 306
spec 5728 334 5729
spec 5721 5582 5730
spec 5715 5584 5731
= 310 0
* 279 331
* 279 309
= 5735 0
+ 61 2127
* 279 5737
* 279 2127
= 5739 5341
* 279 2136
= 5741 5349
+ 61 2136
* 279 5743
= 5744 5592
imp 5742 5745
imp 1829 5746
* 279 2146
= 5748 8
+ 61 2146
* 279 5750
= 5751 2007
imp 5749 5752
imp 1829 5753
all 5754
* 279 2158
= 5756 8
+ 61 2158
* 279 5758
= 5759 251
imp 5757 5760
imp 2012 5761
all 5762
all 5763
spec 2025 2127 2026
spec 5764 279 5765
spec 5755 5341 5766
spec 5747 0 5767
mp 1829 5768 1849
* 279 2126
= 5770 5075
* 279 2135
= 5772 5085
* 279 2199
= 5774 5405
imp 5773 5775
imp 1829 5776
* 279 2145
= 5778 8
* 279 2206
= 5780 2007
imp 5779 5781
imp 1829 5782
all 5783
* 279 2157
= 5785 8
* 279 2215
= 5787 251
imp 5786 5788
imp 2012 5789
all 5790
all 5791
spec 2025 2126 2026
spec 5792 279 5793
spec 5784 5075 5794
spec 5777 8 5795
mp 1829 5796 1849
* 279 2240
= 5798 5210
imp 3875 5799
imp 1829 5800
* 279 2247
= 5802 2007
imp 3881 5803
imp 1829 5804
all 5805
* 279 2255
= 5807 251
imp 3888 5808
imp 2012 5809
all 5810
all 5811
spec 2025 2125 2026
spec 5812 279 5813
spec 5806 3580 5814
spec 5801 20 5815
mp 1829 5816 1849
mp 3873 5817 3918
mp 5771 5797 5818
mp 5740 5769 5819
= 331 5737
= 309 0
= 5735 333
imp 5822 5823
imp 1771 5824
= 358 0
* 279 358
= 5827 65
imp 5826 5828
imp 1874 5829
all 5830
spec 1885 331 1886
spec 5831 279 5832
spec 5825 5737 5833
mp 1771 5834 1852
+ 2128 4076
+ 2127 4075
= 5837 2127
+ 2136 4080
= 5839 2136
+ 2139 4083
= 5841 5743
imp 5840 5842
imp 2502 5843
+ 2146 4088
= 5845 8
+ 2149 4091
= 5847 2401
imp 5846 5848
imp 2502 5849
all 5850
+ 2158 4097
= 5852 8
+ 2161 4100
= 5854 251
imp 5853 5855
imp 2640 5856
all 5857
all 5858
+ 1922 3623
+ 1910 5860
+ 5861 113
= 5862 8
+ 54 5861
+ 5864 2018
= 5865 251
imp 5863 5866
imp 2640 5867
all 5868
all 5869
all 5870
spec 2666 2127 2667
spec 5871 4075 5872
spec 5859 57 5873
spec 5851 2127 5874
spec 5844 0 5875
mp 2502 5876 2530
+ 2126 2562
= 5878 2126
+ 2135 2569
= 5880 2135
+ 2199 4125
= 5882 2199
imp 5881 5883
imp 2387 5884
+ 2145 2580
= 5886 8
+ 2206 4132
= 5888 2401
imp 5887 5889
imp 2387 5890
all 5891
+ 2157 2592
= 5893 8
+ 2215 4140
= 5895 251
imp 5894 5896
imp 2406 5897
all 5898
all 5899
+ 5860 113
= 5901 8
+ 61 5860
+ 5903 813
= 5904 251
imp 5902 5905
imp 2406 5906
all 5907
all 5908
all 5909
spec 2435 2126 2448
spec 5910 2562 5911
spec 5900 57 5912
spec 5892 2126 5913
spec 5885 8 5914
mp 2387 5915 2454
+ 2125 1039
= 5917 2125
+ 2134 1051
= 5919 2134
+ 2240 2678
= 5921 2240
imp 5920 5922
imp 2387 5923
+ 2144 1065
= 5925 8
+ 2247 2685
= 5927 2401
imp 5926 5928
imp 2387 5929
all 5930
+ 2156 1082
= 5932 8
+ 2255 2693
= 5934 251
imp 5933 5935
imp 2406 5936
all 5937
all 5938
+ 61 3623
+ 5940 813
= 5941 251
imp 3721 5942
imp 2406 5943
all 5944
all 5945
all 5946
spec 2435 2125 2448
spec 5947 1039 5948
spec 5939 57 5949
spec 5931 2125 5950
spec 5924 20 5951
mp 2387 5952 2454
+ 2267 1279
= 5954 2267
imp 2387 5955
imp 1047 5956
= 2386 8
= 5954 1073
imp 5958 5959
imp 1047 5960
all 5961
= 5954 251
imp 5958 5963
imp 1078 5964
all 5965
all 5966
spec 3761 1 3762
spec 5967 1 5968
spec 5962 57 5969
spec 5957 113 5970
mp 1047 5971 1122
mp 2387 5972 2454
mp 5918 5953 5973
mp 5879 5916 5974
mp 5838 5877 5975
+ 1003 2136
= 290 5977
+ 5977 0
= 309 5979
imp 105 5980
imp 5978 5981
= 284 8
= 358 11
imp 213 5984
imp 5983 5985
all 5986
= 366 8
+ 366 20
= 5989 11
imp 213 5990
imp 5988 5991
all 5992
all 5993
spec 220 280 306
spec 5994 0 5995
spec 5987 2128 5996
spec 5982 4076 5997
mp 2291 5998 2910
mp 4175 5999 4223
subst 5822 5836 5737 5976 6000
mp 5821 5835 6001
subst 5736 5738 5582 5820 6002
* 309 0
* 0 309
= 6004 6005
spec 72 331 306
spec 6006 279 6007
subst 5733 5734 5582 6003 6008
mp 5708 5732 6009
* 316 333
* 316 311
= 6012 0
+ 333 4075
* 316 6014
* 316 4075
= 6016 4075
* 316 279
= 6018 442
* 316 4080
= 6020 4080
+ 333 4080
* 316 6022
= 6023 5593
imp 6021 6024
imp 6019 6025
* 316 4088
= 6027 8
+ 333 4088
* 316 6029
+ 5583 8
= 6030 6031
imp 6028 6032
imp 6019 6033
all 6034
= 6018 20
* 316 4097
= 6037 8
+ 333 4097
* 316 6039
= 6040 251
imp 6038 6041
imp 6036 6042
all 6043
all 6044
* 316 1722
= 6046 251
imp 2168 6047
imp 6036 6048
all 6049
all 6050
all 6051
spec 2184 279 2185
spec 6052 4075 6053
spec 6045 442 6054
spec 6035 4075 6055
spec 6026 0 6056
= 6018 0
* 316 278
+ 6059 316
= 6060 0
+ 434 316
= 6062 0
+ 434 315
s 6064
= 6065 177
= 6064 0
+ 434 314
s 6068
= 6069 177
= 6068 0
+ 434 313
s 6072
= 6073 177
= 6072 0
+ 434 312
s 6076
= 6077 177
= 6076 0
+ 434 279
s 6080
= 6081 177
= 6080 0
+ 434 278
s 6084
= 6085 177
= 6084 0
+ 434 57
s 6088
= 6089 177
= 6088 0
+ 434 1
s 6092
= 6093 177
spec 3 434 306
refl 6093
law 6096
subst 6094 6092 434 6095 6097
addS 434 1
law 6099
subst 6091 6093 435 6098 6100
refl 6089
law 6102
subst 6090 6088 435 6101 6103
addS 434 57
law 6105
subst 6087 6089 436 6104 6106
refl 6085
law 6108
subst 6086 6084 436 6107 6109
addS 434 278
law 6111
subst 6083 6085 437 6110 6112
refl 6081
law 6114
subst 6082 6080 437 6113 6115
addS 434 279
law 6117
subst 6079 6081 438 6116 6118
refl 6077
law 6120
subst 6078 6076 438 6119 6121
addS 434 312
law 6123
subst 6075 6077 439 6122 6124
refl 6073
law 6126
subst 6074 6072 439 6125 6127
addS 434 313
law 6129
subst 6071 6073 440 6128 6130
refl 6069
law 6132
subst 6070 6068 440 6131 6133
addS 434 314
law 6135
subst 6067 6069 441 6134 6136
refl 6065
law 6138
subst 6066 6064 441 6137 6139
addS 434 315
law 6141
subst 6063 6065 442 6140 6142
= 6059 434
= 316 0
+ 434 0
= 6060 6146
imp 6145 6147
imp 6144 6148
= 6059 8
= 6060 11
imp 6145 6151
imp 6150 6152
all 6153
+ 6059 20
= 6155 11
imp 213 6156
imp 6150 6157
all 6158
all 6159
spec 220 6059 306
spec 6160 316 6161
spec 6154 434 6162
spec 6149 316 6163
= 6059 0
+ 2195 316
= 6166 0
+ 316 316
= 6168 0
+ 316 315
s 6170
= 6171 177
= 6170 0
+ 316 314
s 6174
= 6175 177
= 6174 0
+ 316 313
s 6178
= 6179 177
= 6178 0
s 1185
= 6182 177
refl 6182
law 6184
subst 6183 1185 430 1277 6185
addS 316 312
law 6187
subst 6181 6182 431 6186 6188
refl 6179
law 6190
subst 6180 6178 431 6189 6191
addS 316 313
law 6193
subst 6177 6179 432 6192 6194
refl 6175
law 6196
subst 6176 6174 432 6195 6197
addS 316 314
law 6199
subst 6173 6175 433 6198 6200
refl 6171
law 6202
subst 6172 6170 433 6201 6203
addS 316 315
law 6205
subst 6169 6171 434 6204 6206
= 6166 768
imp 6145 6208
imp 2196 6209
= 6166 11
imp 6145 6211
imp 2272 6212
all 6213
+ 2195 20
= 6215 11
imp 213 6216
imp 2272 6217
all 6218
all 6219
spec 220 2195 306
spec 6220 316 6221
spec 6214 316 6222
spec 6210 316 6223
mp 2196 6224 2234
mp 2292 6225 2314
subst 6167 6168 434 6207 6226
mulS 316 57
law 6228
subst 6165 6166 434 6227 6229
mp 6144 6164 6230
mp 2292 6231 2314
subst 6061 6062 442 6143 6232
mulS 316 278
law 6234
subst 6058 6060 442 6233 6235
mp 6019 6057 6236
* 316 2562
= 6238 2562
* 316 2569
= 6240 2569
* 316 4125
= 6242 4125
imp 6241 6243
imp 2133 6244
* 316 2580
= 6246 8
* 316 4132
= 6248 1073
imp 6247 6249
imp 2133 6250
all 6251
* 316 2592
= 6253 8
* 316 4140
= 6255 251
imp 6254 6256
imp 2155 6257
all 6258
all 6259
spec 2175 2562 2186
spec 6260 1 6261
spec 6252 2562 6262
spec 6245 8 6263
mp 2133 6264 2191
* 316 1039
= 6266 1039
* 316 1051
= 6268 1051
* 316 2678
= 6270 2678
imp 6269 6271
imp 2133 6272
* 316 1065
= 6274 8
* 316 2685
= 6276 1073
imp 6275 6277
imp 2133 6278
all 6279
* 316 1082
= 6281 8
* 316 2693
= 6283 251
imp 6282 6284
imp 2155 6285
all 6286
all 6287
spec 2175 1039 2186
spec 6288 1 6289
spec 6280 1039 6290
spec 6273 20 6291
mp 2133 6292 2191
* 316 1279
= 6294 1279
imp 2133 6295
imp 2133 6296
= 2132 8
= 6294 1073
imp 6298 6299
imp 2133 6300
all 6301
= 6294 251
imp 6298 6303
imp 2155 6304
all 6305
all 6306
spec 2175 1 2186
spec 6307 1 6308
spec 6302 1 6309
spec 6297 113 6310
mp 2133 6311 2191
mp 2133 6312 2191
mp 6267 6293 6313
mp 6239 6265 6314
mp 6017 6237 6315
= 333 6014
= 311 0
= 6012 618
imp 6318 6319
imp 2292 6320
= 319 0
* 316 319
= 6323 65
imp 6322 6324
imp 2297 6325
all 6326
spec 2308 333 2309
spec 6327 316 6328
spec 6321 6014 6329
mp 2292 6330 2314
* 279 4076
* 279 4075
= 6333 4075
* 279 4080
= 6335 4080
* 279 4083
= 6337 6022
imp 6336 6338
imp 1829 6339
* 279 4088
= 6341 8
* 279 4091
= 6343 2007
imp 6342 6344
imp 1829 6345
all 6346
* 279 4097
= 6348 8
* 279 4100
= 6350 251
imp 6349 6351
imp 2012 6352
all 6353
all 6354
spec 2025 4075 2026
spec 6355 279 6356
spec 6347 4075 6357
spec 6340 0 6358
mp 1829 6359 1849
* 279 2562
= 6361 2562
* 279 2569
= 6363 2569
* 279 4125
= 6365 4125
imp 6364 6366
imp 1582 6367
* 279 2580
= 6369 8
* 279 4132
= 6371 1073
imp 6370 6372
imp 1582 6373
all 6374
* 279 2592
= 6376 8
* 279 4140
= 6378 251
imp 6377 6379
imp 1604 6380
all 6381
all 6382
spec 1624 2562 1635
spec 6383 1 6384
spec 6375 2562 6385
spec 6368 8 6386
mp 1582 6387 1640
* 279 1039
= 6389 1039
* 279 1051
= 6391 1051
* 279 2678
= 6393 2678
imp 6392 6394
imp 1582 6395
* 279 1065
= 6397 8
* 279 2685
= 6399 1073
imp 6398 6400
imp 1582 6401
all 6402
* 279 1082
= 6404 8
* 279 2693
= 6406 251
imp 6405 6407
imp 1604 6408
all 6409
all 6410
spec 1624 1039 1635
spec 6411 1 6412
spec 6403 1039 6413
spec 6396 20 6414
mp 1582 6415 1640
* 279 1279
= 6417 1279
imp 1582 6418
imp 1582 6419
= 6417 1073
imp 1711 6421
imp 1582 6422
all 6423
= 6417 251
imp 1711 6425
imp 1604 6426
all 6427
all 6428
spec 1624 1 1635
spec 6429 1 6430
spec 6424 1 6431
spec 6420 113 6432
mp 1582 6433 1640
mp 1582 6434 1640
mp 6390 6416 6435
mp 6362 6388 6436
mp 6334 6360 6437
= 311 333
imp 105 6439
imp 1771 6440
spec 1885 0 1886
spec 1884 279 6442
spec 6441 4076 6443
mp 1771 6444 1852
mp 4175 6445 4223
subst 6318 6332 6014 6438 6446
mp 6317 6331 6447
subst 6013 6015 5584 6316 6448
* 311 0
* 0 311
= 6450 6451
spec 72 333 306
spec 6452 316 6453
subst 5711 6011 5584 6449 6454
mp 5707 6010 6455
subst 5581 5585 5342 5706 6456
mp 5556 5580 6457
* 312 311
* 312 319
= 6460 0
+ 311 2562
+ 54 6462
* 312 6463
* 312 6462
= 6465 5344
+ 319 2569
* 312 6467
= 6468 5350
+ 54 6467
* 312 6470
= 6471 5354
imp 6469 6472
imp 2927 6473
+ 362 2580
* 312 6475
= 6476 8
+ 54 6475
* 312 6478
= 6479 1073
imp 6477 6480
imp 2927 6481
all 6482
+ 341 2592
* 312 6484
= 6485 8
+ 54 6484
* 312 6487
= 6488 251
imp 6486 6489
imp 2941 6490
all 6491
all 6492
spec 2957 6462 2968
spec 6493 1 6494
spec 6483 5344 6495
spec 6474 0 6496
mp 2927 6497 2973
* 312 2562
= 6499 2562
* 312 279
= 6501 430
* 312 2569
= 6503 2569
+ 333 2569
* 312 6505
= 6506 5406
imp 6504 6507
imp 6502 6508
* 312 2580
= 6510 8
+ 333 2580
* 312 6512
= 6513 794
imp 6511 6514
imp 6502 6515
all 6516
= 6501 20
* 312 2592
= 6519 8
+ 333 2592
* 312 6521
= 6522 251
imp 6520 6523
imp 6518 6524
all 6525
all 6526
* 312 1722
= 6528 251
imp 2950 6529
imp 6518 6530
all 6531
all 6532
all 6533
spec 2966 279 2967
spec 6534 2562 6535
spec 6527 430 6536
spec 6517 2562 6537
spec 6509 8 6538
= 6501 0
* 312 278
+ 6541 312
= 6542 0
= 6541 316
= 312 0
= 6542 768
imp 6545 6546
imp 6544 6547
= 6541 8
= 6542 11
imp 6545 6550
imp 6549 6551
all 6552
+ 6541 20
= 6554 11
imp 213 6555
imp 6549 6556
all 6557
all 6558
spec 220 6541 306
spec 6559 312 6560
spec 6553 316 6561
spec 6548 312 6562
= 6541 0
+ 3005 312
= 6565 0
+ 312 312
= 6567 0
+ 312 279
s 6569
= 6570 177
= 6569 0
+ 312 278
s 6573
= 6574 177
= 6573 0
+ 312 57
s 6577
= 6578 177
= 6577 0
+ 312 1
s 6581
= 6582 177
spec 3 312 306
refl 6582
law 6585
subst 6583 6581 312 6584 6586
addS 312 1
law 6588
subst 6580 6582 313 6587 6589
refl 6578
law 6591
subst 6579 6577 313 6590 6592
addS 312 57
law 6594
subst 6576 6578 314 6593 6595
refl 6574
law 6597
subst 6575 6573 314 6596 6598
addS 312 278
law 6600
subst 6572 6574 315 6599 6601
refl 6570
law 6603
subst 6571 6569 315 6602 6604
addS 312 279
law 6606
subst 6568 6570 316 6605 6607
+ 312 0
= 6565 6609
imp 6545 6610
imp 3006 6611
= 3005 8
= 6565 11
imp 6545 6614
imp 6613 6615
all 6616
+ 3005 20
= 6618 11
imp 213 6619
imp 6613 6620
all 6621
all 6622
spec 220 3005 306
spec 6623 312 6624
spec 6617 312 6625
spec 6612 312 6626
mp 3006 6627 3042
mp 3067 6628 3086
subst 6566 6567 316 6608 6629
mulS 312 57
law 6631
subst 6564 6565 316 6630 6632
mp 6544 6563 6633
mp 3067 6634 3086
subst 6543 1185 430 1277 6635
mulS 312 278
law 6637
subst 6540 6542 430 6636 6638
mp 6502 6539 6639
* 312 2678
= 6641 2678
imp 3008 6642
imp 2927 6643
* 312 2685
= 6645 1073
imp 3014 6646
imp 2927 6647
all 6648
* 312 2693
= 6650 251
imp 3023 6651
imp 2941 6652
all 6653
all 6654
spec 2957 1039 2968
spec 6655 1 6656
spec 6649 1039 6657
spec 6644 20 6658
mp 2927 6659 2973
mp 3004 6660 3063
mp 6500 6640 6661
mp 6466 6498 6662
= 311 6463
= 6460 1190
imp 6322 6665
imp 3067 6666
= 362 0
* 312 362
= 6669 65
imp 6668 6670
imp 3071 6671
all 6672
spec 3080 311 3081
spec 6673 312 6674
spec 6667 6463 6675
mp 3067 6676 3086
* 279 2564
* 279 2563
= 6679 6462
* 279 2570
= 6681 6467
* 279 2574
= 6683 6470
imp 6682 6684
imp 1582 6685
* 279 2581
= 6687 8
* 279 2585
= 6689 1073
imp 6688 6690
imp 1582 6691
all 6692
* 279 2593
= 6694 8
* 279 2597
= 6696 251
imp 6695 6697
imp 1604 6698
all 6699
all 6700
spec 1624 2563 1635
spec 6701 1 6702
spec 6693 6462 6703
spec 6686 0 6704
mp 1582 6705 1640
* 279 2626
= 6707 6505
imp 6364 6708
imp 1829 6709
* 279 2634
= 6711 2007
imp 6370 6712
imp 1829 6713
all 6714
* 279 2644
= 6716 251
imp 6377 6717
imp 2012 6718
all 6719
all 6720
spec 2025 2562 2026
spec 6721 279 6722
spec 6715 2562 6723
spec 6710 8 6724
mp 1829 6725 1849
mp 6362 6726 6436
mp 6680 6706 6727
= 319 333
imp 213 6729
imp 1771 6730
= 362 65
imp 2737 6732
imp 1874 6733
all 6734
spec 1885 8 1886
spec 6735 279 6736
spec 6731 2564 6737
mp 1771 6738 1852
mp 2728 6739 2862
subst 6322 6678 6463 6728 6740
mp 6664 6677 6741
subst 6461 6464 5345 6663 6742
* 319 0
* 0 319
= 6744 6745
spec 72 311 306
spec 6746 312 6747
subst 5559 6459 5345 6743 6748
mp 5555 6458 6749
subst 5340 5346 5077 5554 6750
mp 5315 5339 6751
* 322 290
* 322 284
= 6754 0
+ 1891 57
+ 2124 6756
+ 1003 6757
+ 54 6758
* 322 6759
* 322 6758
= 6761 5080
+ 1899 57
+ 1891 6763
+ 225 6764
* 322 6765
= 6766 5089
+ 54 6765
* 322 6768
= 6769 5093
imp 6767 6770
imp 3450 6771
+ 1910 57
+ 1899 6773
+ 488 6774
* 322 6775
= 6776 8
+ 54 6775
* 322 6778
= 6779 1073
imp 6777 6780
imp 3450 6781
all 6782
+ 1922 57
+ 1910 6784
+ 505 6785
* 322 6786
= 6787 8
+ 54 6786
* 322 6789
= 6790 251
imp 6788 6791
imp 3466 6792
all 6793
all 6794
spec 3482 6758 3483
spec 6795 1 6796
spec 6783 5080 6797
spec 6772 0 6798
mp 3450 6799 3488
* 322 6757
= 6801 5079
* 322 6764
= 6803 5088
+ 54 6764
* 322 6805
= 6806 5153
imp 6804 6807
imp 3450 6808
* 322 6774
= 6810 8
+ 54 6774
* 322 6812
= 6813 1073
imp 6811 6814
imp 3450 6815
all 6816
* 322 6785
= 6818 8
+ 54 6785
* 322 6820
= 6821 251
imp 6819 6822
imp 3466 6823
all 6824
all 6825
spec 3482 6757 3483
spec 6826 1 6827
spec 6817 5079 6828
spec 6809 8 6829
mp 3450 6830 3488
* 322 6756
= 6832 5078
* 322 6763
= 6834 5087
+ 61 6763
* 322 6836
= 6837 5211
imp 6835 6838
imp 3380 6839
* 322 6773
= 6841 8
+ 61 6773
* 322 6843
= 6844 863
imp 6842 6845
imp 3380 6846
all 6847
= 3287 20
* 322 6784
= 6850 8
+ 61 6784
* 322 6852
= 6853 251
imp 6851 6854
imp 6849 6855
all 6856
all 6857
* 322 2018
= 6859 251
imp 3145 6860
imp 6849 6861
all 6862
all 6863
all 6864
spec 3161 57 3162
spec 6865 6756 6866
spec 6858 322 6867
spec 6848 5078 6868
spec 6840 20 6869
mp 3380 6870 3400
+ 61 57
* 322 6872
= 6873 5280
imp 3380 6874
imp 3380 6875
= 6873 863
imp 3385 6877
imp 3380 6878
all 6879
= 6873 251
imp 3385 6881
imp 6849 6882
all 6883
all 6884
spec 6865 57 6866
spec 6885 322 6886
spec 6880 322 6887
spec 6876 113 6888
mp 3380 6889 3400
mp 3380 6890 3400
mp 6833 6871 6891
mp 6802 6831 6892
mp 6762 6800 6893
= 290 6759
= 6754 854
imp 2298 6896
imp 3264 6897
= 366 0
* 322 366
= 6900 65
imp 6899 6901
imp 3559 6902
all 6903
spec 3571 290 3572
spec 6904 322 6905
spec 6898 6759 6906
mp 3264 6907 3403
+ 2124 1892
+ 1003 6909
+ 54 6910
+ 6911 2321
+ 6910 2320
= 6913 6758
+ 1891 1900
+ 225 6915
+ 6916 2328
= 6917 6765
+ 54 6916
+ 6919 2332
= 6920 6768
imp 6918 6921
imp 1047 6922
+ 1899 1911
+ 488 6924
+ 6925 2340
= 6926 8
+ 54 6925
+ 6928 2344
= 6929 1073
imp 6927 6930
imp 1047 6931
all 6932
+ 1910 1923
+ 505 6934
+ 6935 2353
= 6936 8
+ 54 6935
+ 6938 2357
= 6939 251
imp 6937 6940
imp 1078 6941
all 6942
all 6943
* 57 567
+ 6945 1
+ 1922 6946
+ 529 6947
+ 6948 113
= 6949 8
+ 54 6948
+ 6951 813
= 6952 251
imp 6950 6953
imp 1078 6954
all 6955
all 6956
all 6957
spec 1115 6910 1116
spec 6958 2320 6959
spec 6944 1 6960
spec 6933 6758 6961
spec 6923 0 6962
mp 1047 6963 1122
+ 6909 2319
= 6965 6757
+ 6915 2327
= 6967 6764
+ 54 6915
+ 6969 2391
= 6970 6805
imp 6968 6971
imp 1047 6972
+ 6924 2339
= 6974 8
+ 54 6924
+ 6976 2399
= 6977 1073
imp 6975 6978
imp 1047 6979
all 6980
+ 6934 2352
= 6982 8
+ 54 6934
+ 6984 2410
= 6985 251
imp 6983 6986
imp 1078 6987
all 6988
all 6989
+ 6947 113
= 6991 8
+ 54 6947
+ 6993 813
= 6994 251
imp 6992 6995
imp 1078 6996
all 6997
all 6998
all 6999
spec 1115 6909 1116
spec 7000 2319 7001
spec 6990 1 7002
spec 6981 6757 7003
spec 6973 8 7004
mp 1047 7005 1122
+ 1892 2125
= 7007 6756
+ 1900 2134
= 7009 6763
+ 61 1900
+ 7011 2461
= 7012 6836
imp 7010 7013
imp 2387 7014
+ 1911 2144
= 7016 8
+ 61 1911
+ 7018 2469
= 7019 2401
imp 7017 7020
imp 2387 7021
all 7022
+ 1923 2156
= 7024 8
+ 61 1923
+ 7026 2478
= 7027 251
imp 7025 7028
imp 2406 7029
all 7030
all 7031
+ 6946 113
= 7033 8
+ 61 6946
+ 7035 813
= 7036 251
imp 7034 7037
imp 2406 7038
all 7039
all 7040
all 7041
spec 2435 1892 2448
spec 7042 2125 7043
spec 7032 57 7044
spec 7023 6756 7045
spec 7015 20 7046
mp 2387 7047 2454
+ 2002 2267
= 7049 6872
imp 2502 7050
imp 2387 7051
= 7049 2401
imp 2507 7053
imp 2387 7054
all 7055
= 7049 251
imp 2507 7057
imp 2406 7058
all 7059
all 7060
+ 2002 813
= 7062 251
imp 1526 7063
imp 2406 7064
all 7065
all 7066
all 7067
spec 2435 1 2448
spec 7068 57 7069
spec 7061 57 7070
spec 7056 57 7071
spec 7052 113 7072
mp 2387 7073 2454
mp 2502 7074 2530
mp 7008 7048 7075
mp 6966 7006 7076
mp 6914 6964 7077
= 214 6911
+ 1003 6916
= 244 7080
+ 7080 0
= 284 7082
imp 2539 7083
imp 7081 7084
= 366 11
imp 2539 7086
imp 2548 7087
all 7088
= 242 8
+ 242 20
= 7091 11
imp 213 7092
imp 7090 7093
all 7094
all 7095
spec 220 214 306
spec 7096 57 7097
spec 7089 6911 7098
spec 7085 2321 7099
= 244 0
+ 1895 2561
+ 1894 2560
= 7103 6910
+ 1902 2568
= 7105 6916
+ 1905 2573
= 7107 6919
imp 7106 7108
imp 1047 7109
+ 1913 2579
= 7111 8
+ 1916 2584
= 7113 1073
imp 7112 7114
imp 1047 7115
all 7116
+ 1925 2591
= 7118 8
+ 1928 2596
= 7120 251
imp 7119 7121
imp 1078 7122
all 7123
all 7124
+ 551 6946
+ 529 7126
+ 7127 113
= 7128 8
+ 54 7127
+ 7130 813
= 7131 251
imp 7129 7132
imp 1078 7133
all 7134
all 7135
all 7136
spec 1115 1894 1116
spec 7137 2560 7138
spec 7125 1 7139
spec 7117 6910 7140
spec 7110 0 7141
mp 1047 7142 1122
+ 1893 2316
= 7144 6909
+ 1901 2325
= 7146 6915
+ 1944 2625
= 7148 6969
imp 7147 7149
imp 1047 7150
+ 1912 2337
= 7152 8
+ 1951 2633
= 7154 1073
imp 7153 7155
imp 1047 7156
all 7157
+ 1924 2350
= 7159 8
+ 1959 2643
= 7161 251
imp 7160 7162
imp 1078 7163
all 7164
all 7165
+ 7126 113
= 7167 8
+ 54 7126
+ 7169 813
= 7170 251
imp 7168 7171
imp 1078 7172
all 7173
all 7174
all 7175
spec 1115 1893 1116
spec 7176 2316 7177
spec 7166 1 7178
spec 7158 6909 7179
spec 7151 8 7180
mp 1047 7181 1122
+ 1892 1039
= 7183 1892
+ 1900 1051
= 7185 1900
+ 1975 2460
= 7187 7011
imp 7186 7188
imp 2502 7189
+ 1911 1065
= 7191 8
+ 1982 2468
= 7193 2401
imp 7192 7194
imp 2502 7195
all 7196
+ 1923 1082
= 7198 8
+ 1990 2477
= 7200 251
imp 7199 7201
imp 2640 7202
all 7203
all 7204
+ 54 6946
+ 7206 2018
= 7207 251
imp 7034 7208
imp 2640 7209
all 7210
all 7211
all 7212
spec 2666 1892 2667
spec 7213 1039 7214
spec 7205 57 7215
spec 7197 1892 7216
spec 7190 20 7217
mp 2502 7218 2530
+ 2002 1279
= 7220 2002
imp 1047 7221
imp 2387 7222
= 7220 2401
imp 2709 7224
imp 2387 7225
all 7226
= 7220 251
imp 2709 7228
imp 2406 7229
all 7230
all 7231
spec 7068 1 7069
spec 7232 57 7233
spec 7227 1 7234
spec 7223 113 7235
mp 2387 7236 2454
mp 1047 7237 1122
mp 7184 7219 7238
mp 7145 7182 7239
mp 7104 7143 7240
= 128 2050
+ 2050 0
= 244 7243
imp 2737 7244
imp 7242 7245
= 365 11
imp 2037 7247
imp 2742 7248
all 7249
= 240 8
+ 240 20
= 7252 11
imp 213 7253
imp 7251 7254
all 7255
all 7256
spec 220 113 306
spec 7257 20 7258
spec 7250 1895 7259
spec 7246 2561 7260
mp 2036 7261 2108
mp 2729 7262 2811
subst 7101 7102 6911 7241 7263
mp 7079 7100 7264
mp 2535 7265 2908
subst 2298 6912 6759 7078 7266
mp 6895 6908 7267
subst 6755 6760 5081 6894 7268
* 284 0
* 0 284
= 7270 7271
spec 72 290 306
spec 7272 322 7273
subst 5318 6753 5081 7269 7274
mp 5314 6752 7275
subst 5061 5082 4842 5313 7276
mp 5060 5074 7277
subst 4838 4843 4252 5059 7278
spec 223 339 306
subst 4835 4836 4252 7279 7280
mp 4808 4834 7281
+ 1003 4254
+ 54 7283
+ 450 2562
+ 54 7285
+ 7284 7286
+ 7283 7285
= 7288 4255
+ 225 4266
+ 455 2569
+ 7290 7291
= 7292 4267
+ 54 7290
+ 54 7291
+ 7294 7295
= 7296 4271
imp 7293 7297
imp 1047 7298
+ 488 4282
+ 4280 2580
+ 7300 7301
= 7302 8
+ 54 7300
+ 54 7301
+ 7304 7305
= 7306 1073
imp 7303 7307
imp 1047 7308
all 7309
+ 505 4300
+ 4298 2592
+ 7311 7312
= 7313 8
+ 54 7311
+ 54 7312
+ 7315 7316
= 7317 251
imp 7314 7318
imp 1078 7319
all 7320
all 7321
+ 2364 449
+ 551 7323
+ 529 7324
+ 7325 113
= 7326 8
+ 54 7325
+ 7328 813
= 7329 251
imp 7327 7330
imp 1078 7331
all 7332
all 7333
all 7334
spec 1115 7283 1116
spec 7335 7285 7336
spec 7322 1 7337
spec 7310 4255 7338
spec 7299 0 7339
mp 1047 7340 1122
+ 4254 2562
= 7342 4254
+ 1 438
= 7344 438
+ 4266 2569
= 7346 4266
+ 54 4266
+ 4362 2569
+ 7348 7349
= 7350 4363
imp 7347 7351
imp 7345 7352
+ 4282 2580
= 7354 8
+ 54 4282
+ 4362 2580
+ 7356 7357
+ 4362 8
= 7358 7359
imp 7355 7360
imp 7345 7361
all 7362
= 7344 20
+ 4300 2592
= 7365 8
+ 54 4300
+ 4362 2592
+ 7367 7368
= 7369 251
imp 7366 7370
imp 7364 7371
all 7372
all 7373
+ 7324 113
= 7375 8
+ 54 7324
+ 7377 4391
= 7378 251
imp 7376 7379
imp 7364 7380
all 7381
all 7382
all 7383
+ 583 4391
= 7385 251
imp 245 7386
imp 7364 7387
all 7388
all 7389
all 7390
all 7391
spec 602 438 603
spec 7392 4254 7393
spec 7384 2562 7394
spec 7374 438 7395
spec 7363 4254 7396
spec 7353 8 7397
spec 6 438 306
mp 7345 7398 7399
+ 4253 1039
= 7401 4253
+ 4265 1051
= 7403 4265
+ 4591 2678
= 7405 4591
imp 7404 7406
imp 1047 7407
+ 4281 1065
= 7409 8
+ 4599 2685
= 7411 1073
imp 7410 7412
imp 1047 7413
all 7414
+ 4299 1082
= 7416 8
+ 4608 2693
= 7418 251
imp 7417 7419
imp 1078 7420
all 7421
all 7422
+ 7323 113
= 7424 8
+ 54 7323
+ 7426 813
= 7427 251
imp 7425 7428
imp 1078 7429
all 7430
all 7431
all 7432
spec 1115 4253 1116
spec 7433 1039 7434
spec 7423 1 7435
spec 7415 4253 7436
spec 7408 20 7437
mp 1047 7438 1122
= 4715 449
+ 4634 1279
= 7441 4634
imp 7440 7442
imp 1047 7443
= 4715 8
= 7441 1073
imp 7445 7446
imp 1047 7447
all 7448
= 7441 251
imp 7445 7450
imp 1078 7451
all 7452
all 7453
+ 449 113
= 7455 8
+ 4634 813
= 7457 251
imp 7456 7458
imp 1078 7459
all 7460
all 7461
all 7462
spec 1115 449 1116
spec 7463 1 7464
spec 7454 1 7465
spec 7449 449 7466
spec 7444 113 7467
mp 1047 7468 1122
mp 7440 7469 4718
mp 7402 7439 7470
mp 7343 7400 7471
mp 7289 7341 7472
= 450 7286
= 449 7284
+ 1003 7290
= 449 7476
= 455 0
+ 7476 0
= 456 7479
imp 7478 7480
imp 7477 7481
= 449 8
= 4280 0
= 4817 11
imp 7484 7485
imp 7483 7486
all 7487
+ 449 20
= 7489 11
imp 213 7490
imp 7483 7491
all 7492
all 7493
spec 220 449 306
spec 7494 450 7495
spec 7488 7284 7496
spec 7482 7286 7497
= 449 7283
= 449 0
= 449 2867
imp 7500 7501
spec 229 449 2870
spec 7502 7283 7503
= 449 4254
= 449 226
imp 7500 7506
spec 2879 449 2880
spec 7507 4254 7508
= 449 4253
= 449 2876
imp 7500 7511
spec 2889 449 2890
spec 7512 4253 7513
= 449 449
= 449 2886
imp 7500 7516
spec 2899 449 2900
spec 7517 449 7518
refl 449
law 7520
mp 7515 7519 7521
mp 7510 7514 7522
mp 7505 7509 7523
mp 7499 7504 7524
mp 7475 7498 7525
* 438 2564
* 438 2563
= 7528 7285
* 438 1
= 7530 1
* 438 2570
= 7532 7291
* 438 2574
= 7534 7295
imp 7533 7535
imp 7531 7536
* 438 2581
= 7538 8
* 438 2585
= 7540 1073
imp 7539 7541
imp 7531 7542
all 7543
= 7530 20
* 438 2593
= 7546 8
* 438 2597
= 7548 251
imp 7547 7549
imp 7545 7550
all 7551
all 7552
= 4280 8
* 438 813
= 7555 251
imp 7554 7556
imp 7545 7557
all 7558
all 7559
all 7560
= 4298 20
* 438 267
= 7563 251
imp 7554 7564
imp 7562 7565
all 7566
all 7567
all 7568
all 7569
spec 276 438 306
spec 7570 1 7571
spec 7561 2563 7572
spec 7553 1 7573
spec 7544 7285 7574
spec 7537 0 7575
spec 52 438 306
mp 7531 7576 7577
* 438 2562
= 7579 2562
* 438 57
= 7581 438
* 438 2569
= 7583 2569
* 438 2626
= 7585 7349
imp 7584 7586
imp 7582 7587
* 438 2580
= 7589 8
* 438 2634
= 7591 7359
imp 7590 7592
imp 7582 7593
all 7594
= 7581 20
* 438 2592
= 7597 8
* 438 2644
= 7599 251
imp 7598 7600
imp 7596 7601
all 7602
all 7603
* 438 2018
= 7605 251
imp 7554 7606
imp 7596 7607
all 7608
all 7609
all 7610
spec 7570 57 7571
spec 7611 2562 7612
spec 7604 438 7613
spec 7595 2562 7614
spec 7588 8 7615
spec 59 438 306
mp 7582 7616 7617
* 438 1039
= 7619 1039
* 438 1051
= 7621 1051
* 438 2678
= 7623 2678
imp 7622 7624
imp 7531 7625
* 438 1065
= 7627 8
* 438 2685
= 7629 1073
imp 7628 7630
imp 7531 7631
all 7632
* 438 1082
= 7634 8
* 438 2693
= 7636 251
imp 7635 7637
imp 7545 7638
all 7639
all 7640
spec 7561 1039 7572
spec 7641 1 7642
spec 7633 1039 7643
spec 7626 20 7644
mp 7531 7645 7577
* 438 1279
= 7647 1279
imp 7531 7648
imp 7531 7649
= 7530 8
= 7647 1073
imp 7651 7652
imp 7531 7653
all 7654
= 7647 251
imp 7651 7656
imp 7545 7657
all 7658
all 7659
spec 7561 1 7572
spec 7660 1 7661
spec 7655 1 7662
spec 7650 113 7663
mp 7531 7664 7577
mp 7531 7665 7577
mp 7620 7646 7666
mp 7580 7618 7667
mp 7529 7578 7668
= 438 438
= 455 4362
imp 213 7671
imp 7670 7672
= 438 8
= 4280 65
imp 2737 7675
imp 7674 7676
all 7677
= 455 65
imp 213 7679
imp 7674 7680
all 7681
all 7682
spec 238 438 306
spec 7683 8 7684
spec 7678 438 7685
spec 7673 2564 7686
refl 438
law 7688
mp 7670 7687 7689
mp 2728 7690 2862
subst 7478 7527 7286 7669 7691
mp 7474 7526 7692
subst 4811 7287 4256 7473 7693
mp 4807 7282 7694
subst 458 4257 479 4806 7695
subst 458 479 423 4247 7696
mp 453 454 7697
intro 7698
mp 357 427 7699
+ 347 0
= 7701 323
imp 7702 95
all 7703
imp 7704 95
+ 346 0
= 7706 321
imp 7707 95
all 7708
imp 7709 95
+ 376 0
= 7711 364
imp 7712 95
all 7713
imp 7714 95
+ 377 0
= 7716 8
imp 7717 95
all 7718
imp 7719 95
+ 364 8
= 383 7721
imp 7722 95
all 7723
imp 7724 95
imp 7720 7725
imp 7715 7726
+ 1022 0
= 7728 399
imp 7729 95
all 7730
imp 7731 95
+ 1024 0
+ 399 8
= 7733 7734
imp 7735 95
all 7736
imp 7737 95
imp 109 7738
imp 7732 7739
all 7740
* 279 567
* 7742 279
* 400 316
+ 7743 7744
* 240 312
+ 7745 7746
+ 7747 0
= 7748 113
imp 7749 95
all 7750
imp 7751 95
+ 7747 20
+ 7753 0
= 7754 136
imp 7755 95
all 7756
imp 7757 95
imp 109 7758
imp 7752 7759
all 7760
all 7761
spec 145 420 306
spec 7762 337 7763
spec 7741 422 7764
spec 7727 338 7765
+ 345 0
= 7767 320
imp 7768 95
all 7769
imp 7770 95
+ 344 0
= 7772 318
imp 7773 95
all 7774
imp 7775 95
+ 374 0
= 7777 361
imp 7778 95
all 7779
imp 7780 95
+ 375 0
= 7782 8
imp 7783 95
all 7784
imp 7785 95
+ 361 8
= 7711 7787
imp 7788 95
all 7789
imp 7790 95
imp 7786 7791
imp 7781 7792
+ 1020 0
= 7794 397
imp 7795 95
all 7796
imp 7797 95
+ 1319 0
+ 397 8
= 7799 7800
imp 7801 95
all 7802
imp 7803 95
imp 109 7804
imp 7798 7805
all 7806
+ 7745 0
= 7808 113
imp 7809 95
all 7810
imp 7811 95
+ 7745 20
+ 7813 0
= 7814 136
imp 7815 95
all 7816
imp 7817 95
imp 109 7818
imp 7812 7819
all 7820
all 7821
spec 145 418 306
spec 7822 335 7823
spec 7807 419 7824
spec 7793 336 7825
+ 343 0
= 7827 317
imp 7828 95
all 7829
imp 7830 95
+ 342 0
= 7832 310
imp 7833 95
all 7834
imp 7835 95
+ 372 0
= 7837 359
imp 7838 95
all 7839
imp 7840 95
+ 373 0
= 7842 8
imp 7843 95
all 7844
imp 7845 95
+ 359 8
= 7777 7847
imp 7848 95
all 7849
imp 7850 95
imp 7846 7851
imp 7841 7852
+ 1018 0
= 7854 395
imp 7855 95
all 7856
imp 7857 95
+ 1560 0
+ 395 8
= 7859 7860
imp 7861 95
all 7862
imp 7863 95
imp 109 7864
imp 7858 7865
all 7866
+ 7743 0
= 7868 113
imp 7869 95
all 7870
imp 7871 95
+ 7743 20
+ 7873 0
= 7874 136
imp 7875 95
all 7876
imp 7877 95
imp 109 7878
imp 7872 7879
all 7880
all 7881
spec 145 416 306
spec 7882 332 7883
spec 7867 417 7884
spec 7853 334 7885
= 1830 279
imp 7887 95
all 7888
imp 7889 95
+ 341 0
= 7891 309
imp 7892 95
all 7893
imp 7894 95
+ 371 0
= 7896 358
imp 7897 95
all 7898
imp 7899 95
= 1830 8
imp 7901 95
all 7902
imp 7903 95
* 358 8
= 7837 7905
imp 7906 95
all 7907
imp 7908 95
imp 7904 7909
imp 7900 7910
+ 1017 0
= 7912 394
imp 7913 95
all 7914
imp 7915 95
* 1017 20
+ 7917 0
* 394 8
= 7918 7919
imp 7920 95
all 7921
imp 7922 95
imp 109 7923
imp 7916 7924
all 7925
+ 7742 0
= 7927 113
imp 7928 95
all 7929
imp 7930 95
* 7742 20
+ 7932 0
= 7933 149
imp 7934 95
all 7935
imp 7936 95
imp 109 7937
imp 7931 7938
all 7939
all 7940
spec 158 362 306
spec 7941 331 7942
spec 7926 279 7943
spec 7911 279 7944
mp 7895 7945 306
spec 98 279 306
mp 7890 7946 7947
mp 7836 7886 7948
= 768 316
imp 7950 95
all 7951
imp 7952 95
+ 290 0
= 7954 311
imp 7955 95
all 7956
imp 7957 95
+ 284 0
= 7959 319
imp 7960 95
all 7961
imp 7962 95
= 768 8
imp 7964 95
all 7965
imp 7966 95
* 319 8
= 7842 7968
imp 7969 95
all 7970
imp 7971 95
imp 7967 7972
imp 7963 7973
+ 366 0
= 7975 362
imp 7976 95
all 7977
imp 7978 95
* 366 20
+ 7980 0
* 362 8
= 7981 7982
imp 7983 95
all 7984
imp 7985 95
imp 109 7986
imp 7979 7987
all 7988
+ 400 0
= 7990 113
imp 7991 95
all 7992
imp 7993 95
* 400 20
+ 7995 0
= 7996 149
imp 7997 95
all 7998
imp 7999 95
imp 109 8000
imp 7994 8001
all 8002
all 8003
spec 158 280 306
spec 8004 333 8005
spec 7989 316 8006
spec 7974 316 8007
mp 7958 8008 306
spec 98 316 306
mp 7953 8009 8010
mp 7831 7949 8011
mp 7776 7826 8012
= 6609 312
imp 8014 95
all 8015
imp 8016 95
= 114 319
imp 8018 95
all 8019
imp 8020 95
= 129 362
imp 8022 95
all 8023
imp 8024 95
= 6609 8
imp 8026 95
all 8027
imp 8028 95
= 7782 7982
imp 8030 95
all 8031
imp 8032 95
imp 8029 8033
imp 8025 8034
+ 241 0
= 8036 341
imp 8037 95
all 8038
imp 8039 95
* 241 20
+ 8041 0
* 341 8
= 8042 8043
imp 8044 95
all 8045
imp 8046 95
imp 109 8047
imp 8040 8048
all 8049
+ 240 0
= 8051 113
imp 8052 95
all 8053
imp 8054 95
* 240 20
+ 8056 0
= 8057 149
imp 8058 95
all 8059
imp 8060 95
imp 109 8061
imp 8055 8062
all 8063
all 8064
spec 158 20 306
spec 8065 311 8066
spec 8050 312 8067
spec 8035 312 8068
mp 8021 8069 306
spec 98 312 306
mp 8017 8070 8071
mp 7771 8013 8072
mp 7710 7766 8073
= 3381 322
imp 8075 95
all 8076
imp 8077 95
= 293 366
imp 8079 95
all 8080
imp 8081 95
= 3381 8
imp 8083 95
all 8084
imp 8085 95
* 366 8
= 7716 8087
imp 8088 95
all 8089
imp 8090 95
imp 8086 8091
imp 8082 8092
* 279 284
s 8094
+ 8095 0
= 8096 400
imp 8097 95
all 8098
imp 8099 95
* 8095 20
+ 8101 0
* 400 8
= 8102 8103
imp 8104 95
all 8105
imp 8106 95
imp 109 8107
imp 8100 8108
all 8109
* 279 366
s 8111
+ 8112 0
= 8113 113
imp 8114 95
all 8115
imp 8116 95
* 8112 20
+ 8118 0
= 8119 149
imp 8120 95
all 8121
imp 8122 95
imp 109 8123
imp 8117 8124
all 8125
all 8126
spec 158 421 306
spec 8127 290 8128
spec 8110 322 8129
spec 8093 322 8130
mp 288 8131 306
spec 98 322 306
mp 8078 8132 8133
mp 7705 8074 8134
mp 353 7700 8135
mp 330 340 8136
intro 8137
mp 289 308 8138
intro 8139
intro 8140
intro 8141
gen 8142
gen 8143
gen 8144
gen 8145
intro 8146
* 241 8
+ 8148 128
* 240 8149
= 8150 0
* 262 0
+ 8152 264
* 240 241
* 8154 8
* 240 128
+ 8155 8156
= 8157 0
+ 76 264
+ 149 8156
+ 149 0
= 8160 8161
refl 8159
law 8163
subst 8162 264 8 306 8164
+ 70 8156
= 8157 8166
refl 8153
law 8168
subst 8167 262 20 306 8169
subst 8158 8159 251 8165 8170
* 128 241
* 0 8172
* 113 241
+ 8173 8174
= 0 8157
+ 8173 264
* 241 240
* 8 8178
+ 8179 8156
+ 8179 0
= 8180 8181
* 0 240
= 246 8183
spec 72 241 306
spec 8184 113 8185
refl 8177
law 8187
subst 8182 264 8174 8186 8188
+ 0 8156
= 8157 8190
= 8155 0
* 8172 0
* 8178 8
= 8194 0
* 0 241
* 128 8196
* 8 240
* 241 8198
= 8199 0
* 0 128
* 8201 241
* 8 241
* 8203 0
* 8 248
= 8204 8205
spec 92 0 306
spec 91 128 8207
spec 8206 241 8208
* 266 241
* 8148 240
= 8211 8183
= 248 8196
spec 72 128 306
spec 8213 0 8214
refl 8210
law 8216
subst 8212 266 8201 8215 8217
= 0 8211
* 8148 0
* 241 65
= 8220 8221
* 240 8
* 8223 0
* 240 65
= 8224 8225
all 8226
spec 92 128 306
spec 8227 0 8228
spec 8222 241 8229
subst 8219 8210 8197 8230 8217
subst 8200 8210 8202 8218 8231
subst 8200 8202 8173 8209 8232
* 128 248
* 241 8223
= 8235 248
spec 8184 0 8185
refl 8234
law 8238
subst 8236 248 8196 8237 8239
* 8178 0
* 241 246
= 8241 8242
spec 8227 241 8228
spec 8243 0 8244
subst 8195 8234 8197 8240 8245
subst 8195 8197 8173 8233 8246
= 8155 70
spec 8184 128 8185
refl 8152
law 8250
subst 8248 262 8172 8249 8251
subst 8192 8193 8173 8247 8252
subst 8191 8152 8173 8253 8169
subst 8158 8177 8175 8189 8254
subst 8176 8153 8175 8255 8169
+ 8201 113
* 241 8257
+ 8203 128
* 240 8259
= 8260 0
* 241 8201
+ 8262 264
* 240 8203
+ 8264 8156
= 8265 0
= 8265 8190
= 8264 0
* 0 262
* 8 8154
= 8270 65
refl 8269
law 8272
subst 8271 262 8172 8249 8273
* 8196 128
* 8198 0
* 8 246
= 8276 8277
spec 91 241 8207
spec 8278 128 8279
* 248 128
* 8223 241
= 8282 8196
refl 8281
law 8284
subst 8283 248 8196 8237 8285
= 0 8282
* 567 8
* 8288 0
* 567 65
= 8289 8290
all 8291
spec 92 241 306
spec 8292 0 8293
spec 8226 128 8294
subst 8287 8281 8262 8295 8285
subst 8268 8281 8275 8286 8296
subst 8268 8275 8269 8280 8297
subst 8268 8269 8173 8274 8298
refl 8263
law 8300
subst 8267 8262 8173 8299 8301
subst 8266 8177 8175 8189 8302
+ 8203 0
* 240 8304
+ 8264 246
= 8305 8306
* 567 11
* 567 0
+ 8288 8309
= 8308 8310
all 8311
spec 80 241 306
spec 8312 8201 8313
spec 8307 113 8314
subst 8261 8263 8175 8303 8315
= 8150 246
+ 0 128
= 8149 8318
refl 267
law 8320
subst 8319 266 8201 8215 8321
refl 268
law 8323
subst 8317 267 8257 8322 8324
subst 8151 8258 8175 8316 8325
subst 8151 8175 8153 8256 8326
subst 8151 8153 251 8171 8327
intro 8328
intro 8329
gen 8330
gen 8331
gen 8332
gen 8333
gen 8334
gen 8335
mp 277 8147 8336
intro 8337
+ 8288 241
+ 8223 128
+ 8339 8340
= 8341 0
* 242 0
+ 8343 244
+ 567 240
* 8345 8
+ 8346 365
= 8347 0
+ 76 244
+ 149 365
= 8350 8161
refl 8349
law 8352
subst 8351 244 8 306 8353
+ 70 365
= 8347 8355
refl 8344
law 8357
subst 8356 242 20 306 8358
subst 8348 8349 251 8354 8359
+ 113 128
+ 8183 8361
+ 8196 8362
= 0 8347
+ 8196 8183
+ 8365 8361
* 8 567
+ 8198 8367
+ 8368 0
+ 8367 0
+ 8198 8370
= 8369 8371
* 20 567
+ 8373 8
+ 8374 0
+ 8373 11
= 8375 8376
all 8377
spec 26 8196 306
spec 8378 8183 8379
spec 8372 8361 8380
+ 8365 244
+ 8368 365
= 8383 8369
+ 0 241
= 8036 8385
spec 18 128 306
spec 8386 113 8387
refl 8382
law 8389
subst 8384 244 8361 8388 8390
+ 0 365
= 8347 8392
= 8346 0
+ 241 240
* 8395 0
+ 240 567
* 8397 8
= 8398 0
+ 248 246
+ 8223 8288
= 8401 0
+ 8196 246
+ 8198 8288
+ 8198 0
= 8404 8405
* 0 567
= 8309 8407
spec 72 240 306
spec 8408 0 8409
refl 8403
law 8411
subst 8406 246 8183 8410 8412
+ 0 8288
= 8401 8414
refl 8400
law 8416
subst 8415 248 8196 8237 8417
subst 8402 8403 8365 8413 8418
* 8397 0
+ 246 8309
= 8420 8421
+ 567 8
* 8423 0
+ 8309 65
= 8424 8425
all 8426
spec 86 241 306
spec 8427 240 8428
spec 8422 0 8429
subst 8399 8400 8365 8419 8430
= 8346 70
+ 567 0
+ 0 567
= 8433 8434
spec 18 240 306
spec 8435 241 8436
refl 8343
law 8438
subst 8432 242 8395 8437 8439
subst 8394 8396 8365 8431 8440
subst 8393 8343 8365 8441 8358
subst 8348 8382 8366 8391 8442
subst 8348 8366 8363 8381 8443
subst 8364 8344 8363 8444 8358
+ 8183 128
+ 8196 113
+ 8446 8447
+ 8367 241
+ 8198 128
+ 8449 8450
= 8451 0
+ 8196 8361
+ 8183 8453
+ 8367 8405
= 8455 8371
v n8
* 20 8457
+ 8458 11
+ 8458 0
+ 8 8460
= 8459 8461
all 8462
spec 37 8183 306
spec 8463 8196 8464
spec 8456 8361 8465
+ 128 8447
+ 8183 8467
+ 241 8450
+ 8367 8469
= 8470 8370
= 8469 0
+ 8196 244
+ 8198 365
= 8474 8405
refl 8473
law 8476
subst 8475 244 8361 8388 8477
+ 241 8405
+ 8198 8036
= 8479 8480
+ 240 11
+ 8 8051
= 8482 8483
all 8484
spec 37 128 306
spec 8485 8196 8486
spec 8481 113 8487
subst 8472 8473 8453 8478 8488
refl 8468
law 8490
subst 8471 8467 8453 8489 8491
+ 8449 0
+ 8367 8036
= 8493 8494
+ 8458 8
+ 8496 0
= 8497 8459
all 8498
spec 26 8183 306
spec 8499 128 8500
spec 8495 8447 8501
subst 8452 8468 8454 8492 8502
subst 8452 8454 8363 8466 8503
+ 8446 249
+ 8449 8340
= 8506 8493
= 8340 8318
refl 249
law 8509
subst 8508 248 8196 8237 8510
refl 8505
law 8512
subst 8507 249 8447 8511 8513
+ 0 8340
= 8341 8515
= 8339 8385
refl 247
law 8518
subst 8517 246 8183 8410 8519
refl 250
law 8521
subst 8516 247 8446 8520 8522
subst 8342 8505 8448 8514 8523
subst 8342 8448 8363 8504 8524
subst 8342 8363 8344 8445 8525
subst 8342 8344 251 8360 8526
intro 8527
intro 8528
gen 8529
gen 8530
gen 8531
gen 8532
gen 8533
gen 8534
gen 8535
mp 261 8338 8536
intro 8537
* 128 113
= 8539 0
* 8 20
* 20 113
= 8542 76
refl 8541
law 8544
subst 8543 20 0 306 8545
= 8539 3091
refl 232
law 8548
subst 8547 113 8 306 8549
subst 8540 8541 65 8546 8550
intro 8551
intro 8552
gen 8553
gen 8554
gen 8555
gen 8556
mp 239 8538 8557
intro 8558
+ 488 8
= 0 8560
= 8560 0
spec 6 0 306
= 8560 16
refl 226
law 8565
subst 8564 225 1 2080 8566
subst 8562 5 0 8563 8567
subst 8561 226 0 8568 8566
subst 213 0 226 8569 306
intro 8570
gen 8571
gen 8572
gen 8573
mp 231 8559 8574
intro 8575
= 9 0
spec 18 0 306
spec 17 57 8578
+ 8 57
= 0 8580
= 8580 0
s 2
s 2822
= 8584 177
refl 8583
law 8586
subst 8585 2 0 4195 8587
addS 0 1
law 8589
subst 8582 8583 177 8588 8590
refl 3769
law 8592
subst 8581 3769 177 8591 8593
subst 8577 3769 222 8579 8594
gen 8595
mp 224 8576 8596
intro 8597
+ 8 20
+ 20 113
= 8600 28
refl 8599
law 8602
subst 8601 20 0 306 8603
+ 0 113
= 244 8605
refl 214
law 8607
subst 8606 113 8 306 8608
subst 7101 8599 11 8604 8609
intro 8610
intro 8611
gen 8612
gen 8613
gen 8614
gen 8615
mp 221 8598 8616
intro 8617
imp 188 95
spec 206 0 306
spec 205 8 8620
mp 8619 8621 306
mp 196 306 8622
intro 8623
dne 8624
intro 8625
gen 8626
gen 8627
mp 211 8618 8628
intro 8629
= 0 8
imp 8631 95
spec 199 0 306
spec 198 8 8633
imp 122 95
= 11 113
imp 8636 95
all 8637
imp 8638 95
imp 8635 8639
spec 190 8 306
spec 8640 0 8641
mp 184 8642 306
mp 188 8634 8643
imp 213 122
spec 111 8 306
spec 8645 0 8646
refl 0
law 8648
subst 8631 0 8 306 8649
mp 105 8647 8650
mp 109 306 8651
intro 8652
mp 8632 8644 8653
intro 8654
gen 8655
gen 8656
mp 207 8630 8657
intro 8658
s 113
+ 8660 0
= 8661 20
imp 8662 95
all 8663
imp 8664 95
spec 182 0 306
mp 176 8666 306
s 128
+ 8668 0
= 8669 113
imp 8670 95
all 8671
imp 8672 95
spec 8671 0 306
+ 8668 8
= 8675 0
= 0 113
= 0 134
refl 136
law 8679
subst 8678 136 20 306 8680
refl 20
law 8682
subst 8677 20 136 8681 8683
= 8675 129
= 0 20
refl 8
law 8687
subst 8686 8 177 306 8688
+ 57 8605
+ 113 177
+ 128 9
= 0 8692
= 8692 0
+ 113 222
+ 57 8
+ 128 8696
= 8697 0
+ 57 114
+ 128 8
+ 57 8700
= 8701 222
= 129 8318
spec 18 113 306
spec 8703 0 8704
refl 8699
law 8706
subst 8702 114 8605 8705 8707
+ 128 222
+ 57 129
= 8709 8710
+ 241 11
+ 8 8036
= 8712 8713
all 8714
spec 37 113 306
spec 8715 57 8716
spec 8711 0 8717
subst 8698 8699 8690 8708 8718
= 8692 129
refl 8691
law 8721
subst 8720 177 222 8595 8722
subst 8694 8695 8690 8719 8723
subst 8693 8691 8690 8724 8722
+ 3753 0
+ 57 128
+ 8727 8
= 8728 0
+ 8727 0
= 8730 8710
+ 8696 0
+ 57 11
= 8732 8733
all 8734
spec 26 57 306
spec 8735 113 8736
spec 8731 0 8737
subst 8729 8699 8690 8708 8738
= 8675 16
= 8668 0
+ 113 57
spec 8703 57 8704
+ 128 57
= 0 8744
= 8744 0
s 2066
+ 128 1
s 8748
= 8749 177
refl 8747
law 8751
subst 8750 2066 113 2068 8752
addS 113 1
law 8754
subst 8746 8747 8660 8753 8755
refl 8742
law 8757
subst 8745 8742 8660 8756 8758
subst 8741 8742 3753 8743 8759
refl 8661
law 8761
subst 8740 8660 3753 8760 8762
subst 8676 8726 8690 8739 8763
subst 8676 8690 8691 8725 8764
subst 8685 177 8 8689 8765
subst 8676 136 20 8684 8766
mp 8662 8674 8767
intro 8768
mp 8673 306 8769
intro 8770
gen 8771
mp 180 8667 8772
intro 8773
dne 8774
mp 8665 306 8775
intro 8776
= 113 114
subst 8631 0 1 306 8649
= 0 2066
refl 2765
law 8781
subst 8780 2765 20 2767 8782
subst 8778 1 0 8779 8783
subst 2737 28 8 306 8784
mp 40 306 8785
intro 8786
dne 8787
mp 8665 306 8788
intro 8789
mp 176 8777 8790
intro 8791
dne 8792
mp 8665 306 8793
intro 8794
gen 8795
mp 108 306 8796
intro 8797
dne 8798
intro 8799
intro 8800
gen 8801
gen 8802
mp 200 8659 8803
intro 8804
= 11 160
imp 8806 95
all 8807
imp 8808 95
imp 208 8809
all 8810
imp 190 8811
all 8812
imp 103 95
= 11 1
imp 8815 95
all 8816
imp 8817 95
imp 8814 8818
all 8819
ind 190
spec 103 0 306
mp 103 306 8822
intro 8823
dne 8824
intro 8825
gen 8826
mp 8820 8821 8827
= 28 8660
imp 8829 95
all 8830
imp 8831 95
= 11 8668
imp 8833 95
all 8834
imp 8835 95
spec 167 0 306
spec 166 20 8837
= 129 8
imp 8839 95
all 8840
imp 8841 95
imp 8842 95
= 11 128
imp 8844 95
all 8845
imp 8846 95
imp 8843 8847
spec 8848 0 306
= 8669 8
imp 8850 95
all 8851
imp 8852 95
= 8669 9
imp 8854 95
all 8855
imp 8856 95
imp 8842 8857
spec 167 20 306
spec 8858 0 8859
mp 122 8860 306
subst 8853 177 8 8689 8861
mp 8665 306 8862
intro 8863
mp 8635 8849 8864
mp 8639 8838 8865
subst 8836 177 8 8689 8866
mp 8832 306 8867
intro 8868
gen 8869
mp 180 8667 8870
intro 8871
dne 8872
mp 8809 306 8873
intro 8874
= 11 8660
imp 8876 95
all 8877
imp 8878 95
spec 103 9 306
subst 8879 1 0 8779 8880
mp 8809 306 8881
intro 8882
mp 176 8875 8883
intro 8884
dne 8885
intro 8886
gen 8887
intro 8888
gen 8889
mp 8813 8828 8890
mp 191 8805 8891
intro 8892
= 177 1
imp 8894 95
= 9 177
imp 8896 95
all 8897
imp 8898 95
imp 8895 8899
imp 182 8900
all 8901
= 1 1
imp 8903 95
= 1 177
imp 8905 95
all 8906
imp 8907 95
imp 8904 8908
ind 182
refl 1
law 8911
mp 8903 306 8912
intro 8913
dne 8914
intro 8915
mp 8909 8910 8916
= 177 177
spec 8897 0 306
refl 177
law 8920
mp 8918 8919 8921
intro 8922
intro 8923
intro 8924
gen 8925
mp 8902 8917 8926
mp 183 8893 8927
intro 8928
nz 0
law 8930
+ 8 177
= 8932 2822
+ 0 9
= 8934 2
= 9 1
imp 8935 8936
+ 0 160
= 8938 16
= 160 8
imp 8939 8940
all 8941
spec 49 177 306
spec 8942 1 8943
spec 8937 8 8944
+ 20 9
= 8946 0
+ 160 8
= 8948 0
= 0 2765
refl 2822
law 8951
subst 8950 2822 8 2824 8952
subst 8949 8 2822 8953 306
+ 57 16
= 0 8948
+ 3793 8
= 8957 0
+ 57 21
= 8959 222
= 28 45
spec 18 8 306
spec 8961 0 8962
refl 8733
law 8964
subst 8960 11 16 8963 8965
+ 3793 0
+ 57 28
= 8967 8968
spec 8735 8 8736
spec 8969 0 8970
subst 8958 8733 8955 8966 8971
= 8948 16
= 160 0
spec 8961 57 8962
+ 20 57
= 0 8976
= 8976 0
s 2765
= 8979 177
refl 8584
law 8981
subst 8980 2822 8 2824 8982
addS 8 1
law 8984
subst 8978 8584 9 8983 8985
refl 8580
law 8987
subst 8977 8580 9 8986 8988
subst 8974 8580 8696 8975 8989
refl 10
law 8991
subst 8973 9 8696 8990 8992
subst 8949 8732 8955 8972 8993
subst 8956 10 8955 8994 8992
+ 8 222
+ 20 8696
= 8997 0
+ 20 222
= 8999 8968
+ 113 11
+ 8 114
= 9001 9002
all 9003
spec 37 8 306
spec 9004 57 9005
spec 9000 0 9006
subst 8998 8733 8955 8966 9007
= 8946 28
refl 8932
law 9010
subst 9009 177 222 8595 9011
subst 8947 8996 8955 9008 9012
subst 8947 8955 10 8995 9013
subst 8947 10 2822 8954 9014
mp 8933 8945 9015
mp 8894 8931 9016
mp 95 306 9017
intro 9018
gen 9019
mp 171 306 9020
intro 9021
dne 9022
intro 9023
gen 9024
mp 174 8929 9025
intro 9026
= 8661 160
imp 9028 95
all 9029
imp 9030 95
spec 9029 0 306
+ 8660 8
= 9033 177
= 0 136
refl 28
law 9036
subst 9035 28 8 306 9037
subst 8686 8 28 9038 8688
= 9033 0
+ 57 45
s 28
s 136
= 0 9043
= 9043 0
+ 45 57
+ 8 113
+ 9047 57
= 9048 0
+ 0 3793
= 8996 8733
spec 37 0 306
spec 36 57 9052
spec 9051 20 9053
+ 0 8976
+ 8 8742
= 9056 11
= 114 8605
spec 18 20 306
spec 9058 57 9059
refl 9055
law 9061
subst 9057 8976 3793 9060 9062
+ 9047 0
= 9064 9002
spec 26 0 306
spec 25 20 9066
spec 9065 57 9067
subst 9049 9055 9050 9063 9068
subst 9049 9050 9041 9054 9069
s 45
= 0 9048
+ 45 1
s 9073
+ 9047 1
s 9075
= 9076 177
add0 45
law 9078
refl 9074
law 9080
subst 9077 9073 45 9079 9081
addS 45 1
law 9083
subst 9049 9074 9071 9082 9084
refl 9046
law 9086
subst 9072 9046 9071 9085 9087
= 9043 177
spec 9058 0 9059
refl 9042
law 9091
subst 9089 28 45 9090 9092
subst 9045 9071 9046 9088 9093
subst 9045 9046 9041 9070 9094
subst 9044 9042 9041 9095 9092
+ 3753 8
= 9097 0
+ 57 136
= 9099 222
refl 8968
law 9101
subst 9100 28 45 9090 9102
= 8726 8699
spec 8735 20 8736
spec 9104 0 9105
subst 9098 8968 9041 9103 9106
= 9033 16
= 8660 0
= 0 8742
= 8742 0
= 8747 177
refl 8979
law 9113
subst 9112 2765 20 2767 9114
addS 20 1
law 9116
subst 9111 8979 160 9115 9117
refl 8976
law 9119
subst 9110 8976 160 9118 9120
subst 9109 8976 3793 9060 9121
refl 161
law 9123
subst 9108 160 3793 9122 9124
subst 9040 8967 9041 9107 9125
subst 9040 9041 9042 9096 9126
subst 9034 28 8 9039 9127
mp 162 9032 9128
intro 9129
mp 9031 306 9130
intro 9131
gen 9132
mp 108 306 9133
intro 9134
dne 9135
intro 9136
gen 9137
gen 9138
mp 168 9027 9139
intro 9140
+ 264 0
= 9142 147
imp 9143 95
all 9144
imp 9145 95
+ 8156 0
= 9147 264
imp 9148 95
all 9149
imp 9150 95
* 8 113
+ 9152 266
+ 264 9153
= 9154 147
spec 9149 9153 306
* 20 128
+ 9157 70
+ 8156 9158
= 9159 3091
+ 241 8
= 0 241
= 0 7252
refl 9161
law 9164
subst 9163 9161 128 306 9165
refl 128
law 9167
subst 9162 128 9161 9166 9168
* 7252 8
+ 9157 9170
+ 8156 9171
* 7252 0
= 9172 9173
= 0 8700
refl 114
law 9176
subst 9175 114 20 306 9177
subst 8677 20 114 9178 8683
= 9172 0
+ 9152 8174
+ 8196 9181
+ 70 9182
* 9161 114
* 7252 8700
= 0 9185
= 9185 0
+ 8 241
* 9188 8605
+ 20 240
+ 8 128
* 9190 9191
= 9192 0
+ 70 9152
+ 8196 8174
+ 9194 9195
+ 8541 9157
* 128 240
+ 8198 9198
+ 9197 9199
= 9200 0
+ 9152 9195
+ 70 9202
+ 9157 9199
+ 8541 9204
+ 8541 0
= 9205 9206
+ 9157 8405
+ 9157 0
+ 8198 9209
= 9208 9210
+ 8174 11
+ 8174 0
+ 8 9213
= 9212 9214
all 9215
spec 37 9152 306
spec 9216 8196 9217
spec 9211 8174 9218
refl 9203
law 9220
subst 9207 9202 9182 9219 9221
+ 9197 0
+ 8541 9209
= 9223 9224
+ 8542 8
+ 9226 0
+ 8542 11
= 9227 9228
all 9229
spec 26 70 306
spec 9230 9152 9231
spec 9225 9195 9232
subst 9201 9203 9183 9222 9233
* 8 8605
* 241 8605
+ 9235 9236
* 20 9191
* 240 9191
+ 9238 9239
= 9240 0
+ 9194 9236
+ 9197 9239
= 9243 9223
= 9239 0
+ 248 264
+ 8223 8156
= 9247 0
+ 8196 264
+ 8198 8156
= 9250 8405
refl 9249
law 9252
subst 9251 264 8174 8186 9253
= 9247 8190
refl 9246
law 9256
subst 9255 248 8196 8237 9257
subst 9248 9249 9195 9254 9258
* 240 11
+ 8223 246
= 9260 9261
spec 8312 0 8313
spec 9262 113 9263
subst 9245 9246 9195 9259 9264
refl 9242
law 9266
subst 9244 9236 9195 9265 9267
+ 0 9239
= 9240 9269
= 9238 0
+ 65 9152
+ 75 9157
+ 0 9157
= 9273 9274
* 0 20
= 76 9276
spec 72 8 306
spec 9277 0 9278
refl 9272
law 9280
subst 9275 65 70 9279 9281
* 113 11
+ 149 3090
= 9283 9284
all 9285
spec 80 8 306
spec 9286 0 9287
spec 78 113 9288
subst 9271 9272 9194 9282 9289
refl 9237
law 9291
subst 9270 9235 9194 9290 9292
subst 9241 9242 9196 9268 9293
* 9190 0
+ 76 246
= 9295 9296
* 136 0
+ 3090 65
= 9298 9299
all 9300
spec 86 8 306
spec 9301 241 9302
spec 9297 8605 9303
subst 9193 9237 9196 9294 9304
subst 9193 9196 9183 9234 9305
* 9188 114
* 9190 8700
= 9308 9295
refl 9307
law 9310
subst 9309 114 8605 8705 9311
* 0 8700
= 9185 9313
+ 0 240
= 8051 9315
spec 18 241 306
spec 9316 8 9317
refl 9184
law 9319
subst 9314 9161 9188 9318 9320
subst 9187 9307 9189 9312 9321
subst 9187 9189 9183 9306 9322
subst 9186 9184 9183 9323 9320
+ 8196 9152
+ 70 9325
+ 8174 9326
+ 8198 9157
+ 8541 9328
+ 9198 9329
= 9330 0
+ 8174 9325
+ 70 9332
+ 9198 9328
+ 8541 9334
= 9335 9206
= 9334 0
+ 8174 9152
+ 8196 9338
+ 9198 9157
+ 8198 9340
= 9341 8405
+ 9198 0
+ 0 9198
= 9343 9344
spec 18 8174 306
spec 9345 9152 9346
refl 9339
law 9348
subst 9342 9338 9181 9347 9349
+ 9198 8405
+ 8198 9343
= 9351 9352
* 241 567
+ 9354 11
+ 9354 0
+ 8 9356
= 9355 9357
all 9358
spec 37 8174 306
spec 9359 8196 9360
spec 9353 9152 9361
subst 9337 9339 9182 9350 9362
refl 9333
law 9364
subst 9336 9332 9182 9363 9365
+ 9198 9206
+ 8541 9343
= 9367 9368
spec 9359 70 9360
spec 9369 9325 9370
subst 9331 9333 9183 9366 9371
* 9161 0
+ 9152 9373
+ 8174 9374
+ 9198 9171
= 9376 9343
= 9171 0
+ 70 8196
+ 9152 9379
+ 8541 8198
+ 9157 9381
= 9382 0
+ 9152 8196
+ 70 9384
+ 9157 8198
+ 8541 9386
= 9387 9206
= 9209 9274
spec 18 9152 306
spec 9389 8196 9390
refl 9385
law 9392
subst 9388 9384 9325 9391 9393
+ 9157 9206
= 9395 9224
spec 9216 70 9217
spec 9396 8196 9397
subst 9383 9385 9326 9394 9398
= 9171 9209
= 9170 0
* 9188 0
* 9190 8
= 9403 0
+ 65 248
+ 75 8223
= 9406 0
+ 70 248
+ 8541 8223
= 9409 9206
refl 9408
law 9411
subst 9410 248 8196 8237 9412
+ 0 8223
= 9406 9414
refl 9405
law 9416
subst 9415 65 70 9279 9417
subst 9407 9408 9379 9413 9418
spec 9297 0 9303
subst 9404 9405 9379 9419 9420
= 9170 70
refl 9373
law 9423
subst 9422 9161 9188 9318 9424
subst 9401 9402 9379 9421 9425
refl 9374
law 9427
subst 9400 9373 9379 9426 9428
subst 9378 9380 9326 9399 9429
refl 9375
law 9431
subst 9377 9374 9326 9430 9432
+ 0 9171
= 9172 9434
+ 264 9374
refl 9436
law 9437
subst 9435 264 8174 8186 9438
subst 9180 9375 9327 9433 9439
subst 9180 9327 9183 9372 9440
subst 9180 9183 9184 9324 9441
subst 9174 114 20 9179 9442
subst 9160 9161 128 9169 9443
mp 9155 9156 9444
intro 9445
mp 9151 306 9446
intro 9447
gen 9448
mp 117 306 9449
intro 9450
dne 9451
mp 9146 306 9452
intro 9453
gen 9454
mp 132 306 9455
intro 9456
dne 9457
intro 9458
intro 9459
gen 9460
gen 9461
gen 9462
gen 9463
mp 159 9141 9464
intro 9465
+ 241 113
+ 9467 0
= 9468 134
imp 9469 95
all 9470
imp 9471 95
+ 240 128
+ 9473 0
= 9474 9467
imp 9475 95
all 9476
imp 9477 95
+ 9467 11
= 9479 134
spec 9476 11 306
+ 9473 21
= 9482 8605
+ 7252 0
= 9482 9484
= 9482 0
+ 113 241
+ 8 9487
+ 0 9488
+ 9161 114
+ 7252 8700
= 0 9491
= 9491 0
+ 9188 8605
+ 9190 9191
= 9495 0
+ 0 9487
+ 8 9497
spec 9004 0 9005
spec 35 9487 9499
+ 241 8605
+ 8 9501
+ 240 9191
+ 20 9503
= 9504 28
= 9503 0
+ 0 9467
+ 8 9473
= 9508 11
spec 9316 113 9317
refl 9507
law 9511
subst 9509 9467 9487 9510 9512
+ 567 11
+ 8 8433
= 9514 9515
all 9516
spec 37 241 306
spec 9517 0 9518
spec 8484 113 9519
subst 9506 9507 9497 9513 9520
refl 9502
law 9522
subst 9505 9501 9497 9521 9523
+ 9190 0
+ 20 8051
= 9525 9526
+ 136 0
= 9528 9001
all 9529
spec 26 8 306
spec 9530 241 9531
spec 9527 8605 9532
subst 9496 9502 9498 9524 9533
subst 9496 9498 9489 9500 9534
+ 9188 114
+ 9190 8700
= 9537 9525
refl 9536
law 9539
subst 9538 114 8605 8705 9540
+ 0 8700
= 9491 9542
refl 9490
law 9544
subst 9543 9161 9188 9318 9545
subst 9493 9536 9494 9541 9546
subst 9493 9494 9489 9535 9547
subst 9492 9490 9489 9548 9545
+ 9487 16
+ 128 240
+ 9551 8599
= 9552 0
+ 0 9188
+ 113 9554
+ 8 9190
+ 128 9556
= 9557 0
+ 113 9188
+ 0 9559
+ 128 9190
+ 8 9561
= 9562 11
+ 128 28
+ 20 129
= 9564 9565
spec 8715 8 8716
spec 9566 241 9567
refl 9560
law 9569
subst 9563 9559 9488 9568 9570
+ 128 11
+ 8 129
= 9572 9573
spec 8715 0 8716
spec 9574 9188 9575
subst 9558 9560 9489 9571 9576
+ 241 16
+ 113 9578
+ 240 8599
+ 128 9580
= 9581 129
= 9580 0
+ 0 9161
+ 8 7252
= 9585 11
refl 9584
law 9587
subst 9586 9161 9188 9318 9588
spec 8484 8 9519
subst 9583 9584 9554 9589 9590
refl 9579
law 9592
subst 9582 9578 9554 9591 9593
+ 9551 0
+ 128 8051
= 9595 9596
+ 9161 0
= 9598 8712
all 9599
spec 26 113 306
spec 9600 241 9601
spec 9597 16 9602
subst 9553 9579 9555 9594 9603
subst 9553 9555 9489 9577 9604
+ 9487 11
+ 9551 21
= 9607 9595
refl 9606
law 9609
subst 9608 11 16 8963 9610
+ 0 21
= 9482 9612
refl 9479
law 9614
subst 9613 9467 9487 9510 9615
subst 9486 9606 9550 9611 9616
subst 9486 9550 9489 9605 9617
subst 9486 9489 9490 9549 9618
subst 9485 114 20 9179 9619
subst 9483 9161 128 9169 9620
mp 9480 9481 9621
intro 9622
mp 9478 306 9623
intro 9624
gen 9625
mp 117 306 9626
intro 9627
dne 9628
mp 9472 306 9629
intro 9630
gen 9631
mp 132 306 9632
intro 9633
dne 9634
intro 9635
intro 9636
gen 9637
gen 9638
gen 9639
gen 9640
mp 146 9466 9641
intro 9642
= 129 20
imp 9644 95
all 9645
imp 9646 95
= 8036 113
imp 9648 95
all 9649
imp 9650 95
= 9572 20
spec 9649 11 306
+ 241 21
= 9654 0
= 9654 16
= 0 128
= 0 2743
refl 8700
law 9659
subst 9658 8700 113 306 9660
refl 113
law 9662
subst 9657 113 8700 9661 9663
+ 0 9191
+ 8700 0
+ 2743 8
= 0 9667
= 9667 0
+ 9191 0
+ 20 241
+ 9671 8
= 9672 0
+ 8 8318
spec 35 128 9499
+ 20 9161
= 9676 28
spec 8386 0 8387
refl 9573
law 9679
subst 9677 129 8318 9678 9680
+ 9671 0
+ 20 8036
= 9682 9683
spec 9530 128 9531
spec 9684 0 9685
subst 9673 9573 9674 9681 9686
subst 9673 9674 9665 9675 9687
= 9667 16
spec 8386 8 8387
refl 9666
law 9691
subst 9689 8700 9191 9690 9692
subst 9669 9670 9665 9688 9693
subst 9668 9666 9665 9694 9692
+ 128 16
+ 241 8599
= 9697 0
+ 8 2743
= 9699 11
refl 9542
law 9701
subst 9700 8700 9191 9690 9702
spec 8485 0 8486
spec 8714 8 9704
subst 9698 9542 9665 9703 9705
= 9654 8036
refl 9572
law 9708
subst 9707 11 16 8963 9709
subst 9655 9696 9665 9706 9710
subst 9655 9665 9666 9695 9711
subst 9656 8700 113 9664 9712
subst 9655 114 20 9179 9713
mp 9652 9653 9714
intro 9715
mp 9651 306 9716
intro 9717
gen 9718
mp 117 306 9719
intro 9720
dne 9721
mp 9647 306 9722
intro 9723
gen 9724
mp 117 306 9725
intro 9726
dne 9727
intro 9728
intro 9729
gen 9730
gen 9731
gen 9732
mp 127 9643 9733
intro 9734
= 2822 0
spec 107 1 306
= 2765 0
subst 9738 8 0 306 2824
mp 9736 9737 9739
intro 9740
intro 9741
gen 9742
gen 9743
mp 112 9735 9744
intro 9745
spec 101 0 306
mp 6 9747 8563
intro 9748
gen 9749
mp 104 9746 9750
intro 9751
spec 96 1 306
mp 3 9753 4195
intro 9754
gen 9755
mp 99 9752 9756
intro 9757
* 75 177
* 8 177
* 20 9760
= 9759 9761
imp 90 9762
all 9763
* 65 1
* 8 51
= 9765 9766
ind 90
* 75 1
= 9769 0
= 1 0
* 8 1
* 20 1
= 9773 76
= 0 9772
mul0 0
law 9776
refl 51
law 9778
subst 9775 51 1 9777 9779
refl 9772
law 9781
subst 9774 1 51 9780 9782
= 0 9773
mul0 8
law 9785
subst 9784 9772 1 9786 9782
subst 9771 9772 9766 9783 9787
mul0 65
law 9789
subst 9770 1 9766 9788 9790
mp 9767 9768 9791
* 232 9
= 9793 0
+ 88 75
* 232 8
+ 9796 232
= 9797 0
+ 89 75
* 113 75
+ 9800 232
= 9801 0
+ 65 8
* 20 9803
+ 75 20
* 113 9805
= 9806 3090
* 20 9
= 0 9808
mulS 8 0
law 9810
refl 9760
law 9812
subst 9809 9760 9803 9811 9813
refl 9804
law 9815
subst 9807 9803 9760 9814 9816
= 0 9806
+ 75 0
* 113 9819
+ 9800 3090
= 9820 9821
* 128 11
* 128 8
+ 9824 266
= 9823 9825
all 9826
spec 80 20 306
spec 9827 65 9828
spec 9822 8 9829
subst 9818 9804 9799 9830 9816
subst 9802 9804 9761 9817 9831
+ 0 232
= 9797 9833
refl 9795
law 9835
subst 9834 88 89 306 9836
subst 9798 9799 9761 9832 9837
mulS 75 0
law 9839
subst 9794 9795 9761 9838 9840
intro 9841
gen 9842
mp 9764 9792 9843
gen 9844
gen 9845
mp 93 9758 9846
intro 9847
* 214 8
= 9849 0
* 0 21
* 8 214
= 9852 0
+ 9276 70
+ 9152 8541
= 9855 0
+ 76 70
+ 149 8541
= 9858 8161
spec 72 0 306
spec 71 8 9860
refl 9857
law 9862
subst 9859 70 65 9861 9863
+ 0 8541
= 9855 9865
spec 71 20 9860
refl 9854
law 9868
subst 9866 9276 76 9867 9869
subst 9856 9857 83 9864 9870
* 8 114
+ 9152 65
= 9872 9873
spec 80 0 306
spec 79 20 9875
spec 9874 8 9876
subst 9853 9854 83 9871 9877
* 214 0
* 0 214
= 9879 9880
spec 72 21 306
spec 9881 0 9882
subst 9850 9851 83 9878 9883
gen 9884
gen 9885
gen 9886
mp 87 9848 9887
intro 9888
* 20 8932
* 20 177
+ 75 9891
= 9890 9892
imp 78 9893
all 9894
* 8 2
+ 65 9772
= 9896 9897
ind 78
* 20 2822
= 9900 0
= 75 0
+ 65 1
+ 75 1
= 9904 9819
refl 9903
law 9906
subst 9905 1 9772 9787 9907
= 0 9904
add0 65
law 9910
subst 9909 9903 65 9911 9907
subst 9902 9903 9897 9908 9912
= 9900 76
refl 9896
law 9915
subst 9914 2 0 4195 9916
subst 9901 65 9897 9913 9917
mp 9898 9899 9918
* 113 8946
= 9920 0
* 20 12
s 21
* 113 9923
= 9924 0
+ 74 20
* 113 21
+ 9927 113
= 9928 0
+ 77 20
+ 232 149
+ 9931 113
= 9932 0
+ 76 20
+ 75 9934
+ 149 113
+ 232 9936
+ 232 0
= 9937 9938
* 113 9
= 0 9940
mulS 20 0
law 9942
refl 9891
law 9944
subst 9941 9891 9934 9943 9945
refl 9935
law 9947
subst 9939 9934 9891 9946 9948
+ 9931 0
+ 232 8161
= 9950 9951
+ 8539 8
+ 9953 0
+ 8539 11
= 9954 9955
all 9956
spec 26 75 306
spec 9957 76 9958
spec 9952 20 9959
subst 9933 9935 9892 9949 9960
= 9928 8605
refl 9926
law 9963
subst 9962 74 77 306 9964
subst 9929 9930 9892 9961 9965
mulS 20 11
law 9967
subst 9925 9926 9892 9966 9968
= 9920 3090
addS 8 0
law 9971
refl 9890
law 9973
subst 9970 8932 12 9972 9974
subst 9921 9922 9892 9969 9975
intro 9976
gen 9977
mp 9895 9919 9978
gen 9979
gen 9980
mp 81 9889 9981
intro 9982
* 177 8
= 9760 9984
imp 71 9985
all 9986
= 51 54
ind 71
= 9772 0
= 0 1003
refl 54
law 9992
subst 9991 54 1 2102 9993
subst 9990 1 54 9994 9777
mp 9988 9989 9995
= 9808 0
= 9805 0
+ 70 8
* 9 20
= 0 10000
spec 68 0 306
spec 67 8 10002
refl 9984
law 10004
subst 10001 9984 9999 10003 10005
= 9805 45
refl 9803
law 10008
subst 10007 65 70 306 10009
subst 9998 9999 9984 10006 10010
subst 9997 9803 9984 10011 9811
intro 10012
gen 10013
mp 9987 9996 10014
gen 10015
mp 73 9983 10016
intro 10017
* 9 177
+ 9760 177
= 10019 10020
imp 67 10021
all 10022
* 177 1
+ 51 1
= 10024 10025
ind 67
* 9 1
= 10028 0
+ 9772 1
= 0 10030
add0 51
law 10032
refl 10025
law 10034
subst 10031 10025 51 10033 10035
subst 9771 51 10025 10036 9780
mul0 177
law 10038
subst 10029 1 10025 10037 10039
mp 10026 10027 10040
* 160 9
= 10042 0
+ 64 9
* 160 8
+ 10045 160
= 10046 0
+ 66 9
+ 75 8
+ 10049 160
= 10050 0
+ 66 8
s 10052
+ 10049 20
s 10054
= 10055 0
+ 9803 0
s 10057
+ 9805 8
s 10059
= 10060 0
+ 9803 177
+ 9805 9
= 10063 8934
refl 10062
law 10065
subst 10064 9803 9760 9814 10066
= 0 10063
addS 9803 0
law 10069
subst 10068 10062 10058 10070 10066
subst 10061 10062 10020 10067 10071
= 10055 177
+ 10049 0
+ 9819 8
= 10074 10075
+ 232 8
+ 10077 0
+ 9938 8
= 10078 10079
all 10080
spec 32 65 306
spec 10081 0 10082
spec 10076 8 10083
refl 10053
law 10085
subst 10073 10052 10057 10084 10086
subst 10056 10058 10020 10072 10087
addS 66 8
law 10089
subst 10051 10053 10020 10088 10090
= 10046 8938
refl 10044
law 10093
subst 10092 64 66 306 10094
subst 10047 10048 10020 10091 10095
mulS 9 0
law 10097
subst 10043 10044 10020 10096 10098
intro 10099
gen 10100
mp 10023 10041 10101
gen 10102
mp 69 10018 10103
intro 10104
* 57 177
= 10106 177
imp 62 10107
all 10108
* 57 1
= 10110 1
ind 62
mul0 57
law 10113
mp 10111 10112 10114
* 57 9
= 10116 0
+ 2123 57
= 10118 0
s 2002
+ 2123 1
s 10121
= 10122 0
s 61
s 2123
= 10125 177
refl 10124
law 10127
subst 10126 61 0 306 10128
= 10122 177
add0 61
law 10131
refl 10120
law 10133
subst 10130 2002 61 10132 10134
subst 10123 10124 177 10129 10135
addS 61 1
law 10137
subst 10119 10120 177 10136 10138
mulS 57 0
law 10140
subst 10117 6872 177 10139 10141
intro 10142
gen 10143
mp 10109 10115 10144
mp 63 10105 10145
intro 10146
* 8 57
= 10148 0
+ 51 0
+ 9772 8
= 10151 0
= 10151 16
refl 10150
law 10154
subst 10153 51 1 9777 10155
subst 10152 5 0 8563 10156
mulS 0 1
law 10158
subst 10149 10150 0 10157 10159
gen 10160
mp 60 10147 10161
intro 10162
* 1 177
= 10164 1
imp 55 10165
all 10166
* 1 1
= 10168 1
ind 55
mul0 1
law 10171
mp 10169 10170 10172
* 1 9
= 10174 0
+ 1003 1
= 10176 0
add0 54
law 10178
subst 10177 54 1 306 10179
mulS 1 0
law 10181
subst 10175 1279 1 10180 10182
intro 10183
gen 10184
mp 10167 10173 10185
mp 56 10163 10186
intro 10187
gen 9777
mp 53 10188 10189
intro 10190
= 114 28
= 113 20
imp 10192 10193
= 129 11
imp 10195 2736
all 10196
spec 43 20 306
spec 10197 8 10198
spec 10194 0 10199
= 136 0
= 9047 0
spec 17 8 8578
subst 10202 16 11 10203 306
subst 10201 45 11 10204 9090
mp 39 10200 10205
intro 10206
gen 10207
gen 10208
gen 10209
mp 50 10191 10210
intro 10211
+ 20 177
= 10213 8932
imp 10214 40
imp 41 10215
all 10216
= 2822 2
imp 10218 105
ind 41
subst 9738 2 0 4195 306
subst 213 2822 0 10221 8953
intro 10222
mp 10219 10220 10223
= 9042 12
inj 28 11
law 10226
+ 113 9
= 10228 0
subst 10229 8932 12 9972 306
= 0 10228
addS 20 0
law 10232
refl 10213
law 10234
subst 10231 10213 9042 10233 10235
subst 9045 10213 12 10230 10236
mp 10225 10227 10237
mp 39 306 10238
intro 10239
intro 10240
gen 10241
mp 10217 10224 10242
gen 10243
gen 10244
mp 44 10212 10245
intro 10246
+ 113 21
= 10248 0
+ 214 8
= 10250 0
+ 8599 0
+ 8600 0
+ 20 114
= 10253 10254
spec 9530 20 9531
spec 10255 0 10256
= 10250 16
spec 9058 8 9059
refl 22
law 10260
subst 10258 21 8599 10259 10261
subst 10251 10252 34 10257 10262
= 0 10250
+ 214 0
+ 113 28
= 10265 10266
= 9666 9572
all 10268
spec 26 20 306
spec 10269 8 10270
spec 10267 0 10271
subst 10264 22 23 10272 10261
subst 10249 22 34 10263 10273
gen 10274
gen 10275
gen 10276
mp 38 10247 10277
intro 10278
+ 20 16
+ 136 20
= 0 10281
spec 10269 0 10270
spec 9529 8 10283
refl 29
law 10285
subst 10282 29 10280 10284 10286
= 10248 114
refl 23
law 10289
subst 10288 11 16 8963 10290
subst 10249 10280 29 10287 10291
subst 10251 23 29 10292 10272
gen 10293
gen 10294
gen 10295
mp 33 10279 10296
intro 10297
+ 21 177
+ 20 8932
= 10299 10300
imp 24 10301
all 10302
+ 11 1
+ 8 2
= 10304 10305
ind 24
+ 21 1
= 10308 0
= 21 28
= 0 2822
refl 2
law 10312
subst 10311 2 0 4195 10313
refl 11
law 10315
subst 10310 0 2 10314 10316
add0 11
law 10318
subst 10309 11 10305 10317 10319
mp 10306 10307 10320
+ 214 9
= 10322 0
s 22
s 10250
= 10325 0
s 23
s 10248
= 10328 0
+ 20 12
+ 113 9923
= 10331 114
= 0 8946
subst 10333 8932 12 9972 9011
refl 10330
law 10335
subst 10332 12 8932 10334 10336
= 0 10331
addS 20 11
law 10339
subst 10338 10330 10327 10340 10336
subst 10329 10330 10300 10337 10341
= 10325 177
refl 10324
law 10344
subst 10343 22 23 306 10345
subst 10326 10327 10300 10342 10346
addS 21 0
law 10348
subst 10323 10324 10300 10347 10349
intro 10350
gen 10351
mp 10303 10321 10352
gen 10353
gen 10354
mp 27 10298 10355
intro 10356
+ 177 8
= 8932 10358
imp 17 10359
all 10360
= 2 5
ind 17
= 0 2816
refl 5
law 10365
subst 10364 5 0 8563 10366
subst 9736 0 5 10367 4195
mp 10362 10363 10368
= 9923 0
s 16
+ 9 20
= 0 10372
spec 14 0 306
spec 13 8 10374
refl 10358
law 10376
subst 10373 10358 10371 10375 10377
= 9923 177
refl 12
law 10380
subst 10379 11 16 306 10381
subst 10370 10371 10358 10378 10382
subst 8947 12 10358 10383 9972
intro 10384
gen 10385
mp 10361 10369 10386
gen 10387
mp 19 10357 10388
intro 10389
+ 9 177
s 8932
= 10391 10392
imp 13 10393
all 10394
+ 177 1
= 10396 8583
ind 13
+ 9 1
= 10399 0
subst 8896 0 2 10314 8921
add0 177
law 10402
subst 10400 177 8583 10401 10403
mp 10397 10398 10404
+ 160 9
= 10406 0
s 10
s 8948
= 10409 0
s 12
s 9923
= 10412 177
refl 10411
law 10414
subst 10413 12 8932 10334 10415
= 10409 177
refl 10408
law 10418
subst 10417 10 12 306 10419
subst 10410 10411 10392 10416 10420
addS 9 0
law 10422
subst 10407 10408 10392 10421 10423
intro 10424
gen 10425
mp 10395 10405 10426
gen 10427
mp 15 10390 10428
intro 10429
+ 1 177
= 10431 177
imp 6 10432
all 10433
ind 6
mp 1047 10435 2773
+ 1 9
= 10437 0
s 5
s 2816
= 10440 177
refl 10439
law 10442
subst 10441 5 0 306 10443
addS 1 0
law 10445
subst 10438 10439 177 10444 10446
intro 10447
gen 10448
mp 10434 10436 10449
mp 7 10430 10450
intro 10451
gen 4195
mp 4 10452 10453"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + n4) = (((n1 + n2) + (Nat.succ 0)) + n3)) → False)) → False) → (((∀ n4 : Nat, (((((n1 + n2) + (Nat.succ 0)) + n4) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)) → False)) → False) → (((∀ n4 : Nat, (((n1 + n4) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) → False)) → False) → ((∀ n4 : Nat, (((((n0 + n1) + (Nat.succ 0)) + n4) = ((Nat.succ (Nat.succ (Nat.succ 0))) * ((n2 + n3) + (Nat.succ 0)))) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + n4) = (((n1 + n2) + (Nat.succ 0)) + n3))) → ((∃ n4 : Nat, ((((n1 + n2) + (Nat.succ 0)) + n4) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → ((∃ n4 : Nat, ((n1 + n4) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → (∃ n4 : Nat, ((((n0 + n1) + (Nat.succ 0)) + n4) = ((Nat.succ (Nat.succ (Nat.succ 0))) * ((n2 + n3) + (Nat.succ 0)))))))))))) :=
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
