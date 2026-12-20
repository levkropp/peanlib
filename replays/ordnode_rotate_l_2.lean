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
v n2
v n1
+ 3 4
* 2 5
v n0
+ 6 7
s 2
s 9
s 10
s 11
s 12
s 13
s 14
v n3
* 15 16
+ 17 9
= 8 18
bot
imp 19 20
all 21
imp 22 20
s 3
+ 24 7
* 2 4
= 25 26
imp 27 20
all 28
imp 29 20
* 9 16
+ 31 1
= 25 32
imp 33 20
all 34
imp 35 20
imp 30 36
imp 23 37
all 38
all 39
all 40"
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
* 275 113
+ 276 57
+ 277 0
= 278 20
imp 279 95
all 280
imp 281 95
imp 282 95
* 275 128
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
* 275 20
+ 297 57
hyp
spec 206 298 299
spec 296 8 300
s 275
s 302
s 303
s 304
s 305
s 306
* 307 113
+ 308 275
* 274 8
+ 309 310
* 20 275
+ 311 312
s 313
+ 314 0
= 315 313
imp 316 95
all 317
imp 318 95
* 307 20
+ 320 275
* 274 0
+ 321 322
* 8 275
+ 323 324
spec 173 325 299
* 274 21
+ 327 160
* 277 275
+ 328 329
+ 330 0
= 331 313
imp 332 95
all 333
imp 334 95
= 315 330
imp 336 95
all 337
imp 338 95
* 307 128
+ 340 275
* 274 20
+ 341 342
* 113 275
+ 343 344
s 345
+ 346 0
* 274 210
s 113
+ 348 349
* 285 275
+ 350 351
= 347 352
imp 353 95
all 354
imp 355 95
+ 352 0
= 357 8
imp 358 95
all 359
imp 360 95
= 347 8
imp 362 95
all 363
imp 364 95
imp 361 365
imp 356 366
* 307 236
+ 368 275
* 274 113
+ 369 370
* 128 275
+ 371 372
s 373
+ 374 0
= 375 20
imp 376 95
all 377
imp 378 95
= 375 8
imp 380 95
all 381
imp 382 95
imp 109 383
imp 379 384
all 385
* 274 11
+ 387 9
* 298 275
+ 388 389
s 325
spec 126 391 299
spec 386 390 392
spec 367 325 393
+ 391 1
= 395 390
spec 337 1 299
+ 314 1
= 398 0
* 275 8
+ 320 302
+ 400 401
+ 322 402
= 0 330
= 330 0
+ 221 57
+ 400 406
+ 322 407
* 1 8
+ 409 321
+ 54 410
+ 408 411
+ 407 410
= 413 402
+ 274 1
= 415 274
* 1 113
+ 417 57
+ 297 418
+ 221 309
+ 419 420
+ 308 302
+ 297 422
= 421 423
+ 322 419
+ 54 420
+ 425 426
+ 322 423
= 427 428
imp 424 429
imp 416 430
* 1 128
+ 432 57
+ 276 433
+ 417 341
+ 434 435
= 436 8
+ 322 434
+ 54 435
+ 438 439
+ 322 8
= 440 441
imp 437 442
imp 416 443
all 444
= 415 20
* 1 236
+ 447 57
+ 284 448
+ 432 369
+ 449 450
= 451 8
+ 322 449
+ 54 450
+ 453 454
= 455 244
imp 452 456
imp 446 457
all 458
all 459
* 275 236
* 1 254
+ 462 57
+ 461 463
+ 464 113
= 465 8
+ 322 464
+ 54 113
+ 467 468
= 469 244
imp 466 470
imp 446 471
all 472
all 473
all 474
+ 322 128
+ 476 468
= 477 244
imp 258 478
imp 446 479
all 480
all 481
all 482
all 483
+ 274 236
= 485 20
+ 476 262
= 487 244
imp 258 488
imp 486 489
all 490
all 491
all 492
all 493
all 494
spec 272 274 299
spec 495 1 496
spec 484 407 497
spec 475 410 498
spec 460 274 499
spec 445 402 500
spec 431 0 501
spec 3 274 299
mp 416 502 503
+ 406 321
= 505 401
+ 275 1
= 507 275
+ 418 309
= 509 422
* 275 0
+ 511 418
+ 54 309
+ 512 513
+ 511 422
= 514 515
imp 510 516
imp 508 517
+ 433 341
= 519 8
+ 511 433
+ 54 341
+ 521 522
+ 511 8
= 523 524
imp 520 525
imp 508 526
all 527
= 507 20
+ 448 369
= 530 8
+ 511 448
+ 54 369
+ 532 533
= 534 244
imp 531 535
imp 529 536
all 537
all 538
+ 463 113
= 540 8
+ 511 463
+ 542 468
= 543 244
imp 541 544
imp 529 545
all 546
all 547
all 548
+ 511 128
+ 550 468
= 551 244
imp 258 552
imp 529 553
all 554
all 555
all 556
all 557
+ 275 236
= 559 20
+ 550 262
= 561 244
imp 258 562
imp 560 563
all 564
all 565
all 566
all 567
all 568
spec 272 275 299
spec 569 1 570
spec 558 406 571
spec 549 321 572
spec 539 275 573
spec 528 401 574
spec 518 8 575
spec 3 275 299
mp 508 576 577
+ 57 275
= 579 302
+ 1 307
= 581 307
+ 54 57
* 307 0
+ 584 275
+ 583 585
+ 584 302
= 586 587
imp 580 588
imp 582 589
= 579 8
+ 584 8
= 586 592
imp 591 593
imp 582 594
all 595
= 581 20
= 586 244
imp 591 598
imp 597 599
all 600
all 601
+ 57 113
= 603 8
+ 584 113
+ 583 605
= 606 244
imp 604 607
imp 597 608
all 609
all 610
all 611
+ 54 128
+ 613 605
= 614 244
imp 258 615
imp 597 616
all 617
all 618
all 619
all 620
+ 1 236
= 622 20
+ 613 262
= 624 244
imp 258 625
imp 623 626
all 627
all 628
all 629
all 630
all 631
spec 272 1 299
spec 632 307 633
spec 621 57 634
spec 612 275 635
spec 602 307 636
spec 596 302 637
spec 590 20 638
spec 6 307 299
mp 582 639 640
= 579 0
+ 275 57
= 643 0
s 507
= 645 177
refl 645
law 647
subst 646 507 275 577 648
addS 275 1
law 650
subst 644 645 302 649 651
+ 0 57
= 218 653
spec 18 57 299
spec 654 275 655
subst 642 643 302 652 656
mp 580 641 657
mp 506 578 658
mp 414 504 659
= 389 411
= 388 408
+ 310 419
= 328 663
= 329 0
+ 663 0
= 330 666
imp 665 667
imp 664 668
= 350 8
= 351 0
= 352 11
imp 671 672
imp 670 673
all 674
* 274 257
s 128
+ 676 677
= 678 8
+ 678 20
= 680 11
imp 209 681
imp 679 682
all 683
all 684
spec 216 388 299
spec 685 389 686
spec 675 408 687
spec 669 411 688
= 328 0
+ 221 1
+ 310 691
+ 322 692
* 57 8
+ 694 406
+ 54 695
+ 693 696
+ 692 695
= 698 407
+ 417 1
+ 342 700
* 57 20
+ 702 418
+ 701 703
= 704 419
+ 322 701
+ 54 703
+ 706 707
= 708 425
imp 705 709
imp 416 710
+ 432 1
+ 370 712
* 57 113
+ 714 433
+ 713 715
= 716 8
+ 322 713
+ 54 715
+ 718 719
= 720 441
imp 717 721
imp 416 722
all 723
* 274 128
+ 447 1
+ 725 726
* 57 128
+ 728 448
+ 727 729
= 730 8
+ 322 727
+ 54 729
+ 732 733
= 734 244
imp 731 735
imp 446 736
all 737
all 738
* 274 236
+ 462 1
+ 740 741
+ 742 113
= 743 8
+ 322 742
+ 745 468
= 746 244
imp 744 747
imp 446 748
all 749
all 750
all 751
spec 484 692 497
spec 752 695 753
spec 739 274 754
spec 724 407 755
spec 711 0 756
mp 416 757 503
+ 691 406
= 759 406
+ 274 57
= 761 275
+ 700 418
= 763 418
+ 322 700
+ 61 418
+ 765 766
= 767 512
imp 764 768
imp 762 769
+ 712 433
= 771 8
+ 322 712
+ 61 433
+ 773 774
= 775 524
imp 772 776
imp 762 777
all 778
= 761 20
+ 726 448
= 781 8
+ 322 726
+ 61 448
+ 783 784
= 785 244
imp 782 786
imp 780 787
all 788
all 789
+ 741 113
= 791 8
+ 322 741
+ 61 113
+ 793 794
= 795 244
imp 792 796
imp 780 797
all 798
all 799
all 800
+ 476 794
= 802 244
imp 258 803
imp 780 804
all 805
all 806
all 807
all 808
spec 495 57 496
spec 809 691 810
spec 801 406 811
spec 790 275 812
spec 779 406 813
spec 770 8 814
= 761 0
s 415
= 817 177
refl 817
law 819
subst 818 415 274 503 820
addS 274 1
law 822
subst 816 817 275 821 823
mp 762 815 824
+ 1 57
= 826 57
+ 1 1
= 828 1
+ 54 1
+ 830 583
= 831 583
imp 827 832
imp 829 833
= 826 8
+ 54 8
= 831 836
imp 835 837
imp 829 838
all 839
= 828 20
= 831 244
imp 835 842
imp 841 843
all 844
all 845
+ 1 113
= 847 8
+ 830 468
= 849 244
imp 848 850
imp 841 851
all 852
all 853
all 854
+ 613 468
= 856 244
imp 258 857
imp 841 858
all 859
all 860
all 861
all 862
spec 632 1 633
spec 863 1 864
spec 855 57 865
spec 846 1 866
spec 840 57 867
spec 834 20 868
spec 3 1 299
mp 829 869 870
spec 6 57 299
mp 827 871 872
mp 760 825 873
mp 699 758 874
= 9 696
= 387 693
+ 310 701
= 327 878
= 160 0
+ 878 0
= 328 881
imp 880 882
imp 879 883
= 348 8
= 349 0
= 350 11
imp 886 887
imp 885 888
all 889
= 676 8
+ 676 20
= 892 11
imp 209 893
imp 891 894
all 895
all 896
spec 216 387 299
spec 897 9 898
spec 890 693 899
spec 884 696 900
= 327 0
+ 694 691
+ 61 903
* 274 904
* 274 903
= 906 692
* 274 57
= 908 274
+ 702 700
* 274 910
= 911 701
+ 61 910
* 274 913
= 914 706
imp 912 915
imp 909 916
+ 714 712
* 274 918
= 919 8
+ 61 918
* 274 921
= 922 441
imp 920 923
imp 909 924
all 925
= 908 20
+ 728 726
* 274 928
= 929 8
+ 61 928
* 274 931
= 932 244
imp 930 933
imp 927 934
all 935
all 936
= 370 8
* 274 794
= 939 244
imp 938 940
imp 927 941
all 942
all 943
all 944
= 725 20
* 274 242
= 947 244
imp 938 948
imp 946 949
all 950
all 951
all 952
all 953
spec 252 274 299
spec 954 57 955
spec 945 903 956
spec 937 274 957
spec 926 692 958
spec 917 0 959
spec 59 274 299
mp 909 960 961
* 274 691
= 963 691
* 274 700
= 965 700
+ 61 700
* 274 967
= 968 765
imp 966 969
imp 909 970
* 274 712
= 972 8
+ 61 712
* 274 974
= 975 441
imp 973 976
imp 909 977
all 978
* 274 726
= 980 8
+ 61 726
* 274 982
= 983 244
imp 981 984
imp 927 985
all 986
all 987
spec 945 691 956
spec 988 274 989
spec 979 691 990
spec 971 8 991
mp 909 992 961
* 274 1
= 994 1
* 274 830
= 996 830
imp 995 997
imp 995 998
= 994 8
= 996 836
imp 1000 1001
imp 995 1002
all 1003
= 994 20
= 996 244
imp 1000 1006
imp 1005 1007
all 1008
all 1009
* 274 468
= 1011 244
imp 938 1012
imp 1005 1013
all 1014
all 1015
all 1016
spec 954 1 955
spec 1017 1 1018
spec 1010 1 1019
spec 1004 1 1020
spec 999 20 1021
spec 52 274 299
mp 995 1022 1023
mp 995 1024 1023
mp 964 993 1025
mp 907 962 1026
= 11 904
= 274 274
= 21 0
= 327 322
imp 1030 1031
imp 1029 1032
= 274 8
= 210 0
= 348 65
imp 1035 1036
imp 1034 1037
all 1038
= 342 65
imp 209 1040
imp 1034 1041
all 1042
all 1043
spec 234 274 299
spec 1044 11 1045
spec 1039 274 1046
spec 1033 904 1047
refl 274
law 1049
mp 1029 1048 1050
+ 54 903
+ 409 691
+ 61 1053
+ 1052 1054
+ 903 1053
= 1056 903
+ 221 700
+ 910 1058
= 1059 910
+ 54 910
+ 61 1058
+ 1061 1062
= 1063 913
imp 1060 1064
imp 827 1065
+ 417 712
+ 918 1067
= 1068 8
+ 54 918
+ 61 1067
+ 1070 1071
+ 61 8
= 1072 1073
imp 1069 1074
imp 827 1075
all 1076
= 826 20
+ 432 726
+ 928 1079
= 1080 8
+ 54 928
+ 61 1079
+ 1082 1083
= 1084 244
imp 1081 1085
imp 1078 1086
all 1087
all 1088
* 57 236
+ 1090 741
+ 1091 113
= 1092 8
+ 54 1091
+ 1094 794
= 1095 244
imp 1093 1096
imp 1078 1097
all 1098
all 1099
all 1100
+ 613 794
= 1102 244
imp 258 1103
imp 1078 1104
all 1105
all 1106
all 1107
all 1108
spec 632 57 633
spec 1109 903 1110
spec 1101 1053 1111
spec 1089 57 1112
spec 1077 903 1113
spec 1066 0 1114
mp 827 1115 872
+ 691 691
= 1117 691
+ 57 1
= 1119 57
+ 700 700
= 1121 700
+ 54 700
+ 967 1123
= 1124 967
imp 1122 1125
imp 1120 1126
+ 712 712
= 1128 8
+ 54 712
+ 974 1130
= 1131 1073
imp 1129 1132
imp 1120 1133
all 1134
= 1119 20
+ 726 726
= 1137 8
+ 54 726
+ 982 1139
= 1140 244
imp 1138 1141
imp 1136 1142
all 1143
all 1144
+ 61 741
+ 1146 468
= 1147 244
imp 792 1148
imp 1136 1149
all 1150
all 1151
all 1152
+ 61 128
+ 1154 468
= 1155 244
imp 258 1156
imp 1136 1157
all 1158
all 1159
all 1160
all 1161
+ 57 236
= 1163 20
+ 1154 262
= 1165 244
imp 258 1166
imp 1164 1167
all 1168
all 1169
all 1170
all 1171
all 1172
spec 272 57 299
spec 1173 1 1174
spec 1162 691 1175
spec 1153 691 1176
spec 1145 57 1177
spec 1135 691 1178
spec 1127 8 1179
spec 3 57 299
mp 1120 1180 1181
+ 830 830
= 1183 830
imp 829 1184
imp 829 1185
= 828 8
= 1183 836
imp 1187 1188
imp 829 1189
all 1190
= 1183 244
imp 1187 1192
imp 841 1193
all 1194
all 1195
spec 855 1 865
spec 1196 1 1197
spec 1191 1 1198
spec 1186 20 1199
mp 829 1200 870
mp 829 1201 870
mp 1118 1182 1202
mp 1057 1116 1203
= 0 1054
= 8 1052
+ 409 910
= 20 1207
+ 1207 0
= 21 1209
imp 105 1210
imp 1208 1211
= 128 8
= 134 11
imp 209 1214
imp 1213 1215
all 1216
all 1217
spec 216 8 299
spec 1218 0 1219
spec 214 1052 1220
spec 1212 1054 1221
= 0 1207
= 1207 0
+ 1 8
spec 6 8 299
+ 1 903
+ 1 910
= 1228 5
= 910 0
+ 8 1
add0 8
law 1232
+ 8 691
+ 20 700
= 1235 28
= 700 0
add0 1
law 1238
= 700 2
spec 55 20 299
refl 691
law 1242
subst 1240 221 1 1241 1243
subst 1237 828 1 1239 1244
refl 1234
law 1246
subst 1236 691 1 1245 1247
+ 0 700
= 910 1249
spec 62 8 299
refl 903
law 1252
subst 1250 694 8 1251 1253
subst 1230 1234 1231 1248 1254
subst 1230 1231 8 1233 1255
refl 1227
law 1257
subst 1229 903 8 1256 1258
+ 0 910
= 1207 1260
spec 55 0 299
refl 1052
law 1263
subst 1261 54 1 1262 1264
subst 1224 1227 1225 1259 1265
subst 1224 1225 8 1226 1266
subst 1223 1052 8 1267 1264
mp 1206 1222 1268
+ 694 1058
= 0 1270
= 1270 0
add0 0
law 1273
+ 0 1053
+ 8 1058
= 1276 11
= 1058 0
+ 1 691
+ 1 700
= 1280 5
refl 1279
law 1282
subst 1281 691 1 1245 1283
= 1058 1249
spec 55 8 299
refl 1053
law 1287
subst 1285 409 1 1286 1288
subst 1278 1279 828 1284 1289
subst 1278 828 1 1239 1290
refl 1275
law 1292
subst 1277 1053 1 1291 1293
+ 0 1058
= 1270 1295
spec 62 0 299
refl 1054
law 1298
subst 1296 61 0 1297 1299
subst 1272 1275 2 1294 1300
subst 1272 2 0 1274 1301
subst 1271 1054 0 1302 1299
mp 1205 1269 1303
subst 1030 1055 904 1204 1304
mp 1028 1051 1305
subst 902 905 693 1027 1306
mp 877 901 1307
+ 57 8
+ 57 20
= 1310 0
+ 409 406
+ 54 1312
+ 1313 1052
+ 1312 903
= 1315 695
+ 221 418
+ 1317 910
= 1318 703
+ 54 1317
+ 1320 1061
= 1321 707
imp 1319 1322
imp 829 1323
+ 417 433
+ 1325 918
= 1326 8
+ 54 1325
+ 1328 1070
= 1329 836
imp 1327 1330
imp 829 1331
all 1332
+ 432 448
+ 1334 928
= 1335 8
+ 54 1334
+ 1337 1082
= 1338 244
imp 1336 1339
imp 841 1340
all 1341
all 1342
+ 447 463
+ 1344 113
= 1345 8
+ 54 1344
+ 1347 468
= 1348 244
imp 1346 1349
imp 841 1350
all 1351
all 1352
all 1353
spec 863 1312 864
spec 1354 903 1355
spec 1343 1 1356
spec 1333 695 1357
spec 1324 0 1358
mp 829 1359 870
+ 406 691
= 1361 406
+ 418 700
= 1363 418
+ 54 418
+ 1365 967
= 1366 766
imp 1364 1367
imp 827 1368
+ 433 712
= 1370 8
+ 54 433
+ 1372 974
= 1373 1073
imp 1371 1374
imp 827 1375
all 1376
+ 448 726
= 1378 8
+ 54 448
+ 1380 982
= 1381 244
imp 1379 1382
imp 1078 1383
all 1384
all 1385
+ 54 463
+ 1387 794
= 1388 244
imp 541 1389
imp 1078 1390
all 1391
all 1392
all 1393
spec 1109 406 1110
spec 1394 691 1395
spec 1386 57 1396
spec 1377 406 1397
spec 1369 8 1398
mp 827 1399 872
+ 583 830
= 1401 583
imp 1120 1402
imp 829 1403
= 1119 8
= 1401 836
imp 1405 1406
imp 829 1407
all 1408
= 1401 244
imp 1405 1410
imp 841 1411
all 1412
all 1413
+ 583 468
= 1415 244
imp 604 1416
imp 841 1417
all 1418
all 1419
all 1420
spec 863 57 864
spec 1421 1 1422
spec 1414 1 1423
spec 1409 57 1424
spec 1404 20 1425
mp 829 1426 870
mp 1120 1427 1181
mp 1362 1400 1428
mp 1316 1360 1429
= 57 1313
+ 409 1317
= 57 1432
+ 1432 0
= 1310 1434
imp 209 1435
imp 1433 1436
= 57 8
= 113 0
= 603 11
imp 1439 1440
imp 1438 1441
all 1442
= 1310 11
imp 209 1444
imp 1438 1445
all 1446
all 1447
spec 216 57 299
spec 1448 8 1449
spec 1443 1313 1450
spec 1437 1052 1451
= 57 1312
= 57 0
+ 409 0
= 57 1455
imp 1454 1456
spec 226 0 299
spec 225 57 1458
spec 1457 1312 1459
= 57 406
= 57 222
imp 1454 1462
+ 417 0
= 8 1464
imp 105 1465
all 1466
spec 226 8 299
spec 1467 57 1468
spec 1463 406 1469
= 57 57
= 57 1464
imp 1454 1472
+ 432 0
= 8 1474
imp 105 1475
all 1476
spec 226 20 299
spec 1477 57 1478
spec 1473 57 1479
refl 57
law 1481
mp 1471 1480 1482
mp 1461 1470 1483
mp 1453 1460 1484
mp 1431 1452 1485
mp 1206 1486 1268
subst 1311 1314 696 1430 1487
spec 219 8 299
subst 880 1309 696 1488 1489
mp 876 1308 1490
subst 690 697 408 875 1491
mp 662 689 1492
* 275 298
* 275 277
= 1495 0
+ 409 298
+ 54 1497
* 275 1498
* 275 1497
= 1500 410
* 275 1
= 1502 1
+ 221 277
* 275 1504
= 1505 420
+ 54 1504
* 275 1507
= 1508 426
imp 1506 1509
imp 1503 1510
+ 417 285
* 275 1512
= 1513 8
+ 54 1512
* 275 1515
= 1516 836
imp 1514 1517
imp 1503 1518
all 1519
= 1502 20
+ 461 57
+ 432 1522
* 275 1523
= 1524 8
+ 54 1523
* 275 1526
= 1527 244
imp 1525 1528
imp 1521 1529
all 1530
all 1531
= 276 8
* 275 468
= 1534 244
imp 1533 1535
imp 1521 1536
all 1537
all 1538
all 1539
= 284 20
* 275 242
= 1542 244
imp 1533 1543
imp 1541 1544
all 1545
all 1546
all 1547
all 1548
spec 252 275 299
spec 1549 1 1550
spec 1540 1497 1551
spec 1532 1 1552
spec 1520 410 1553
spec 1511 0 1554
spec 52 275 299
mp 1503 1555 1556
= 1494 321
= 1495 309
+ 54 277
* 275 1560
= 1561 513
imp 1559 1562
imp 1503 1563
* 275 285
= 1565 8
+ 54 285
* 275 1567
= 1568 836
imp 1566 1569
imp 1503 1570
all 1571
* 275 1522
= 1573 8
+ 54 1522
* 275 1575
= 1576 244
imp 1574 1577
imp 1521 1578
all 1579
all 1580
spec 1540 298 1551
spec 1581 1 1582
spec 1572 321 1583
spec 1564 8 1584
mp 1503 1585 1556
* 275 57
= 1587 275
* 275 275
= 1589 307
+ 511 57
* 275 1591
= 1592 585
imp 1588 1593
imp 1590 1594
= 1587 8
= 1592 592
imp 1596 1597
imp 1590 1598
all 1599
= 1589 20
= 1592 244
imp 1596 1602
imp 1601 1603
all 1604
all 1605
+ 511 113
* 275 1607
= 1608 244
imp 1533 1609
imp 1601 1610
all 1611
all 1612
all 1613
spec 1549 275 1550
spec 1614 57 1615
spec 1606 307 1616
spec 1600 275 1617
spec 1595 20 1618
= 1589 0
* 275 274
+ 1621 275
= 1622 0
+ 304 275
= 1624 0
+ 304 274
s 1626
= 1627 177
= 1626 0
+ 304 57
s 1630
= 1631 177
= 1630 0
+ 304 1
s 1634
= 1635 177
spec 3 304 299
refl 1635
law 1638
subst 1636 1634 304 1637 1639
addS 304 1
law 1641
subst 1633 1635 305 1640 1642
refl 1631
law 1644
subst 1632 1630 305 1643 1645
addS 304 57
law 1647
subst 1629 1631 306 1646 1648
refl 1627
law 1650
subst 1628 1626 306 1649 1651
addS 304 274
law 1653
subst 1625 1627 307 1652 1654
= 275 275
= 1621 304
= 275 0
+ 304 0
= 1622 1659
imp 1658 1660
imp 1657 1661
= 1621 8
= 1622 11
imp 1658 1664
imp 1663 1665
all 1666
+ 1621 20
= 1668 11
imp 209 1669
imp 1663 1670
all 1671
all 1672
spec 216 1621 299
spec 1673 275 1674
spec 1667 304 1675
spec 1662 275 1676
= 1621 0
+ 1587 275
= 1679 0
+ 275 275
= 1681 0
+ 275 274
s 1683
= 1684 177
= 1683 0
s 643
= 1687 177
refl 1687
law 1689
subst 1688 643 302 652 1690
addS 275 57
law 1692
subst 1686 1687 303 1691 1693
refl 1684
law 1695
subst 1685 1683 303 1694 1696
addS 275 274
law 1698
subst 1682 1684 304 1697 1699
+ 275 0
= 1679 1701
imp 1658 1702
imp 1588 1703
= 1679 11
imp 1658 1705
imp 1596 1706
all 1707
+ 1587 20
= 1709 11
imp 209 1710
imp 1596 1711
all 1712
all 1713
spec 216 1587 299
spec 1714 275 1715
spec 1708 275 1716
spec 1704 275 1717
spec 59 275 299
mp 1588 1718 1719
refl 275
law 1721
mp 1656 1720 1722
subst 1680 1681 304 1700 1723
mulS 275 57
law 1725
subst 1678 1679 304 1724 1726
mp 1657 1677 1727
mp 1656 1728 1722
subst 1623 1624 307 1655 1729
mulS 275 274
law 1731
subst 1620 1622 307 1730 1732
mp 1590 1619 1733
mp 1588 1734 1719
mp 1558 1586 1735
mp 1501 1557 1736
= 298 1498
= 277 0
= 1495 511
imp 1739 1740
imp 1656 1741
= 275 8
= 285 0
= 1565 65
imp 1744 1745
imp 1743 1746
all 1747
= 297 65
imp 209 1749
imp 1743 1750
all 1751
all 1752
spec 234 275 299
spec 1753 298 1754
spec 1748 275 1755
spec 1742 1498 1756
mp 1656 1757 1722
+ 297 1
+ 409 1759
+ 54 1760
+ 1761 1313
+ 1760 1312
= 1763 1497
+ 276 1
+ 221 1765
+ 1766 1317
= 1767 1504
+ 54 1766
+ 1769 1320
= 1770 1507
imp 1768 1771
imp 829 1772
+ 284 1
+ 417 1774
+ 1775 1325
= 1776 8
+ 54 1775
+ 1778 1328
= 1779 836
imp 1777 1780
imp 829 1781
all 1782
+ 461 1
+ 432 1784
+ 1785 1334
= 1786 8
+ 54 1785
+ 1788 1337
= 1789 244
imp 1787 1790
imp 841 1791
all 1792
all 1793
* 275 254
+ 1795 1
+ 447 1796
+ 1797 113
= 1798 8
+ 54 1797
+ 1800 468
= 1801 244
imp 1799 1802
imp 841 1803
all 1804
all 1805
all 1806
spec 863 1760 864
spec 1807 1312 1808
spec 1794 1 1809
spec 1783 1497 1810
spec 1773 0 1811
mp 829 1812 870
+ 1759 406
= 1814 298
+ 1765 418
= 1816 277
+ 54 1765
+ 1818 1365
= 1819 1560
imp 1817 1820
imp 829 1821
+ 1774 433
= 1823 8
+ 54 1774
+ 1825 1372
= 1826 836
imp 1824 1827
imp 829 1828
all 1829
+ 1784 448
= 1831 8
+ 54 1784
+ 1833 1380
= 1834 244
imp 1832 1835
imp 841 1836
all 1837
all 1838
+ 1796 113
= 1840 8
+ 54 1796
+ 1842 468
= 1843 244
imp 1841 1844
imp 841 1845
all 1846
all 1847
all 1848
spec 863 1759 864
spec 1849 406 1850
spec 1839 1 1851
spec 1830 298 1852
spec 1822 8 1853
mp 829 1854 870
+ 511 1
+ 1856 583
= 1857 1591
imp 827 1858
imp 508 1859
= 1857 524
imp 835 1861
imp 508 1862
all 1863
= 1857 244
imp 835 1865
imp 529 1866
all 1867
all 1868
+ 1856 468
= 1870 244
imp 848 1871
imp 529 1872
all 1873
all 1874
all 1875
spec 558 1 571
spec 1876 57 1877
spec 1869 275 1878
spec 1864 57 1879
spec 1860 20 1880
mp 508 1881 577
mp 827 1882 872
mp 1815 1855 1883
mp 1764 1813 1884
= 297 1761
+ 409 1766
= 276 1887
+ 1887 0
= 277 1889
imp 1454 1890
imp 1888 1891
= 284 8
= 285 11
imp 1454 1894
imp 1893 1895
all 1896
= 461 8
+ 461 20
= 1899 11
imp 209 1900
imp 1898 1901
all 1902
all 1903
spec 216 297 299
spec 1904 57 1905
spec 1897 1761 1906
spec 1892 1313 1907
= 276 0
+ 702 1
+ 409 1910
+ 54 1911
* 275 1912
* 275 1911
= 1914 1760
+ 714 1
+ 221 1916
* 275 1917
= 1918 1766
+ 54 1917
* 275 1920
= 1921 1769
imp 1919 1922
imp 1503 1923
+ 728 1
+ 417 1925
* 275 1926
= 1927 8
+ 54 1926
* 275 1929
= 1930 836
imp 1928 1931
imp 1503 1932
all 1933
+ 1090 1
+ 432 1935
* 275 1936
= 1937 8
+ 54 1936
* 275 1939
= 1940 244
imp 1938 1941
imp 1521 1942
all 1943
all 1944
spec 1540 1911 1551
spec 1945 1 1946
spec 1934 1760 1947
spec 1924 0 1948
mp 1503 1949 1556
* 275 1910
= 1951 1759
* 275 1916
= 1953 1765
+ 54 1916
* 275 1955
= 1956 1818
imp 1954 1957
imp 1503 1958
* 275 1925
= 1960 8
+ 54 1925
* 275 1962
= 1963 836
imp 1961 1964
imp 1503 1965
all 1966
* 275 1935
= 1968 8
+ 54 1935
* 275 1970
= 1971 244
imp 1969 1972
imp 1521 1973
all 1974
all 1975
spec 1540 1910 1551
spec 1976 1 1977
spec 1967 1759 1978
spec 1959 8 1979
mp 1503 1980 1556
+ 61 1
* 275 1982
= 1983 1856
imp 1503 1984
imp 1588 1985
= 1502 8
= 1983 524
imp 1987 1988
imp 1588 1989
all 1990
= 1587 20
= 1983 244
imp 1987 1993
imp 1992 1994
all 1995
all 1996
* 275 794
= 1998 244
imp 1533 1999
imp 1992 2000
all 2001
all 2002
all 2003
spec 1549 57 1550
spec 2004 1 2005
spec 1997 275 2006
spec 1991 1 2007
spec 1986 20 2008
mp 1588 2009 1719
mp 1503 2010 1556
mp 1952 1981 2011
mp 1915 1950 2012
= 20 1912
= 276 511
imp 1439 2015
imp 1656 2016
= 128 0
= 284 65
imp 2018 2019
imp 1743 2020
all 2021
spec 1753 20 1754
spec 2022 275 2023
spec 2017 1912 2024
mp 1656 2025 1722
+ 409 1917
= 0 2027
= 2027 0
+ 1 20
spec 6 20 299
+ 1 1911
+ 1 1917
= 2033 5
= 1917 0
+ 1 1910
+ 1 1916
= 2037 5
= 1916 0
+ 20 1
add0 20
law 2041
= 1916 2
spec 62 20 299
refl 1910
law 2045
subst 2043 702 20 2044 2046
subst 2039 2040 20 2042 2047
refl 2036
law 2049
subst 2038 1910 20 2048 2050
+ 0 1916
= 1917 2052
refl 1911
law 2054
subst 2053 409 1 1286 2055
subst 2035 2036 2030 2051 2056
subst 2035 2030 20 2031 2057
refl 2032
law 2059
subst 2034 1911 20 2058 2060
+ 0 1917
= 2027 2062
refl 1912
law 2064
subst 2063 54 1 1262 2065
subst 2029 2032 2030 2061 2066
subst 2029 2030 20 2031 2067
subst 2028 1912 20 2068 2065
mp 2014 2026 2069
subst 1909 1913 1761 2013 2070
mp 1886 1908 2071
mp 1431 2072 1485
subst 1739 1762 1498 1885 2073
mp 1738 1758 2074
subst 1496 1499 411 1737 2075
* 277 0
* 0 277
= 2077 2078
spec 72 298 299
spec 2079 275 2080
subst 665 1494 411 2076 2081
mp 661 1493 2082
subst 405 412 403 660 2083
refl 390
law 2085
subst 404 390 403 2084 2086
+ 54 1053
+ 403 2088
+ 402 1053
= 2090 402
+ 423 1058
= 2092 423
+ 54 1058
+ 428 2094
= 2095 428
imp 2093 2096
imp 416 2097
+ 340 302
+ 276 2099
+ 2100 1067
= 2101 8
+ 322 2100
+ 54 1067
+ 2103 2104
= 2105 441
imp 2102 2106
imp 416 2107
all 2108
+ 368 302
+ 284 2110
+ 2111 1079
= 2112 8
+ 322 2111
+ 54 1079
+ 2114 2115
= 2116 244
imp 2113 2117
imp 446 2118
all 2119
all 2120
* 307 254
+ 2122 302
+ 461 2123
+ 2124 113
= 2125 8
+ 322 2124
+ 2127 468
= 2128 244
imp 2126 2129
imp 446 2130
all 2131
all 2132
all 2133
spec 484 402 497
spec 2134 1053 2135
spec 2121 274 2136
spec 2109 402 2137
spec 2098 0 2138
mp 416 2139 503
+ 401 691
= 2141 401
+ 422 700
= 2143 422
+ 515 1123
= 2145 515
imp 2144 2146
imp 508 2147
+ 2099 712
= 2149 8
+ 511 2099
+ 2151 1130
= 2152 524
imp 2150 2153
imp 508 2154
all 2155
+ 2110 726
= 2157 8
+ 511 2110
+ 2159 1139
= 2160 244
imp 2158 2161
imp 529 2162
all 2163
all 2164
+ 2123 113
= 2166 8
+ 511 2123
+ 2168 468
= 2169 244
imp 2167 2170
imp 529 2171
all 2172
all 2173
all 2174
spec 558 401 571
spec 2175 691 2176
spec 2165 275 2177
spec 2156 401 2178
spec 2148 8 2179
mp 508 2180 577
+ 302 1
= 2182 302
+ 307 1
= 2184 307
+ 587 830
= 2186 587
imp 2183 2187
imp 2185 2188
= 2182 8
= 2186 592
imp 2190 2191
imp 2185 2192
all 2193
= 2184 20
= 2186 244
imp 2190 2196
imp 2195 2197
all 2198
all 2199
+ 302 113
= 2201 8
+ 587 468
= 2203 244
imp 2202 2204
imp 2195 2205
all 2206
all 2207
all 2208
+ 584 128
+ 2210 468
= 2211 244
imp 258 2212
imp 2195 2213
all 2214
all 2215
all 2216
all 2217
+ 307 236
= 2219 20
+ 2210 262
= 2221 244
imp 258 2222
imp 2220 2223
all 2224
all 2225
all 2226
all 2227
all 2228
spec 272 307 299
spec 2229 1 2230
spec 2218 302 2231
spec 2209 1 2232
spec 2200 307 2233
spec 2194 302 2234
spec 2189 20 2235
spec 3 307 299
mp 2185 2236 2237
spec 3 302 299
mp 2183 2238 2239
mp 2142 2181 2240
mp 2091 2140 2241
= 1 2088
= 391 403
+ 310 423
= 314 2245
= 1 0
+ 2245 0
= 398 2248
imp 2247 2249
imp 2246 2250
= 346 8
+ 346 1
= 2253 11
imp 2247 2254
imp 2252 2255
all 2256
= 374 8
+ 374 20
= 2259 11
imp 209 2260
imp 2258 2261
all 2262
all 2263
spec 216 391 299
spec 2264 1 2265
spec 2257 403 2266
spec 2251 2088 2267
= 314 0
+ 57 325
+ 57 313
= 2271 0
+ 400 321
+ 322 2273
+ 1313 2274
+ 1312 2273
= 2276 402
+ 1 274
= 2278 274
+ 297 309
+ 1317 2280
= 2281 423
+ 322 2280
+ 1320 2283
= 2284 428
imp 2282 2285
imp 2279 2286
+ 276 341
+ 1325 2288
= 2289 8
+ 322 2288
+ 1328 2291
= 2292 441
imp 2290 2293
imp 2279 2294
all 2295
= 2278 20
+ 284 369
+ 1334 2298
= 2299 8
+ 322 2298
+ 1337 2301
= 2302 244
imp 2300 2303
imp 2297 2304
all 2305
all 2306
+ 322 113
+ 1347 2308
= 2309 244
imp 1346 2310
imp 2297 2311
all 2312
all 2313
all 2314
+ 613 2308
= 2316 244
imp 258 2317
imp 2297 2318
all 2319
all 2320
all 2321
all 2322
spec 632 274 633
spec 2323 1312 2324
spec 2315 2273 2325
spec 2307 274 2326
spec 2296 402 2327
spec 2287 0 2328
spec 6 274 299
mp 2279 2329 2330
+ 1 275
= 2332 275
+ 511 309
+ 1365 2334
= 2335 515
imp 510 2336
imp 2333 2337
+ 511 341
+ 1372 2339
= 2340 524
imp 520 2341
imp 2333 2342
all 2343
= 2332 20
+ 511 369
+ 1380 2346
= 2347 244
imp 531 2348
imp 2345 2349
all 2350
all 2351
+ 1387 1607
= 2353 244
imp 541 2354
imp 2345 2355
all 2356
all 2357
all 2358
+ 613 1607
= 2360 244
imp 258 2361
imp 2345 2362
all 2363
all 2364
all 2365
all 2366
spec 632 275 633
spec 2367 406 2368
spec 2359 321 2369
spec 2352 275 2370
spec 2344 401 2371
spec 2338 8 2372
spec 6 275 299
mp 2333 2373 2374
mp 506 2375 658
mp 2277 2331 2376
= 325 2274
= 313 0
= 2271 1434
imp 2379 2380
imp 1433 2381
= 345 0
+ 57 345
= 2384 11
imp 2383 2385
imp 1438 2386
all 2387
spec 1448 325 1449
spec 2388 1313 2389
spec 2382 2274 2390
mp 1431 2391 1485
+ 322 410
+ 400 691
+ 54 2394
+ 2393 2395
+ 410 2394
= 2397 2273
+ 297 700
+ 420 2399
= 2400 2280
+ 322 420
+ 54 2399
+ 2402 2403
= 2404 2283
imp 2401 2405
imp 416 2406
+ 276 712
+ 435 2408
= 2409 8
+ 322 435
+ 54 2408
+ 2411 2412
= 2413 441
imp 2410 2414
imp 416 2415
all 2416
+ 284 726
+ 450 2418
= 2419 8
+ 322 450
+ 54 2418
+ 2421 2422
= 2423 244
imp 2420 2424
imp 446 2425
all 2426
all 2427
+ 2122 275
+ 447 2429
+ 2430 113
= 2431 8
+ 322 2430
+ 2433 468
= 2434 244
imp 2432 2435
imp 446 2436
all 2437
all 2438
all 2439
spec 484 410 497
spec 2440 2394 2441
spec 2428 274 2442
spec 2417 2273 2443
spec 2407 0 2444
mp 416 2445 503
+ 321 691
= 2447 321
+ 309 700
= 2449 309
+ 511 700
+ 513 2451
= 2452 2334
imp 2450 2453
imp 2333 2454
+ 341 712
= 2456 8
+ 511 712
+ 522 2458
= 2459 524
imp 2457 2460
imp 2333 2461
all 2462
+ 369 726
= 2464 8
+ 511 726
+ 533 2466
= 2467 244
imp 2465 2468
imp 2345 2469
all 2470
all 2471
+ 2429 113
= 2473 8
+ 54 2429
+ 2475 1607
= 2476 244
imp 2474 2477
imp 2345 2478
all 2479
all 2480
all 2481
spec 2367 321 2368
spec 2482 691 2483
spec 2472 275 2484
spec 2463 321 2485
spec 2455 8 2486
mp 2333 2487 2374
+ 585 830
= 2489 585
imp 508 2490
imp 2185 2491
= 507 8
= 2489 592
imp 2493 2494
imp 2185 2495
all 2496
= 2489 244
imp 2493 2498
imp 2195 2499
all 2500
all 2501
+ 275 113
= 2503 8
+ 585 468
= 2505 244
imp 2504 2506
imp 2195 2507
all 2508
all 2509
all 2510
spec 2218 275 2231
spec 2511 1 2512
spec 2502 307 2513
spec 2497 275 2514
spec 2492 20 2515
mp 2185 2516 2237
mp 508 2517 577
mp 2448 2488 2518
mp 2398 2446 2519
= 324 2395
= 323 2393
+ 310 420
= 311 2523
= 312 0
+ 2523 0
= 313 2526
imp 2525 2527
imp 2524 2528
= 343 8
= 344 0
= 345 11
imp 2531 2532
imp 2530 2533
all 2534
= 371 8
+ 371 20
= 2537 11
imp 209 2538
imp 2536 2539
all 2540
all 2541
spec 216 323 299
spec 2542 324 2543
spec 2535 2393 2544
spec 2529 2395 2545
= 311 0
+ 322 1053
+ 411 2548
+ 410 1053
= 2550 410
+ 420 1058
= 2552 420
+ 322 1058
+ 426 2554
= 2555 2402
imp 2553 2556
imp 2279 2557
+ 435 1067
= 2559 8
+ 322 1067
+ 439 2561
= 2562 441
imp 2560 2563
imp 2279 2564
all 2565
+ 450 1079
= 2567 8
+ 322 1079
+ 454 2569
= 2570 244
imp 2568 2571
imp 2297 2572
all 2573
all 2574
+ 54 2430
+ 2576 2308
= 2577 244
imp 2432 2578
imp 2297 2579
all 2580
all 2581
all 2582
spec 2323 410 2324
spec 2583 1053 2584
spec 2575 274 2585
spec 2566 410 2586
spec 2558 0 2587
mp 2279 2588 2330
+ 513 1123
= 2590 513
imp 2450 2591
imp 829 2592
+ 522 1130
= 2594 836
imp 2457 2595
imp 829 2596
all 2597
+ 533 1139
= 2599 244
imp 2465 2600
imp 841 2601
all 2602
all 2603
+ 2475 468
= 2605 244
imp 2474 2606
imp 841 2607
all 2608
all 2609
all 2610
spec 863 321 864
spec 2611 691 2612
spec 2604 1 2613
spec 2598 321 2614
spec 2593 8 2615
mp 829 2616 870
mp 2448 2617 2518
mp 2551 2589 2618
= 322 2548
= 321 411
+ 409 420
= 309 2622
= 310 0
+ 2622 0
= 311 2625
imp 2624 2626
imp 2623 2627
= 341 8
= 342 0
= 343 11
imp 2630 2631
imp 2629 2632
all 2633
= 369 8
+ 369 20
= 2636 11
imp 209 2637
imp 2635 2638
all 2639
all 2640
spec 216 321 299
spec 2641 322 2642
spec 2634 411 2643
spec 2628 2548 2644
= 309 0
+ 320 1
+ 409 2647
+ 54 2648
+ 221 275
+ 409 2650
+ 54 2651
+ 2649 2652
+ 2648 2651
= 2654 410
+ 308 1
+ 221 2656
+ 417 275
+ 221 2658
+ 2657 2659
= 2660 420
+ 54 2657
+ 54 2659
+ 2662 2663
= 2664 426
imp 2661 2665
imp 829 2666
+ 340 1
+ 417 2668
+ 432 275
+ 417 2670
+ 2669 2671
= 2672 8
+ 54 2669
+ 54 2671
+ 2674 2675
= 2676 836
imp 2673 2677
imp 829 2678
all 2679
+ 368 1
+ 432 2681
+ 447 275
+ 432 2683
+ 2682 2684
= 2685 8
+ 54 2682
+ 54 2684
+ 2687 2688
= 2689 244
imp 2686 2690
imp 841 2691
all 2692
all 2693
+ 2122 1
+ 447 2695
+ 2696 113
= 2697 8
+ 54 2696
+ 2699 468
= 2700 244
imp 2698 2701
imp 841 2702
all 2703
all 2704
all 2705
spec 863 2648 864
spec 2706 2651 2707
spec 2694 1 2708
spec 2680 410 2709
spec 2667 0 2710
mp 829 2711 870
+ 2647 2650
= 2713 321
+ 2656 2658
= 2715 309
+ 54 2656
+ 54 2658
+ 2717 2718
= 2719 513
imp 2716 2720
imp 829 2721
+ 2668 2670
= 2723 8
+ 54 2668
+ 54 2670
+ 2725 2726
= 2727 836
imp 2724 2728
imp 829 2729
all 2730
+ 2681 2683
= 2732 8
+ 54 2681
+ 54 2683
+ 2734 2735
= 2736 244
imp 2733 2737
imp 841 2738
all 2739
all 2740
+ 2695 113
= 2742 8
+ 54 2695
+ 2744 468
= 2745 244
imp 2743 2746
imp 841 2747
all 2748
all 2749
all 2750
spec 863 2647 864
spec 2751 2650 2752
spec 2741 1 2753
spec 2731 321 2754
spec 2722 8 2755
mp 829 2756 870
+ 584 1
+ 54 275
+ 2758 2759
= 2760 585
imp 2333 2761
imp 2185 2762
= 2332 8
= 2760 592
imp 2764 2765
imp 2185 2766
all 2767
= 2760 244
imp 2764 2769
imp 2195 2770
all 2771
all 2772
+ 2758 468
= 2774 244
imp 848 2775
imp 2195 2776
all 2777
all 2778
all 2779
spec 2218 1 2231
spec 2780 275 2781
spec 2773 307 2782
spec 2768 275 2783
spec 2763 20 2784
mp 2185 2785 2237
mp 2333 2786 2374
mp 2714 2757 2787
mp 2655 2712 2788
= 275 2652
= 320 2649
+ 409 2657
= 308 2792
+ 2792 0
= 309 2794
imp 1658 2795
imp 2793 2796
= 340 8
= 341 11
imp 1658 2799
imp 2798 2800
all 2801
= 368 8
+ 368 20
= 2804 11
imp 209 2805
imp 2803 2806
all 2807
all 2808
spec 216 320 299
spec 2809 275 2810
spec 2802 2649 2811
spec 2797 2652 2812
= 308 0
* 307 1912
* 307 1911
= 2816 2648
* 307 1
= 2818 1
* 307 1917
= 2820 2657
* 307 1920
= 2822 2662
imp 2821 2823
imp 2819 2824
* 307 1926
= 2826 8
* 307 1929
= 2828 836
imp 2827 2829
imp 2819 2830
all 2831
= 2818 20
* 307 1936
= 2834 8
* 307 1939
= 2836 244
imp 2835 2837
imp 2833 2838
all 2839
all 2840
= 308 8
* 307 468
= 2843 244
imp 2842 2844
imp 2833 2845
all 2846
all 2847
all 2848
= 340 20
* 307 242
= 2851 244
imp 2842 2852
imp 2850 2853
all 2854
all 2855
all 2856
all 2857
spec 252 307 299
spec 2858 1 2859
spec 2849 1911 2860
spec 2841 1 2861
spec 2832 2648 2862
spec 2825 0 2863
spec 52 307 299
mp 2819 2864 2865
* 307 1910
= 2867 2647
* 307 1916
= 2869 2656
* 307 1955
= 2871 2717
imp 2870 2872
imp 2819 2873
* 307 1925
= 2875 8
* 307 1962
= 2877 836
imp 2876 2878
imp 2819 2879
all 2880
* 307 1935
= 2882 8
* 307 1970
= 2884 244
imp 2883 2885
imp 2833 2886
all 2887
all 2888
spec 2849 1910 2860
spec 2889 1 2890
spec 2881 2647 2891
spec 2874 8 2892
mp 2819 2893 2865
* 307 57
= 2895 307
* 307 1982
= 2897 2758
imp 2819 2898
imp 2896 2899
= 2818 8
= 2897 592
imp 2901 2902
imp 2896 2903
all 2904
= 2895 20
= 2897 244
imp 2901 2907
imp 2906 2908
all 2909
all 2910
* 307 794
= 2912 244
imp 2842 2913
imp 2906 2914
all 2915
all 2916
all 2917
spec 2858 57 2859
spec 2918 1 2919
spec 2911 307 2920
spec 2905 1 2921
spec 2900 20 2922
spec 59 307 299
mp 2896 2923 2924
mp 2819 2925 2865
mp 2868 2894 2926
mp 2817 2866 2927
= 307 307
= 308 584
imp 1439 2930
imp 2929 2931
= 307 8
= 340 65
imp 2018 2934
imp 2933 2935
all 2936
= 320 65
imp 209 2938
imp 2933 2939
all 2940
all 2941
spec 234 307 299
spec 2942 20 2943
spec 2937 307 2944
spec 2932 1912 2945
refl 307
law 2947
mp 2929 2946 2948
mp 2014 2949 2069
subst 2814 2815 2649 2928 2950
mp 2791 2813 2951
= 275 2651
= 275 1455
imp 1658 2954
spec 225 275 1458
spec 2955 2651 2956
= 275 2650
= 275 222
imp 1658 2959
spec 1467 275 1468
spec 2960 2650 2961
= 275 1464
imp 1658 2963
spec 1477 275 1478
spec 2964 275 2965
mp 1656 2966 1722
mp 2958 2962 2967
mp 2953 2957 2968
mp 2790 2952 2969
subst 2646 2653 411 2789 2970
mp 2621 2645 2971
* 274 1054
* 274 1053
= 2974 1053
* 274 1058
= 2976 1058
* 274 1062
= 2978 2554
imp 2977 2979
imp 909 2980
* 274 1067
= 2982 8
* 274 1071
= 2984 441
imp 2983 2985
imp 909 2986
all 2987
* 274 1079
= 2989 8
* 274 1083
= 2991 244
imp 2990 2992
imp 927 2993
all 2994
all 2995
spec 945 1053 956
spec 2996 274 2997
spec 2988 1053 2998
spec 2981 0 2999
mp 909 3000 961
* 274 1123
= 3002 1123
imp 966 3003
imp 995 3004
* 274 1130
= 3006 836
imp 973 3007
imp 995 3008
all 3009
* 274 1139
= 3011 244
imp 981 3012
imp 1005 3013
all 3014
all 3015
spec 1017 691 1018
spec 3016 1 3017
spec 3010 691 3018
spec 3005 8 3019
mp 995 3020 1023
mp 964 3021 1025
mp 2975 3001 3022
= 310 322
imp 105 3024
imp 1029 3025
spec 1044 0 1045
spec 1043 274 3027
spec 3026 1054 3028
mp 1029 3029 1050
mp 1205 3030 1303
subst 2624 2973 2548 3023 3031
mp 2620 2972 3032
subst 2547 2549 2393 2619 3033
mp 2522 2546 3034
= 297 0
* 275 1052
* 275 903
= 3038 2394
* 275 910
= 3040 2399
* 275 1061
= 3042 2403
imp 3041 3043
imp 1503 3044
* 275 918
= 3046 8
* 275 1070
= 3048 836
imp 3047 3049
imp 1503 3050
all 3051
* 275 928
= 3053 8
* 275 1082
= 3055 244
imp 3054 3056
imp 1521 3057
all 3058
all 3059
spec 1540 903 1551
spec 3060 1 3061
spec 3052 2394 3062
spec 3045 0 3063
mp 1503 3064 1556
* 275 691
= 3066 691
* 275 700
= 3068 700
* 275 967
= 3070 2451
imp 3069 3071
imp 1588 3072
* 275 712
= 3074 8
* 275 974
= 3076 524
imp 3075 3077
imp 1588 3078
all 3079
* 275 726
= 3081 8
* 275 982
= 3083 244
imp 3082 3084
imp 1992 3085
all 3086
all 3087
spec 2004 691 2005
spec 3088 275 3089
spec 3080 691 3090
spec 3073 8 3091
mp 1588 3092 1719
* 275 830
= 3094 830
imp 1503 3095
imp 1503 3096
= 3094 836
imp 1987 3098
imp 1503 3099
all 3100
= 3094 244
imp 1987 3102
imp 1521 3103
all 3104
all 3105
spec 1540 1 1551
spec 3106 1 3107
spec 3101 1 3108
spec 3097 20 3109
mp 1503 3110 1556
mp 1503 3111 1556
mp 3067 3093 3112
mp 3039 3065 3113
= 297 511
imp 209 3115
imp 1656 3116
= 276 65
imp 1439 3118
imp 1743 3119
all 3120
spec 1753 8 1754
spec 3121 275 3122
spec 3117 1052 3123
mp 1656 3124 1722
mp 1206 3125 1268
subst 3036 3037 2395 3114 3126
* 0 20
= 76 3128
spec 72 8 299
spec 3129 275 3130
subst 2525 400 2395 3127 3131
mp 2521 3035 3132
subst 2379 2396 2274 2520 3133
mp 2378 2392 3134
subst 2272 2275 403 2377 3135
spec 219 325 299
subst 2269 2270 403 3136 3137
mp 2244 2268 3138
= 1 1053
= 1 1455
imp 2247 3141
spec 225 1 1458
spec 3142 1053 3143
= 1 691
= 1 222
imp 2247 3146
spec 1467 1 1468
spec 3147 691 3148
= 1 1
= 1 1464
imp 2247 3151
spec 1477 1 1478
spec 3152 1 3153
refl 1
law 3155
mp 3150 3154 3156
mp 3145 3149 3157
mp 3140 3144 3158
mp 2243 3139 3159
subst 399 2089 403 2242 3160
subst 399 403 390 2087 3161
mp 396 397 3162
intro 3163
mp 339 394 3164
+ 329 0
= 3166 312
imp 3167 95
all 3168
imp 3169 95
+ 328 0
= 3171 311
imp 3172 95
all 3173
imp 3174 95
+ 350 0
= 3176 343
imp 3177 95
all 3178
imp 3179 95
+ 351 0
= 3181 8
imp 3182 95
all 3183
imp 3184 95
+ 343 8
= 357 3186
imp 3187 95
all 3188
imp 3189 95
imp 3185 3190
imp 3180 3191
+ 678 0
= 3193 371
imp 3194 95
all 3195
imp 3196 95
+ 680 0
+ 371 8
= 3198 3199
imp 3200 95
all 3201
imp 3202 95
imp 109 3203
imp 3197 3204
all 3205
+ 236 128
* 274 3207
s 236
+ 3208 3209
+ 3210 0
= 3211 113
imp 3212 95
all 3213
imp 3214 95
+ 3210 20
+ 3216 0
= 3217 136
imp 3218 95
all 3219
imp 3220 95
imp 109 3221
imp 3215 3222
all 3223
all 3224
spec 145 388 299
spec 3225 323 3226
spec 3206 389 3227
spec 3192 324 3228
= 161 310
imp 3230 95
all 3231
imp 3232 95
+ 327 0
= 3234 309
imp 3235 95
all 3236
imp 3237 95
+ 348 0
= 3239 341
imp 3240 95
all 3241
imp 3242 95
+ 349 0
= 3244 8
imp 3245 95
all 3246
imp 3247 95
+ 341 8
= 3176 3249
imp 3250 95
all 3251
imp 3252 95
imp 3248 3253
imp 3243 3254
+ 676 0
= 3256 369
imp 3257 95
all 3258
imp 3259 95
+ 892 0
+ 369 8
= 3261 3262
imp 3263 95
all 3264
imp 3265 95
imp 109 3266
imp 3260 3267
all 3268
+ 3208 0
= 3270 113
imp 3271 95
all 3272
imp 3273 95
+ 3208 20
+ 3275 0
= 3276 136
imp 3277 95
all 3278
imp 3279 95
imp 109 3280
imp 3274 3281
all 3282
all 3283
spec 145 387 299
spec 3284 321 3285
spec 3269 9 3286
spec 3255 322 3287
mp 3238 3288 299
mp 3233 3289 299
mp 3175 3229 3290
= 1701 275
imp 3292 95
all 3293
imp 3294 95
= 286 113
imp 3296 95
all 3297
imp 3298 95
= 1701 8
imp 3300 95
all 3301
imp 3302 95
= 3181 149
imp 3304 95
all 3305
imp 3306 95
imp 3303 3307
imp 3299 3308
+ 1522 0
= 3310 128
imp 3311 95
all 3312
imp 3313 95
* 1522 20
+ 3315 0
* 128 8
= 3316 3317
imp 3318 95
all 3319
imp 3320 95
imp 109 3321
imp 3314 3322
all 3323
+ 1795 57
+ 3325 0
= 3326 113
imp 3327 95
all 3328
imp 3329 95
* 3325 20
+ 3331 0
= 3332 149
imp 3333 95
all 3334
imp 3335 95
imp 109 3336
imp 3330 3337
all 3338
all 3339
spec 158 298 299
spec 3340 8 3341
spec 3324 275 3342
spec 3309 275 3343
mp 282 3344 299
spec 98 275 299
mp 3295 3345 3346
mp 3170 3291 3347
mp 335 3165 3348
mp 319 326 3349
intro 3350
mp 283 301 3351
intro 3352
intro 3353
gen 3354
gen 3355
gen 3356
intro 3357
v n7
* 3359 8
+ 3360 236
* 254 8
+ 3362 128
+ 3361 3363
= 3364 0
* 255 0
+ 3366 257
+ 3359 254
* 3368 8
+ 3369 3207
= 3370 0
+ 76 257
+ 149 3207
+ 149 0
= 3373 3374
refl 3372
law 3376
subst 3375 257 8 299 3377
+ 70 3207
= 3370 3379
refl 3367
law 3381
subst 3380 255 20 299 3382
subst 3371 3372 244 3378 3383
* 0 236
* 0 254
+ 113 128
+ 3386 3387
+ 3385 3388
= 0 3370
+ 3385 3386
+ 3391 3387
* 8 254
* 8 3359
+ 3393 3394
+ 3395 0
+ 3394 0
+ 3393 3397
= 3396 3398
* 20 3359
+ 3400 8
+ 3401 0
+ 3400 11
= 3402 3403
all 3404
spec 26 3385 299
spec 3405 3386 3406
spec 3399 3387 3407
+ 3391 257
+ 3395 3207
= 3410 3396
+ 236 0
+ 0 236
= 3412 3413
spec 18 128 299
spec 3414 113 3415
refl 3409
law 3417
subst 3411 257 3387 3416 3418
+ 0 3207
= 3370 3420
= 3369 0
+ 236 254
* 3423 0
+ 254 3359
* 3425 8
= 3426 0
+ 261 259
+ 3362 3360
= 3429 0
+ 3385 259
+ 3393 3360
+ 3393 0
= 3432 3433
* 3359 0
* 0 3359
= 3435 3436
spec 72 254 299
spec 3437 0 3438
refl 3431
law 3440
subst 3434 259 3386 3439 3441
+ 0 3360
= 3429 3443
= 259 3386
spec 72 236 299
spec 3445 0 3446
refl 3428
law 3448
subst 3444 261 3385 3447 3449
subst 3430 3431 3391 3442 3450
* 3425 0
+ 259 3435
= 3452 3453
+ 3359 8
* 3455 0
+ 3435 65
= 3456 3457
all 3458
spec 86 236 299
spec 3459 254 3460
spec 3454 0 3461
subst 3427 3428 3391 3451 3462
= 3369 70
+ 3359 0
+ 0 3359
= 3465 3466
spec 18 254 299
spec 3467 236 3468
refl 3366
law 3470
subst 3464 255 3423 3469 3471
subst 3422 3424 3391 3463 3472
subst 3421 3366 3391 3473 3382
subst 3371 3409 3392 3419 3474
subst 3371 3392 3389 3408 3475
subst 3390 3367 3389 3476 3382
+ 3386 128
+ 3385 113
+ 3478 3479
+ 3394 236
+ 3393 128
+ 3481 3482
= 3483 0
+ 3385 3387
+ 3386 3485
+ 3394 3433
= 3487 3398
v n8
* 20 3489
+ 3490 11
+ 3490 0
+ 8 3492
= 3491 3493
all 3494
spec 37 3386 299
spec 3495 3385 3496
spec 3488 3387 3497
+ 128 3479
+ 3386 3499
+ 236 3482
+ 3394 3501
= 3502 3397
= 3501 0
+ 3385 257
+ 3393 3207
= 3506 3433
refl 3505
law 3508
subst 3507 257 3387 3416 3509
+ 236 3433
+ 3393 3412
= 3511 3512
+ 254 11
+ 254 0
+ 8 3515
= 3514 3516
all 3517
spec 37 128 299
spec 3518 3385 3519
spec 3513 113 3520
subst 3504 3505 3485 3510 3521
refl 3500
law 3523
subst 3503 3499 3485 3522 3524
+ 3481 0
+ 3394 3412
= 3526 3527
+ 3490 8
+ 3529 0
= 3530 3491
all 3531
spec 26 3386 299
spec 3532 128 3533
spec 3528 3479 3534
subst 3484 3500 3486 3525 3535
subst 3484 3486 3389 3498 3536
+ 3478 262
+ 3481 3363
= 3539 3526
+ 0 128
= 3363 3541
refl 262
law 3543
subst 3542 261 3385 3447 3544
refl 3538
law 3546
subst 3540 262 3479 3545 3547
+ 0 3363
= 3364 3549
= 3361 3413
refl 260
law 3552
subst 3551 259 3386 3439 3553
refl 263
law 3555
subst 3550 260 3478 3554 3556
subst 3365 3538 3480 3548 3557
subst 3365 3480 3389 3537 3558
subst 3365 3389 3367 3477 3559
subst 3365 3367 244 3384 3560
intro 3561
intro 3562
gen 3563
gen 3564
gen 3565
gen 3566
gen 3567
gen 3568
gen 3569
mp 273 3358 3570
intro 3571
* 236 8
+ 3573 128
* 254 3574
= 3575 0
* 237 0
+ 3577 239
* 254 236
* 3579 8
* 254 128
+ 3580 3581
= 3582 0
+ 76 239
+ 149 3581
= 3585 3374
refl 3584
law 3587
subst 3586 239 8 299 3588
+ 70 3581
= 3582 3590
refl 3578
law 3592
subst 3591 237 20 299 3593
subst 3583 3584 244 3589 3594
* 128 236
* 0 3596
* 113 236
+ 3597 3598
= 0 3582
+ 3597 239
* 236 254
* 8 3602
+ 3603 3581
+ 3603 0
= 3604 3605
spec 3445 113 3446
refl 3601
law 3608
subst 3606 239 3598 3607 3609
+ 0 3581
= 3582 3611
= 3580 0
* 3596 0
* 3602 8
= 3615 0
* 128 3385
* 236 3393
= 3618 0
* 0 128
* 3620 236
* 8 236
* 3622 0
* 8 261
= 3623 3624
spec 92 0 299
spec 91 128 3626
spec 3625 236 3627
* 241 236
* 3573 254
= 3630 3386
= 261 3385
spec 72 128 299
spec 3632 0 3633
refl 3629
law 3635
subst 3631 241 3620 3634 3636
= 0 3630
* 3573 0
* 236 65
= 3639 3640
* 3362 0
* 254 65
= 3642 3643
all 3644
spec 92 128 299
spec 3645 0 3646
spec 3641 236 3647
subst 3638 3629 3617 3648 3636
subst 3619 3629 3621 3637 3649
subst 3619 3621 3597 3628 3650
* 128 261
* 236 3362
= 3653 261
refl 3652
law 3655
subst 3654 261 3385 3447 3656
* 3602 0
* 236 259
= 3658 3659
spec 3645 236 3646
spec 3660 0 3661
subst 3616 3652 3617 3657 3662
subst 3616 3617 3597 3651 3663
= 3580 70
spec 3445 128 3446
refl 3577
law 3667
subst 3665 237 3596 3666 3668
subst 3613 3614 3597 3664 3669
subst 3612 3577 3597 3670 3593
subst 3583 3601 3599 3610 3671
subst 3600 3578 3599 3672 3593
+ 3620 113
* 236 3674
+ 3622 128
* 254 3676
= 3677 0
* 236 3620
+ 3679 239
* 254 3622
+ 3681 3581
= 3682 0
= 3682 3611
= 3681 0
* 0 237
* 8 3579
= 3687 65
refl 3686
law 3689
subst 3688 237 3596 3666 3690
* 3385 128
* 3393 0
* 8 259
= 3693 3694
spec 91 236 3626
spec 3695 128 3696
* 261 128
* 3362 236
= 3699 3385
refl 3698
law 3701
subst 3700 261 3385 3447 3702
= 0 3699
* 3360 0
* 3359 65
= 3705 3706
all 3707
spec 92 236 299
spec 3708 0 3709
spec 3644 128 3710
subst 3704 3698 3679 3711 3702
subst 3685 3698 3692 3703 3712
subst 3685 3692 3686 3697 3713
subst 3685 3686 3597 3691 3714
refl 3680
law 3716
subst 3684 3679 3597 3715 3717
subst 3683 3601 3599 3610 3718
+ 3622 0
* 254 3720
+ 3681 259
= 3721 3722
* 3359 11
+ 3360 3435
= 3724 3725
all 3726
spec 80 236 299
spec 3727 3620 3728
spec 3723 113 3729
subst 3678 3680 3599 3719 3730
= 3575 259
= 3574 3541
refl 242
law 3734
subst 3733 241 3620 3634 3735
refl 243
law 3737
subst 3732 242 3674 3736 3738
subst 3576 3675 3599 3731 3739
subst 3576 3599 3578 3673 3740
subst 3576 3578 244 3595 3741
intro 3742
intro 3743
gen 3744
gen 3745
gen 3746
gen 3747
gen 3748
gen 3749
mp 253 3572 3750
intro 3751
* 128 113
= 3753 0
* 8 20
* 20 113
= 3756 76
refl 3755
law 3758
subst 3757 20 0 299 3759
* 0 113
= 3753 3761
refl 228
law 3763
subst 3762 113 8 299 3764
subst 3754 3755 65 3760 3765
intro 3766
intro 3767
gen 3768
gen 3769
gen 3770
gen 3771
mp 235 3752 3772
intro 3773
+ 417 8
= 0 3775
= 3775 0
spec 6 0 299
= 3775 16
refl 222
law 3780
subst 3779 221 1 1241 3781
subst 3777 5 0 3778 3782
subst 3776 222 0 3783 3781
subst 209 0 222 3784 299
intro 3785
gen 3786
gen 3787
gen 3788
mp 227 3774 3789
intro 3790
= 9 0
spec 18 0 299
spec 17 57 3793
+ 8 57
= 0 3795
= 3795 0
s 2
s 1231
= 3799 177
refl 3798
law 3801
subst 3800 2 0 1274 3802
addS 0 1
law 3804
subst 3797 3798 177 3803 3805
refl 653
law 3807
subst 3796 653 177 3806 3808
subst 3792 653 218 3794 3809
gen 3810
mp 220 3791 3811
intro 3812
= 257 0
+ 8 20
+ 20 113
= 3816 28
refl 3815
law 3818
subst 3817 20 0 299 3819
+ 0 113
= 257 3821
refl 210
law 3823
subst 3822 113 8 299 3824
subst 3814 3815 11 3820 3825
intro 3826
intro 3827
gen 3828
gen 3829
gen 3830
gen 3831
mp 217 3813 3832
intro 3833
= 0 8
imp 3835 95
spec 199 0 299
spec 198 8 3837
imp 122 95
= 11 113
imp 3840 95
all 3841
imp 3842 95
imp 3839 3843
spec 190 8 299
spec 3844 0 3845
mp 184 3846 299
mp 188 3838 3847
imp 209 122
spec 111 8 299
spec 3849 0 3850
refl 0
law 3852
subst 3835 0 8 299 3853
mp 105 3851 3854
mp 109 299 3855
intro 3856
mp 3836 3848 3857
intro 3858
gen 3859
gen 3860
mp 207 3834 3861
intro 3862
= 3244 20
imp 3864 95
all 3865
imp 3866 95
spec 182 0 299
mp 176 3868 299
+ 677 0
= 3870 113
imp 3871 95
all 3872
imp 3873 95
spec 3872 0 299
+ 677 8
= 3876 0
= 0 113
= 0 134
refl 136
law 3880
subst 3879 136 20 299 3881
refl 20
law 3883
subst 3878 20 136 3882 3884
= 3876 129
= 0 20
refl 8
law 3888
subst 3887 8 177 299 3889
+ 57 3821
+ 113 177
+ 128 9
= 0 3893
= 3893 0
+ 113 218
+ 128 1309
= 3897 0
+ 57 114
+ 128 8
+ 57 3900
= 3901 218
= 129 3541
spec 18 113 299
spec 3903 0 3904
refl 3899
law 3906
subst 3902 114 3821 3905 3907
+ 128 218
+ 57 129
= 3909 3910
+ 236 11
+ 8 3412
= 3912 3913
all 3914
spec 37 113 299
spec 3915 57 3916
spec 3911 0 3917
subst 3898 3899 3891 3908 3918
= 3893 129
refl 3892
law 3921
subst 3920 177 218 3810 3922
subst 3895 3896 3891 3919 3923
subst 3894 3892 3891 3924 3922
+ 603 0
+ 57 128
+ 3927 8
= 3928 0
+ 3927 0
= 3930 3910
+ 1309 0
+ 57 11
= 3932 3933
all 3934
spec 26 57 299
spec 3935 113 3936
spec 3931 0 3937
subst 3929 3899 3891 3908 3938
= 3876 16
= 677 0
+ 113 57
spec 3903 57 3904
+ 128 57
= 0 3944
= 3944 0
+ 113 1
s 3947
+ 128 1
s 3949
= 3950 177
add0 113
law 3952
refl 3948
law 3954
subst 3951 3947 113 3953 3955
addS 113 1
law 3957
subst 3946 3948 349 3956 3958
refl 3942
law 3960
subst 3945 3942 349 3959 3961
subst 3941 3942 603 3943 3962
refl 3244
law 3964
subst 3940 349 603 3963 3965
subst 3877 3926 3891 3939 3966
subst 3877 3891 3892 3925 3967
subst 3886 177 8 3890 3968
subst 3877 136 20 3885 3969
mp 3864 3875 3970
intro 3971
mp 3874 299 3972
intro 3973
gen 3974
mp 180 3869 3975
intro 3976
dne 3977
mp 3867 299 3978
intro 3979
= 113 114
subst 3835 0 1 299 3853
= 0 3947
refl 2040
law 3984
subst 3983 2040 20 2042 3985
subst 3981 1 0 3982 3986
subst 1439 28 8 299 3987
mp 40 299 3988
intro 3989
dne 3990
mp 3867 299 3991
intro 3992
mp 176 3980 3993
intro 3994
dne 3995
mp 3867 299 3996
intro 3997
gen 3998
mp 108 299 3999
intro 4000
dne 4001
intro 4002
intro 4003
gen 4004
gen 4005
mp 200 3863 4006
intro 4007
imp 196 95
= 11 160
imp 4010 95
all 4011
imp 4012 95
imp 4009 4013
all 4014
imp 190 4015
all 4016
imp 103 95
= 11 1
imp 4019 95
all 4020
imp 4021 95
imp 4018 4022
all 4023
ind 190
spec 103 0 299
mp 103 299 4026
intro 4027
dne 4028
intro 4029
gen 4030
mp 4024 4025 4031
= 28 349
imp 4033 95
all 4034
imp 4035 95
= 11 677
imp 4037 95
all 4038
imp 4039 95
spec 167 0 299
spec 166 20 4041
= 129 8
imp 4043 95
all 4044
imp 4045 95
imp 4046 95
= 11 128
imp 4048 95
all 4049
imp 4050 95
imp 4047 4051
spec 4052 0 299
= 3870 8
imp 4054 95
all 4055
imp 4056 95
= 3870 9
imp 4058 95
all 4059
imp 4060 95
imp 4046 4061
spec 167 20 299
spec 4062 0 4063
mp 122 4064 299
subst 4057 177 8 3890 4065
mp 3867 299 4066
intro 4067
mp 3839 4053 4068
mp 3843 4042 4069
subst 4040 177 8 3890 4070
mp 4036 299 4071
intro 4072
gen 4073
mp 180 3869 4074
intro 4075
dne 4076
mp 4013 299 4077
intro 4078
= 11 349
imp 4080 95
all 4081
imp 4082 95
spec 103 9 299
subst 4083 1 0 3982 4084
mp 4013 299 4085
intro 4086
mp 176 4079 4087
intro 4088
dne 4089
intro 4090
gen 4091
intro 4092
gen 4093
mp 4017 4032 4094
mp 191 4008 4095
intro 4096
= 177 1
imp 4098 95
= 9 177
imp 4100 95
all 4101
imp 4102 95
imp 4099 4103
imp 182 4104
all 4105
imp 3150 95
= 1 177
imp 4108 95
all 4109
imp 4110 95
imp 4107 4111
ind 182
mp 3150 299 3156
intro 4114
dne 4115
intro 4116
mp 4112 4113 4117
= 177 177
spec 4101 0 299
refl 177
law 4121
mp 4119 4120 4122
intro 4123
intro 4124
intro 4125
gen 4126
mp 4106 4118 4127
mp 183 4097 4128
intro 4129
nz 0
law 4131
+ 8 177
= 4133 1231
+ 0 9
= 4135 2
= 9 1
imp 4136 4137
+ 0 160
= 4139 16
= 160 8
imp 4140 4141
all 4142
spec 49 177 299
spec 4143 1 4144
spec 4138 8 4145
+ 20 9
= 4147 0
+ 160 8
= 4149 0
= 0 2040
refl 1231
law 4152
subst 4151 1231 8 1233 4153
subst 4150 8 1231 4154 299
+ 57 16
= 0 4149
+ 1310 8
= 4158 0
+ 57 21
= 4160 218
= 28 45
spec 18 8 299
spec 4162 0 4163
refl 3933
law 4165
subst 4161 11 16 4164 4166
+ 1310 0
+ 57 28
= 4168 4169
spec 3935 8 3936
spec 4170 0 4171
subst 4159 3933 4156 4167 4172
= 4149 16
spec 4162 57 4163
+ 20 57
= 0 4176
= 4176 0
s 2040
= 4179 177
refl 3799
law 4181
subst 4180 1231 8 1233 4182
addS 8 1
law 4184
subst 4178 3799 9 4183 4185
refl 3795
law 4187
subst 4177 3795 9 4186 4188
subst 880 3795 1309 4175 4189
refl 10
law 4191
subst 4174 9 1309 4190 4192
subst 4150 3932 4156 4173 4193
subst 4157 10 4156 4194 4192
+ 8 218
+ 20 1309
= 4197 0
+ 20 218
= 4199 4169
+ 113 11
+ 8 114
= 4201 4202
all 4203
spec 37 8 299
spec 4204 57 4205
spec 4200 0 4206
subst 4198 3933 4156 4167 4207
= 4147 28
refl 4133
law 4210
subst 4209 177 218 3810 4211
subst 4148 4196 4156 4208 4212
subst 4148 4156 10 4195 4213
subst 4148 10 1231 4155 4214
mp 4134 4146 4215
mp 4098 4132 4216
mp 95 299 4217
intro 4218
gen 4219
mp 171 299 4220
intro 4221
dne 4222
intro 4223
gen 4224
mp 174 4130 4225
intro 4226
= 3244 160
imp 4228 95
all 4229
imp 4230 95
spec 4229 0 299
+ 349 8
= 4233 177
= 0 136
refl 28
law 4236
subst 4235 28 8 299 4237
subst 3887 8 28 4238 3889
= 4233 0
+ 57 45
s 28
s 136
= 0 4243
= 4243 0
+ 45 57
+ 8 113
+ 4247 57
= 4248 0
+ 0 1310
= 4196 3933
spec 37 0 299
spec 36 57 4252
spec 4251 20 4253
+ 0 4176
+ 8 3942
= 4256 11
= 114 3821
spec 18 20 299
spec 4258 57 4259
refl 4255
law 4261
subst 4257 4176 1310 4260 4262
+ 4247 0
= 4264 4202
spec 26 0 299
spec 25 20 4266
spec 4265 57 4267
subst 4249 4255 4250 4263 4268
subst 4249 4250 4241 4254 4269
s 45
= 0 4248
+ 45 1
s 4273
+ 4247 1
s 4275
= 4276 177
add0 45
law 4278
refl 4274
law 4280
subst 4277 4273 45 4279 4281
addS 45 1
law 4283
subst 4249 4274 4271 4282 4284
refl 4246
law 4286
subst 4272 4246 4271 4285 4287
= 4243 177
spec 4258 0 4259
refl 4242
law 4291
subst 4289 28 45 4290 4292
subst 4245 4271 4246 4288 4293
subst 4245 4246 4241 4270 4294
subst 4244 4242 4241 4295 4292
+ 603 8
= 4297 0
+ 57 136
= 4299 218
refl 4169
law 4301
subst 4300 28 45 4290 4302
= 3926 3899
spec 3935 20 3936
spec 4304 0 4305
subst 4298 4169 4241 4303 4306
= 4233 16
= 0 3942
= 3942 0
= 3948 177
refl 4179
law 4312
subst 4311 2040 20 2042 4313
addS 20 1
law 4315
subst 4310 4179 160 4314 4316
refl 4176
law 4318
subst 4309 4176 160 4317 4319
subst 886 4176 1310 4260 4320
refl 161
law 4322
subst 4308 160 1310 4321 4323
subst 4240 4168 4241 4307 4324
subst 4240 4241 4242 4296 4325
subst 4234 28 8 4239 4326
mp 162 4232 4327
intro 4328
mp 4231 299 4329
intro 4330
gen 4331
mp 108 299 4332
intro 4333
dne 4334
intro 4335
gen 4336
gen 4337
mp 168 4227 4338
intro 4339
+ 239 0
= 4341 147
imp 4342 95
all 4343
imp 4344 95
+ 3581 0
= 4346 239
imp 4347 95
all 4348
imp 4349 95
* 8 113
+ 4351 241
+ 239 4352
= 4353 147
spec 4348 4352 299
* 20 128
+ 4356 70
+ 3581 4357
= 4358 3761
+ 236 8
= 0 236
+ 254 20
= 0 4362
refl 4360
law 4364
subst 4363 4360 128 299 4365
refl 128
law 4367
subst 4361 128 4360 4366 4368
* 4362 8
+ 4356 4370
+ 3581 4371
* 4362 0
= 4372 4373
= 0 3900
refl 114
law 4376
subst 4375 114 20 299 4377
subst 3878 20 114 4378 3884
= 4372 0
+ 4351 3598
+ 3385 4381
+ 70 4382
* 4360 114
* 4362 3900
= 0 4385
= 4385 0
+ 8 236
* 4388 3821
+ 20 254
+ 8 128
* 4390 4391
= 4392 0
+ 70 4351
+ 3385 3598
+ 4394 4395
+ 3755 4356
* 128 254
+ 3393 4398
+ 4397 4399
= 4400 0
+ 4351 4395
+ 70 4402
+ 4356 4399
+ 3755 4404
+ 3755 0
= 4405 4406
+ 4356 3433
+ 4356 0
+ 3393 4409
= 4408 4410
+ 3598 11
+ 3598 0
+ 8 4413
= 4412 4414
all 4415
spec 37 4351 299
spec 4416 3385 4417
spec 4411 3598 4418
refl 4403
law 4420
subst 4407 4402 4382 4419 4421
+ 4397 0
+ 3755 4409
= 4423 4424
+ 3756 8
+ 4426 0
+ 3756 11
= 4427 4428
all 4429
spec 26 70 299
spec 4430 4351 4431
spec 4425 4395 4432
subst 4401 4403 4383 4422 4433
* 8 3821
* 236 3821
+ 4435 4436
* 20 4391
* 254 4391
+ 4438 4439
= 4440 0
+ 4394 4436
+ 4397 4439
= 4443 4423
= 4439 0
+ 261 239
+ 3362 3581
= 4447 0
+ 3385 239
+ 3393 3581
= 4450 3433
refl 4449
law 4452
subst 4451 239 3598 3607 4453
= 4447 3611
refl 4446
law 4456
subst 4455 261 3385 3447 4457
subst 4448 4449 4395 4454 4458
* 254 11
+ 3362 259
= 4460 4461
spec 3727 0 3728
spec 4462 113 4463
subst 4445 4446 4395 4459 4464
refl 4442
law 4466
subst 4444 4436 4395 4465 4467
+ 0 4439
= 4440 4469
= 4438 0
+ 65 4351
+ 75 4356
+ 0 4356
= 4473 4474
spec 3129 0 3130
refl 4472
law 4477
subst 4475 65 70 4476 4478
* 113 11
* 113 0
+ 149 4481
= 4480 4482
all 4483
spec 80 8 299
spec 4484 0 4485
spec 78 113 4486
subst 4471 4472 4394 4479 4487
refl 4437
law 4489
subst 4470 4435 4394 4488 4490
subst 4441 4442 4396 4468 4491
* 4390 0
+ 76 259
= 4493 4494
* 136 0
+ 4481 65
= 4496 4497
all 4498
spec 86 8 299
spec 4499 236 4500
spec 4495 3821 4501
subst 4393 4437 4396 4492 4502
subst 4393 4396 4383 4434 4503
* 4388 114
* 4390 3900
= 4506 4493
refl 4505
law 4508
subst 4507 114 3821 3905 4509
* 0 3900
= 4385 4511
+ 0 254
= 3515 4513
spec 18 236 299
spec 4514 8 4515
refl 4384
law 4517
subst 4512 4360 4388 4516 4518
subst 4387 4505 4389 4510 4519
subst 4387 4389 4383 4504 4520
subst 4386 4384 4383 4521 4518
+ 3385 4351
+ 70 4523
+ 3598 4524
+ 3393 4356
+ 3755 4526
+ 4398 4527
= 4528 0
+ 3598 4523
+ 70 4530
+ 4398 4526
+ 3755 4532
= 4533 4406
= 4532 0
+ 3598 4351
+ 3385 4536
+ 4398 4356
+ 3393 4538
= 4539 3433
+ 4398 0
+ 0 4398
= 4541 4542
spec 18 3598 299
spec 4543 4351 4544
refl 4537
law 4546
subst 4540 4536 4381 4545 4547
+ 4398 3433
+ 3393 4541
= 4549 4550
* 236 3359
+ 4552 11
+ 4552 0
+ 8 4554
= 4553 4555
all 4556
spec 37 3598 299
spec 4557 3385 4558
spec 4551 4351 4559
subst 4535 4537 4382 4548 4560
refl 4531
law 4562
subst 4534 4530 4382 4561 4563
+ 4398 4406
+ 3755 4541
= 4565 4566
spec 4557 70 4558
spec 4567 4523 4568
subst 4529 4531 4383 4564 4569
* 4360 0
+ 4351 4571
+ 3598 4572
+ 4398 4371
= 4574 4541
= 4371 0
+ 70 3385
+ 4351 4577
+ 3755 3393
+ 4356 4579
= 4580 0
+ 4351 3385
+ 70 4582
+ 4356 3393
+ 3755 4584
= 4585 4406
= 4409 4474
spec 18 4351 299
spec 4587 3385 4588
refl 4583
law 4590
subst 4586 4582 4523 4589 4591
+ 4356 4406
= 4593 4424
spec 4416 70 4417
spec 4594 3385 4595
subst 4581 4583 4524 4592 4596
= 4371 4409
= 4370 0
* 4388 0
* 4390 8
= 4601 0
+ 65 261
+ 75 3362
= 4604 0
+ 70 261
+ 3755 3362
= 4607 4406
refl 4606
law 4609
subst 4608 261 3385 3447 4610
+ 0 3362
= 4604 4612
refl 4603
law 4614
subst 4613 65 70 4476 4615
subst 4605 4606 4577 4611 4616
spec 4495 0 4501
subst 4602 4603 4577 4617 4618
= 4370 70
refl 4571
law 4621
subst 4620 4360 4388 4516 4622
subst 4599 4600 4577 4619 4623
refl 4572
law 4625
subst 4598 4571 4577 4624 4626
subst 4576 4578 4524 4597 4627
refl 4573
law 4629
subst 4575 4572 4524 4628 4630
+ 0 4371
= 4372 4632
+ 239 4572
refl 4634
law 4635
subst 4633 239 3598 3607 4636
subst 4380 4573 4525 4631 4637
subst 4380 4525 4383 4570 4638
subst 4380 4383 4384 4522 4639
subst 4374 114 20 4379 4640
subst 4359 4360 128 4369 4641
mp 4354 4355 4642
intro 4643
mp 4350 299 4644
intro 4645
gen 4646
mp 117 299 4647
intro 4648
dne 4649
mp 4345 299 4650
intro 4651
gen 4652
mp 132 299 4653
intro 4654
dne 4655
intro 4656
intro 4657
gen 4658
gen 4659
gen 4660
gen 4661
mp 159 4340 4662
intro 4663
+ 236 113
+ 4665 0
= 4666 134
imp 4667 95
all 4668
imp 4669 95
+ 254 128
+ 4671 0
= 4672 4665
imp 4673 95
all 4674
imp 4675 95
+ 4665 11
= 4677 134
spec 4674 11 299
+ 4671 21
= 4680 3821
+ 4362 0
= 4680 4682
= 4680 0
+ 113 236
+ 8 4685
+ 0 4686
+ 4360 114
+ 4362 3900
= 0 4689
= 4689 0
+ 4388 3821
+ 4390 4391
= 4693 0
+ 0 4685
+ 8 4695
spec 4204 0 4205
spec 35 4685 4697
+ 236 3821
+ 8 4699
+ 254 4391
+ 20 4701
= 4702 28
= 4701 0
+ 0 4665
+ 8 4671
= 4706 11
spec 4514 113 4515
refl 4705
law 4709
subst 4707 4665 4685 4708 4710
+ 3359 11
+ 8 3465
= 4712 4713
all 4714
spec 37 236 299
spec 4715 0 4716
spec 3517 113 4717
subst 4704 4705 4695 4711 4718
refl 4700
law 4720
subst 4703 4699 4695 4719 4721
+ 4390 0
+ 20 3515
= 4723 4724
+ 136 0
= 4726 4201
all 4727
spec 26 8 299
spec 4728 236 4729
spec 4725 3821 4730
subst 4694 4700 4696 4722 4731
subst 4694 4696 4687 4698 4732
+ 4388 114
+ 4390 3900
= 4735 4723
refl 4734
law 4737
subst 4736 114 3821 3905 4738
+ 0 3900
= 4689 4740
refl 4688
law 4742
subst 4741 4360 4388 4516 4743
subst 4691 4734 4692 4739 4744
subst 4691 4692 4687 4733 4745
subst 4690 4688 4687 4746 4743
+ 4685 16
+ 128 254
+ 4749 3815
= 4750 0
+ 0 4388
+ 113 4752
+ 8 4390
+ 128 4754
= 4755 0
+ 113 4388
+ 0 4757
+ 128 4390
+ 8 4759
= 4760 11
+ 128 28
+ 20 129
= 4762 4763
spec 3915 8 3916
spec 4764 236 4765
refl 4758
law 4767
subst 4761 4757 4686 4766 4768
+ 128 11
+ 8 129
= 4770 4771
spec 3915 0 3916
spec 4772 4388 4773
subst 4756 4758 4687 4769 4774
+ 236 16
+ 113 4776
+ 254 3815
+ 128 4778
= 4779 129
= 4778 0
+ 0 4360
+ 8 4362
= 4783 11
refl 4782
law 4785
subst 4784 4360 4388 4516 4786
spec 3517 8 4717
subst 4781 4782 4752 4787 4788
refl 4777
law 4790
subst 4780 4776 4752 4789 4791
+ 4749 0
+ 128 3515
= 4793 4794
+ 4360 0
= 4796 3912
all 4797
spec 26 113 299
spec 4798 236 4799
spec 4795 16 4800
subst 4751 4777 4753 4792 4801
subst 4751 4753 4687 4775 4802
+ 4685 11
+ 4749 21
= 4805 4793
refl 4804
law 4807
subst 4806 11 16 4164 4808
+ 0 21
= 4680 4810
refl 4677
law 4812
subst 4811 4665 4685 4708 4813
subst 4684 4804 4748 4809 4814
subst 4684 4748 4687 4803 4815
subst 4684 4687 4688 4747 4816
subst 4683 114 20 4379 4817
subst 4681 4360 128 4369 4818
mp 4678 4679 4819
intro 4820
mp 4676 299 4821
intro 4822
gen 4823
mp 117 299 4824
intro 4825
dne 4826
mp 4670 299 4827
intro 4828
gen 4829
mp 132 299 4830
intro 4831
dne 4832
intro 4833
intro 4834
gen 4835
gen 4836
gen 4837
gen 4838
mp 146 4664 4839
intro 4840
= 129 20
imp 4842 95
all 4843
imp 4844 95
= 3412 113
imp 4846 95
all 4847
imp 4848 95
= 4770 20
spec 4847 11 299
+ 236 21
= 4852 0
= 4852 16
= 0 128
+ 236 20
= 0 4856
refl 3900
law 4858
subst 4857 3900 113 299 4859
refl 113
law 4861
subst 4855 113 3900 4860 4862
+ 0 4391
+ 3900 0
+ 4856 8
= 0 4866
= 4866 0
+ 4391 0
+ 20 236
+ 4870 8
= 4871 0
+ 8 3541
spec 35 128 4697
+ 20 4360
= 4875 28
spec 3414 0 3415
refl 4771
law 4878
subst 4876 129 3541 4877 4879
+ 4870 0
+ 20 3412
= 4881 4882
spec 4728 128 4729
spec 4883 0 4884
subst 4872 4771 4873 4880 4885
subst 4872 4873 4864 4874 4886
= 4866 16
spec 3414 8 3415
refl 4865
law 4890
subst 4888 3900 4391 4889 4891
subst 4868 4869 4864 4887 4892
subst 4867 4865 4864 4893 4891
+ 128 16
+ 236 3815
= 4896 0
+ 8 4856
= 4898 11
refl 4740
law 4900
subst 4899 3900 4391 4889 4901
spec 3518 0 3519
spec 3914 8 4903
subst 4897 4740 4864 4902 4904
= 4852 3412
refl 4770
law 4907
subst 4906 11 16 4164 4908
subst 4853 4895 4864 4905 4909
subst 4853 4864 4865 4894 4910
subst 4854 3900 113 4863 4911
subst 4853 114 20 4379 4912
mp 4850 4851 4913
intro 4914
mp 4849 299 4915
intro 4916
gen 4917
mp 117 299 4918
intro 4919
dne 4920
mp 4845 299 4921
intro 4922
gen 4923
mp 117 299 4924
intro 4925
dne 4926
intro 4927
intro 4928
gen 4929
gen 4930
gen 4931
mp 127 4841 4932
intro 4933
= 1231 0
spec 107 1 299
= 2040 0
subst 4937 8 0 299 1233
mp 4935 4936 4938
intro 4939
intro 4940
gen 4941
gen 4942
mp 112 4934 4943
intro 4944
spec 101 0 299
mp 6 4946 3778
intro 4947
gen 4948
mp 104 4945 4949
intro 4950
spec 96 1 299
mp 3 4952 1274
intro 4953
gen 4954
mp 99 4951 4955
intro 4956
* 75 177
* 8 177
* 20 4959
= 4958 4960
imp 90 4961
all 4962
* 65 1
* 8 51
= 4964 4965
ind 90
* 75 1
= 4968 0
* 8 1
* 20 1
= 4971 76
= 0 4970
mul0 0
law 4974
refl 51
law 4976
subst 4973 51 1 4975 4977
refl 4970
law 4979
subst 4972 1 51 4978 4980
= 0 4971
mul0 8
law 4983
subst 4982 4970 1 4984 4980
subst 2247 4970 4965 4981 4985
mul0 65
law 4987
subst 4969 1 4965 4986 4988
mp 4966 4967 4989
* 228 9
= 4991 0
+ 88 75
* 228 8
+ 4994 228
= 4995 0
+ 89 75
* 113 75
+ 4998 228
= 4999 0
+ 65 8
* 20 5001
+ 75 20
* 113 5003
= 5004 4481
* 20 9
= 0 5006
mulS 8 0
law 5008
refl 4959
law 5010
subst 5007 4959 5001 5009 5011
refl 5002
law 5013
subst 5005 5001 4959 5012 5014
= 0 5004
+ 75 0
* 113 5017
+ 4998 4481
= 5018 5019
* 128 11
+ 3317 241
= 5021 5022
all 5023
spec 80 20 299
spec 5024 65 5025
spec 5020 8 5026
subst 5016 5002 4997 5027 5014
subst 5000 5002 4960 5015 5028
+ 0 228
= 4995 5030
refl 4993
law 5032
subst 5031 88 89 299 5033
subst 4996 4997 4960 5029 5034
mulS 75 0
law 5036
subst 4992 4993 4960 5035 5037
intro 5038
gen 5039
mp 4963 4990 5040
gen 5041
gen 5042
mp 93 4957 5043
intro 5044
* 210 8
= 5046 0
* 0 21
* 8 210
= 5049 0
+ 3128 70
+ 4351 3755
= 5052 0
+ 76 70
+ 149 3755
= 5055 3374
spec 72 0 299
spec 71 8 5057
refl 5054
law 5059
subst 5056 70 65 5058 5060
+ 0 3755
= 5052 5062
spec 71 20 5057
refl 5051
law 5065
subst 5063 3128 76 5064 5066
subst 5053 5054 83 5061 5067
* 8 114
+ 4351 65
= 5069 5070
spec 80 0 299
spec 79 20 5072
spec 5071 8 5073
subst 5050 5051 83 5068 5074
* 210 0
* 0 210
= 5076 5077
spec 72 21 299
spec 5078 0 5079
subst 5047 5048 83 5075 5080
gen 5081
gen 5082
gen 5083
mp 87 5045 5084
intro 5085
* 20 4133
* 20 177
+ 75 5088
= 5087 5089
imp 78 5090
all 5091
* 8 2
+ 65 4970
= 5093 5094
ind 78
* 20 1231
= 5097 0
= 75 0
+ 65 1
+ 75 1
= 5101 5017
refl 5100
law 5103
subst 5102 1 4970 4985 5104
= 0 5101
add0 65
law 5107
subst 5106 5100 65 5108 5104
subst 5099 5100 5094 5105 5109
= 5097 76
refl 5093
law 5112
subst 5111 2 0 1274 5113
subst 5098 65 5094 5110 5114
mp 5095 5096 5115
* 113 4147
= 5117 0
* 20 12
s 21
* 113 5120
= 5121 0
+ 74 20
* 113 21
+ 5124 113
= 5125 0
+ 77 20
+ 228 149
+ 5128 113
= 5129 0
+ 76 20
+ 75 5131
+ 149 113
+ 228 5133
+ 228 0
= 5134 5135
* 113 9
= 0 5137
mulS 20 0
law 5139
refl 5088
law 5141
subst 5138 5088 5131 5140 5142
refl 5132
law 5144
subst 5136 5131 5088 5143 5145
+ 5128 0
+ 228 3374
= 5147 5148
+ 3753 8
+ 5150 0
+ 3753 11
= 5151 5152
all 5153
spec 26 75 299
spec 5154 76 5155
spec 5149 20 5156
subst 5130 5132 5089 5146 5157
= 5125 3821
refl 5123
law 5160
subst 5159 74 77 299 5161
subst 5126 5127 5089 5158 5162
mulS 20 11
law 5164
subst 5122 5123 5089 5163 5165
= 5117 4481
addS 8 0
law 5168
refl 5087
law 5170
subst 5167 4133 12 5169 5171
subst 5118 5119 5089 5166 5172
intro 5173
gen 5174
mp 5092 5116 5175
gen 5176
gen 5177
mp 81 5086 5178
intro 5179
* 177 8
= 4959 5181
imp 71 5182
all 5183
= 51 54
ind 71
= 4970 0
= 0 409
refl 54
law 5189
subst 5188 54 1 1262 5190
subst 5187 1 54 5191 4975
mp 5185 5186 5192
= 5006 0
= 5003 0
+ 70 8
* 9 20
= 0 5197
spec 68 0 299
spec 67 8 5199
refl 5181
law 5201
subst 5198 5181 5196 5200 5202
= 5003 45
refl 5001
law 5205
subst 5204 65 70 299 5206
subst 5195 5196 5181 5203 5207
subst 5194 5001 5181 5208 5009
intro 5209
gen 5210
mp 5184 5193 5211
gen 5212
mp 73 5180 5213
intro 5214
* 9 177
+ 4959 177
= 5216 5217
imp 67 5218
all 5219
* 177 1
+ 51 1
= 5221 5222
ind 67
* 9 1
= 5225 0
+ 4970 1
= 0 5227
add0 51
law 5229
refl 5222
law 5231
subst 5228 5222 51 5230 5232
subst 2247 51 5222 5233 4978
mul0 177
law 5235
subst 5226 1 5222 5234 5236
mp 5223 5224 5237
* 160 9
= 5239 0
+ 64 9
* 160 8
+ 5242 160
= 5243 0
+ 66 9
+ 75 8
+ 5246 160
= 5247 0
+ 66 8
s 5249
+ 5246 20
s 5251
= 5252 0
+ 5001 0
s 5254
+ 5003 8
s 5256
= 5257 0
+ 5001 177
+ 5003 9
= 5260 4135
refl 5259
law 5262
subst 5261 5001 4959 5012 5263
= 0 5260
addS 5001 0
law 5266
subst 5265 5259 5255 5267 5263
subst 5258 5259 5217 5264 5268
= 5252 177
+ 5246 0
+ 5017 8
= 5271 5272
+ 228 8
+ 5274 0
+ 5135 8
= 5275 5276
all 5277
spec 32 65 299
spec 5278 0 5279
spec 5273 8 5280
refl 5250
law 5282
subst 5270 5249 5254 5281 5283
subst 5253 5255 5217 5269 5284
addS 66 8
law 5286
subst 5248 5250 5217 5285 5287
= 5243 4139
refl 5241
law 5290
subst 5289 64 66 299 5291
subst 5244 5245 5217 5288 5292
mulS 9 0
law 5294
subst 5240 5241 5217 5293 5295
intro 5296
gen 5297
mp 5220 5238 5298
gen 5299
mp 69 5215 5300
intro 5301
* 57 177
= 5303 177
imp 62 5304
all 5305
* 57 1
= 5307 1
ind 62
mul0 57
law 5310
mp 5308 5309 5311
* 57 9
= 5313 0
+ 61 57
+ 694 57
= 5316 0
s 1982
+ 694 1
s 5319
= 5320 0
s 61
s 694
= 5323 177
refl 5322
law 5325
subst 5324 61 0 299 5326
= 5320 177
add0 61
law 5329
refl 5318
law 5331
subst 5328 1982 61 5330 5332
subst 5321 5322 177 5327 5333
addS 61 1
law 5335
subst 5317 5318 177 5334 5336
mulS 57 0
law 5338
subst 5314 5315 177 5337 5339
intro 5340
gen 5341
mp 5306 5312 5342
mp 63 5302 5343
intro 5344
* 8 57
= 5346 0
+ 51 0
+ 4970 8
= 5349 0
= 5349 16
refl 5348
law 5352
subst 5351 51 1 4975 5353
subst 5350 5 0 3778 5354
mulS 0 1
law 5356
subst 5347 5348 0 5355 5357
gen 5358
mp 60 5345 5359
intro 5360
* 1 177
= 5362 1
imp 55 5363
all 5364
* 1 1
= 5366 1
ind 55
mul0 1
law 5369
mp 5367 5368 5370
* 1 9
= 5372 0
+ 409 1
= 5374 0
add0 54
law 5376
subst 5375 54 1 299 5377
mulS 1 0
law 5379
subst 5373 830 1 5378 5380
intro 5381
gen 5382
mp 5365 5371 5383
mp 56 5361 5384
intro 5385
gen 4975
mp 53 5386 5387
intro 5388
= 114 28
= 113 20
imp 5390 5391
= 129 11
imp 5393 1213
all 5394
spec 43 20 299
spec 5395 8 5396
spec 5392 0 5397
= 136 0
= 4247 0
spec 17 8 3793
subst 5400 16 11 5401 299
subst 5399 45 11 5402 4290
mp 39 5398 5403
intro 5404
gen 5405
gen 5406
gen 5407
mp 50 5389 5408
intro 5409
+ 20 177
= 5411 4133
imp 5412 40
imp 41 5413
all 5414
= 1231 2
imp 5416 105
ind 41
subst 4937 2 0 1274 299
subst 209 1231 0 5419 4154
intro 5420
mp 5417 5418 5421
= 4242 12
inj 28 11
law 5424
+ 113 9
= 5426 0
subst 5427 4133 12 5169 299
= 0 5426
addS 20 0
law 5430
refl 5411
law 5432
subst 5429 5411 4242 5431 5433
subst 4245 5411 12 5428 5434
mp 5423 5425 5435
mp 39 299 5436
intro 5437
intro 5438
gen 5439
mp 5415 5422 5440
gen 5441
gen 5442
mp 44 5410 5443
intro 5444
+ 113 21
= 5446 0
+ 210 8
= 5448 0
+ 3815 0
+ 3816 0
+ 20 114
= 5451 5452
spec 4728 20 4729
spec 5453 0 5454
= 5448 16
spec 4258 8 4259
refl 22
law 5458
subst 5456 21 3815 5457 5459
subst 5449 5450 34 5455 5460
= 0 5448
+ 210 0
+ 113 28
= 5463 5464
= 4865 4770
all 5466
spec 26 20 299
spec 5467 8 5468
spec 5465 0 5469
subst 5462 22 23 5470 5459
subst 5447 22 34 5461 5471
gen 5472
gen 5473
gen 5474
mp 38 5445 5475
intro 5476
+ 20 16
+ 136 20
= 0 5479
spec 5467 0 5468
spec 4727 8 5481
refl 29
law 5483
subst 5480 29 5478 5482 5484
= 5446 114
refl 23
law 5487
subst 5486 11 16 4164 5488
subst 5447 5478 29 5485 5489
subst 5449 23 29 5490 5470
gen 5491
gen 5492
gen 5493
mp 33 5477 5494
intro 5495
+ 21 177
+ 20 4133
= 5497 5498
imp 24 5499
all 5500
+ 11 1
+ 8 2
= 5502 5503
ind 24
+ 21 1
= 5506 0
= 21 28
= 0 1231
refl 2
law 5510
subst 5509 2 0 1274 5511
refl 11
law 5513
subst 5508 0 2 5512 5514
add0 11
law 5516
subst 5507 11 5503 5515 5517
mp 5504 5505 5518
+ 210 9
= 5520 0
s 22
s 5448
= 5523 0
s 23
s 5446
= 5526 0
+ 20 12
+ 113 5120
= 5529 114
= 0 4147
subst 5531 4133 12 5169 4211
refl 5528
law 5533
subst 5530 12 4133 5532 5534
= 0 5529
addS 20 11
law 5537
subst 5536 5528 5525 5538 5534
subst 5527 5528 5498 5535 5539
= 5523 177
refl 5522
law 5542
subst 5541 22 23 299 5543
subst 5524 5525 5498 5540 5544
addS 21 0
law 5546
subst 5521 5522 5498 5545 5547
intro 5548
gen 5549
mp 5501 5519 5550
gen 5551
gen 5552
mp 27 5496 5553
intro 5554
+ 177 8
= 4133 5556
imp 17 5557
all 5558
= 2 5
ind 17
= 0 1225
refl 5
law 5563
subst 5562 5 0 3778 5564
subst 4935 0 5 5565 1274
mp 5560 5561 5566
= 5120 0
s 16
+ 9 20
= 0 5570
spec 14 0 299
spec 13 8 5572
refl 5556
law 5574
subst 5571 5556 5569 5573 5575
= 5120 177
refl 12
law 5578
subst 5577 11 16 299 5579
subst 5568 5569 5556 5576 5580
subst 4148 12 5556 5581 5169
intro 5582
gen 5583
mp 5559 5567 5584
gen 5585
mp 19 5555 5586
intro 5587
+ 9 177
s 4133
= 5589 5590
imp 13 5591
all 5592
+ 177 1
= 5594 3798
ind 13
+ 9 1
= 5597 0
subst 4100 0 2 5512 4122
add0 177
law 5600
subst 5598 177 3798 5599 5601
mp 5595 5596 5602
+ 160 9
= 5604 0
s 10
s 4149
= 5607 0
s 12
s 5120
= 5610 177
refl 5609
law 5612
subst 5611 12 4133 5532 5613
= 5607 177
refl 5606
law 5616
subst 5615 10 12 299 5617
subst 5608 5609 5590 5614 5618
addS 9 0
law 5620
subst 5605 5606 5590 5619 5621
intro 5622
gen 5623
mp 5593 5603 5624
gen 5625
mp 15 5588 5626
intro 5627
+ 1 177
= 5629 177
imp 6 5630
all 5631
ind 6
mp 829 5633 1239
+ 1 9
= 5635 0
s 5
s 1225
= 5638 177
refl 5637
law 5640
subst 5639 5 0 299 5641
addS 1 0
law 5643
subst 5636 5637 177 5642 5644
intro 5645
gen 5646
mp 5632 5634 5647
mp 7 5628 5648
intro 5649
gen 1274
mp 4 5650 5651"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * (n1 + n2)) + n3) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n0) + (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ 0)) * n2)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ 0))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * (n1 + n2)) + n3) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n0) + (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ 0)) * n2))) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ 0))))))))) :=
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
