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
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 9 1
= 10 3
imp 11 5
all 12
imp 13 5
v n4
s 15
+ 16 1
v n7
= 17 18
imp 19 5
all 20
imp 21 5
s 3
+ 23 1
v n8
* 16 25
s 26
= 24 27
imp 28 5
all 29
imp 30 5
v n9
* 1 27
+ 33 3
= 32 34
imp 35 5
all 36
imp 37 5
imp 38 5
imp 31 39
imp 40 5
v n6
= 17 42
imp 43 5
all 44
imp 45 5
= 9 3
imp 46 47
+ 42 1
= 49 15
imp 50 5
all 51
imp 52 5
= 9 23
imp 53 54
imp 55 5
imp 48 56
imp 57 5
s 9
+ 59 1
s 0
v n10
* 61 62
s 63
= 60 64
imp 65 5
all 66
imp 67 5
v n11
* 1 64
+ 70 9
= 69 71
imp 72 5
all 73
imp 74 5
imp 75 5
imp 68 76
imp 77 5
v n5
= 24 79
imp 80 5
all 81
imp 82 5
= 1 0
imp 83 84
+ 79 1
= 86 3
imp 87 5
all 88
imp 89 5
= 1 61
imp 90 91
imp 92 5
imp 85 93
imp 94 5
imp 78 95
imp 58 96
imp 41 97
imp 22 98
all 99
all 100
all 101
all 102
+ 61 1
s 79
= 104 105
imp 106 5
all 107
imp 108 5
* 61 25
s 110
= 60 111
imp 112 5
all 113
imp 114 5
* 1 111
+ 116 9
= 32 117
imp 118 5
all 119
imp 120 5
imp 121 5
imp 115 122
imp 123 5
= 60 105
imp 125 5
all 126
imp 127 5
imp 124 128
imp 109 129
all 130
all 131
s 42
= 24 133
imp 134 5
all 135
imp 136 5
= 104 133
imp 138 5
all 139
imp 140 5
* 23 32
s 142
= 60 143
imp 144 5
all 145
imp 146 5
* 1 143
+ 148 9
= 62 149
imp 150 5
all 151
imp 152 5
imp 153 5
imp 147 154
imp 155 5
* 61 32
s 157
= 60 158
imp 159 5
all 160
imp 161 5
* 1 158
+ 163 9
= 62 164
imp 165 5
all 166
imp 167 5
imp 168 5
imp 162 169
imp 170 5
= 0 9
imp 171 172
imp 156 173
imp 141 174
imp 137 175
all 176
all 177
all 178
imp 179 5
imp 132 180
imp 181 5
= 104 79
imp 183 5
all 184
imp 185 5
* 61 42
s 187
= 60 188
imp 189 5
all 190
imp 191 5
* 1 188
+ 193 9
= 18 194
imp 195 5
all 196
imp 197 5
imp 198 5
imp 192 199
imp 200 5
= 60 79
imp 202 5
all 203
imp 204 5
imp 201 205
imp 186 206
all 207
all 208
= 24 42
imp 210 5
all 211
imp 212 5
= 104 42
imp 214 5
all 215
imp 216 5
* 23 18
s 218
= 60 219
imp 220 5
all 221
imp 222 5
* 1 219
+ 224 9
= 25 225
imp 226 5
all 227
imp 228 5
imp 229 5
imp 223 230
imp 231 5
* 61 18
s 233
= 60 234
imp 235 5
all 236
imp 237 5
* 1 234
+ 239 9
= 25 240
imp 241 5
all 242
imp 243 5
imp 244 5
imp 238 245
imp 246 5
imp 247 172
imp 232 248
imp 217 249
imp 213 250
all 251
all 252
all 253
imp 254 5
imp 209 255
imp 256 5
imp 182 257
imp 103 258
imp 14 259
imp 8 260
all 261
all 262
all 263
all 264
all 265
all 266
all 267"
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
= 2 5
bot
imp 61 62
all 63
imp 64 62
all 65
= 8 6
imp 67 62
all 68
imp 69 62
all 70
= 5 1
= 25 5
imp 73 62
all 74
imp 75 62
imp 72 76
all 77
all 78
v n3
+ 80 1
= 81 17
imp 82 62
all 83
imp 84 62
= 81 5
imp 86 62
all 87
imp 88 62
imp 76 89
imp 85 90
all 91
all 92
all 93
+ 80 5
+ 95 1
= 96 18
imp 97 62
all 98
imp 99 62
imp 100 85
all 101
all 102
all 103
s 17
+ 105 1
= 106 6
imp 107 62
all 108
imp 109 62
imp 76 110
all 111
all 112
= 7 5
imp 114 62
all 115
imp 116 62
imp 117 62
all 118
= 106 5
imp 120 62
all 121
imp 122 62
imp 72 62
imp 123 124
all 125
all 126
= 1 0
imp 128 62
s 1
= 5 130
imp 131 62
all 132
imp 133 62
imp 129 134
all 135
imp 76 62
= 8 17
imp 138 62
all 139
imp 140 62
imp 137 141
all 142
all 143
imp 124 123
imp 76 145
all 146
all 147
= 7 17
imp 149 62
all 150
imp 151 62
imp 137 152
all 153
all 154
imp 123 62
imp 156 141
all 157
all 158
= 106 80
imp 160 62
all 161
imp 162 62
= 1 5
imp 163 164
= 1 6
imp 85 166
imp 167 62
imp 165 168
imp 169 62
imp 170 62
all 171
imp 172 62
all 173
all 174
s 0
+ 176 1
= 177 6
imp 178 62
all 179
imp 180 62
all 181
s 80
= 7 183
imp 184 62
all 185
imp 186 62
* 183 1
+ 188 5
= 189 17
imp 190 62
all 191
imp 192 62
imp 193 62
imp 187 194
imp 195 62
imp 196 62
all 197
imp 198 62
all 199
all 200
* 105 80
s 202
= 7 203
imp 204 62
all 205
imp 206 62
* 203 1
+ 208 5
v n4
= 209 210
imp 211 62
all 212
imp 213 62
imp 214 62
imp 207 215
imp 216 62
* 1 203
+ 218 5
= 210 219
imp 220 62
all 221
imp 222 62
imp 223 62
imp 207 224
imp 225 62
imp 217 226
all 227
all 228
all 229
all 230
imp 226 62
all 232
imp 233 62
all 234
all 235
all 236
imp 110 76
all 238
all 239
+ 210 1
= 241 5
imp 242 62
all 243
imp 244 62
+ 183 1
= 246 210
imp 247 62
all 248
imp 249 62
= 5 17
imp 250 251
= 241 80
imp 253 62
all 254
imp 255 62
= 5 105
imp 256 257
imp 258 62
imp 252 259
imp 260 62
= 246 5
imp 262 62
all 263
imp 264 62
imp 265 110
imp 110 265
imp 267 62
imp 266 268
imp 269 62
imp 261 270
imp 245 271
all 272
all 273
all 274
all 275
imp 250 257
= 17 80
= 5 0
imp 278 279
s 210
+ 281 1
= 282 80
imp 283 62
all 284
imp 285 62
imp 286 251
imp 287 62
imp 280 288
imp 289 62
imp 290 62
imp 277 291
imp 292 62
= 1 105
imp 250 294
imp 278 128
= 1 17
imp 286 297
imp 298 62
imp 296 299
imp 300 62
imp 301 62
imp 295 302
imp 303 62
imp 304 72
imp 293 305
all 306
all 307
all 308
all 309
= 7 80
imp 311 62
all 312
imp 313 62
= 6 130
imp 314 315
= 6 0
imp 297 317
= 6 1
imp 265 319
imp 320 62
imp 318 321
imp 322 62
imp 323 62
imp 316 324
imp 325 62
imp 170 326
all 327
all 328
all 329
imp 250 297
imp 256 294
imp 332 62
imp 331 333
imp 334 62
= 106 210
imp 336 62
all 337
imp 338 62
imp 339 164
= 241 17
imp 341 62
all 342
imp 343 62
imp 344 166
imp 345 62
imp 340 346
imp 347 62
imp 348 37
imp 335 349
all 350
all 351
all 352
all 353
imp 335 72
imp 261 355
all 356
all 357
all 358
all 359
v n5
s 361
= 106 362
imp 363 62
all 364
imp 365 62
v n8
* 105 367
s 368
= 7 369
imp 370 62
all 371
imp 372 62
v n9
* 1 369
+ 375 5
= 374 376
imp 377 62
all 378
imp 379 62
imp 380 62
imp 373 381
imp 382 62
= 7 362
imp 384 62
all 385
imp 386 62
imp 383 387
imp 366 388
all 389
all 390
v n6
s 392
= 246 393
imp 394 62
all 395
imp 396 62
= 106 393
imp 398 62
all 399
imp 400 62
* 183 374
s 402
= 7 403
imp 404 62
all 405
imp 406 62
v n10
* 1 403
+ 409 5
= 408 410
imp 411 62
all 412
imp 413 62
imp 414 62
imp 407 415
imp 416 62
* 105 374
s 418
= 7 419
imp 420 62
all 421
imp 422 62
* 1 419
+ 424 5
= 408 425
imp 426 62
all 427
imp 428 62
imp 429 62
imp 423 430
imp 431 62
imp 432 37
imp 417 433
imp 401 434
imp 397 435
all 436
all 437
all 438
imp 439 62
imp 391 440
imp 441 62
= 246 392
imp 443 62
all 444
imp 445 62
= 106 392
imp 447 62
all 448
imp 449 62
v n7
* 183 451
s 452
= 7 453
imp 454 62
all 455
imp 456 62
* 1 453
+ 458 5
= 367 459
imp 460 62
all 461
imp 462 62
imp 463 62
imp 457 464
imp 465 62
* 105 451
s 467
= 7 468
imp 469 62
all 470
imp 471 62
* 1 468
+ 473 5
= 367 474
imp 475 62
all 476
imp 477 62
imp 478 62
imp 472 479
imp 480 62
imp 481 37
imp 466 482
imp 450 483
imp 446 484
all 485
all 486
all 487
= 106 361
imp 489 62
all 490
imp 491 62
* 105 392
s 493
= 7 494
imp 495 62
all 496
imp 497 62
* 1 494
+ 499 5
= 451 500
imp 501 62
all 502
imp 503 62
imp 504 62
imp 498 505
imp 506 62
= 7 361
imp 508 62
all 509
imp 510 62
imp 507 511
imp 492 512
all 513
all 514
hyp
= 246 361
imp 517 62
all 518
imp 519 62
imp 520 297
+ 361 1
= 522 80
imp 523 62
all 524
imp 525 62
imp 526 294
imp 527 62
imp 521 528
imp 529 62
imp 530 62
all 531
imp 450 164
+ 392 1
= 534 17
imp 535 62
all 536
imp 537 62
imp 538 166
imp 539 62
imp 533 540
imp 541 62
imp 542 62
all 543
imp 544 62
spec 174 80 516
spec 545 5 546
* 105 408
s 548
= 7 549
imp 550 62
all 551
imp 552 62
v n11
* 1 549
+ 555 5
= 554 556
imp 557 62
all 558
imp 559 62
imp 560 62
imp 553 561
imp 562 62
imp 563 62
all 564
* 105 554
s 566
= 7 567
imp 568 62
all 569
imp 570 62
v n12
* 1 567
+ 573 5
= 572 574
imp 575 62
all 576
imp 577 62
imp 578 62
imp 571 579
imp 580 62
imp 581 62
all 582
imp 583 62
v n13
= 585 219
imp 586 62
all 587
imp 588 62
imp 589 62
imp 207 590
imp 591 62
imp 592 62
all 593
imp 594 62
all 595
spec 236 374 516
spec 596 367 597
spec 584 1 598
= 246 451
imp 600 62
all 601
imp 602 62
s 451
= 7 604
imp 605 62
all 606
imp 607 62
imp 603 608
imp 608 603
imp 610 62
imp 609 611
= 522 451
imp 613 62
all 614
imp 615 62
= 534 5
imp 617 62
all 618
imp 619 62
= 282 392
imp 621 62
all 622
imp 623 62
= 5 80
imp 624 625
= 534 210
imp 627 62
all 628
imp 629 62
= 5 183
imp 630 631
imp 632 62
imp 626 633
imp 634 62
= 282 5
imp 636 62
all 637
imp 638 62
imp 639 110
imp 110 639
imp 641 62
imp 640 642
imp 643 62
imp 635 644
imp 620 645
+ 451 1
= 647 5
imp 648 62
all 649
imp 650 62
+ 362 1
= 652 451
imp 653 62
all 654
imp 655 62
= 5 210
imp 656 657
= 647 361
imp 659 62
all 660
imp 661 62
= 5 281
imp 662 663
imp 664 62
imp 658 665
imp 666 62
= 652 5
imp 668 62
all 669
imp 670 62
imp 671 110
imp 110 671
imp 673 62
imp 672 674
imp 675 62
imp 667 676
imp 651 677
all 678
+ 367 1
= 680 5
imp 681 62
all 682
imp 683 62
= 246 367
imp 685 62
all 686
imp 687 62
imp 688 251
= 680 80
imp 690 62
all 691
imp 692 62
imp 693 257
imp 694 62
imp 689 695
imp 696 62
imp 697 270
imp 684 698
all 699
all 700
spec 275 210 516
spec 701 17 702
spec 679 1 703
spec 646 392 704
mp 616 705 516
* 281 367
s 707
= 246 708
imp 709 62
all 710
imp 711 62
* 1 708
+ 713 80
= 374 714
imp 715 62
all 716
imp 717 62
imp 718 62
imp 712 719
imp 720 62
= 282 451
imp 722 62
all 723
imp 724 62
= 652 367
imp 726 62
all 727
imp 728 62
* 362 374
s 730
= 282 731
imp 732 62
all 733
imp 734 62
* 1 731
+ 736 210
= 408 737
imp 738 62
all 739
imp 740 62
imp 741 62
imp 735 742
imp 743 62
= 17 210
imp 656 745
= 17 281
imp 662 747
imp 748 62
imp 746 749
imp 750 62
* 183 554
s 752
= 7 753
imp 754 62
all 755
imp 756 62
* 1 753
+ 758 5
= 572 759
imp 760 62
all 761
imp 762 62
imp 763 62
imp 757 764
imp 765 62
= 1 80
imp 624 767
= 1 183
imp 630 769
imp 770 62
imp 768 771
imp 772 62
imp 766 773
imp 751 774
imp 744 775
imp 729 776
+ 393 1
= 778 374
imp 779 62
all 780
imp 781 62
* 393 408
s 783
= 652 784
imp 785 62
all 786
imp 787 62
* 1 784
+ 789 361
= 554 790
imp 791 62
all 792
imp 793 62
imp 794 62
imp 788 795
imp 796 62
= 778 367
imp 798 62
all 799
imp 800 62
= 5 361
imp 801 802
= 680 392
imp 804 62
all 805
imp 806 62
= 5 362
imp 807 808
imp 809 62
imp 803 810
imp 811 62
* 105 572
s 813
= 7 814
imp 815 62
all 816
imp 817 62
* 1 814
+ 819 5
= 585 820
imp 821 62
all 822
imp 823 62
imp 824 62
imp 818 825
imp 826 62
= 1 210
imp 656 828
= 1 281
imp 662 830
imp 831 62
imp 829 832
imp 833 62
imp 827 834
imp 812 835
imp 797 836
imp 782 837
all 838
+ 604 1
= 840 408
imp 841 62
all 842
imp 843 62
* 604 554
s 845
= 246 846
imp 847 62
all 848
imp 849 62
* 1 846
+ 851 80
= 572 852
imp 853 62
all 854
imp 855 62
imp 856 62
imp 850 857
imp 858 62
= 840 374
imp 860 62
all 861
imp 862 62
= 5 392
imp 863 864
+ 374 1
= 866 451
imp 867 62
all 868
imp 869 62
= 5 393
imp 870 871
imp 872 62
imp 865 873
imp 874 62
* 105 585
s 876
= 7 877
imp 878 62
all 879
imp 880 62
v n14
* 1 877
+ 883 5
= 882 884
imp 885 62
all 886
imp 887 62
imp 888 62
imp 881 889
imp 890 62
imp 688 297
imp 693 294
imp 893 62
imp 892 894
imp 895 62
imp 891 896
imp 875 897
imp 859 898
imp 844 899
all 900
all 901
= 282 554
imp 903 62
all 904
imp 905 62
* 281 572
s 907
= 246 908
imp 909 62
all 910
imp 911 62
* 1 908
+ 913 80
= 585 914
imp 915 62
all 916
imp 917 62
imp 918 62
imp 912 919
imp 920 62
= 282 408
imp 922 62
all 923
imp 924 62
imp 925 625
+ 408 1
= 927 210
imp 928 62
all 929
imp 930 62
imp 931 631
imp 932 62
imp 926 933
imp 934 62
* 105 882
s 936
= 7 937
imp 938 62
all 939
imp 940 62
v n15
* 1 937
+ 943 5
= 942 944
imp 945 62
all 946
imp 947 62
imp 948 62
imp 941 949
imp 950 62
= 246 374
imp 952 62
all 953
imp 954 62
imp 955 297
= 866 80
imp 957 62
all 958
imp 959 62
imp 960 294
imp 961 62
imp 956 962
imp 963 62
imp 951 964
imp 935 965
imp 921 966
imp 906 967
all 968
all 969
all 970
spec 971 80 516
spec 902 17 972
spec 839 5 973
spec 777 1 974
mp 725 975 516
mp 721 976 516
mp 635 977 516
mp 563 978 516
mp 530 706 979
mp 610 516 516
intro 981
intro 982
mp 612 980 983
intro 984
dne 985
= 106 604
imp 987 62
all 988
imp 989 62
s 367
= 246 991
imp 992 62
all 993
imp 994 62
= 7 991
imp 996 62
all 997
imp 998 62
imp 766 999
imp 995 1000
s 374
= 106 1002
imp 1003 62
all 1004
imp 1005 62
= 7 1002
imp 1007 62
all 1008
imp 1009 62
imp 827 1010
imp 1006 1011
all 1012
spec 1013 5 516
spec 1001 1 1014
imp 725 990
imp 990 725
imp 1017 62
imp 1016 1018
= 534 451
imp 1020 62
all 1021
imp 1022 62
= 246 6
imp 1024 62
all 1025
imp 1026 62
imp 671 1027
imp 1027 671
imp 1029 62
imp 1028 1030
imp 1031 62
imp 751 1032
imp 651 1033
= 778 5
imp 1035 62
all 1036
imp 1037 62
imp 1038 110
imp 110 1038
imp 1040 62
imp 1039 1041
imp 1042 62
imp 812 1043
imp 684 1044
all 1045
= 866 5
imp 1047 62
all 1048
imp 1049 62
imp 955 251
imp 960 257
imp 1052 62
imp 1051 1053
imp 1054 62
imp 1055 270
imp 1050 1056
all 1057
all 1058
spec 275 361 516
spec 1059 80 1060
spec 1046 5 1061
spec 1034 392 1062
mp 1023 1063 516
mp 635 1064 516
mp 1016 516 516
intro 1066
intro 1067
mp 1019 1065 1068
intro 1069
dne 1070
mp 725 1071 516
mp 990 1015 1072
mp 563 1073 516
mp 608 986 1074
mp 603 516 1075
intro 1076
gen 1077
mp 565 599 1078
intro 1079
dne 1080
mp 450 516 1081
intro 1082
gen 1083
mp 532 547 1084
intro 1085
dne 1086
intro 1087
intro 1088
gen 1089
gen 1090
mp 515 516 1091
imp 773 62
all 1093
= 106 451
imp 1095 62
all 1096
imp 1097 62
imp 1098 164
= 647 17
imp 1100 62
all 1101
imp 1102 62
imp 1103 166
imp 1104 62
imp 1099 1105
imp 1106 62
imp 1107 62
all 1108
imp 1109 62
spec 174 210 516
spec 1110 17 1111
= 80 17
imp 725 767
= 647 210
imp 1115 62
all 1116
imp 1117 62
imp 1118 769
imp 1119 62
imp 1114 1120
imp 1121 62
imp 1122 62
all 1123
= 106 367
imp 1125 62
all 1126
imp 1127 62
imp 1128 164
= 680 17
imp 1130 62
all 1131
imp 1132 62
imp 1133 166
imp 1134 62
imp 1129 1135
imp 1136 62
imp 1137 62
all 1138
imp 1139 62
spec 174 361 516
spec 1140 17 1141
= 210 80
* 183 572
s 1144
= 7 1145
imp 1146 62
all 1147
imp 1148 62
* 1 1145
+ 1150 5
= 585 1151
imp 1152 62
all 1153
imp 1154 62
imp 1155 62
imp 1149 1156
imp 1157 62
imp 1158 62
all 1159
imp 891 62
all 1161
imp 1162 62
= 942 219
imp 1164 62
all 1165
imp 1166 62
imp 1167 62
imp 207 1168
imp 1169 62
imp 1170 62
all 1171
imp 1172 62
all 1173
spec 236 554 516
spec 1174 408 1175
spec 1163 5 1176
= 361 210
* 183 585
s 1179
= 7 1180
imp 1181 62
all 1182
imp 1183 62
* 1 1180
+ 1185 5
= 882 1186
imp 1187 62
all 1188
imp 1189 62
imp 1190 62
imp 1184 1191
imp 1192 62
imp 1193 62
all 1194
imp 951 62
all 1196
imp 1197 62
v n16
= 1199 219
imp 1200 62
all 1201
imp 1202 62
imp 1203 62
imp 207 1204
imp 1205 62
imp 1206 62
all 1207
imp 1208 62
all 1209
spec 236 572 516
spec 1210 554 1211
spec 1198 5 1212
= 392 361
= 80 361
imp 782 1215
= 866 392
imp 1217 62
all 1218
imp 1219 62
= 80 362
imp 1220 1221
imp 1222 62
imp 1216 1223
imp 1224 62
= 80 392
imp 863 1226
= 80 393
imp 870 1228
imp 1229 62
imp 1227 1230
imp 1231 62
+ 991 1
= 1233 408
imp 1234 62
all 1235
imp 1236 62
= 1 451
imp 1237 1238
= 927 367
imp 1240 62
all 1241
imp 1242 62
= 1 604
imp 1243 1244
imp 1245 62
imp 1239 1246
imp 1247 62
= 1 392
imp 844 1249
= 927 451
imp 1251 62
all 1252
imp 1253 62
= 1 393
imp 1254 1255
imp 1256 62
imp 1250 1257
imp 1258 62
= 451 392
imp 1259 1260
imp 1248 1261
+ 1002 1
= 1263 554
imp 1264 62
all 1265
imp 1266 62
= 1 367
imp 1267 1268
+ 554 1
= 1270 374
imp 1271 62
all 1272
imp 1273 62
= 1 991
imp 1274 1275
imp 1276 62
imp 1269 1277
imp 1278 62
= 106 554
imp 1280 62
all 1281
imp 1282 62
imp 1283 164
= 1270 17
imp 1285 62
all 1286
imp 1287 62
imp 1288 166
imp 1289 62
imp 1284 1290
imp 1291 62
= 367 5
imp 1292 1293
imp 1279 1294
all 1295
= 246 572
imp 1297 62
all 1298
imp 1299 62
imp 1300 297
+ 572 1
= 1302 80
imp 1303 62
all 1304
imp 1305 62
imp 1306 294
imp 1307 62
imp 1301 1308
imp 1309 62
= 106 572
imp 1311 62
all 1312
imp 1313 62
imp 1314 164
= 1302 17
imp 1316 62
all 1317
imp 1318 62
imp 1319 166
imp 1320 62
imp 1315 1321
imp 1322 62
imp 1323 37
imp 1310 1324
all 1325
all 1326
spec 353 367 516
spec 1327 392 1328
spec 1296 361 1329
spec 1262 80 1330
mp 1232 1331 516
= 106 1180
imp 1333 62
all 1334
imp 1335 62
+ 1185 17
= 882 1337
imp 1338 62
all 1339
imp 1340 62
imp 1341 62
imp 1336 1342
imp 1343 62
* 281 585
s 1345
= 106 1346
imp 1347 62
all 1348
imp 1349 62
* 1 1346
+ 1351 17
= 882 1352
imp 1353 62
all 1354
imp 1355 62
imp 1356 62
imp 1350 1357
imp 1358 62
s 408
= 246 1360
imp 1361 62
all 1362
imp 1363 62
= 282 1360
imp 1365 62
all 1366
imp 1367 62
s 554
= 652 1369
imp 1370 62
all 1371
imp 1372 62
= 282 1369
imp 1374 62
all 1375
imp 1376 62
* 362 882
s 1378
= 7 1379
imp 1380 62
all 1381
imp 1382 62
* 1 1379
+ 1384 5
= 942 1385
imp 1386 62
all 1387
imp 1388 62
imp 1389 62
imp 1383 1390
imp 1391 62
* 281 882
s 1393
= 7 1394
imp 1395 62
all 1396
imp 1397 62
* 1 1394
+ 1399 5
= 942 1400
imp 1401 62
all 1402
imp 1403 62
imp 1404 62
imp 1398 1405
imp 1406 62
imp 1407 1143
imp 1392 1408
imp 1377 1409
imp 1373 1410
s 572
= 778 1412
imp 1413 62
all 1414
imp 1415 62
= 106 1412
imp 1417 62
all 1418
imp 1419 62
* 393 942
s 1421
= 7 1422
imp 1423 62
all 1424
imp 1425 62
* 1 1422
+ 1427 5
= 1199 1428
imp 1429 62
all 1430
imp 1431 62
imp 1432 62
imp 1426 1433
imp 1434 62
* 105 942
s 1436
= 7 1437
imp 1438 62
all 1439
imp 1440 62
* 1 1437
+ 1442 5
= 1199 1443
imp 1444 62
all 1445
imp 1446 62
imp 1447 62
imp 1441 1448
imp 1449 62
= 361 5
imp 1450 1451
imp 1435 1452
imp 1420 1453
imp 1416 1454
all 1455
s 585
= 246 1457
imp 1458 62
all 1459
imp 1460 62
= 106 1457
imp 1462 62
all 1463
imp 1464 62
* 183 1199
s 1466
= 7 1467
imp 1468 62
all 1469
imp 1470 62
v n17
* 1 1467
+ 1473 5
= 1472 1474
imp 1475 62
all 1476
imp 1477 62
imp 1478 62
imp 1471 1479
imp 1480 62
* 105 1199
s 1482
= 7 1483
imp 1484 62
all 1485
imp 1486 62
* 1 1483
+ 1488 5
= 1472 1489
imp 1490 62
all 1491
imp 1492 62
imp 1493 62
imp 1487 1494
imp 1495 62
imp 1496 37
imp 1481 1497
imp 1465 1498
imp 1461 1499
all 1500
all 1501
spec 1502 80 516
spec 1456 17 1503
spec 1411 5 1504
imp 844 1368
imp 1368 844
imp 1507 62
imp 1506 1508
= 866 408
imp 1510 62
all 1511
imp 1512 62
= 927 5
imp 1514 62
all 1515
imp 1516 62
= 210 451
imp 1237 1518
= 210 604
imp 1243 1520
imp 1521 62
imp 1519 1522
imp 1523 62
= 1233 5
imp 1525 62
all 1526
imp 1527 62
= 652 6
imp 1529 62
all 1530
imp 1531 62
imp 1528 1532
imp 1532 1528
imp 1534 62
imp 1533 1535
imp 1536 62
imp 1524 1537
imp 1517 1538
= 1270 5
imp 1540 62
all 1541
imp 1542 62
= 5 367
imp 1267 1544
= 5 991
imp 1274 1546
imp 1547 62
imp 1545 1548
imp 1549 62
= 1263 5
imp 1551 62
all 1552
imp 1553 62
imp 1554 110
imp 110 1554
imp 1556 62
imp 1555 1557
imp 1558 62
imp 1550 1559
imp 1543 1560
all 1561
= 1302 5
imp 1563 62
all 1564
imp 1565 62
imp 1300 251
imp 1306 257
imp 1568 62
imp 1567 1569
imp 1570 62
imp 1571 270
imp 1566 1572
all 1573
all 1574
spec 275 367 516
spec 1575 392 1576
spec 1562 80 1577
spec 1539 374 1578
mp 1513 1579 516
mp 1232 1580 516
mp 1506 516 516
intro 1582
intro 1583
mp 1509 1581 1584
intro 1585
dne 1586
mp 844 1587 516
mp 1368 1505 1588
= 778 408
imp 1590 62
all 1591
imp 1592 62
imp 1593 1364
imp 1364 1593
imp 1595 62
imp 1594 1596
= 17 361
imp 782 1598
= 17 362
imp 1220 1600
imp 1601 62
imp 1599 1602
imp 1603 62
imp 844 1226
imp 1254 1228
imp 1606 62
imp 1605 1607
imp 1608 62
= 840 5
imp 1610 62
all 1611
imp 1612 62
= 282 6
imp 1614 62
all 1615
imp 1616 62
imp 1613 1617
imp 1617 1613
imp 1619 62
imp 1618 1620
imp 1621 62
imp 1609 1622
imp 1517 1623
= 1233 554
imp 1625 62
all 1626
imp 1627 62
= 5 451
imp 1628 1629
= 1270 367
imp 1631 62
all 1632
imp 1633 62
= 5 604
imp 1634 1635
imp 1636 62
imp 1630 1637
imp 1638 62
imp 1528 110
imp 110 1528
imp 1641 62
imp 1640 1642
imp 1643 62
imp 1639 1644
imp 1543 1645
all 1646
spec 1575 361 1576
spec 1647 17 1648
spec 1624 374 1649
mp 1513 1650 516
mp 1604 1651 516
mp 1594 516 516
intro 1653
intro 1654
mp 1597 1652 1655
intro 1656
dne 1657
mp 1593 1658 516
mp 1364 1589 1659
mp 1359 1660 516
imp 729 828
= 680 361
imp 1663 62
all 1664
imp 1665 62
imp 1666 830
imp 1667 62
imp 1662 1668
imp 1669 62
imp 729 657
imp 1666 663
imp 1672 62
imp 1671 1673
imp 1674 62
= 1 361
imp 782 1676
= 1 362
imp 1220 1678
imp 1679 62
imp 1677 1680
imp 1681 62
= 17 1
imp 1682 1683
imp 1604 1684
imp 844 864
imp 1254 871
imp 1687 62
imp 1686 1688
imp 1689 62
imp 1259 72
imp 1690 1691
all 1692
= 246 554
imp 1694 62
all 1695
imp 1696 62
imp 1697 251
= 1270 80
imp 1699 62
all 1700
imp 1701 62
imp 1702 257
imp 1703 62
imp 1698 1704
imp 1705 62
imp 1697 297
imp 1702 294
imp 1708 62
imp 1707 1709
imp 1710 62
imp 1711 72
imp 1706 1712
all 1713
all 1714
spec 359 451 516
spec 1715 210 1716
spec 1693 5 1717
spec 1685 1 1718
= 652 846
imp 1720 62
all 1721
imp 1722 62
+ 851 361
= 572 1724
imp 1725 62
all 1726
imp 1727 62
imp 1728 62
imp 1723 1729
imp 1730 62
* 991 572
s 1732
= 778 1733
imp 1734 62
all 1735
imp 1736 62
* 1 1733
+ 1738 392
= 585 1739
imp 1740 62
all 1741
imp 1742 62
imp 1743 62
imp 1737 1744
imp 1745 62
imp 1392 1682
imp 1524 1747
imp 1746 1748
imp 1628 1749
= 1263 572
imp 1751 62
all 1752
imp 1753 62
* 1002 585
s 1755
= 840 1756
imp 1757 62
all 1758
imp 1759 62
* 1 1756
+ 1761 451
= 882 1762
imp 1763 62
all 1764
imp 1765 62
imp 1766 62
imp 1760 1767
imp 1768 62
imp 1450 1259
imp 1550 1770
imp 1769 1771
imp 1754 1772
all 1773
+ 1360 1
= 1775 585
imp 1776 62
all 1777
imp 1778 62
* 1360 882
s 1780
= 246 1781
imp 1782 62
all 1783
imp 1784 62
* 1 1781
+ 1786 80
= 942 1787
imp 1788 62
all 1789
imp 1790 62
imp 1791 62
imp 1785 1792
imp 1793 62
= 1775 572
imp 1795 62
all 1796
imp 1797 62
= 5 374
imp 1798 1799
= 1302 408
imp 1801 62
all 1802
imp 1803 62
= 5 1002
imp 1804 1805
imp 1806 62
imp 1800 1807
imp 1808 62
imp 1496 1711
imp 1809 1810
imp 1794 1811
imp 1779 1812
all 1813
all 1814
= 282 882
imp 1816 62
all 1817
imp 1818 62
* 281 942
s 1820
= 246 1821
imp 1822 62
all 1823
imp 1824 62
* 1 1821
+ 1826 80
= 1199 1827
imp 1828 62
all 1829
imp 1830 62
imp 1831 62
imp 1825 1832
imp 1833 62
= 282 585
imp 1835 62
all 1836
imp 1837 62
imp 1838 625
+ 585 1
= 1840 210
imp 1841 62
all 1842
imp 1843 62
imp 1844 631
imp 1845 62
imp 1839 1846
imp 1847 62
* 105 1472
s 1849
= 7 1850
imp 1851 62
all 1852
imp 1853 62
v n18
* 1 1850
+ 1856 5
= 1855 1857
imp 1858 62
all 1859
imp 1860 62
imp 1861 62
imp 1854 1862
imp 1863 62
imp 1864 1310
imp 1848 1865
imp 1834 1866
imp 1819 1867
all 1868
all 1869
all 1870
spec 1871 392 516
spec 1815 210 1872
spec 1774 80 1873
spec 1750 5 1874
mp 844 1875 516
mp 1731 1876 516
mp 1232 1877 516
mp 1359 1878 516
mp 1675 1719 1879
* 393 554
s 1881
= 652 1882
imp 1883 62
all 1884
imp 1885 62
* 1 1882
+ 1887 361
= 572 1888
imp 1889 62
all 1890
imp 1891 62
imp 1892 62
imp 1886 1893
imp 1894 62
= 840 554
imp 1896 62
all 1897
imp 1898 62
* 604 572
s 1900
= 778 1901
imp 1902 62
all 1903
imp 1904 62
* 1 1901
+ 1906 392
= 585 1907
imp 1908 62
all 1909
imp 1910 62
imp 1911 62
imp 1905 1912
imp 1913 62
imp 1407 1682
imp 1609 1915
imp 1914 1916
imp 1899 1917
= 1233 572
imp 1919 62
all 1920
imp 1921 62
* 991 585
s 1923
= 840 1924
imp 1925 62
all 1926
imp 1927 62
* 1 1924
+ 1929 451
= 882 1930
imp 1931 62
all 1932
imp 1933 62
imp 1934 62
imp 1928 1935
imp 1936 62
imp 1639 1770
imp 1937 1938
imp 1922 1939
all 1940
= 1263 585
imp 1942 62
all 1943
imp 1944 62
* 1002 882
s 1946
= 246 1947
imp 1948 62
all 1949
imp 1950 62
* 1 1947
+ 1952 80
= 942 1953
imp 1954 62
all 1955
imp 1956 62
imp 1957 62
imp 1951 1958
imp 1959 62
imp 1754 1544
= 1302 374
imp 1962 62
all 1963
imp 1964 62
imp 1965 1546
imp 1966 62
imp 1961 1967
imp 1968 62
imp 1969 1810
imp 1960 1970
imp 1945 1971
all 1972
all 1973
spec 1871 361 516
spec 1974 210 1975
spec 1941 17 1976
spec 1918 1 1977
mp 1593 1978 516
mp 1895 1979 516
mp 1604 1980 516
mp 1193 1981 516
mp 1670 1880 1982
refl 5
law 1984
subst 297 5 1 1983 1985
subst 1407 1 5 1986 516
mp 1344 1661 1987
refl 80
law 1989
subst 828 80 17 1988 1990
subst 1259 17 80 1991 516
mp 1225 1332 1992
mp 1214 516 1993
intro 1994
gen 1995
mp 1195 1213 1996
intro 1997
dne 1998
mp 1178 516 1999
intro 2000
gen 2001
mp 1160 1177 2002
intro 2003
dne 2004
mp 1143 516 2005
intro 2006
gen 2007
mp 1124 1142 2008
intro 2009
dne 2010
mp 1113 516 2011
intro 2012
gen 2013
mp 1094 1112 2014
intro 2015
dne 2016
intro 2017
intro 2018
intro 2019
intro 2020
gen 2021
gen 2022
gen 2023
mp 488 1092 2024
intro 2025
intro 2026
mp 439 516 516
intro 2028
intro 2029
mp 441 516 2030
intro 2031
dne 2032
mp 439 2027 2033
intro 2034
mp 391 516 516
intro 2036
intro 2037
mp 441 516 2038
intro 2039
dne 2040
mp 391 2035 2041
intro 2042
mp 442 2043 516
intro 2044
intro 2045
intro 2046
intro 2047
gen 2048
gen 2049
gen 2050
gen 2051
gen 2052
gen 2053
gen 2054
intro 2055
imp 250 62
mp 332 516 516
intro 2058
intro 2059
mp 334 516 2060
intro 2061
dne 2062
mp 256 2063 516
refl 1
law 2065
subst 164 1 105 2064 2066
mp 258 516 516
intro 2068
intro 2069
mp 260 516 2070
intro 2071
dne 2072
mp 256 2073 516
subst 1683 105 1 2067 2074
intro 2075
imp 639 62
= 8 210
imp 2078 62
all 2079
imp 2080 62
imp 2077 2081
spec 158 17 516
spec 2082 80 2083
mp 2057 2084 516
mp 256 2076 2085
mp 72 516 2086
intro 2087
mp 331 516 516
intro 2089
intro 2090
mp 334 516 2091
intro 2092
dne 2093
mp 250 2094 516
subst 164 1 17 2095 2066
mp 252 516 516
intro 2097
intro 2098
mp 260 516 2099
intro 2100
dne 2101
mp 250 2102 516
subst 1683 17 1 2096 2103
mp 72 516 2104
intro 2105
mp 2057 2088 2106
intro 2107
dne 2108
intro 2109
intro 2110
gen 2111
gen 2112
gen 2113
gen 2114
mp 360 2056 2115
intro 2116
= 105 6
inj 17 5
law 2119
= 7 210
imp 2121 62
all 2122
imp 2123 62
imp 2124 315
imp 767 317
imp 639 319
imp 2127 62
imp 2126 2128
imp 2129 62
imp 2130 62
imp 2125 2131
imp 2132 62
= 105 130
imp 2124 2134
= 105 0
imp 767 2136
= 105 1
imp 639 2138
imp 2139 62
imp 2137 2140
imp 2141 62
imp 2142 62
imp 2135 2143
imp 2144 62
= 183 6
imp 492 2146
= 183 0
imp 657 2148
= 652 17
imp 2150 62
all 2151
imp 2152 62
= 183 5
imp 2153 2154
imp 2155 62
imp 2149 2156
imp 2157 62
imp 2158 62
imp 2147 2159
imp 2160 62
imp 492 166
imp 657 128
imp 2153 164
imp 2164 62
imp 2163 2165
imp 2166 62
imp 2167 62
imp 2162 2168
imp 2169 62
= 183 1
imp 2170 2171
imp 2161 2172
imp 446 257
imp 1598 279
= 778 80
imp 2176 62
all 2177
imp 2178 62
imp 2179 251
imp 2180 62
imp 2175 2181
imp 2182 62
imp 2183 62
imp 2174 2184
imp 2185 62
imp 446 294
imp 1598 128
imp 2179 297
imp 2189 62
imp 2188 2190
imp 2191 62
imp 2192 62
imp 2187 2193
imp 2194 62
imp 2195 72
imp 2186 2196
all 2197
imp 603 257
= 17 392
imp 2200 279
= 840 80
imp 2202 62
all 2203
imp 2204 62
imp 2205 251
imp 2206 62
imp 2201 2207
imp 2208 62
imp 2209 62
imp 2199 2210
imp 2211 62
imp 603 294
imp 2200 128
imp 2205 297
imp 2215 62
imp 2214 2216
imp 2217 62
imp 2218 62
imp 2213 2219
imp 2220 62
imp 2221 72
imp 2212 2222
all 2223
all 2224
spec 309 80 516
spec 2225 1 2226
spec 2198 105 2227
spec 2173 6 2228
= 282 361
imp 2230 62
all 2231
imp 2232 62
imp 2233 767
= 522 210
imp 2235 62
all 2236
imp 2237 62
imp 2238 769
imp 2239 62
imp 2234 2240
imp 2241 62
= 183 130
imp 511 2243
imp 828 2148
imp 671 2171
imp 2246 62
imp 2245 2247
imp 2248 62
imp 2249 62
imp 2244 2250
imp 2251 62
imp 2242 2252
= 7 392
imp 2254 62
all 2255
imp 2256 62
imp 2257 315
imp 1676 317
imp 1038 319
imp 2260 62
imp 2259 2261
imp 2262 62
imp 2263 62
imp 2258 2264
imp 2265 62
imp 542 2266
all 2267
spec 329 80 516
spec 2268 17 2269
spec 2253 1 2270
mp 335 2271 516
mp 2145 2229 2272
imp 511 2134
imp 828 2136
imp 671 2138
imp 2276 62
imp 2275 2277
imp 2278 62
imp 2279 62
imp 2274 2280
imp 2281 62
imp 530 2282
spec 2268 5 2269
spec 2283 1 2284
mp 348 2285 516
mp 2133 2273 2286
mp 2118 2120 2287
intro 2288
intro 2289
gen 2290
gen 2291
gen 2292
gen 2293
mp 354 2117 2294
intro 2295
imp 163 62
= 246 105
imp 2298 62
all 2299
imp 2300 62
mp 167 516 516
intro 2302
intro 2303
mp 169 516 2304
intro 2305
dne 2306
mp 85 2307 516
subst 164 1 6 2308 2066
= 6 17
imp 2310 317
= 6 6
imp 2301 2312
imp 2313 62
imp 2311 2314
imp 2315 62
s 105
+ 2317 1
= 2318 80
imp 2319 62
all 2320
imp 2321 62
s 6
= 6 2323
imp 2322 2324
= 246 80
imp 2326 62
all 2327
imp 2328 62
spec 118 17 516
= 282 183
imp 2331 62
all 2332
imp 2333 62
imp 265 639
imp 2334 2335
imp 76 671
imp 2153 2337
all 2338
spec 93 105 516
spec 2339 6 2340
spec 2336 17 2341
mp 2301 2342 516
= 106 2317
imp 2344 62
all 2345
imp 2346 62
s 183
= 246 2348
imp 2349 62
all 2350
imp 2351 62
+ 2348 1
= 2353 5
imp 2354 62
all 2355
imp 2356 62
imp 2357 265
imp 2352 2358
= 282 17
imp 2360 62
all 2361
imp 2362 62
imp 76 639
imp 2363 2364
all 2365
spec 93 6 516
spec 2366 2323 2367
spec 2359 17 2368
spec 70 6 516
mp 2347 2369 2370
mp 2322 2371 516
mp 163 2343 2372
mp 2329 2330 2373
intro 2374
dne 2375
intro 2376
mp 2325 516 2377
= 17 6
= 80 1
imp 2380 62
imp 639 2381
spec 126 17 516
spec 2382 6 2383
mp 2301 2384 516
refl 6
law 2386
subst 294 6 17 516 2387
mp 2379 2385 2388
intro 2389
dne 2390
intro 2391
mp 2311 516 2392
intro 2387
mp 2313 2393 2394
intro 2395
mp 2316 2378 2396
intro 2397
subst 2145 6 1 2309 2398
intro 2399
imp 245 1617
spec 112 17 516
spec 2401 5 2402
mp 85 2403 516
mp 2301 2400 2404
intro 2405
imp 265 62
= 8 80
imp 2408 62
all 2409
imp 2410 62
imp 2407 2411
spec 158 5 516
spec 2412 17 2413
mp 2297 2414 516
mp 85 2406 2415
mp 326 516 2416
intro 2417
mp 165 516 516
intro 2419
intro 2420
mp 169 516 2421
intro 2422
dne 2423
mp 163 2424 516
subst 164 1 5 2425 2066
imp 251 317
= 246 17
imp 2428 62
all 2429
imp 2430 62
= 6 5
imp 2431 2432
imp 2433 62
imp 2427 2434
imp 2435 62
imp 163 2312
mp 2437 516 2394
imp 1683 62
imp 265 2439
spec 126 5 516
spec 2440 17 2441
mp 163 2442 516
mp 251 2443 516
intro 2444
dne 2445
intro 2446
mp 2427 516 2447
= 106 17
imp 2449 62
all 2450
imp 2451 62
spec 118 5 516
imp 245 265
imp 250 2454
spec 2366 17 2367
spec 2455 5 2456
mp 163 2457 516
= 81 183
imp 2459 62
all 2460
imp 2461 62
= 241 281
imp 2463 62
all 2464
imp 2465 62
imp 639 245
imp 2466 2467
= 522 17
imp 2469 62
all 2470
imp 2471 62
= 522 5
imp 2473 62
all 2474
imp 2475 62
imp 76 2476
imp 2472 2477
all 2478
spec 93 17 516
spec 2479 105 2480
spec 2468 5 2481
spec 70 17 516
mp 2462 2482 2483
mp 2431 2484 516
mp 85 2458 2485
mp 2452 2453 2486
intro 2487
dne 2488
intro 2489
mp 2433 2448 2490
intro 2491
mp 2436 2438 2492
intro 2493
subst 2145 5 1 2426 2494
mp 326 516 2495
intro 2496
mp 2297 2418 2497
intro 2498
dne 2499
intro 2500
gen 2501
gen 2502
gen 2503
mp 330 2296 2504
intro 2505
imp 278 62
mp 286 516 516
subst 164 1 17 2508 2066
subst 1683 17 1 2509 2508
intro 2510
imp 1113 62
= 210 1
imp 2513 62
imp 2514 671
imp 2476 2515
spec 147 80 516
spec 2516 17 2517
mp 256 2518 2085
subst 828 80 17 516 1990
mp 278 516 2520
intro 2521
mp 2512 2519 2522
mp 286 2511 2523
mp 72 516 2524
intro 2525
mp 278 516 516
subst 164 1 0 2527 2066
subst 1683 0 1 2528 2527
mp 72 516 2529
intro 2530
mp 2507 2526 2531
intro 2532
dne 2533
mp 72 516 2534
intro 2535
mp 250 516 516
subst 164 1 105 2537 2066
subst 1683 105 1 2538 2537
mp 72 516 2539
intro 2540
mp 2057 2536 2541
intro 2542
dne 2543
intro 2544
mp 298 516 516
intro 2546
intro 2547
mp 300 516 2548
intro 2549
dne 2550
mp 298 2545 2551
intro 2552
mp 296 516 516
intro 2554
intro 2555
mp 300 516 2556
intro 2557
dne 2558
mp 296 2553 2559
intro 2560
mp 301 516 516
intro 2562
intro 2563
mp 303 516 2564
intro 2565
dne 2566
mp 301 2561 2567
intro 2568
mp 295 516 516
intro 2570
intro 2571
mp 303 516 2572
intro 2573
dne 2574
mp 295 2569 2575
intro 2576
mp 304 2577 516
intro 2578
mp 287 516 516
intro 2580
intro 2581
mp 289 516 2582
intro 2583
dne 2584
mp 287 2579 2585
intro 2586
mp 280 516 516
intro 2588
intro 2589
mp 289 516 2590
intro 2591
dne 2592
mp 280 2587 2593
intro 2594
mp 290 516 516
intro 2596
intro 2597
mp 292 516 2598
intro 2599
dne 2600
mp 290 2595 2601
intro 2602
mp 277 516 516
intro 2604
intro 2605
mp 292 516 2606
intro 2607
dne 2608
mp 277 2603 2609
intro 2610
mp 293 2611 516
intro 2612
intro 2613
gen 2614
gen 2615
gen 2616
gen 2617
mp 310 2506 2618
intro 2619
= 7 105
imp 2621 62
all 2622
imp 2623 62
subst 297 5 105 2074 1985
s 281
+ 2626 1
= 2627 6
imp 2628 62
all 2629
imp 2630 62
imp 639 2631
spec 112 105 516
spec 2632 1 2633
mp 265 2634 516
subst 2624 105 5 2625 2635
intro 2636
mp 266 516 2637
= 2353 6
imp 2639 62
all 2640
imp 2641 62
imp 2631 639
spec 239 105 516
spec 2643 1 2644
subst 2624 5 105 2074 516
mp 2642 2645 2646
intro 2647
mp 267 2638 2648
intro 2649
intro 2650
mp 256 2651 2085
mp 270 516 2652
intro 2653
subst 297 5 17 2103 1985
spec 2339 1 2340
spec 2365 130 2656
mp 265 2657 516
spec 70 1 516
mp 70 2658 2659
subst 2624 17 5 2655 2660
intro 2661
mp 266 516 2662
imp 2476 639
imp 2233 2664
spec 2339 80 2340
spec 2665 1 2666
mp 250 2667 516
mp 245 2668 516
intro 2669
mp 267 2663 2670
intro 2671
mp 270 516 2672
intro 2673
mp 2057 2654 2674
intro 2675
dne 2676
intro 2677
intro 2678
gen 2679
gen 2680
gen 2681
gen 2682
mp 276 2620 2683
intro 2684
+ 17 176
+ 2686 1
+ 5 176
= 2687 2688
imp 2689 62
all 2690
imp 2691 62
+ 210 5
+ 2693 1
= 2694 18
imp 2695 62
all 2696
imp 2697 62
imp 2698 344
all 2699
spec 103 5 516
spec 2700 1 2701
spec 101 176 2702
= 106 2688
imp 2704 62
all 2705
imp 2706 62
= 2687 105
imp 2708 62
all 2709
imp 2710 62
+ 80 176
+ 2712 1
= 2713 183
imp 2714 62
all 2715
imp 2716 62
= 2713 5
imp 2718 62
all 2719
imp 2720 62
imp 265 2721
imp 2717 2722
+ 1 176
+ 210 176
+ 2725 1
= 2726 17
imp 2727 62
all 2728
imp 2729 62
= 2726 5
imp 2731 62
all 2732
imp 2733 62
imp 76 2734
imp 2730 2735
all 2736
spec 93 2688 516
spec 2737 6 2738
spec 2723 2724 2739
= 2688 6
= 2686 1
imp 2742 2721
spec 78 2688 516
spec 2743 6 2744
+ 176 5
= 25 42
spec 15 5 516
spec 2747 176 2748
= 1 2686
+ 5 0
s 2751
+ 17 0
s 2753
= 2754 130
add0 5
law 2756
refl 2752
law 2758
subst 2755 2751 5 2757 2759
addS 5 0
law 2761
subst 2742 2752 6 2760 2762
refl 2688
law 2764
subst 2750 2688 6 2763 2765
subst 2138 2688 2746 2749 2766
subst 294 6 2746 2767 2387
subst 2742 2746 6 2768 2749
mp 2741 2745 2769
mp 2711 2740 2770
= 7 2688
imp 2772 62
all 2773
imp 2774 62
imp 123 265
imp 2301 2776
spec 2366 130 2367
spec 2777 2724 2778
mp 110 2779 516
= 130 2724
imp 319 123
spec 78 130 516
spec 2782 2724 2783
= 1 2688
spec 15 1 516
spec 14 176 2786
refl 2724
law 2788
subst 2785 2724 177 2787 2789
= 2688 1
+ 1 0
s 2792
= 2752 130
add0 1
law 2795
refl 2793
law 2797
subst 2794 2792 1 2796 2798
addS 1 0
law 2800
subst 2791 2793 130 2799 2801
subst 2785 2724 130 2802 2789
subst 319 2724 177 2787 2803
subst 319 177 2724 2790 2804
mp 2781 2784 2805
mp 2775 2780 2806
mp 2707 2771 2807
mp 2692 2703 2808
intro 2809
gen 2810
gen 2811
mp 240 2685 2812
intro 2813
imp 217 62
all 2815
* 183 210
s 2817
= 7 2818
imp 2819 62
all 2820
imp 2821 62
* 2818 1
+ 2823 5
= 2824 17
imp 2825 62
all 2826
imp 2827 62
imp 2828 62
imp 2822 2829
imp 2830 62
imp 2831 62
all 2832
imp 2833 62
* 130 5
spec 200 2835 516
spec 2834 17 2836
* 1 2818
+ 2838 5
= 361 2839
imp 2840 62
all 2841
imp 2842 62
imp 2843 62
imp 2822 2844
imp 2845 62
imp 2846 62
all 2847
imp 2848 62
spec 2847 1 516
= 2824 361
imp 2851 62
all 2852
imp 2853 62
imp 2854 62
imp 2822 2855
imp 2856 62
imp 2857 2846
* 105 361
s 2859
= 7 2860
imp 2861 62
all 2862
imp 2863 62
* 2860 1
+ 2865 5
= 2866 392
imp 2867 62
all 2868
imp 2869 62
imp 2870 62
imp 2864 2871
imp 2872 62
* 1 2860
+ 2874 5
= 392 2875
imp 2876 62
all 2877
imp 2878 62
imp 2879 62
imp 2864 2880
imp 2881 62
imp 2873 2882
all 2883
= 209 451
imp 2885 62
all 2886
imp 2887 62
imp 2888 62
imp 207 2889
imp 2890 62
= 451 219
imp 2892 62
all 2893
imp 2894 62
imp 2895 62
imp 207 2896
imp 2897 62
imp 2891 2898
all 2899
all 2900
spec 230 80 516
spec 2901 17 2902
spec 2884 5 2903
spec 2858 1 2904
mp 217 2905 516
mp 226 2850 2906
intro 2907
mp 2849 516 2908
intro 2909
gen 2910
mp 2816 2837 2911
intro 2912
dne 2913
gen 2914
gen 2915
gen 2916
mp 237 2814 2917
intro 2918
mp 207 516 516
intro 2920
intro 2921
mp 216 516 2922
intro 2923
dne 2924
mp 207 516 2925
mp 214 516 516
intro 2927
intro 2928
mp 216 516 2929
intro 2930
dne 2931
+ 2838 17
= 361 2933
imp 2934 62
all 2935
imp 2936 62
spec 2935 1 516
= 361 1
* 2818 5
+ 2940 17
= 2941 42
= 2823 2838
spec 59 203 516
spec 2943 1 2944
refl 209
law 2946
subst 2942 208 218 2945 2947
= 1 2941
subst 2949 209 210 516 2947
subst 2939 209 219 2948 2950
mp 220 2938 2951
intro 2952
mp 2937 516 2953
intro 2954
gen 2955
mp 213 2932 2956
intro 2957
dne 2958
mp 223 2926 2959
intro 2960
intro 2961
gen 2962
gen 2963
gen 2964
gen 2965
mp 231 2919 2966
intro 2967
= 189 105
imp 2969 62
all 2970
imp 2971 62
imp 2972 62
imp 187 2973
imp 2974 62
imp 2975 62
all 2976
imp 2977 62
imp 199 2978
all 2979
* 105 1
+ 2981 5
= 2982 0
imp 2983 62
all 2984
imp 2985 62
imp 2986 62
imp 2624 2987
imp 2988 62
imp 2989 62
all 2990
imp 2991 62
ind 199
+ 51 0
= 2994 0
imp 2995 62
all 2996
imp 2997 62
imp 2998 62
imp 181 2999
imp 3000 62
spec 2990 0 516
spec 181 1 516
mp 181 516 3003
* 130 0
+ 3005 0
= 3006 0
spec 2996 0 516
* 6 0
+ 3009 0
= 3010 1
mul0 130
law 3012
add0 3005
law 3014
subst 3011 3005 0 3013 3015
mp 3007 3008 3016
intro 3017
mp 2998 3004 3018
intro 3019
mp 3001 3002 3020
intro 3021
mp 2992 2993 3022
= 7 281
imp 3024 62
all 3025
imp 3026 62
* 281 1
+ 3028 5
= 3029 183
imp 3030 62
all 3031
imp 3032 62
imp 3033 62
imp 3027 3034
imp 3035 62
imp 3036 62
all 3037
imp 3038 62
mp 193 516 516
intro 3040
intro 3041
mp 195 516 3042
intro 3043
dne 3044
* 362 1
+ 3046 5
= 3047 281
imp 3048 62
all 3049
imp 3050 62
imp 3051 62
imp 387 3052
imp 3053 62
imp 3054 62
all 3055
imp 3056 62
= 6 183
imp 3058 62
= 2318 281
imp 3060 62
all 3061
imp 3062 62
+ 3028 105
= 3064 183
imp 3065 62
all 3066
imp 3067 62
imp 3068 62
imp 3063 3069
imp 3070 62
spec 3055 6 516
= 106 281
imp 3073 62
all 3074
imp 3075 62
imp 2138 62
imp 3077 2357
imp 265 3078
spec 147 6 516
spec 3079 183 3080
mp 3076 3081 516
mp 3059 3082 516
mp 3063 516 3083
+ 188 6
= 3085 105
spec 3066 1 516
* 281 5
+ 3088 105
= 3089 1
s 189
+ 3088 17
s 3092
= 3093 130
refl 3091
law 3095
subst 3094 189 17 516 3096
addS 188 5
law 3098
subst 3090 3091 105 3097 3099
mp 3086 3087 3100
intro 3101
mp 3068 3084 3102
intro 3103
mp 3071 3072 3104
intro 3105
mp 3057 516 3106
intro 3107
= 177 281
imp 3109 62
all 3110
imp 3111 62
+ 3028 0
= 3113 183
imp 3114 62
all 3115
imp 3116 62
imp 3117 62
imp 3112 3118
imp 3119 62
spec 3055 0 516
spec 181 80 516
mp 3112 516 3122
* 183 130
+ 3124 0
= 3125 105
spec 3115 130 516
* 281 6
+ 3128 0
= 3129 1
+ 188 183
+ 3088 281
= 3132 1
+ 57 1
+ 57 105
= 3134 3135
subst 294 6 183 516 2387
refl 183
law 3138
subst 830 183 6 3137 3139
+ 51 6
refl 3141
law 3142
subst 3136 6 183 3140 3143
subst 3133 3085 105 3100 3144
mulS 183 1
law 3146
add0 3124
law 3148
subst 3130 3124 3131 3147 3149
subst 3130 3131 105 3145 3150
mp 3126 3127 3151
intro 3152
mp 3117 3123 3153
intro 3154
mp 3120 3121 3155
intro 3156
mp 3057 516 3157
intro 3158
mp 3059 3108 3159
intro 3160
dne 3161
mp 3057 516 3162
intro 3163
gen 3164
mp 192 3045 3165
intro 3166
dne 3167
intro 3168
mp 187 516 516
intro 3170
intro 3171
mp 195 516 3172
intro 3173
dne 3174
mp 187 3169 3175
mp 3039 516 3176
intro 3177
gen 3178
mp 198 516 3179
intro 3180
dne 3181
intro 3182
gen 3183
mp 2980 3023 3184
gen 3185
mp 201 2968 3186
intro 3187
imp 65 181
spec 112 0 516
spec 3189 1 3190
spec 65 1 516
mp 65 3191 3192
gen 3193
mp 182 3188 3194
intro 3195
imp 152 62
= 130 1
imp 152 3198
= 130 130
imp 76 3200
imp 3201 62
imp 3199 3202
imp 3203 62
spec 171 130 516
spec 118 1 516
imp 89 123
imp 163 3207
imp 76 265
imp 2431 3209
all 3210
spec 93 130 516
spec 3211 5 3212
spec 3208 1 3213
mp 152 3214 516
mp 76 3215 516
mp 117 3206 3216
intro 3217
dne 3218
intro 3219
mp 3199 516 3220
refl 130
law 3222
intro 3223
mp 3201 3221 3224
intro 3225
mp 3204 3205 3226
intro 3227
intro 3228
spec 158 1 516
spec 157 5 3230
mp 3197 3231 516
mp 76 3229 3232
mp 173 516 3233
intro 3234
= 1 1
imp 152 3236
= 1 130
imp 76 3238
imp 3239 62
imp 3237 3240
imp 3241 62
spec 171 1 516
intro 2066
mp 3237 516 3244
mp 3239 3245 3220
intro 3246
mp 3242 3243 3247
intro 3248
mp 173 516 3249
intro 3250
mp 3197 3235 3251
intro 3252
dne 3253
gen 3254
gen 3255
mp 175 3196 3256
intro 3257
imp 141 62
spec 154 1 516
spec 153 5 3260
mp 3259 3261 516
mp 123 516 3262
intro 3263
dne 3264
intro 3265
gen 3266
gen 3267
mp 159 3258 3268
intro 3269
imp 164 62
spec 147 1 516
spec 146 5 3272
imp 89 62
imp 3274 2411
spec 143 5 516
spec 3275 1 3276
mp 137 3277 516
mp 141 3273 3278
imp 1683 89
spec 78 5 516
spec 3280 1 3281
subst 164 1 5 516 2066
mp 72 3282 3283
mp 76 516 3284
intro 3285
mp 3271 3279 3286
intro 3287
gen 3288
gen 3289
mp 155 3270 3290
intro 3291
spec 135 1 516
mp 129 3293 516
spec 284 1 516
+ 281 5
= 3296 1
+ 210 17
= 1 3298
refl 95
law 3300
subst 3299 95 17 516 3301
refl 17
law 3303
subst 767 17 95 3302 3304
= 3296 241
subst 297 5 130 516 1985
+ 1 80
+ 176 3308
+ 80 130
+ 210 6
= 1 3311
= 3311 1
+ 80 177
+ 210 2746
= 3315 1
+ 176 81
+ 176 2693
= 3318 177
+ 1 210
= 241 3320
spec 15 80 516
spec 3321 1 3322
refl 3317
law 3324
subst 3319 81 3308 3323 3325
+ 210 177
+ 176 241
= 3327 3328
+ 361 8
+ 5 522
= 3330 3331
all 3332
spec 34 80 516
spec 3333 176 3334
spec 3329 1 3335
subst 3316 3317 3309 3326 3336
= 3311 241
refl 3310
law 3339
subst 3338 130 177 2804 3340
subst 3313 3314 3309 3337 3341
subst 3312 3310 3309 3342 3340
+ 176 80
+ 3344 1
+ 176 210
+ 3346 5
= 3347 1
+ 3346 1
= 3349 3328
+ 2746 1
+ 176 8
= 3351 3352
all 3353
spec 23 176 516
spec 3354 80 3355
spec 3350 1 3356
subst 3348 3317 3309 3326 3357
= 3296 13
= 281 1
spec 3321 176 3322
= 1 2725
= 2725 1
+ 80 0
s 3364
+ 210 0
s 3366
= 3367 130
add0 80
law 3369
refl 3365
law 3371
subst 3368 3364 80 3370 3372
addS 80 0
law 3374
subst 3363 3365 183 3373 3375
refl 2712
law 3377
subst 3362 2712 183 3376 3378
subst 3360 2712 3344 3361 3379
refl 246
law 3381
subst 3359 183 3344 3380 3382
subst 3297 3345 3309 3358 3383
subst 3297 3309 3310 3343 3384
subst 3306 130 5 3307 3385
subst 3297 95 17 3305 3386
mp 2428 3295 3387
intro 3388
mp 286 516 3389
intro 3390
gen 3391
mp 133 3294 3392
intro 3393
dne 3394
mp 2431 516 3395
intro 3396
= 80 81
subst 164 1 0 516 2066
= 1 3364
add0 17
law 3401
refl 2753
law 3403
subst 3400 2753 17 3402 3404
subst 3398 0 1 3399 3405
subst 2380 25 5 516 3406
mp 37 516 3407
intro 3408
dne 3409
mp 2431 516 3410
intro 3411
mp 129 3397 3412
intro 3413
dne 3414
mp 2431 516 3415
intro 3416
gen 3417
mp 75 516 3418
intro 3419
dne 3420
intro 3421
intro 3422
gen 3423
gen 3424
mp 148 3292 3425
intro 3426
= 8 105
imp 3428 62
all 3429
imp 3430 62
imp 156 3431
all 3432
imp 143 3433
all 3434
imp 65 62
= 8 0
imp 3437 62
all 3438
imp 3439 62
imp 3436 3440
all 3441
ind 143
mp 65 516 3192
intro 3444
dne 3445
intro 3446
gen 3447
mp 3442 3443 3448
= 25 183
imp 3450 62
all 3451
imp 3452 62
= 8 281
imp 3454 62
all 3455
imp 3456 62
spec 112 1 516
spec 111 17 3458
imp 245 62
imp 3460 2081
spec 3461 1 516
spec 2401 1 2402
mp 89 3463 516
subst 639 130 5 3307 3464
mp 2431 516 3465
intro 3466
mp 3274 3462 3467
mp 2411 3459 3468
subst 3457 130 5 3307 3469
mp 3453 516 3470
intro 3471
gen 3472
mp 133 3294 3473
intro 3474
dne 3475
mp 3431 516 3476
intro 3477
= 8 183
imp 3479 62
all 3480
imp 3481 62
spec 65 6 516
subst 3482 0 1 3399 3483
mp 3431 516 3484
intro 3485
mp 129 3478 3486
intro 3487
dne 3488
intro 3489
gen 3490
intro 3491
gen 3492
mp 3435 3449 3493
mp 144 3427 3494
intro 3495
= 130 0
imp 3497 62
imp 315 62
all 3499
imp 3500 62
imp 3498 3501
imp 135 3502
all 3503
= 0 0
imp 3505 62
= 0 130
imp 3507 62
all 3508
imp 3509 62
imp 3506 3510
ind 135
refl 0
law 3513
mp 3505 516 3514
intro 3515
dne 3516
intro 3517
mp 3511 3512 3518
spec 3499 1 516
mp 3200 3520 3223
intro 3521
intro 3522
intro 3523
gen 3524
mp 3504 3519 3525
mp 136 3496 3526
intro 3527
spec 2366 1 2367
spec 3210 5 3529
mp 123 3530 516
spec 78 1 516
spec 77 5 3532
subst 297 5 1 516 1985
mp 164 3533 3534
mp 141 3531 3535
mp 2452 2453 3536
intro 3537
intro 3538
gen 3539
gen 3540
mp 127 3528 3541
intro 3542
nz 1
law 3544
+ 5 130
= 3546 2751
+ 1 6
= 3548 2792
imp 3549 317
+ 1 105
= 3551 13
= 105 5
imp 3552 3553
all 3554
spec 46 130 516
spec 3555 0 3556
spec 3550 5 3557
+ 17 6
= 3559 1
+ 105 5
= 3561 1
= 1 2753
refl 2751
law 3564
subst 3563 2751 5 2757 3565
subst 3562 5 2751 3566 516
+ 176 13
= 1 3561
+ 176 17
+ 3570 5
= 3571 1
+ 176 18
= 3573 177
spec 2747 1 2748
refl 3352
law 3576
subst 3574 8 13 3575 3577
+ 3570 1
+ 176 25
= 3579 3580
spec 3354 5 3355
spec 3581 1 3582
subst 3572 3352 3568 3578 3583
= 3561 13
refl 7
law 3586
subst 3585 6 2746 2767 3587
subst 3562 3351 3568 3584 3588
subst 3569 7 3568 3589 3587
+ 5 177
+ 17 2746
= 3592 1
+ 17 177
= 3594 3580
+ 80 8
+ 5 81
= 3596 3597
all 3598
spec 34 5 516
spec 3599 176 3600
spec 3595 1 3601
subst 3593 3352 3568 3578 3602
= 3559 25
refl 3546
law 3605
subst 3604 130 177 2804 3606
subst 3560 3591 3568 3603 3607
subst 3560 3568 7 3590 3608
subst 3560 7 2751 3567 3609
mp 3547 3558 3610
mp 3497 3545 3611
mp 62 516 3612
intro 3613
gen 3614
mp 116 516 3615
intro 3616
dne 3617
intro 3618
gen 3619
mp 119 3543 3620
intro 3621
spec 2299 1 516
+ 183 5
= 3624 130
= 1 95
refl 25
law 3627
subst 3626 25 5 516 3628
subst 297 5 25 3629 1985
= 3624 1
+ 176 42
s 25
s 95
= 1 3634
= 3634 1
+ 42 176
+ 5 80
+ 3638 176
= 3639 1
+ 1 3570
= 3591 3352
spec 34 1 516
spec 33 176 3643
spec 3642 17 3644
+ 1 2686
+ 5 2712
= 3647 8
= 81 3308
spec 15 17 516
spec 3649 176 3650
refl 3646
law 3652
subst 3648 2686 3570 3651 3653
+ 3638 1
= 3655 3597
spec 23 1 516
spec 22 17 3657
spec 3656 176 3658
subst 3640 3646 3641 3654 3659
subst 3640 3641 3632 3645 3660
s 42
= 1 3639
+ 42 0
s 3664
+ 3638 0
s 3666
= 3667 130
add0 42
law 3669
refl 3665
law 3671
subst 3668 3664 42 3670 3672
addS 42 0
law 3674
subst 3640 3665 3662 3673 3675
refl 3637
law 3677
subst 3663 3637 3662 3676 3678
= 3634 130
spec 3649 1 3650
refl 3633
law 3682
subst 3680 25 42 3681 3683
subst 3636 3662 3637 3679 3684
subst 3636 3637 3632 3661 3685
subst 3635 3633 3632 3686 3683
+ 3344 5
= 3688 1
+ 176 95
= 3690 177
refl 3580
law 3692
subst 3691 25 42 3681 3693
= 3345 3317
spec 3354 17 3355
spec 3695 1 3696
subst 3689 3580 3632 3694 3697
= 3624 13
= 1 2712
= 2712 1
= 3365 130
refl 2754
law 3703
subst 3702 2753 17 3402 3704
addS 17 0
law 3706
subst 3701 2754 105 3705 3707
refl 2686
law 3709
subst 3700 2686 105 3708 3710
subst 2171 2686 3570 3651 3711
refl 106
law 3713
subst 3699 105 3570 3712 3714
subst 3631 3579 3632 3698 3715
subst 3631 3632 3633 3687 3716
subst 3625 25 5 3630 3717
mp 107 3623 3718
intro 3719
mp 2301 516 3720
intro 3721
gen 3722
mp 75 516 3723
intro 3724
dne 3725
intro 3726
gen 3727
gen 3728
mp 113 3622 3729
intro 3730
spec 254 1 516
+ 81 5
= 3733 18
= 2694 81
= 2693 80
imp 3735 3736
+ 361 17
+ 3738 1
= 3739 8
= 3738 5
imp 3740 3741
all 3742
spec 40 81 516
spec 3743 17 3744
spec 3737 5 3745
+ 2693 17
= 3747 1
+ 1 3638
+ 3298 5
= 1 3750
= 3750 1
+ 17 210
+ 3753 5
= 3754 1
+ 5 3308
spec 3599 1 3600
spec 32 80 3757
+ 17 2693
= 3759 25
refl 3597
law 3761
subst 3760 81 3308 3323 3762
+ 3753 1
+ 17 241
= 3764 3765
= 96 3596
all 3767
spec 23 5 516
spec 3768 80 3769
spec 3766 1 3770
subst 3755 3597 3756 3763 3771
subst 3755 3756 3749 3758 3772
= 3750 13
spec 3321 5 3322
refl 96
law 3776
subst 3774 95 3638 3775 3777
subst 3752 3655 3749 3773 3778
subst 3751 96 3749 3779 3777
+ 3308 5
+ 5 210
+ 3782 17
= 3783 1
+ 1 95
+ 5 3298
= 3786 8
refl 3785
law 3788
subst 3787 95 3638 3775 3789
+ 3782 1
+ 5 241
= 3791 3792
spec 22 80 3657
spec 3793 5 3794
subst 3784 3785 3749 3790 3795
= 3747 42
refl 3733
law 3798
subst 3797 81 3308 3323 3799
subst 3748 3781 3749 3796 3800
subst 3748 3749 96 3780 3801
subst 3748 96 18 516 3802
mp 3734 3746 3803
mp 82 3732 3804
intro 3805
mp 256 516 3806
intro 3807
gen 3808
mp 99 516 3809
intro 3810
dne 3811
intro 3812
gen 3813
gen 3814
gen 3815
mp 104 3731 3816
intro 3817
+ 210 8
= 3819 17
spec 524 8 516
+ 361 18
= 3822 1
= 1 2693
refl 81
law 3825
subst 3824 81 17 516 3826
subst 767 17 81 3827 3304
= 3822 13
= 1 3738
refl 2693
law 3831
subst 3830 2693 80 516 3832
subst 828 80 2693 3833 1990
+ 1 3782
+ 3738 5
= 1 3836
= 3836 1
+ 17 361
+ 3839 5
= 3840 1
+ 5 3320
spec 32 210 3757
+ 361 5
+ 17 3844
= 3845 25
+ 1 361
= 522 3847
spec 15 210 516
spec 3848 1 3849
refl 3792
law 3851
subst 3846 241 3320 3850 3852
+ 3839 1
+ 17 522
= 3854 3855
spec 3768 210 3769
spec 3856 1 3857
subst 3841 3792 3842 3853 3858
subst 3841 3842 3835 3843 3859
= 3836 13
spec 3848 5 3849
refl 2694
law 3863
subst 3861 2693 3782 3862 3864
subst 3838 3791 3835 3860 3865
subst 3837 2694 3835 3866 3864
+ 210 13
+ 5 17
+ 361 3869
= 3870 1
+ 1 2693
+ 5 3738
= 3873 8
refl 3872
law 3875
subst 3874 2693 3782 3862 3876
+ 392 8
+ 5 534
= 3878 3879
all 3880
spec 34 210 516
spec 3881 1 3882
spec 3332 5 3883
subst 3871 3872 3835 3877 3884
= 3822 522
refl 3819
law 3887
subst 3886 8 13 3575 3888
subst 3823 3868 3835 3885 3889
subst 3823 3835 2694 3867 3890
subst 3829 2693 80 3834 3891
subst 3823 81 17 3828 3892
mp 3820 3821 3893
intro 3894
mp 526 516 3895
intro 3896
gen 3897
mp 84 516 3898
intro 3899
dne 3900
mp 344 516 3901
intro 3902
gen 3903
mp 84 516 3904
intro 3905
dne 3906
intro 3907
intro 3908
gen 3909
gen 3910
gen 3911
mp 94 3818 3912
intro 3913
= 2751 1
spec 74 0 516
= 2753 1
subst 3917 5 1 516 2757
mp 3915 3916 3918
intro 3919
intro 3920
gen 3921
gen 3922
mp 79 3914 3923
intro 3924
= 2724 130
spec 68 176 516
subst 166 130 177 2804 3223
subst 2791 177 130 3928 2787
mp 3926 3927 3929
intro 3930
gen 3931
mp 71 3925 3932
intro 3933
spec 63 1 516
spec 3 1 516
mp 3 3935 3936
intro 3937
gen 3938
mp 66 3934 3939
intro 3940
* 5 130
= 3942 2835
imp 58 3943
all 3944
* 1 0
= 3946 48
ind 58
* 5 0
= 3949 1
* 0 5
= 1 3951
spec 49 1 516
refl 48
law 3954
subst 3952 48 0 3953 3955
mul0 1
law 3957
subst 3950 0 48 3956 3958
mp 3947 3948 3959
* 17 6
= 3961 1
+ 52 5
* 17 5
+ 3964 17
= 3965 1
+ 57 5
* 6 17
= 1 3968
spec 55 1 516
spec 54 5 3970
refl 2835
law 3972
subst 3969 2835 3967 3971 3973
= 3965 42
refl 3963
law 3976
subst 3975 52 57 516 3977
subst 3966 3967 2835 3974 3978
mulS 5 1
law 3980
subst 3962 3963 2835 3979 3981
intro 3982
gen 3983
mp 3945 3960 3984
gen 3985
mp 60 3941 3986
intro 3987
* 6 130
+ 3942 130
= 3989 3990
imp 54 3991
all 3992
+ 3946 0
= 3005 3994
ind 54
= 3009 1
= 0 1
+ 3949 0
= 1 3999
add0 3946
law 4001
refl 3994
law 4003
subst 4000 3994 3946 4002 4004
= 1 3949
refl 3946
law 4007
subst 4006 3946 0 3958 4008
subst 3998 3946 3994 4005 4009
subst 3997 0 3994 4010 3013
mp 3995 3996 4011
* 105 6
= 4013 1
* 105 5
+ 4015 105
= 4016 1
+ 53 6
+ 3964 5
+ 4019 105
= 4020 1
+ 53 5
s 4022
+ 4019 17
s 4024
= 4025 1
+ 3963 1
s 4027
+ 3965 5
s 4029
= 4030 1
+ 3963 130
+ 3965 6
= 4033 3548
= 1 3961
refl 3942
law 4036
subst 4035 3942 3963 3981 4037
refl 4032
law 4039
subst 4034 3963 3942 4038 4040
= 1 4033
addS 3963 1
law 4043
subst 4042 4032 4028 4044 4040
subst 4031 4032 3990 4041 4045
= 4025 130
+ 4019 1
+ 3964 1
+ 4049 5
= 4048 4050
* 80 17
+ 4052 5
+ 4053 1
+ 4052 1
+ 4055 5
= 4054 4056
all 4057
spec 29 52 516
spec 4058 1 4059
spec 4051 5 4060
refl 4023
law 4062
subst 4047 4022 4027 4061 4063
subst 4026 4028 3990 4046 4064
addS 53 5
law 4066
subst 4021 4023 3990 4065 4067
= 4016 3551
subst 4069 51 53 516 3143
subst 4017 4018 3990 4068 4070
mulS 6 1
law 4072
subst 4014 3141 3990 4071 4073
intro 4074
gen 4075
mp 3993 4012 4076
gen 4077
mp 56 3988 4078
intro 4079
* 0 130
= 4081 0
imp 49 4082
all 4083
* 0 0
= 4085 0
ind 49
mul0 0
law 4088
mp 4086 4087 4089
* 0 6
= 4091 1
+ 48 0
+ 3951 0
= 4094 1
add0 48
law 4096
subst 4095 48 0 516 4097
mulS 0 1
law 4099
subst 4092 4093 0 4098 4100
intro 4101
gen 4102
mp 4084 4090 4103
mp 50 4080 4104
intro 4105
= 81 25
imp 4107 1113
= 241 8
= 210 5
imp 4109 4110
all 4111
spec 40 17 516
spec 4112 5 4113
spec 4108 1 4114
= 95 1
= 3638 1
spec 14 5 2786
subst 4117 13 8 4118 516
subst 4116 42 8 4119 3681
mp 36 4115 4120
intro 4121
gen 4122
gen 4123
gen 4124
mp 47 4106 4125
intro 4126
+ 17 130
= 4128 3546
imp 4129 37
imp 38 4130
all 4131
= 2751 2792
imp 4133 72
ind 38
subst 3917 2792 1 2796 516
subst 1683 2751 1 4136 3566
intro 4137
mp 4134 4135 4138
= 3633 9
inj 25 8
law 4141
+ 80 6
= 4143 1
addS 5 1
law 4145
subst 4144 3546 9 4146 516
= 1 4143
addS 17 1
law 4149
refl 4128
law 4151
subst 4148 4128 3633 4150 4152
subst 3636 4128 9 4147 4153
mp 4140 4142 4154
mp 36 516 4155
intro 4156
intro 4157
gen 4158
mp 4132 4139 4159
gen 4160
gen 4161
mp 41 4127 4162
intro 4163
+ 80 18
= 4165 1
+ 80 17
+ 4167 5
= 4168 1
+ 3869 1
+ 17 80
+ 4171 1
+ 17 81
= 4172 4173
spec 3768 17 3769
spec 4174 1 4175
= 4168 13
spec 3649 5 3650
refl 19
law 4179
subst 4177 18 3869 4178 4180
subst 4169 4170 31 4176 4181
= 1 4168
+ 4167 1
+ 80 25
= 4184 4185
= 2694 3819
all 4187
spec 23 17 516
spec 4188 5 4189
spec 4186 1 4190
subst 4183 19 20 4191 4180
subst 4166 19 31 4182 4192
gen 4193
gen 4194
gen 4195
mp 35 4164 4196
intro 4197
+ 17 13
+ 95 17
= 1 4200
spec 4188 1 4189
spec 3767 5 4202
refl 26
law 4204
subst 4201 26 4199 4203 4205
= 4165 81
refl 20
law 4208
subst 4207 8 13 3575 4209
subst 4166 4199 26 4206 4210
subst 4169 20 26 4211 4191
gen 4212
gen 4213
gen 4214
mp 30 4198 4215
intro 4216
+ 18 130
+ 17 3546
= 4218 4219
imp 21 4220
all 4221
+ 8 0
+ 5 2792
= 4223 4224
ind 21
+ 18 0
= 4227 1
= 18 25
= 1 2751
refl 2792
law 4231
subst 4230 2792 1 2796 4232
refl 8
law 4234
subst 4229 1 2792 4233 4235
add0 8
law 4237
subst 4228 8 4224 4236 4238
mp 4225 4226 4239
+ 4167 6
= 4241 1
s 19
s 4168
= 4244 1
s 20
s 4165
= 4247 1
+ 17 9
s 18
+ 80 4250
= 4251 81
= 1 3559
subst 4253 3546 9 4146 3606
refl 4249
law 4255
subst 4252 9 3546 4254 4256
= 1 4251
addS 17 8
law 4259
subst 4258 4249 4246 4260 4256
subst 4248 4249 4219 4257 4261
= 4244 130
refl 4243
law 4264
subst 4263 19 20 516 4265
subst 4245 4246 4219 4262 4266
addS 18 1
law 4268
subst 4242 4243 4219 4267 4269
intro 4270
gen 4271
mp 4222 4240 4272
gen 4273
gen 4274
mp 24 4217 4275
intro 4276
+ 130 5
= 3546 4278
imp 14 4279
all 4280
= 2792 2
ind 14
+ 0 5
= 1 4284
refl 2
law 4286
subst 4285 2 1 3936 4287
subst 3915 1 2 4288 2796
mp 4282 4283 4289
= 4250 1
s 13
+ 6 17
= 1 4293
spec 11 1 516
spec 10 5 4295
refl 4278
law 4297
subst 4294 4278 4292 4296 4298
= 4250 130
refl 9
law 4301
subst 4300 8 13 516 4302
subst 4291 4292 4278 4299 4303
subst 3560 9 4278 4304 4146
intro 4305
gen 4306
mp 4281 4290 4307
gen 4308
mp 16 4277 4309
intro 4310
+ 6 130
s 3546
= 4312 4313
imp 10 4314
all 4315
+ 130 0
= 4317 2793
ind 10
+ 6 0
= 4320 1
subst 315 1 2792 4233 3223
add0 130
law 4323
subst 4321 130 2793 4322 4324
mp 4318 4319 4325
+ 105 6
= 4327 1
s 7
s 3561
= 4330 1
s 9
s 4250
= 4333 130
refl 4332
law 4335
subst 4334 9 3546 4254 4336
= 4330 130
refl 4329
law 4339
subst 4338 7 9 516 4340
subst 4331 4332 4313 4337 4341
addS 6 1
law 4343
subst 4328 4329 4313 4342 4344
intro 4345
gen 4346
mp 4316 4326 4347
gen 4348
mp 12 4311 4349
intro 4350
+ 0 130
= 4352 130
imp 3 4353
all 4354
+ 0 0
= 4356 0
ind 3
add0 0
law 4359
mp 4357 4358 4360
+ 0 6
= 4362 1
s 2
s 4284
= 4365 130
refl 4364
law 4367
subst 4366 2 1 516 4368
addS 0 1
law 4370
subst 4363 4364 130 4369 4371
intro 4372
gen 4373
mp 4355 4361 4374
mp 4 4351 4375"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((∀ n7 : Nat, (((n6 + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n5) → False)) → False) → (n9 = n7)) → ((((∀ n11 : Nat, (((n5 + n11) = n7) → False)) → False) → (n9 = (Nat.succ n7))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (n10 = n8)) → ((((∀ n11 : Nat, (((n6 + n11) = n8) → False)) → False) → (n10 = (Nat.succ n8))) → False)) → False))))))))) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n4)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n4)) → False)) → False))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ n4)) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (n7 = n8)))))))) → False)) → False) → (((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n4) → False)) → False))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (n7 = n8)))))))) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → ((∃ n7 : Nat, ((n6 + n7) = n4)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((((∃ n11 : Nat, (((Nat.succ n7) + n11) = n5)) → (n9 = n7)) ∧ ((∃ n11 : Nat, ((n5 + n11) = n7)) → (n9 = (Nat.succ n7)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (n10 = n8)) ∧ ((∃ n11 : Nat, ((n6 + n11) = n8)) → (n10 = (Nat.succ n8)))))))))))) → (((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n4))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n4))))))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ n4))) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (n7 = n8))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = n4)))))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (n7 = n8)))))))))))))))))))) :=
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
