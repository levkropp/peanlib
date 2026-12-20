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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n9
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
s 10
+ 11 2
v n10
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n11
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n8
= 3 30
imp 31 6
all 32
imp 33 6
v n1
= 35 10
imp 34 36
+ 30 2
= 38 0
imp 39 6
all 40
imp 41 6
= 35 11
imp 42 43
imp 44 6
imp 37 45
imp 46 6
s 35
+ 48 2
v n2
s 50
v n12
* 51 52
s 53
= 49 54
imp 55 6
all 56
imp 57 6
v n13
* 2 54
+ 60 35
= 59 61
imp 62 6
all 63
imp 64 6
imp 65 6
imp 58 66
imp 67 6
v n7
= 12 69
imp 70 6
all 71
imp 72 6
= 2 50
imp 73 74
+ 69 2
= 76 10
imp 77 6
all 78
imp 79 6
= 2 51
imp 80 81
imp 82 6
imp 75 83
imp 84 6
imp 68 85
imp 47 86
imp 29 87
imp 9 88
all 89
all 90
all 91
all 92
v n5
* 1 94
s 95
= 12 96
imp 97 6
all 98
imp 99 6
v n6
* 2 96
+ 102 10
= 101 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 100 108
imp 109 6
imp 110 87
imp 9 111
all 112
all 113
all 114
all 115
+ 51 2
= 117 69
imp 118 6
all 119
imp 120 6
* 51 30
s 122
= 49 123
imp 124 6
all 125
imp 126 6
* 2 123
+ 128 35
= 4 129
imp 130 6
all 131
imp 132 6
imp 133 6
imp 127 134
imp 135 6
* 51 10
s 137
= 49 138
imp 139 6
all 140
imp 141 6
* 2 138
+ 143 35
= 0 144
imp 145 6
all 146
imp 147 6
imp 148 6
imp 142 149
imp 150 6
imp 136 151
imp 121 152
all 153
all 154
imp 116 155
imp 93 156
all 157
all 158
all 159
all 160
all 161
all 162
all 163
all 164
all 165"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 6
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
s 17
+ 122 1
= 123 6
imp 124 89
all 125
imp 126 89
imp 103 127
all 128
all 129
= 7 5
imp 131 89
all 132
imp 133 89
imp 134 89
all 135
= 123 5
imp 137 89
all 138
imp 139 89
imp 99 89
imp 140 141
all 142
all 143
= 1 0
imp 145 89
s 1
= 5 147
imp 148 89
all 149
imp 150 89
imp 146 151
all 152
imp 103 89
= 8 17
imp 155 89
all 156
imp 157 89
imp 154 158
all 159
all 160
imp 141 140
imp 103 162
all 163
all 164
+ 51 1
= 166 6
imp 167 89
all 168
imp 169 89
all 170
s 107
= 7 172
imp 173 89
all 174
imp 175 89
* 172 1
+ 177 5
= 178 17
imp 179 89
all 180
imp 181 89
imp 182 89
imp 176 183
imp 184 89
imp 185 89
all 186
imp 187 89
all 188
all 189
* 122 107
s 191
= 7 192
imp 193 89
all 194
imp 195 89
* 192 1
+ 197 5
v n4
= 198 199
imp 200 89
all 201
imp 202 89
imp 203 89
imp 196 204
imp 205 89
* 1 192
+ 207 5
= 199 208
imp 209 89
all 210
imp 211 89
imp 212 89
imp 196 213
imp 214 89
imp 206 215
all 216
all 217
all 218
all 219
imp 215 89
all 221
imp 222 89
all 223
all 224
all 225
= 7 17
imp 227 89
all 228
imp 229 89
imp 154 230
all 231
all 232
imp 140 89
imp 234 158
all 235
all 236
= 123 107
imp 238 89
all 239
imp 240 89
= 1 5
imp 241 242
= 1 6
imp 112 244
imp 245 89
imp 243 246
imp 247 89
imp 248 89
all 249
imp 250 89
all 251
all 252
+ 172 1
= 254 199
imp 255 89
all 256
imp 257 89
= 5 122
imp 258 259
= 17 107
= 5 0
imp 261 262
s 199
+ 264 1
= 265 107
imp 266 89
all 267
imp 268 89
= 5 17
imp 269 270
imp 271 89
imp 263 272
imp 273 89
imp 274 89
imp 260 275
imp 276 89
= 1 122
imp 258 278
imp 261 145
= 1 17
imp 269 281
imp 282 89
imp 280 283
imp 284 89
imp 285 89
imp 279 286
imp 287 89
imp 288 99
imp 277 289
all 290
all 291
all 292
all 293
= 7 107
imp 295 89
all 296
imp 297 89
= 6 147
imp 298 299
= 6 0
imp 281 301
= 254 5
imp 303 89
all 304
imp 305 89
= 6 1
imp 306 307
imp 308 89
imp 302 309
imp 310 89
imp 311 89
imp 300 312
imp 313 89
imp 248 314
all 315
all 316
all 317
imp 258 281
+ 199 1
= 320 107
imp 321 89
all 322
imp 323 89
imp 324 278
imp 325 89
imp 319 326
imp 327 89
= 123 199
imp 329 89
all 330
imp 331 89
imp 332 242
= 320 17
imp 334 89
all 335
imp 336 89
imp 337 244
imp 338 89
imp 333 339
imp 340 89
imp 341 37
imp 328 342
all 343
all 344
all 345
all 346
* 172 199
s 348
= 7 349
imp 350 89
all 351
imp 352 89
v n5
* 1 349
+ 355 5
= 354 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 353 361
imp 362 89
imp 363 89
all 364
* 122 354
s 366
= 7 367
imp 368 89
all 369
imp 370 89
v n6
* 1 367
+ 373 5
= 372 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 371 379
imp 380 89
imp 381 89
all 382
imp 383 89
v n7
= 385 208
imp 386 89
all 387
imp 388 89
imp 389 89
imp 196 390
imp 391 89
imp 392 89
all 393
imp 394 89
all 395
hyp
spec 225 107 397
spec 396 17 398
spec 384 5 399
= 123 349
imp 401 89
all 402
imp 403 89
+ 355 17
= 354 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 404 410
imp 411 89
v n8
= 265 413
imp 414 89
all 415
imp 416 89
= 1 107
imp 417 418
+ 413 1
= 420 199
imp 421 89
all 422
imp 423 89
= 1 172
imp 424 425
imp 426 89
imp 419 427
imp 428 89
imp 429 89
all 430
v n9
= 123 432
imp 433 89
all 434
imp 435 89
imp 436 242
+ 432 1
= 438 17
imp 439 89
all 440
imp 441 89
imp 442 244
imp 443 89
imp 437 444
imp 445 89
imp 446 89
all 447
imp 448 89
spec 252 372 397
spec 449 17 450
* 264 354
s 452
= 254 453
imp 454 89
all 455
imp 456 89
* 1 453
+ 458 107
= 372 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 457 464
imp 465 89
v n13
* 122 467
s 468
= 7 469
imp 470 89
all 471
imp 472 89
v n14
* 1 469
+ 475 5
= 474 476
imp 477 89
all 478
imp 479 89
imp 480 89
imp 473 481
imp 482 89
imp 483 89
all 484
* 122 474
s 486
= 7 487
imp 488 89
all 489
imp 490 89
v n15
* 1 487
+ 493 5
= 492 494
imp 495 89
all 496
imp 497 89
imp 498 89
imp 491 499
imp 500 89
imp 501 89
all 502
imp 503 89
v n16
= 505 208
imp 506 89
all 507
imp 508 89
imp 509 89
imp 196 510
imp 511 89
imp 512 89
all 513
imp 514 89
all 515
v n11
v n12
spec 225 518 397
spec 516 517 519
spec 504 1 520
s 354
* 522 372
s 523
= 265 524
imp 525 89
all 526
imp 527 89
* 1 524
+ 529 199
= 385 530
imp 531 89
all 532
imp 533 89
imp 534 89
imp 528 535
imp 536 89
s 372
* 538 385
s 539
= 7 540
imp 541 89
all 542
imp 543 89
* 1 540
+ 545 5
= 413 546
imp 547 89
all 548
imp 549 89
imp 550 89
imp 544 551
imp 552 89
= 1 199
= 254 413
imp 555 89
all 556
imp 557 89
imp 558 281
= 420 107
imp 560 89
all 561
imp 562 89
imp 563 278
imp 564 89
imp 559 565
imp 566 89
+ 522 1
= 568 432
imp 569 89
all 570
imp 571 89
imp 572 554
= 438 354
imp 574 89
all 575
imp 576 89
= 1 264
imp 577 578
imp 579 89
imp 573 580
imp 581 89
= 265 432
imp 583 89
all 584
imp 585 89
imp 586 418
= 438 199
imp 588 89
all 589
imp 590 89
imp 591 425
imp 592 89
imp 587 593
imp 594 89
= 199 107
imp 595 596
imp 582 597
+ 538 1
v n10
= 599 600
imp 601 89
all 602
imp 603 89
= 1 354
imp 604 605
+ 600 1
= 607 372
imp 608 89
all 609
imp 610 89
= 1 522
imp 611 612
imp 613 89
imp 606 614
imp 615 89
= 123 600
imp 617 89
all 618
imp 619 89
imp 620 242
= 607 17
imp 622 89
all 623
imp 624 89
imp 625 244
imp 626 89
imp 621 627
imp 628 89
= 354 5
imp 629 630
imp 616 631
all 632
= 254 517
imp 634 89
all 635
imp 636 89
imp 637 281
+ 517 1
= 639 107
imp 640 89
all 641
imp 642 89
imp 643 278
imp 644 89
imp 638 645
imp 646 89
= 123 517
imp 648 89
all 649
imp 650 89
imp 651 242
= 639 17
imp 653 89
all 654
imp 655 89
imp 656 244
imp 657 89
imp 652 658
imp 659 89
imp 660 37
imp 647 661
all 662
all 663
spec 346 385 397
spec 664 107 665
spec 633 17 666
spec 598 1 667
= 5 199
imp 572 669
= 5 264
imp 577 671
imp 672 89
imp 670 673
imp 674 89
* 522 517
s 676
= 265 677
imp 678 89
all 679
imp 680 89
* 1 677
+ 682 199
= 518 683
imp 684 89
all 685
imp 686 89
imp 687 89
imp 681 688
imp 689 89
= 568 600
imp 691 89
all 692
imp 693 89
= 599 517
imp 695 89
all 696
imp 697 89
* 538 518
s 699
= 568 700
imp 701 89
all 702
imp 703 89
* 1 700
+ 705 354
= 467 706
imp 707 89
all 708
imp 709 89
imp 710 89
imp 704 711
imp 712 89
= 17 354
imp 604 714
= 17 522
imp 611 716
imp 717 89
imp 715 718
imp 719 89
* 172 474
s 721
= 7 722
imp 723 89
all 724
imp 725 89
* 1 722
+ 727 5
= 492 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
imp 735 582
imp 720 736
imp 713 737
imp 698 738
s 385
+ 740 1
= 741 518
imp 742 89
all 743
imp 744 89
* 740 467
s 746
= 599 747
imp 748 89
all 749
imp 750 89
* 1 747
+ 752 372
= 474 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 751 758
imp 759 89
= 741 517
imp 761 89
all 762
imp 763 89
= 5 372
imp 764 765
= 639 385
imp 767 89
all 768
imp 769 89
= 5 538
imp 770 771
imp 772 89
imp 766 773
imp 774 89
* 122 492
s 776
= 7 777
imp 778 89
all 779
imp 780 89
* 1 777
+ 782 5
= 505 783
imp 784 89
all 785
imp 786 89
imp 787 89
imp 781 788
imp 789 89
imp 790 616
imp 775 791
imp 760 792
imp 745 793
all 794
s 413
+ 796 1
= 797 467
imp 798 89
all 799
imp 800 89
* 796 474
s 802
= 254 803
imp 804 89
all 805
imp 806 89
* 1 803
+ 808 107
= 492 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 807 814
imp 815 89
= 797 518
imp 817 89
all 818
imp 819 89
= 5 385
imp 820 821
+ 518 1
= 823 413
imp 824 89
all 825
imp 826 89
= 5 740
imp 827 828
imp 829 89
imp 822 830
imp 831 89
* 122 505
s 833
= 7 834
imp 835 89
all 836
imp 837 89
v n17
* 1 834
+ 840 5
= 839 841
imp 842 89
all 843
imp 844 89
imp 845 89
imp 838 846
imp 847 89
imp 848 647
imp 832 849
imp 816 850
imp 801 851
all 852
all 853
= 265 474
imp 855 89
all 856
imp 857 89
* 264 492
s 859
= 254 860
imp 861 89
all 862
imp 863 89
* 1 860
+ 865 107
= 505 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 864 871
imp 872 89
= 265 467
imp 874 89
all 875
imp 876 89
= 5 107
imp 877 878
+ 467 1
= 880 199
imp 881 89
all 882
imp 883 89
= 5 172
imp 884 885
imp 886 89
imp 879 887
imp 888 89
* 122 839
s 890
= 7 891
imp 892 89
all 893
imp 894 89
v n18
* 1 891
+ 897 5
= 896 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 895 903
imp 904 89
= 254 518
imp 906 89
all 907
imp 908 89
imp 909 281
= 823 107
imp 911 89
all 912
imp 913 89
imp 914 278
imp 915 89
imp 910 916
imp 917 89
imp 905 918
imp 889 919
imp 873 920
imp 858 921
all 922
all 923
all 924
spec 925 199 397
spec 854 107 926
spec 795 5 927
spec 739 1 928
mp 694 929 397
mp 690 930 397
mp 675 931 397
mp 483 932 397
mp 429 668 933
= 254 524
imp 935 89
all 936
imp 937 89
+ 529 107
= 385 939
imp 940 89
all 941
imp 942 89
imp 943 89
imp 938 944
imp 945 89
= 265 540
imp 947 89
all 948
imp 949 89
+ 545 199
= 413 951
imp 952 89
all 953
imp 954 89
imp 955 89
imp 950 956
imp 957 89
imp 735 595
imp 720 959
imp 958 960
imp 698 961
* 740 413
s 963
= 568 964
imp 965 89
all 966
imp 967 89
* 1 964
+ 969 354
= 432 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 968 975
imp 976 89
imp 694 554
= 607 354
imp 979 89
all 980
imp 981 89
imp 982 578
imp 983 89
imp 978 984
imp 985 89
imp 790 986
imp 775 987
imp 977 988
imp 745 989
all 990
* 796 432
s 992
= 254 993
imp 994 89
all 995
imp 996 89
* 1 993
+ 998 107
= 600 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 997 1004
imp 1005 89
imp 1006 850
imp 801 1007
all 1008
all 1009
* 264 600
s 1011
= 254 1012
imp 1013 89
all 1014
imp 1015 89
* 1 1012
+ 1017 107
= 517 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1016 1023
imp 1024 89
imp 1025 920
imp 858 1026
all 1027
all 1028
all 1029
spec 1030 199 397
spec 1010 17 1031
spec 991 5 1032
spec 962 1 1033
mp 694 1034 397
mp 946 1035 397
mp 675 1036 397
mp 483 1037 397
mp 567 934 1038
refl 107
law 1040
subst 554 107 17 1039 1041
subst 553 17 107 1042 397
mp 537 397 1043
intro 1044
gen 1045
mp 485 521 1046
intro 1047
dne 1048
mp 466 397 1049
intro 1050
gen 1051
mp 431 451 1052
intro 1053
dne 1054
mp 412 397 1055
intro 1056
gen 1057
mp 365 400 1058
intro 1059
dne 1060
intro 1061
intro 1062
gen 1063
gen 1064
intro 1065
intro 1066
gen 1067
gen 1068
gen 1069
gen 1070
gen 1071
gen 1072
gen 1073
gen 1074
gen 1075
intro 1076
= 122 6
inj 17 5
law 1079
= 7 199
imp 1081 89
all 1082
imp 1083 89
imp 1084 299
imp 418 301
= 265 5
imp 1087 89
all 1088
imp 1089 89
imp 1090 307
imp 1091 89
imp 1086 1092
imp 1093 89
imp 1094 89
imp 1085 1095
imp 1096 89
= 122 147
imp 1084 1098
= 122 0
imp 418 1100
= 122 1
imp 1090 1102
imp 1103 89
imp 1101 1104
imp 1105 89
imp 1106 89
imp 1099 1107
imp 1108 89
= 123 354
imp 1110 89
all 1111
imp 1112 89
= 172 6
imp 1113 1114
= 172 0
imp 669 1116
= 568 17
imp 1118 89
all 1119
imp 1120 89
= 172 5
imp 1121 1122
imp 1123 89
imp 1117 1124
imp 1125 89
imp 1126 89
imp 1115 1127
imp 1128 89
imp 1113 244
imp 669 145
imp 1121 242
imp 1132 89
imp 1131 1133
imp 1134 89
imp 1135 89
imp 1130 1136
imp 1137 89
= 172 1
imp 1138 1139
imp 1129 1140
= 254 372
imp 1142 89
all 1143
imp 1144 89
imp 1145 259
imp 714 262
= 599 107
imp 1148 89
all 1149
imp 1150 89
imp 1151 270
imp 1152 89
imp 1147 1153
imp 1154 89
imp 1155 89
imp 1146 1156
imp 1157 89
imp 1145 278
imp 714 145
imp 1151 281
imp 1161 89
imp 1160 1162
imp 1163 89
imp 1164 89
imp 1159 1165
imp 1166 89
imp 1167 99
imp 1158 1168
all 1169
= 254 385
imp 1171 89
all 1172
imp 1173 89
imp 1174 259
= 17 372
imp 1176 262
= 741 107
imp 1178 89
all 1179
imp 1180 89
imp 1181 270
imp 1182 89
imp 1177 1183
imp 1184 89
imp 1185 89
imp 1175 1186
imp 1187 89
imp 1174 278
imp 1176 145
imp 1181 281
imp 1191 89
imp 1190 1192
imp 1193 89
imp 1194 89
imp 1189 1195
imp 1196 89
imp 1197 99
imp 1188 1198
all 1199
all 1200
spec 293 107 397
spec 1201 1 1202
spec 1170 122 1203
spec 1141 6 1204
= 265 354
imp 1206 89
all 1207
imp 1208 89
imp 1209 418
+ 354 1
= 1211 199
imp 1212 89
all 1213
imp 1214 89
imp 1215 425
imp 1216 89
imp 1210 1217
imp 1218 89
= 7 354
imp 1220 89
all 1221
imp 1222 89
= 172 147
imp 1223 1224
imp 554 1116
= 568 5
imp 1227 89
all 1228
imp 1229 89
imp 1230 1139
imp 1231 89
imp 1226 1232
imp 1233 89
imp 1234 89
imp 1225 1235
imp 1236 89
imp 1219 1237
= 123 372
imp 1239 89
all 1240
imp 1241 89
imp 1242 242
+ 372 1
= 1244 17
imp 1245 89
all 1246
imp 1247 89
imp 1248 244
imp 1249 89
imp 1243 1250
imp 1251 89
= 7 372
imp 1253 89
all 1254
imp 1255 89
imp 1256 299
imp 605 301
= 599 5
imp 1259 89
all 1260
imp 1261 89
imp 1262 307
imp 1263 89
imp 1258 1264
imp 1265 89
imp 1266 89
imp 1257 1267
imp 1268 89
imp 1252 1269
all 1270
spec 317 107 397
spec 1271 17 1272
spec 1238 1 1273
mp 328 1274 397
mp 1109 1205 1275
= 254 354
imp 1277 89
all 1278
imp 1279 89
imp 1280 281
= 1211 107
imp 1282 89
all 1283
imp 1284 89
imp 1285 278
imp 1286 89
imp 1281 1287
imp 1288 89
imp 1223 1098
imp 554 1100
imp 1230 1102
imp 1292 89
imp 1291 1293
imp 1294 89
imp 1295 89
imp 1290 1296
imp 1297 89
imp 1289 1298
spec 1271 5 1272
spec 1299 1 1300
mp 341 1301 397
mp 1097 1276 1302
mp 1078 1080 1303
intro 1304
intro 1305
gen 1306
gen 1307
gen 1308
gen 1309
mp 347 1077 1310
intro 1311
imp 241 89
= 254 122
imp 1314 89
all 1315
imp 1316 89
mp 245 397 397
intro 1318
intro 1319
mp 247 397 1320
intro 1321
dne 1322
mp 112 1323 397
refl 1
law 1325
subst 242 1 6 1324 1326
= 6 17
imp 1328 301
= 6 6
imp 1317 1330
imp 1331 89
imp 1329 1332
imp 1333 89
s 122
+ 1335 1
= 1336 107
imp 1337 89
all 1338
imp 1339 89
s 6
= 6 1341
imp 1340 1342
= 254 107
imp 1344 89
all 1345
imp 1346 89
spec 135 17 397
= 265 172
imp 1349 89
all 1350
imp 1351 89
imp 306 1090
imp 1352 1353
imp 103 1230
imp 1121 1355
all 1356
spec 120 122 397
spec 1357 6 1358
spec 1354 17 1359
mp 1317 1360 397
= 123 1335
imp 1362 89
all 1363
imp 1364 89
s 172
= 254 1366
imp 1367 89
all 1368
imp 1369 89
+ 1366 1
= 1371 5
imp 1372 89
all 1373
imp 1374 89
imp 1375 306
imp 1370 1376
= 265 17
imp 1378 89
all 1379
imp 1380 89
imp 103 1090
imp 1381 1382
all 1383
spec 120 6 397
spec 1384 1341 1385
spec 1377 17 1386
spec 97 6 397
mp 1365 1387 1388
mp 1340 1389 397
mp 241 1361 1390
mp 1347 1348 1391
intro 1392
dne 1393
intro 1394
mp 1343 397 1395
= 17 6
= 107 1
imp 1398 89
imp 1090 1399
spec 143 17 397
spec 1400 6 1401
mp 1317 1402 397
refl 6
law 1404
subst 278 6 17 397 1405
mp 1397 1403 1406
intro 1407
dne 1408
intro 1409
mp 1329 397 1410
intro 1405
mp 1331 1411 1412
intro 1413
mp 1334 1396 1414
intro 1415
subst 1109 6 1 1327 1416
intro 1417
= 320 5
imp 1419 89
all 1420
imp 1421 89
= 265 6
imp 1423 89
all 1424
imp 1425 89
imp 1422 1426
spec 129 17 397
spec 1427 5 1428
mp 112 1429 397
mp 1317 1418 1430
intro 1431
imp 306 89
= 8 107
imp 1434 89
all 1435
imp 1436 89
imp 1433 1437
spec 236 5 397
spec 1438 17 1439
mp 1313 1440 397
mp 112 1432 1441
mp 314 397 1442
intro 1443
mp 243 397 397
intro 1445
intro 1446
mp 247 397 1447
intro 1448
dne 1449
mp 241 1450 397
subst 242 1 5 1451 1326
imp 270 301
= 254 17
imp 1454 89
all 1455
imp 1456 89
= 6 5
imp 1457 1458
imp 1459 89
imp 1453 1460
imp 1461 89
imp 241 1330
mp 1463 397 1412
= 17 1
imp 1465 89
imp 306 1466
spec 143 5 397
spec 1467 17 1468
mp 241 1469 397
mp 270 1470 397
intro 1471
dne 1472
intro 1473
mp 1453 397 1474
= 123 17
imp 1476 89
all 1477
imp 1478 89
spec 135 5 397
imp 1422 306
imp 258 1481
spec 1384 17 1385
spec 1482 5 1483
mp 241 1484 397
= 108 172
imp 1486 89
all 1487
imp 1488 89
= 320 264
imp 1490 89
all 1491
imp 1492 89
imp 1090 1422
imp 1493 1494
= 1211 17
imp 1496 89
all 1497
imp 1498 89
= 1211 5
imp 1500 89
all 1501
imp 1502 89
imp 103 1503
imp 1499 1504
all 1505
spec 120 17 397
spec 1506 122 1507
spec 1495 5 1508
spec 97 17 397
mp 1489 1509 1510
mp 1457 1511 397
mp 112 1485 1512
mp 1479 1480 1513
intro 1514
dne 1515
intro 1516
mp 1459 1475 1517
intro 1518
mp 1462 1464 1519
intro 1520
subst 1109 5 1 1452 1521
mp 314 397 1522
intro 1523
mp 1313 1444 1524
intro 1525
dne 1526
intro 1527
gen 1528
gen 1529
gen 1530
mp 318 1312 1531
intro 1532
imp 258 89
imp 261 89
mp 269 397 397
subst 242 1 17 1536 1326
subst 1465 17 1 1537 1536
intro 1538
= 107 17
imp 1540 89
= 199 1
imp 1542 89
imp 1543 1230
imp 1503 1544
spec 164 107 397
spec 1545 17 1546
imp 1090 89
= 8 199
imp 1549 89
all 1550
imp 1551 89
imp 1548 1552
spec 236 17 397
spec 1553 107 1554
mp 1534 1555 397
mp 324 1547 1556
subst 554 107 17 397 1041
mp 261 397 1558
intro 1559
mp 1541 1557 1560
mp 269 1539 1561
mp 99 397 1562
intro 1563
mp 261 397 397
subst 242 1 0 1565 1326
subst 1465 0 1 1566 1565
mp 99 397 1567
intro 1568
mp 1535 1564 1569
intro 1570
dne 1571
mp 99 397 1572
intro 1573
mp 258 397 397
subst 242 1 122 1575 1326
subst 1465 122 1 1576 1575
mp 99 397 1577
intro 1578
mp 1534 1574 1579
intro 1580
dne 1581
intro 1582
mp 282 397 397
intro 1584
intro 1585
mp 284 397 1586
intro 1587
dne 1588
mp 282 1583 1589
intro 1590
mp 280 397 397
intro 1592
intro 1593
mp 284 397 1594
intro 1595
dne 1596
mp 280 1591 1597
intro 1598
mp 285 397 397
intro 1600
intro 1601
mp 287 397 1602
intro 1603
dne 1604
mp 285 1599 1605
intro 1606
mp 279 397 397
intro 1608
intro 1609
mp 287 397 1610
intro 1611
dne 1612
mp 279 1607 1613
intro 1614
mp 288 1615 397
intro 1616
mp 271 397 397
intro 1618
intro 1619
mp 273 397 1620
intro 1621
dne 1622
mp 271 1617 1623
intro 1624
mp 263 397 397
intro 1626
intro 1627
mp 273 397 1628
intro 1629
dne 1630
mp 263 1625 1631
intro 1632
mp 274 397 397
intro 1634
intro 1635
mp 276 397 1636
intro 1637
dne 1638
mp 274 1633 1639
intro 1640
mp 260 397 397
intro 1642
intro 1643
mp 276 397 1644
intro 1645
dne 1646
mp 260 1641 1647
intro 1648
mp 277 1649 397
intro 1650
intro 1651
gen 1652
gen 1653
gen 1654
gen 1655
mp 294 1533 1656
intro 1657
imp 230 89
= 147 1
imp 230 1660
= 147 147
imp 103 1662
imp 1663 89
imp 1661 1664
imp 1665 89
spec 249 147 397
spec 135 1 397
imp 116 140
imp 241 1669
imp 103 306
imp 1457 1671
all 1672
spec 120 147 397
spec 1673 5 1674
spec 1670 1 1675
mp 230 1676 397
mp 103 1677 397
mp 134 1668 1678
intro 1679
dne 1680
intro 1681
mp 1661 397 1682
refl 147
law 1684
intro 1685
mp 1663 1683 1686
intro 1687
mp 1666 1667 1688
intro 1689
intro 1690
spec 236 1 397
spec 235 5 1692
mp 1659 1693 397
mp 103 1691 1694
mp 251 397 1695
intro 1696
= 1 1
imp 230 1698
= 1 147
imp 103 1700
imp 1701 89
imp 1699 1702
imp 1703 89
spec 249 1 397
intro 1326
mp 1699 397 1706
mp 1701 1707 1682
intro 1708
mp 1704 1705 1709
intro 1710
mp 251 397 1711
intro 1712
mp 1659 1697 1713
intro 1714
dne 1715
gen 1716
gen 1717
mp 253 1658 1718
intro 1719
imp 158 89
spec 232 1 397
spec 231 5 1722
mp 1721 1723 397
mp 140 397 1724
intro 1725
dne 1726
intro 1727
gen 1728
gen 1729
mp 237 1720 1730
intro 1731
imp 242 89
spec 164 1 397
spec 163 5 1734
imp 116 89
imp 1736 1437
spec 160 5 397
spec 1737 1 1738
mp 154 1739 397
mp 158 1735 1740
imp 1465 116
spec 105 5 397
spec 1742 1 1743
subst 242 1 5 397 1326
mp 99 1744 1745
mp 103 397 1746
intro 1747
mp 1733 1741 1748
intro 1749
gen 1750
gen 1751
mp 233 1732 1752
intro 1753
imp 206 89
all 1755
* 349 1
+ 1757 5
= 1758 17
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 353 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
* 147 5
spec 189 1769 397
spec 1768 17 1770
imp 365 89
spec 364 1 397
= 1758 354
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 353 1778
imp 1779 89
imp 1780 363
* 367 1
+ 1782 5
= 1783 372
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 371 1788
imp 1789 89
imp 1790 381
all 1791
= 198 385
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 196 1797
imp 1798 89
imp 1799 392
all 1800
all 1801
spec 219 107 397
spec 1802 17 1803
spec 1792 5 1804
spec 1781 1 1805
mp 206 1806 397
mp 215 1773 1807
intro 1808
mp 1772 397 1809
intro 1810
gen 1811
mp 1756 1771 1812
intro 1813
dne 1814
gen 1815
gen 1816
gen 1817
mp 226 1754 1818
intro 1819
mp 196 397 397
intro 1821
intro 1822
mp 205 397 1823
intro 1824
dne 1825
mp 196 397 1826
mp 203 397 397
intro 1828
intro 1829
mp 205 397 1830
intro 1831
dne 1832
spec 407 1 397
= 354 1
* 349 5
+ 1836 17
= 1837 42
= 1757 355
spec 66 192 397
spec 1839 1 1840
refl 198
law 1842
subst 1838 197 207 1841 1843
= 1 1837
subst 1845 198 199 397 1843
subst 1835 198 208 1844 1846
mp 209 1834 1847
intro 1848
mp 409 397 1849
intro 1850
gen 1851
mp 202 1833 1852
intro 1853
dne 1854
mp 212 1827 1855
intro 1856
intro 1857
gen 1858
gen 1859
gen 1860
gen 1861
mp 220 1820 1862
intro 1863
= 178 122
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 176 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 188 1874
all 1875
= 7 122
imp 1877 89
all 1878
imp 1879 89
* 122 1
+ 1881 5
= 1882 0
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1880 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
ind 188
+ 58 0
= 1894 0
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 170 1899
imp 1900 89
spec 1890 0 397
spec 170 1 397
mp 170 397 1903
* 147 0
+ 1905 0
= 1906 0
spec 1896 0 397
* 6 0
+ 1909 0
= 1910 1
mul0 147
law 1912
add0 1905
law 1914
subst 1911 1905 0 1913 1915
mp 1907 1908 1916
intro 1917
mp 1898 1904 1918
intro 1919
mp 1901 1902 1920
intro 1921
mp 1892 1893 1922
= 7 264
imp 1924 89
all 1925
imp 1926 89
* 264 1
+ 1928 5
= 1929 172
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
mp 182 397 397
intro 1940
intro 1941
mp 184 397 1942
intro 1943
dne 1944
= 7 522
imp 1946 89
all 1947
imp 1948 89
* 522 1
+ 1950 5
= 1951 264
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1949 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
= 6 172
imp 1962 89
= 1336 264
imp 1964 89
all 1965
imp 1966 89
+ 1928 122
= 1968 172
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1967 1973
imp 1974 89
spec 1959 6 397
= 123 264
imp 1977 89
all 1978
imp 1979 89
imp 1102 89
imp 1981 1375
imp 306 1982
spec 164 6 397
spec 1983 172 1984
mp 1980 1985 397
mp 1963 1986 397
mp 1967 397 1987
+ 177 6
= 1989 122
spec 1970 1 397
* 264 5
+ 1992 122
= 1993 1
s 178
+ 1992 17
s 1996
= 1997 147
refl 1995
law 1999
subst 1998 178 17 397 2000
addS 177 5
law 2002
subst 1994 1995 122 2001 2003
mp 1990 1991 2004
intro 2005
mp 1972 1988 2006
intro 2007
mp 1975 1976 2008
intro 2009
mp 1961 397 2010
intro 2011
= 166 264
imp 2013 89
all 2014
imp 2015 89
+ 1928 0
= 2017 172
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 2016 2022
imp 2023 89
spec 1959 0 397
spec 170 107 397
mp 2016 397 2026
* 172 147
+ 2028 0
= 2029 122
spec 2019 147 397
* 264 6
+ 2032 0
= 2033 1
+ 177 172
+ 1992 264
= 2036 1
+ 64 1
+ 64 122
= 2038 2039
subst 278 6 172 397 1405
refl 172
law 2042
subst 578 172 6 2041 2043
+ 58 6
refl 2045
law 2046
subst 2040 6 172 2044 2047
subst 2037 1989 122 2004 2048
mulS 172 1
law 2050
add0 2028
law 2052
subst 2034 2028 2035 2051 2053
subst 2034 2035 122 2049 2054
mp 2030 2031 2055
intro 2056
mp 2021 2027 2057
intro 2058
mp 2024 2025 2059
intro 2060
mp 1961 397 2061
intro 2062
mp 1963 2012 2063
intro 2064
dne 2065
mp 1961 397 2066
intro 2067
gen 2068
mp 181 1945 2069
intro 2070
dne 2071
intro 2072
mp 176 397 397
intro 2074
intro 2075
mp 184 397 2076
intro 2077
dne 2078
mp 176 2073 2079
mp 1939 397 2080
intro 2081
gen 2082
mp 187 397 2083
intro 2084
dne 2085
intro 2086
gen 2087
mp 1876 1923 2088
gen 2089
mp 190 1864 2090
intro 2091
imp 92 170
spec 129 0 397
spec 2093 1 2094
spec 92 1 397
mp 92 2095 2096
gen 2097
mp 171 2092 2098
intro 2099
spec 152 1 397
mp 146 2101 397
spec 267 1 397
+ 264 5
= 2104 1
+ 107 5
+ 199 17
= 1 2107
refl 2106
law 2109
subst 2108 2106 17 397 2110
refl 17
law 2112
subst 418 17 2106 2111 2113
= 2104 320
refl 5
law 2116
subst 281 5 147 397 2117
+ 1 107
+ 51 2119
+ 107 147
+ 199 6
= 1 2122
= 2122 1
+ 107 166
+ 51 5
+ 199 2126
= 2127 1
+ 51 108
+ 199 5
+ 51 2130
= 2131 166
+ 1 199
= 320 2133
spec 15 107 397
spec 2134 1 2135
refl 2129
law 2137
subst 2132 108 2119 2136 2138
+ 199 166
+ 51 320
= 2140 2141
+ 354 8
+ 5 1211
= 2143 2144
all 2145
spec 34 107 397
spec 2146 51 2147
spec 2142 1 2148
subst 2128 2129 2120 2139 2149
= 2122 320
+ 1 51
spec 15 1 397
spec 14 51 2153
+ 5 51
= 1 2155
= 2155 1
+ 1 0
s 2158
+ 5 0
s 2160
= 2161 147
add0 1
law 2163
refl 2159
law 2165
subst 2162 2158 1 2164 2166
addS 1 0
law 2168
subst 2157 2159 147 2167 2169
refl 2152
law 2171
subst 2156 2152 147 2170 2172
subst 307 2152 166 2154 2173
refl 2121
law 2175
subst 2151 147 166 2174 2176
subst 2124 2125 2120 2150 2177
subst 2123 2121 2120 2178 2176
+ 51 107
+ 2180 1
+ 51 199
+ 2182 5
= 2183 1
+ 2182 1
= 2185 2141
+ 2126 1
+ 51 8
= 2187 2188
all 2189
spec 23 51 397
spec 2190 107 2191
spec 2186 1 2192
subst 2184 2129 2120 2139 2193
= 2104 13
= 264 1
+ 107 51
spec 2134 51 2135
+ 199 51
= 1 2199
= 2199 1
+ 107 0
s 2202
+ 199 0
s 2204
= 2205 147
add0 107
law 2207
refl 2203
law 2209
subst 2206 2202 107 2208 2210
addS 107 0
law 2212
subst 2201 2203 172 2211 2213
refl 2197
law 2215
subst 2200 2197 172 2214 2216
subst 2196 2197 2180 2198 2217
refl 254
law 2219
subst 2195 172 2180 2218 2220
subst 2105 2181 2120 2194 2221
subst 2105 2120 2121 2179 2222
subst 2115 147 5 2118 2223
subst 2105 2106 17 2114 2224
mp 1454 2103 2225
intro 2226
mp 269 397 2227
intro 2228
gen 2229
mp 150 2102 2230
intro 2231
dne 2232
mp 1457 397 2233
intro 2234
= 107 108
subst 242 1 0 397 1326
= 1 2202
+ 17 0
add0 17
law 2240
refl 2239
law 2242
subst 2238 2239 17 2241 2243
subst 2236 0 1 2237 2244
subst 1398 25 5 397 2245
mp 37 397 2246
intro 2247
dne 2248
mp 1457 397 2249
intro 2250
mp 146 2235 2251
intro 2252
dne 2253
mp 1457 397 2254
intro 2255
gen 2256
mp 102 397 2257
intro 2258
dne 2259
intro 2260
intro 2261
gen 2262
gen 2263
mp 165 2100 2264
intro 2265
= 8 122
imp 2267 89
all 2268
imp 2269 89
imp 234 2270
all 2271
imp 160 2272
all 2273
imp 92 89
= 8 0
imp 2276 89
all 2277
imp 2278 89
imp 2275 2279
all 2280
ind 160
mp 92 397 2096
intro 2283
dne 2284
intro 2285
gen 2286
mp 2281 2282 2287
= 25 172
imp 2289 89
all 2290
imp 2291 89
= 8 264
imp 2293 89
all 2294
imp 2295 89
spec 129 1 397
spec 128 17 2297
imp 1422 89
imp 2299 1552
spec 2300 1 397
spec 1427 1 1428
mp 116 2302 397
subst 1090 147 5 2118 2303
mp 1457 397 2304
intro 2305
mp 1736 2301 2306
mp 1437 2298 2307
subst 2296 147 5 2118 2308
mp 2292 397 2309
intro 2310
gen 2311
mp 150 2102 2312
intro 2313
dne 2314
mp 2270 397 2315
intro 2316
= 8 172
imp 2318 89
all 2319
imp 2320 89
spec 92 6 397
subst 2321 0 1 2237 2322
mp 2270 397 2323
intro 2324
mp 146 2317 2325
intro 2326
dne 2327
intro 2328
gen 2329
intro 2330
gen 2331
mp 2274 2288 2332
mp 161 2266 2333
intro 2334
= 147 0
imp 2336 89
imp 299 89
all 2338
imp 2339 89
imp 2337 2340
imp 152 2341
all 2342
= 0 0
imp 2344 89
= 0 147
imp 2346 89
all 2347
imp 2348 89
imp 2345 2349
ind 152
refl 0
law 2352
mp 2344 397 2353
intro 2354
dne 2355
intro 2356
mp 2350 2351 2357
spec 2338 1 397
mp 1662 2359 1685
intro 2360
intro 2361
intro 2362
gen 2363
mp 2343 2358 2364
mp 153 2335 2365
intro 2366
spec 1384 1 1385
spec 1672 5 2368
mp 140 2369 397
spec 105 1 397
spec 104 5 2371
subst 281 5 1 397 2117
mp 242 2372 2373
mp 158 2370 2374
mp 1479 1480 2375
intro 2376
intro 2377
gen 2378
gen 2379
mp 144 2367 2380
intro 2381
nz 1
law 2383
+ 5 147
= 2385 2160
+ 1 6
= 2387 2158
imp 2388 301
+ 1 122
= 2390 13
= 122 5
imp 2391 2392
all 2393
spec 46 147 397
spec 2394 0 2395
spec 2389 5 2396
+ 17 6
= 2398 1
+ 122 5
= 2400 1
= 1 2239
add0 5
law 2403
refl 2160
law 2405
subst 2402 2160 5 2404 2406
subst 2401 5 2160 2407 397
+ 51 13
= 1 2400
+ 51 17
+ 2411 5
= 2412 1
+ 51 18
= 2414 166
= 25 42
spec 15 5 397
spec 2416 1 2417
refl 2188
law 2419
subst 2415 8 13 2418 2420
+ 2411 1
+ 51 25
= 2422 2423
spec 2190 5 2191
spec 2424 1 2425
subst 2413 2188 2409 2421 2426
= 2400 13
spec 2416 51 2417
+ 17 51
= 1 2430
= 2430 1
s 2239
= 2433 147
refl 2161
law 2435
subst 2434 2160 5 2404 2436
addS 5 0
law 2438
subst 2432 2161 6 2437 2439
refl 2155
law 2441
subst 2431 2155 6 2440 2442
subst 1102 2155 2126 2429 2443
refl 7
law 2445
subst 2428 6 2126 2444 2446
subst 2401 2187 2409 2427 2447
subst 2410 7 2409 2448 2446
+ 5 166
+ 17 2126
= 2451 1
+ 17 166
= 2453 2423
+ 107 8
+ 5 108
= 2455 2456
all 2457
spec 34 5 397
spec 2458 51 2459
spec 2454 1 2460
subst 2452 2188 2409 2421 2461
= 2398 25
refl 2385
law 2464
subst 2463 147 166 2174 2465
subst 2399 2450 2409 2462 2466
subst 2399 2409 7 2449 2467
subst 2399 7 2160 2408 2468
mp 2386 2397 2469
mp 2336 2384 2470
mp 89 397 2471
intro 2472
gen 2473
mp 133 397 2474
intro 2475
dne 2476
intro 2477
gen 2478
mp 136 2382 2479
intro 2480
spec 1315 1 397
+ 172 5
= 2483 147
= 1 2106
refl 25
law 2486
subst 2485 25 5 397 2487
subst 281 5 25 2488 2117
= 2483 1
+ 51 42
s 25
s 2106
= 1 2493
= 2493 1
+ 42 51
+ 5 107
+ 2497 51
= 2498 1
+ 1 2411
= 2450 2188
spec 34 1 397
spec 33 51 2502
spec 2501 17 2503
+ 1 2430
+ 5 2197
= 2506 8
= 108 2119
spec 15 17 397
spec 2508 51 2509
refl 2505
law 2511
subst 2507 2430 2411 2510 2512
+ 2497 1
= 2514 2456
spec 23 1 397
spec 22 17 2516
spec 2515 51 2517
subst 2499 2505 2500 2513 2518
subst 2499 2500 2491 2504 2519
s 42
= 1 2498
+ 42 0
s 2523
+ 2497 0
s 2525
= 2526 147
add0 42
law 2528
refl 2524
law 2530
subst 2527 2523 42 2529 2531
addS 42 0
law 2533
subst 2499 2524 2521 2532 2534
refl 2496
law 2536
subst 2522 2496 2521 2535 2537
= 2493 147
spec 2508 1 2509
refl 2492
law 2541
subst 2539 25 42 2540 2542
subst 2495 2521 2496 2538 2543
subst 2495 2496 2491 2520 2544
subst 2494 2492 2491 2545 2542
+ 2180 5
= 2547 1
+ 51 2106
= 2549 166
refl 2423
law 2551
subst 2550 25 42 2540 2552
= 2181 2129
spec 2190 17 2191
spec 2554 1 2555
subst 2548 2423 2491 2553 2556
= 2483 13
= 1 2197
= 2197 1
= 2203 147
refl 2433
law 2562
subst 2561 2239 17 2241 2563
addS 17 0
law 2565
subst 2560 2433 122 2564 2566
refl 2430
law 2568
subst 2559 2430 122 2567 2569
subst 1139 2430 2411 2510 2570
refl 123
law 2572
subst 2558 122 2411 2571 2573
subst 2490 2422 2491 2557 2574
subst 2490 2491 2492 2546 2575
subst 2484 25 5 2489 2576
mp 124 2482 2577
intro 2578
mp 1317 397 2579
intro 2580
gen 2581
mp 102 397 2582
intro 2583
dne 2584
intro 2585
gen 2586
gen 2587
mp 130 2481 2588
intro 2589
+ 199 8
= 2591 17
spec 1283 8 397
+ 354 18
= 2594 1
= 1 2130
refl 108
law 2597
subst 2596 108 17 397 2598
subst 418 17 108 2599 2113
= 2594 13
+ 354 17
= 1 2602
refl 2130
law 2604
subst 2603 2130 107 397 2605
subst 554 107 2130 2606 1041
+ 5 199
+ 1 2608
+ 2130 1
+ 2602 5
= 1 2611
= 2611 1
+ 2608 1
+ 17 354
+ 2615 5
= 2616 1
+ 5 2133
spec 2458 1 2459
spec 32 199 2619
+ 5 320
+ 354 5
+ 17 2622
= 2623 25
+ 1 354
= 1211 2625
spec 15 199 397
spec 2626 1 2627
refl 2621
law 2629
subst 2624 320 2133 2628 2630
+ 2615 1
+ 17 1211
= 2632 2633
+ 2106 1
= 2635 2455
all 2636
spec 23 5 397
spec 2637 199 2638
spec 2634 1 2639
subst 2617 2621 2618 2631 2640
subst 2617 2618 2609 2620 2641
= 2611 13
spec 2626 5 2627
refl 2610
law 2645
subst 2643 2130 2608 2644 2646
subst 2613 2614 2609 2642 2647
subst 2612 2610 2609 2648 2646
+ 199 13
+ 5 17
+ 354 2651
= 2652 1
+ 1 2130
+ 5 2602
= 2655 8
refl 2654
law 2657
subst 2656 2130 2608 2644 2658
+ 372 8
+ 5 1244
= 2660 2661
all 2662
spec 34 199 397
spec 2663 1 2664
spec 2145 5 2665
subst 2653 2654 2609 2659 2666
= 2594 1211
refl 2591
law 2669
subst 2668 8 13 2418 2670
subst 2595 2650 2609 2667 2671
subst 2595 2609 2610 2649 2672
subst 2601 2130 107 2607 2673
subst 2595 108 17 2600 2674
mp 2592 2593 2675
intro 2676
mp 1285 397 2677
intro 2678
gen 2679
mp 111 397 2680
intro 2681
dne 2682
mp 337 397 2683
intro 2684
gen 2685
mp 111 397 2686
intro 2687
dne 2688
intro 2689
intro 2690
gen 2691
gen 2692
gen 2693
mp 121 2590 2694
intro 2695
= 2160 1
spec 101 0 397
= 2239 1
subst 2699 5 1 397 2404
mp 2697 2698 2700
intro 2701
intro 2702
gen 2703
gen 2704
mp 106 2696 2705
intro 2706
= 2152 147
spec 95 51 397
subst 244 147 166 2174 1685
subst 2157 166 147 2710 2154
mp 2708 2709 2711
intro 2712
gen 2713
mp 98 2707 2714
intro 2715
spec 90 1 397
spec 3 1 397
mp 3 2717 2718
intro 2719
gen 2720
mp 93 2716 2721
intro 2722
* 69 147
* 5 147
* 17 2725
= 2724 2726
imp 84 2727
all 2728
* 59 0
* 1 0
* 5 2731
= 2730 2732
ind 84
* 69 0
= 2735 1
= 0 1
* 5 0
* 17 0
= 2739 70
= 1 2738
mul0 1
law 2742
refl 2731
law 2744
subst 2741 2731 0 2743 2745
refl 2738
law 2747
subst 2740 0 2731 2746 2748
= 1 2739
mul0 5
law 2751
subst 2750 2738 0 2752 2748
subst 2737 2738 2732 2749 2753
mul0 59
law 2755
subst 2736 0 2732 2754 2756
mp 2733 2734 2757
* 107 17
* 2759 6
= 2760 1
+ 82 69
* 2759 5
+ 2763 2759
= 2764 1
+ 83 69
* 107 69
+ 2767 2759
= 2768 1
+ 59 5
* 17 2770
+ 69 17
* 107 2772
* 107 1
= 2773 2774
* 17 6
= 1 2776
mulS 5 1
law 2778
refl 2725
law 2780
subst 2777 2725 2770 2779 2781
refl 2771
law 2783
subst 2775 2770 2725 2782 2784
= 1 2773
+ 69 1
* 107 2787
+ 2767 2774
= 2788 2789
* 199 8
* 199 5
* 199 1
+ 2792 2793
= 2791 2794
all 2795
spec 74 17 397
spec 2796 59 2797
spec 2790 5 2798
subst 2786 2771 2766 2799 2784
subst 2769 2771 2726 2785 2800
+ 1 2759
= 2764 2802
refl 2762
law 2804
subst 2803 82 83 397 2805
subst 2765 2766 2726 2801 2806
mulS 69 1
law 2808
subst 2761 2762 2726 2807 2809
intro 2810
gen 2811
mp 2729 2758 2812
gen 2813
gen 2814
mp 87 2723 2815
intro 2816
+ 107 17
* 2818 5
= 2819 1
* 1 18
* 5 2818
= 2822 1
* 1 17
+ 2824 64
* 5 107
* 5 17
+ 2826 2827
= 2828 1
+ 70 64
* 107 5
+ 2831 2827
+ 2831 1
= 2832 2833
spec 66 1 397
spec 65 5 2835
refl 2830
law 2837
subst 2834 64 59 2836 2838
+ 1 2827
= 2828 2840
spec 65 17 2835
refl 2825
law 2843
subst 2841 2824 70 2842 2844
subst 2829 2830 77 2839 2845
* 5 108
+ 2826 59
= 2847 2848
spec 74 1 397
spec 73 17 2850
spec 2849 5 2851
subst 2823 2825 77 2846 2852
* 2818 1
* 1 2818
= 2854 2855
spec 66 18 397
spec 2856 1 2857
subst 2820 2821 77 2853 2858
gen 2859
gen 2860
gen 2861
mp 81 2817 2862
intro 2863
* 17 2385
* 17 147
+ 69 2866
= 2865 2867
imp 72 2868
all 2869
* 5 2158
+ 59 2738
= 2871 2872
ind 72
* 17 2160
= 2875 1
= 69 1
+ 59 0
+ 69 0
= 2879 2787
refl 2878
law 2881
subst 2880 0 2738 2753 2882
= 1 2879
add0 59
law 2885
subst 2884 2878 59 2886 2882
subst 2877 2878 2872 2883 2887
= 2875 70
refl 2871
law 2890
subst 2889 2158 1 2164 2891
subst 2876 59 2872 2888 2892
mp 2873 2874 2893
* 107 2398
= 2895 1
* 17 9
s 18
* 107 2898
= 2899 1
+ 68 17
* 107 18
+ 2902 107
= 2903 1
+ 71 17
+ 2759 2831
+ 2906 107
= 2907 1
+ 70 17
+ 69 2909
+ 2831 107
+ 2759 2911
+ 2759 1
= 2912 2913
* 107 6
= 1 2915
mulS 17 1
law 2917
refl 2866
law 2919
subst 2916 2866 2909 2918 2920
refl 2910
law 2922
subst 2914 2909 2866 2921 2923
+ 2906 1
+ 2759 2833
= 2925 2926
* 199 107
+ 2928 5
+ 2929 1
+ 2928 8
= 2930 2931
all 2932
spec 23 69 397
spec 2933 70 2934
spec 2927 17 2935
subst 2908 2910 2867 2924 2936
= 2903 2119
refl 2901
law 2939
subst 2938 68 71 397 2940
subst 2904 2905 2867 2937 2941
mulS 17 8
law 2943
subst 2900 2901 2867 2942 2944
= 2895 2774
addS 5 1
law 2947
refl 2865
law 2949
subst 2946 2385 9 2948 2950
subst 2896 2897 2867 2945 2951
intro 2952
gen 2953
mp 2870 2894 2954
gen 2955
gen 2956
mp 75 2864 2957
intro 2958
= 2725 1769
imp 65 2960
all 2961
= 2731 48
ind 65
= 2738 1
* 0 5
= 1 2966
spec 49 1 397
refl 48
law 2969
subst 2967 48 0 2968 2970
subst 2965 0 48 2971 2743
mp 2963 2964 2972
= 2776 1
= 2772 1
+ 64 5
* 6 17
= 1 2977
spec 62 1 397
spec 61 5 2979
refl 1769
law 2981
subst 2978 1769 2976 2980 2982
= 2772 42
refl 2770
law 2985
subst 2984 59 64 397 2986
subst 2975 2976 1769 2983 2987
subst 2974 2770 1769 2988 2779
intro 2989
gen 2990
mp 2962 2973 2991
gen 2992
mp 67 2959 2993
intro 2994
* 6 147
+ 2725 147
= 2996 2997
imp 61 2998
all 2999
+ 2731 0
= 1905 3001
ind 61
= 1909 1
+ 2738 0
= 1 3005
add0 2731
law 3007
refl 3001
law 3009
subst 3006 3001 2731 3008 3010
subst 2737 2731 3001 3011 2746
subst 3004 0 3001 3012 1913
mp 3002 3003 3013
* 122 6
= 3015 1
* 122 5
+ 3017 122
= 3018 1
+ 60 6
+ 69 5
+ 3021 122
= 3022 1
+ 60 5
s 3024
+ 3021 17
s 3026
= 3027 1
+ 2770 1
s 3029
+ 2772 5
s 3031
= 3032 1
+ 2770 147
+ 2772 6
= 3035 2387
refl 3034
law 3037
subst 3036 2770 2725 2782 3038
= 1 3035
addS 2770 1
law 3041
subst 3040 3034 3030 3042 3038
subst 3033 3034 2997 3039 3043
= 3027 147
+ 3021 1
+ 2787 5
= 3046 3047
+ 2759 5
+ 3049 1
+ 2913 5
= 3050 3051
all 3052
spec 29 59 397
spec 3053 1 3054
spec 3048 5 3055
refl 3025
law 3057
subst 3045 3024 3029 3056 3058
subst 3028 3030 2997 3044 3059
addS 60 5
law 3061
subst 3023 3025 2997 3060 3062
= 3018 2390
subst 3064 58 60 397 2047
subst 3019 3020 2997 3063 3065
mulS 6 1
law 3067
subst 3016 2045 2997 3066 3068
intro 3069
gen 3070
mp 3000 3014 3071
gen 3072
mp 63 2995 3073
intro 3074
* 51 147
= 3076 147
imp 56 3077
all 3078
* 51 0
= 3080 0
ind 56
mul0 51
law 3083
mp 3081 3082 3084
* 51 6
= 3086 1
+ 55 51
* 51 5
+ 3089 51
= 3090 1
+ 55 0
s 3092
+ 3089 0
s 3094
= 3095 1
s 55
s 3089
= 3098 147
refl 3097
law 3100
subst 3099 55 1 397 3101
= 3095 147
add0 55
law 3104
refl 3093
law 3106
subst 3103 3092 55 3105 3107
subst 3096 3097 147 3102 3108
addS 55 0
law 3110
subst 3091 3093 147 3109 3111
mulS 51 1
law 3113
subst 3087 3088 147 3112 3114
intro 3115
gen 3116
mp 3079 3085 3117
mp 57 3075 3118
intro 3119
* 5 51
= 3121 1
+ 2731 1
+ 2738 5
= 3124 1
= 3124 13
refl 3123
law 3127
subst 3126 2731 0 2743 3128
subst 3125 2 1 2718 3129
mulS 1 0
law 3131
subst 3122 3123 1 3130 3132
gen 3133
mp 54 3120 3134
intro 3135
* 0 147
= 3137 0
imp 49 3138
all 3139
* 0 0
= 3141 0
ind 49
mul0 0
law 3144
mp 3142 3143 3145
* 0 6
= 3147 1
+ 48 0
+ 2966 0
= 3150 1
add0 48
law 3152
subst 3151 48 0 397 3153
mulS 0 1
law 3155
subst 3148 3149 0 3154 3156
intro 3157
gen 3158
mp 3140 3146 3159
mp 50 3136 3160
intro 3161
= 108 25
imp 3163 1540
= 320 8
= 199 5
imp 3165 3166
all 3167
spec 40 17 397
spec 3168 5 3169
spec 3164 1 3170
= 2106 1
= 2497 1
spec 14 5 2153
subst 3173 13 8 3174 397
subst 3172 42 8 3175 2540
mp 36 3171 3176
intro 3177
gen 3178
gen 3179
gen 3180
mp 47 3162 3181
intro 3182
+ 17 147
= 3184 2385
imp 3185 37
imp 38 3186
all 3187
= 2160 2158
imp 3189 99
ind 38
subst 2699 2158 1 2164 397
subst 1465 2160 1 3192 2407
intro 3193
mp 3190 3191 3194
= 2492 9
inj 25 8
law 3197
+ 107 6
= 3199 1
subst 3200 2385 9 2948 397
= 1 3199
addS 17 1
law 3203
refl 3184
law 3205
subst 3202 3184 2492 3204 3206
subst 2495 3184 9 3201 3207
mp 3196 3198 3208
mp 36 397 3209
intro 3210
intro 3211
gen 3212
mp 3188 3195 3213
gen 3214
gen 3215
mp 41 3183 3216
intro 3217
+ 107 18
= 3219 1
+ 2818 5
= 3221 1
+ 2651 1
+ 17 107
+ 3224 1
+ 17 108
= 3225 3226
spec 2637 17 2638
spec 3227 1 3228
= 3221 13
spec 2508 5 2509
refl 19
law 3232
subst 3230 18 2651 3231 3233
subst 3222 3223 31 3229 3234
= 1 3221
+ 2818 1
+ 107 25
= 3237 3238
= 2610 2591
all 3240
spec 23 17 397
spec 3241 5 3242
spec 3239 1 3243
subst 3236 19 20 3244 3233
subst 3220 19 31 3235 3245
gen 3246
gen 3247
gen 3248
mp 35 3218 3249
intro 3250
+ 17 13
+ 2106 17
= 1 3253
spec 3241 1 3242
spec 2636 5 3255
refl 26
law 3257
subst 3254 26 3252 3256 3258
= 3219 108
refl 20
law 3261
subst 3260 8 13 2418 3262
subst 3220 3252 26 3259 3263
subst 3222 20 26 3264 3244
gen 3265
gen 3266
gen 3267
mp 30 3251 3268
intro 3269
+ 18 147
+ 17 2385
= 3271 3272
imp 21 3273
all 3274
+ 8 0
+ 5 2158
= 3276 3277
ind 21
+ 18 0
= 3280 1
= 18 25
= 1 2160
refl 2158
law 3284
subst 3283 2158 1 2164 3285
refl 8
law 3287
subst 3282 1 2158 3286 3288
add0 8
law 3290
subst 3281 8 3277 3289 3291
mp 3278 3279 3292
+ 2818 6
= 3294 1
s 19
s 3221
= 3297 1
s 20
s 3219
= 3300 1
+ 17 9
+ 107 2898
= 3303 108
= 1 2398
subst 3305 2385 9 2948 2465
refl 3302
law 3307
subst 3304 9 2385 3306 3308
= 1 3303
addS 17 8
law 3311
subst 3310 3302 3299 3312 3308
subst 3301 3302 3272 3309 3313
= 3297 147
refl 3296
law 3316
subst 3315 19 20 397 3317
subst 3298 3299 3272 3314 3318
addS 18 1
law 3320
subst 3295 3296 3272 3319 3321
intro 3322
gen 3323
mp 3275 3293 3324
gen 3325
gen 3326
mp 24 3270 3327
intro 3328
+ 147 5
= 2385 3330
imp 14 3331
all 3332
= 2158 2
ind 14
+ 0 5
= 1 3336
refl 2
law 3338
subst 3337 2 1 2718 3339
subst 2697 1 2 3340 2164
mp 3334 3335 3341
= 2898 1
s 13
+ 6 17
= 1 3345
spec 11 1 397
spec 10 5 3347
refl 3330
law 3349
subst 3346 3330 3344 3348 3350
= 2898 147
refl 9
law 3353
subst 3352 8 13 397 3354
subst 3343 3344 3330 3351 3355
subst 2399 9 3330 3356 2948
intro 3357
gen 3358
mp 3333 3342 3359
gen 3360
mp 16 3329 3361
intro 3362
+ 6 147
s 2385
= 3364 3365
imp 10 3366
all 3367
+ 147 0
= 3369 2159
ind 10
+ 6 0
= 3372 1
subst 299 1 2158 3286 1685
add0 147
law 3375
subst 3373 147 2159 3374 3376
mp 3370 3371 3377
+ 122 6
= 3379 1
s 7
s 2400
= 3382 1
s 9
s 2898
= 3385 147
refl 3384
law 3387
subst 3386 9 2385 3306 3388
= 3382 147
refl 3381
law 3391
subst 3390 7 9 397 3392
subst 3383 3384 3365 3389 3393
addS 6 1
law 3395
subst 3380 3381 3365 3394 3396
intro 3397
gen 3398
mp 3368 3378 3399
gen 3400
mp 12 3363 3401
intro 3402
+ 0 147
= 3404 147
imp 3 3405
all 3406
+ 0 0
= 3408 0
ind 3
add0 0
law 3411
mp 3409 3410 3412
+ 0 6
= 3414 1
s 2
s 3336
= 3417 147
refl 3416
law 3419
subst 3418 2 1 397 3420
addS 0 1
law 3422
subst 3415 3416 147 3421 3423
intro 3424
gen 3425
mp 3407 3413 3426
mp 4 3403 3427"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n5) → False)) → False) → (n11 = n9)) → ((((∀ n13 : Nat, (((n5 + n13) = n9) → False)) → False) → (n11 = (Nat.succ n9))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n6) → False)) → False) → (n12 = n10)) → ((((∀ n13 : Nat, (((n6 + n13) = n10) → False)) → False) → (n12 = (Nat.succ n10))) → False)) → False))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n13 : Nat, ((n7 = ((n13 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n5) → False)) → False) → (n11 = n9)) → ((((∀ n13 : Nat, (((n5 + n13) = n9) → False)) → False) → (n11 = (Nat.succ n9))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n6) → False)) → False) → (n12 = n10)) → ((((∀ n13 : Nat, (((n6 + n13) = n10) → False)) → False) → (n12 = (Nat.succ n10))) → False)) → False))))))))) → (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n9) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → ((((∃ n13 : Nat, (((Nat.succ n9) + n13) = n5)) → (n11 = n9)) ∧ ((∃ n13 : Nat, ((n5 + n13) = n9)) → (n11 = (Nat.succ n9)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = n6)) → (n12 = n10)) ∧ ((∃ n13 : Nat, ((n6 + n13) = n10)) → (n12 = (Nat.succ n10)))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n9) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n13 : Nat, (n7 = ((n13 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((((∃ n13 : Nat, (((Nat.succ n9) + n13) = n5)) → (n11 = n9)) ∧ ((∃ n13 : Nat, ((n5 + n13) = n9)) → (n11 = (Nat.succ n9)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = n6)) → (n12 = n10)) ∧ ((∃ n13 : Nat, ((n6 + n13) = n10)) → (n12 = (Nat.succ n10)))))))))))) → (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10))))))))))))))))))) :=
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
