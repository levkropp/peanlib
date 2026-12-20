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
v n0
+ 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
s 9
+ 10 1
s 0
v n8
* 12 13
s 14
= 11 15
imp 16 5
all 17
imp 18 5
v n9
* 1 15
+ 21 9
= 20 22
imp 23 5
all 24
imp 25 5
imp 26 5
imp 19 27
imp 28 5
+ 12 1
= 30 20
imp 31 5
all 32
imp 33 5
v n10
* 12 35
s 36
= 11 37
imp 38 5
all 39
imp 40 5
v n11
* 1 37
+ 43 9
= 42 44
imp 45 5
all 46
imp 47 5
imp 48 5
imp 41 49
imp 50 5
= 30 13
imp 52 5
all 53
imp 54 5
v n1
= 56 9
imp 55 57
+ 13 1
= 59 0
imp 60 5
all 61
imp 62 5
= 56 10
imp 63 64
imp 65 5
imp 58 66
imp 67 5
s 56
+ 69 1
v n2
s 71
v n12
* 72 73
s 74
= 70 75
imp 76 5
all 77
imp 78 5
v n13
* 1 75
+ 81 56
= 80 82
imp 83 5
all 84
imp 85 5
imp 86 5
imp 79 87
imp 88 5
v n7
= 11 90
imp 91 5
all 92
imp 93 5
= 1 71
imp 94 95
+ 90 1
= 97 9
imp 98 5
all 99
imp 100 5
= 1 72
imp 101 102
imp 103 5
imp 96 104
imp 105 5
imp 89 106
imp 68 107
imp 51 108
imp 34 109
all 110
all 111
all 112
all 113
imp 114 5
imp 29 115
imp 116 5
* 12 56
s 118
= 11 119
imp 120 5
all 121
imp 122 5
* 1 119
+ 124 9
= 71 125
imp 126 5
all 127
imp 128 5
imp 129 5
imp 123 130
imp 131 5
* 72 3
s 133
= 70 134
imp 135 5
all 136
imp 137 5
v n6
* 1 134
+ 140 56
= 139 141
imp 142 5
all 143
imp 144 5
imp 145 5
imp 138 146
imp 147 5
imp 148 106
imp 68 149
imp 51 150
imp 34 151
all 152
all 153
all 154
all 155
imp 156 5
imp 132 157
imp 158 5
+ 72 1
s 90
= 160 161
imp 162 5
all 163
imp 164 5
* 72 35
s 166
= 70 167
imp 168 5
all 169
imp 170 5
* 1 167
+ 172 56
= 42 173
imp 174 5
all 175
imp 176 5
imp 177 5
imp 171 178
imp 179 5
* 72 9
s 181
= 70 182
imp 183 5
all 184
imp 185 5
* 1 182
+ 187 56
= 0 188
imp 189 5
all 190
imp 191 5
imp 192 5
imp 186 193
imp 194 5
imp 180 195
imp 165 196
all 197
all 198
imp 159 199
imp 117 200
imp 8 201
all 202
all 203
all 204
all 205
all 206
all 207
all 208
all 209
all 210"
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
+ 122 1
= 146 18
imp 147 76
all 148
imp 149 76
imp 150 104
all 151
all 152
all 153
s 17
+ 155 1
= 156 6
imp 157 76
all 158
imp 159 76
imp 95 160
all 161
all 162
= 7 5
imp 164 76
all 165
imp 166 76
imp 167 76
all 168
= 156 5
imp 170 76
all 171
imp 172 76
imp 91 76
imp 173 174
all 175
all 176
= 1 0
imp 178 76
s 1
= 5 180
imp 181 76
all 182
imp 183 76
imp 179 184
all 185
imp 95 76
= 8 17
imp 188 76
all 189
imp 190 76
imp 187 191
all 192
all 193
imp 174 173
imp 95 195
all 196
all 197
imp 191 91
imp 95 199
all 200
all 201
= 7 17
imp 203 76
all 204
imp 205 76
imp 187 206
all 207
all 208
imp 173 76
imp 210 191
all 211
all 212
s 0
+ 214 1
= 215 5
imp 216 76
all 217
imp 218 76
imp 219 184
all 220
imp 160 95
all 222
all 223
= 1 5
imp 225 76
= 7 99
imp 227 76
all 228
imp 229 76
imp 230 91
imp 108 181
imp 232 76
imp 231 233
imp 234 76
imp 235 76
all 236
imp 237 76
imp 226 238
all 239
all 240
= 115 5
imp 242 76
all 243
imp 244 76
s 99
+ 246 1
= 247 114
imp 248 76
all 249
imp 250 76
= 5 17
imp 251 252
= 5 155
imp 119 254
imp 255 76
imp 253 256
imp 257 76
= 247 5
imp 259 76
all 260
imp 261 76
imp 262 160
imp 160 262
imp 264 76
imp 263 265
imp 266 76
imp 258 267
imp 245 268
all 269
all 270
all 271
all 272
= 215 6
imp 274 76
all 275
imp 276 76
all 277
= 7 246
imp 279 76
all 280
imp 281 76
* 246 1
+ 283 5
= 284 17
imp 285 76
all 286
imp 287 76
imp 288 76
imp 282 289
imp 290 76
imp 291 76
all 292
imp 293 76
all 294
all 295
* 155 99
s 297
= 7 298
imp 299 76
all 300
imp 301 76
* 298 1
+ 303 5
= 304 114
imp 305 76
all 306
imp 307 76
imp 308 76
imp 302 309
imp 310 76
* 1 298
+ 312 5
= 114 313
imp 314 76
all 315
imp 316 76
imp 317 76
imp 302 318
imp 319 76
imp 311 320
all 321
all 322
all 323
all 324
imp 320 76
all 326
imp 327 76
all 328
all 329
all 330
= 1 17
imp 251 332
= 1 155
imp 119 334
imp 335 76
imp 333 336
imp 337 76
imp 338 91
imp 258 339
all 340
all 341
all 342
all 343
s 114
+ 345 1
v n5
s 347
= 346 348
imp 349 76
all 350
imp 351 76
* 345 5
+ 353 99
= 354 347
* 345 1
+ 356 17
= 357 347
imp 358 191
imp 355 359
imp 352 360
all 361
all 362
all 363
all 364
all 365
all 366
= 156 246
imp 368 76
all 369
imp 370 76
+ 283 17
= 372 114
imp 373 76
all 374
imp 375 76
imp 376 76
imp 371 377
imp 378 76
= 284 114
imp 380 76
all 381
imp 382 76
imp 383 76
imp 282 384
imp 385 76
imp 386 91
imp 379 387
all 388
all 389
all 390
all 391
imp 320 311
all 393
all 394
all 395
all 396
* 246 114
s 398
= 156 399
imp 400 76
all 401
imp 402 76
* 1 399
+ 404 17
= 347 405
imp 406 76
all 407
imp 408 76
imp 409 76
imp 403 410
imp 411 76
= 7 399
imp 413 76
all 414
imp 415 76
+ 404 5
= 347 417
imp 418 76
all 419
imp 420 76
imp 421 76
imp 416 422
imp 423 76
imp 424 91
imp 412 425
all 426
all 427
all 428
all 429
all 430
v n8
* 345 432
s 433
= 247 434
imp 435 76
all 436
imp 437 76
v n9
* 1 434
+ 440 99
= 439 441
imp 442 76
all 443
imp 444 76
imp 445 76
imp 438 446
imp 447 76
= 346 439
imp 449 76
all 450
imp 451 76
v n10
* 345 453
s 454
= 247 455
imp 456 76
all 457
imp 458 76
v n11
* 1 455
+ 461 99
= 460 462
imp 463 76
all 464
imp 465 76
imp 466 76
imp 459 467
imp 468 76
= 346 432
imp 470 76
all 471
imp 472 76
= 5 99
imp 473 474
+ 432 1
= 476 114
imp 477 76
all 478
imp 479 76
= 5 246
imp 480 481
imp 482 76
imp 475 483
imp 484 76
v n12
* 155 486
s 487
= 7 488
imp 489 76
all 490
imp 491 76
v n13
* 1 488
+ 494 5
= 493 495
imp 496 76
all 497
imp 498 76
imp 499 76
imp 492 500
imp 501 76
v n7
= 247 503
imp 504 76
all 505
imp 506 76
imp 507 332
+ 503 1
= 509 99
imp 510 76
all 511
imp 512 76
imp 513 334
imp 514 76
imp 508 515
imp 516 76
imp 502 517
imp 485 518
imp 469 519
imp 452 520
all 521
all 522
all 523
all 524
imp 525 76
imp 448 526
imp 527 76
s 353
= 247 529
imp 530 76
all 531
imp 532 76
* 1 529
+ 534 99
= 17 535
imp 536 76
all 537
imp 538 76
imp 539 76
imp 533 540
imp 541 76
* 155 347
s 543
= 7 544
imp 545 76
all 546
imp 547 76
v n6
* 1 544
+ 550 5
= 549 551
imp 552 76
all 553
imp 554 76
imp 555 76
imp 548 556
imp 557 76
imp 558 517
imp 485 559
imp 469 560
imp 452 561
all 562
all 563
all 564
all 565
imp 566 76
imp 542 567
imp 568 76
= 5 347
imp 570 76
hyp
= 7 503
imp 573 76
all 574
imp 575 76
= 17 1
imp 576 577
= 509 5
imp 579 76
all 580
imp 581 76
= 17 180
imp 582 583
imp 584 76
imp 578 585
imp 586 76
imp 587 76
all 588
= 1 549
imp 590 76
= 7 432
imp 592 76
all 593
imp 594 76
imp 595 91
= 476 5
imp 597 76
all 598
imp 599 76
imp 600 181
imp 601 76
imp 596 602
imp 603 76
imp 604 76
all 605
imp 606 76
imp 591 607
spec 240 347 572
spec 608 5 609
mp 571 610 572
* 155 453
s 612
= 7 613
imp 614 76
all 615
imp 616 76
* 1 613
+ 618 5
= 460 619
imp 620 76
all 621
imp 622 76
imp 623 76
imp 617 624
imp 625 76
imp 626 76
all 627
* 155 460
s 629
= 7 630
imp 631 76
all 632
imp 633 76
* 1 630
+ 635 5
= 486 636
imp 637 76
all 638
imp 639 76
imp 640 76
imp 634 641
imp 642 76
imp 643 76
all 644
imp 645 76
= 493 313
imp 647 76
all 648
imp 649 76
imp 650 76
imp 302 651
imp 652 76
imp 653 76
all 654
imp 655 76
all 656
spec 330 439 572
spec 657 432 658
spec 646 1 659
* 345 347
s 661
= 247 662
imp 663 76
all 664
imp 665 76
* 1 662
+ 667 99
= 549 668
imp 669 76
all 670
imp 671 76
imp 672 76
imp 666 673
imp 674 76
* 348 549
s 676
= 7 677
imp 678 76
all 679
imp 680 76
* 1 677
+ 682 5
= 503 683
imp 684 76
all 685
imp 686 76
imp 687 76
imp 681 688
imp 689 76
imp 690 76
all 691
* 155 503
s 693
= 7 694
imp 695 76
all 696
imp 697 76
* 1 694
+ 699 5
= 432 700
imp 701 76
all 702
imp 703 76
imp 704 76
imp 698 705
imp 706 76
imp 707 76
all 708
imp 709 76
= 439 313
imp 711 76
all 712
imp 713 76
imp 714 76
imp 302 715
imp 716 76
imp 717 76
all 718
imp 719 76
all 720
spec 330 347 572
spec 721 114 722
spec 710 99 723
= 346 677
imp 725 76
all 726
imp 727 76
+ 682 114
= 503 729
imp 730 76
all 731
imp 732 76
imp 733 76
imp 728 734
imp 735 76
s 549
* 737 503
s 738
= 7 739
imp 740 76
all 741
imp 742 76
* 1 739
+ 744 5
= 432 745
imp 746 76
all 747
imp 748 76
imp 749 76
imp 743 750
imp 751 76
= 156 432
imp 753 76
all 754
imp 755 76
= 99 5
imp 756 757
= 476 17
imp 759 76
all 760
imp 761 76
= 99 6
imp 762 763
imp 764 76
imp 758 765
imp 766 76
imp 756 225
= 1 6
imp 762 769
imp 770 76
imp 768 771
imp 772 76
= 247 439
imp 774 76
all 775
imp 776 76
imp 777 252
+ 439 1
= 779 99
imp 780 76
all 781
imp 782 76
imp 783 254
imp 784 76
imp 778 785
imp 786 76
imp 777 332
imp 783 334
imp 789 76
imp 788 790
imp 791 76
imp 792 91
imp 787 793
= 346 453
imp 795 76
all 796
imp 797 76
imp 798 474
+ 453 1
= 800 114
imp 801 76
all 802
imp 803 76
imp 804 481
imp 805 76
imp 799 806
imp 807 76
= 1 99
imp 798 809
= 1 246
imp 804 811
imp 812 76
imp 810 813
imp 814 76
imp 815 91
imp 808 816
all 817
= 247 460
imp 819 76
all 820
imp 821 76
imp 822 252
+ 460 1
= 824 99
imp 825 76
all 826
imp 827 76
imp 828 254
imp 829 76
imp 823 830
imp 831 76
imp 822 332
imp 828 334
imp 834 76
imp 833 835
imp 836 76
imp 837 91
imp 832 838
all 839
all 840
spec 343 503 572
spec 841 5 842
spec 818 1 843
spec 794 99 844
= 114 17
imp 777 846
= 114 155
imp 783 848
imp 849 76
imp 847 850
imp 851 76
* 246 460
s 853
= 156 854
imp 855 76
all 856
imp 857 76
* 1 854
+ 859 17
= 486 860
imp 861 76
all 862
imp 863 76
imp 864 76
imp 858 865
imp 866 76
= 247 453
imp 868 76
all 869
imp 870 76
= 346 460
imp 872 76
all 873
imp 874 76
* 345 486
s 876
= 247 877
imp 878 76
all 879
imp 880 76
* 1 877
+ 882 99
= 493 883
imp 884 76
all 885
imp 886 76
imp 887 76
imp 881 888
imp 889 76
= 347 99
imp 798 891
= 347 246
imp 804 893
imp 894 76
imp 892 895
imp 896 76
imp 752 792
imp 897 898
imp 890 899
imp 875 900
+ 348 1
= 902 486
imp 903 76
all 904
imp 905 76
* 348 493
s 907
= 346 908
imp 909 76
all 910
imp 911 76
v n14
* 1 908
+ 914 114
= 913 915
imp 916 76
all 917
imp 918 76
imp 919 76
imp 912 920
imp 921 76
= 902 460
imp 923 76
all 924
imp 925 76
= 5 114
imp 926 927
= 824 347
imp 929 76
all 930
imp 931 76
= 5 345
imp 932 933
imp 934 76
imp 928 935
imp 936 76
* 155 432
s 938
= 7 939
imp 940 76
all 941
imp 942 76
* 1 939
+ 944 5
= 439 945
imp 946 76
all 947
imp 948 76
imp 949 76
imp 943 950
imp 951 76
imp 952 815
imp 937 953
imp 922 954
imp 906 955
all 956
+ 737 1
= 958 493
imp 959 76
all 960
imp 961 76
* 737 913
s 963
= 247 964
imp 965 76
all 966
imp 967 76
v n15
* 1 964
+ 970 99
= 969 971
imp 972 76
all 973
imp 974 76
imp 975 76
imp 968 976
imp 977 76
= 958 486
imp 979 76
all 980
imp 981 76
imp 982 570
+ 486 1
= 984 549
imp 985 76
all 986
imp 987 76
= 5 348
imp 988 989
imp 990 76
imp 983 991
imp 992 76
* 155 439
s 994
= 7 995
imp 996 76
all 997
imp 998 76
* 1 995
+ 1000 5
= 453 1001
imp 1002 76
all 1003
imp 1004 76
imp 1005 76
imp 999 1006
imp 1007 76
imp 1008 837
imp 993 1009
imp 978 1010
imp 962 1011
all 1012
all 1013
= 346 913
imp 1015 76
all 1016
imp 1017 76
* 345 969
s 1019
= 247 1020
imp 1021 76
all 1022
imp 1023 76
v n16
* 1 1020
+ 1026 99
= 1025 1027
imp 1028 76
all 1029
imp 1030 76
imp 1031 76
imp 1024 1032
imp 1033 76
= 346 493
imp 1035 76
all 1036
imp 1037 76
imp 1038 474
+ 493 1
= 1040 114
imp 1041 76
all 1042
imp 1043 76
imp 1044 481
imp 1045 76
imp 1039 1046
imp 1047 76
= 247 486
imp 1049 76
all 1050
imp 1051 76
imp 1052 332
= 984 99
imp 1054 76
all 1055
imp 1056 76
imp 1057 334
imp 1058 76
imp 1053 1059
imp 1060 76
imp 626 1061
imp 1048 1062
imp 1034 1063
imp 1018 1064
all 1065
all 1066
all 1067
spec 1068 17 572
spec 1014 5 1069
spec 957 114 1070
spec 901 1 1071
mp 871 1072 572
mp 867 1073 572
mp 852 1074 572
mp 690 1075 572
mp 773 845 1076
= 7 964
imp 1078 76
all 1079
imp 1080 76
+ 970 5
= 969 1082
imp 1083 76
all 1084
imp 1085 76
imp 1086 76
imp 1081 1087
imp 1088 76
imp 1089 792
imp 897 1090
imp 890 1091
imp 875 1092
* 155 969
s 1094
= 7 1095
imp 1096 76
all 1097
imp 1098 76
* 1 1095
+ 1100 5
= 1025 1101
imp 1102 76
all 1103
imp 1104 76
imp 1105 76
imp 1099 1106
imp 1107 76
imp 1108 815
imp 937 1109
imp 922 1110
imp 906 1111
all 1112
* 155 1025
s 1114
= 7 1115
imp 1116 76
all 1117
imp 1118 76
v n17
* 1 1115
+ 1121 5
= 1120 1122
imp 1123 76
all 1124
imp 1125 76
imp 1126 76
imp 1119 1127
imp 1128 76
imp 1129 837
imp 993 1130
imp 978 1131
imp 962 1132
all 1133
all 1134
* 155 1120
s 1136
= 7 1137
imp 1138 76
all 1139
imp 1140 76
v n18
* 1 1137
+ 1143 5
= 1142 1144
imp 1145 76
all 1146
imp 1147 76
imp 1148 76
imp 1141 1149
imp 1150 76
imp 1151 1061
imp 1048 1152
imp 1034 1153
imp 1018 1154
all 1155
all 1156
all 1157
spec 1158 17 572
spec 1135 5 1159
spec 1113 114 1160
spec 1093 99 1161
mp 871 1162 572
mp 867 1163 572
mp 852 1164 572
mp 922 1165 572
mp 767 1077 1166
subst 752 1 99 1167 572
mp 736 572 1168
intro 1169
gen 1170
mp 692 724 1171
intro 1172
dne 1173
mp 675 572 1174
intro 1175
gen 1176
mp 628 660 1177
intro 1178
dne 1179
intro 1180
s 432
= 247 1182
imp 1183 76
all 1184
imp 1185 76
imp 595 1186
imp 1186 595
imp 1188 76
imp 1187 1189
= 509 432
imp 1191 76
all 1192
imp 1193 76
= 346 6
imp 1195 76
all 1196
imp 1197 76
imp 173 1198
imp 1198 173
imp 1200 76
imp 1199 1201
imp 1202 76
imp 767 1203
imp 600 1204
= 779 5
imp 1206 76
all 1207
imp 1208 76
imp 787 267
imp 1209 1210
all 1211
= 800 5
imp 1213 76
all 1214
imp 1215 76
imp 871 252
= 800 99
imp 1218 76
all 1219
imp 1220 76
imp 1221 254
imp 1222 76
imp 1217 1223
imp 1224 76
imp 1225 267
imp 1216 1226
all 1227
all 1228
spec 272 549 572
spec 1229 1 1230
spec 1212 17 1231
spec 1205 503 1232
mp 1194 1233 572
mp 587 1234 572
mp 1188 572 572
intro 1236
intro 1237
mp 1190 1235 1238
intro 1239
dne 1240
mp 1186 1241 572
mp 595 1181 1242
mp 412 572 1243
intro 1244
gen 1245
mp 589 611 1246
intro 1247
dne 1248
mp 320 572 1249
intro 1250
* 6 114
s 1252
= 156 1253
imp 1254 76
all 1255
imp 1256 76
* 1 1253
+ 1258 17
= 347 1259
imp 1260 76
all 1261
imp 1262 76
imp 1263 76
imp 1257 1264
imp 1265 76
refl 5
law 1267
subst 332 5 347 572 1268
s 503
* 1270 114
s 1271
= 7 1272
imp 1273 76
all 1274
imp 1275 76
* 1 1272
+ 1277 5
= 347 1278
imp 1279 76
all 1280
imp 1281 76
imp 1282 76
imp 1276 1283
imp 1284 76
* 737 453
s 1286
= 902 1287
imp 1288 76
all 1289
imp 1290 76
* 1 1287
+ 1292 347
= 460 1293
imp 1294 76
all 1295
imp 1296 76
imp 1297 76
imp 1291 1298
imp 1299 76
= 7 1287
imp 1301 76
all 1302
imp 1303 76
+ 1292 5
= 460 1305
imp 1306 76
all 1307
imp 1308 76
imp 1309 76
imp 1304 1310
imp 1311 76
* 1270 460
s 1313
= 156 1314
imp 1315 76
all 1316
imp 1317 76
* 1 1314
+ 1319 17
= 486 1320
imp 1321 76
all 1322
imp 1323 76
imp 1324 76
imp 1318 1325
imp 1326 76
= 7 1314
imp 1328 76
all 1329
imp 1330 76
+ 1319 5
= 486 1332
imp 1333 76
all 1334
imp 1335 76
imp 1336 76
imp 1331 1337
imp 1338 76
imp 1339 91
imp 1327 1340
* 1182 486
s 1342
= 156 1343
imp 1344 76
all 1345
imp 1346 76
* 1 1343
+ 1348 17
= 493 1349
imp 1350 76
all 1351
imp 1352 76
imp 1353 76
imp 1347 1354
imp 1355 76
= 7 1343
imp 1357 76
all 1358
imp 1359 76
+ 1348 5
= 493 1361
imp 1362 76
all 1363
imp 1364 76
imp 1365 76
imp 1360 1366
imp 1367 76
imp 1368 91
imp 1356 1369
all 1370
* 246 493
s 1372
= 156 1373
imp 1374 76
all 1375
imp 1376 76
* 1 1373
+ 1378 17
= 913 1379
imp 1380 76
all 1381
imp 1382 76
imp 1383 76
imp 1377 1384
imp 1385 76
= 7 1373
imp 1387 76
all 1388
imp 1389 76
+ 1378 5
= 913 1391
imp 1392 76
all 1393
imp 1394 76
imp 1395 76
imp 1390 1396
imp 1397 76
imp 1398 91
imp 1386 1399
all 1400
all 1401
= 969 405
imp 1403 76
all 1404
imp 1405 76
imp 1406 76
imp 403 1407
imp 1408 76
= 969 417
imp 1410 76
all 1411
imp 1412 76
imp 1413 76
imp 416 1414
imp 1415 76
imp 1416 91
imp 1409 1417
all 1418
all 1419
all 1420
spec 430 453 572
spec 1421 439 1422
spec 1402 347 1423
spec 1371 1 1424
spec 1341 114 1425
* 6 460
s 1427
= 156 1428
imp 1429 76
all 1430
imp 1431 76
* 1 1428
+ 1433 17
= 486 1434
imp 1435 76
all 1436
imp 1437 76
imp 1438 76
imp 1432 1439
imp 1440 76
subst 1441 5 347 572 572
mp 1312 1426 1442
mp 1300 1443 572
refl 1
law 1445
subst 225 1 114 1444 1446
subst 1285 114 1 1447 572
subst 1266 347 5 1269 1448
mp 320 572 1449
intro 1450
mp 571 1251 1451
intro 1452
dne 1453
intro 1454
intro 1455
gen 1456
gen 1457
intro 1458
mp 566 572 572
intro 1460
intro 1461
mp 568 572 1462
intro 1463
dne 1464
mp 566 1459 1465
intro 1466
mp 542 572 572
intro 1468
intro 1469
mp 568 572 1470
intro 1471
dne 1472
mp 542 1467 1473
intro 1474
mp 569 1475 572
intro 1476
mp 525 572 572
intro 1478
intro 1479
mp 527 572 1480
intro 1481
dne 1482
mp 525 1477 1483
intro 1484
mp 448 572 572
intro 1486
intro 1487
mp 527 572 1488
intro 1489
dne 1490
mp 448 1485 1491
intro 1492
mp 528 1493 572
intro 1494
intro 1495
intro 1496
gen 1497
gen 1498
gen 1499
gen 1500
gen 1501
gen 1502
gen 1503
gen 1504
gen 1505
intro 1506
* 399 1
+ 1508 5
= 1509 347
imp 1510 76
all 1511
imp 1512 76
imp 1513 76
imp 416 1514
imp 1515 76
+ 1508 17
= 1517 347
imp 1518 76
all 1519
imp 1520 76
imp 1521 76
imp 403 1522
imp 1523 76
* 662 1
+ 1525 99
= 1526 549
imp 1527 76
all 1528
imp 1529 76
imp 1530 76
imp 666 1531
imp 1532 76
= 7 662
imp 1534 76
all 1535
imp 1536 76
+ 1525 5
= 1538 549
imp 1539 76
all 1540
imp 1541 76
imp 1542 76
imp 1537 1543
imp 1544 76
imp 1545 577
imp 1533 1546
= 156 677
imp 1548 76
all 1549
imp 1550 76
* 677 1
+ 1552 17
= 1553 503
imp 1554 76
all 1555
imp 1556 76
imp 1557 76
imp 1551 1558
imp 1559 76
+ 1552 5
= 1561 503
imp 1562 76
all 1563
imp 1564 76
imp 1565 76
imp 681 1566
imp 1567 76
imp 1568 91
imp 1560 1569
all 1570
= 372 432
imp 1572 76
all 1573
imp 1574 76
imp 1575 76
imp 371 1576
imp 1577 76
= 284 432
imp 1579 76
all 1580
imp 1581 76
imp 1582 76
imp 282 1583
imp 1584 76
imp 1585 91
imp 1578 1586
all 1587
all 1588
spec 391 114 572
spec 1589 297 1590
spec 1571 5 1591
spec 1547 1 1592
+ 667 5
= 549 1594
imp 1595 76
all 1596
imp 1597 76
imp 1598 76
imp 1537 1599
imp 1600 76
imp 1601 1545
* 155 549
s 1603
= 7 1604
imp 1605 76
all 1606
imp 1607 76
* 1 1604
+ 1609 5
= 503 1610
imp 1611 76
all 1612
imp 1613 76
imp 1614 76
imp 1608 1615
imp 1616 76
* 1604 1
+ 1618 5
= 1619 503
imp 1620 76
all 1621
imp 1622 76
imp 1623 76
imp 1608 1624
imp 1625 76
imp 1617 1626
all 1627
= 432 313
imp 1629 76
all 1630
imp 1631 76
imp 1632 76
imp 302 1633
imp 1634 76
= 304 432
imp 1636 76
all 1637
imp 1638 76
imp 1639 76
imp 302 1640
imp 1641 76
imp 1635 1642
all 1643
all 1644
spec 396 114 572
spec 1645 99 1646
spec 1628 17 1647
spec 1602 5 1648
mp 412 1649 572
mp 1524 1593 1650
spec 1602 1 1648
mp 424 1652 572
mp 1516 1651 1653
intro 1654
intro 1655
gen 1656
gen 1657
gen 1658
gen 1659
gen 1660
mp 431 1507 1661
intro 1662
mp 302 572 572
intro 1664
intro 1665
mp 319 572 1666
intro 1667
dne 1668
mp 302 572 1669
mp 317 572 572
intro 1671
intro 1672
mp 319 572 1673
intro 1674
dne 1675
spec 1519 1 572
* 399 5
+ 1678 17
= 1679 1
= 1 347
refl 114
law 1682
subst 1681 114 313 572 1683
= 1679 42
= 1508 404
spec 59 298 572
spec 1686 1 1687
refl 304
law 1689
subst 1685 303 312 1688 1690
subst 1680 313 114 1684 1691
mp 305 1677 1692
intro 1693
mp 1521 572 1694
intro 1695
gen 1696
mp 316 1676 1697
intro 1698
dne 1699
mp 308 1670 1700
intro 1701
intro 1702
gen 1703
gen 1704
gen 1705
gen 1706
mp 397 1663 1707
intro 1708
imp 358 76
all 1710
= 99 17
+ 353 17
= 354 1713
+ 1 114
+ 1 99
= 1715 1716
= 114 99
imp 1717 1718
+ 1 347
= 1720 13
= 347 5
imp 1721 1722
all 1723
spec 46 99 572
spec 1724 17 1725
spec 1719 353 1726
* 348 17
+ 1728 114
= 1729 1
= 549 1
* 348 1
+ 1732 99
+ 1728 99
= 1733 1734
= 8 99
imp 1736 76
all 1737
imp 1738 76
imp 1739 577
imp 108 1740
spec 201 5 572
spec 1741 1 1742
= 247 348
imp 1744 76
all 1745
imp 1746 76
= 346 737
imp 1748 76
all 1749
imp 1750 76
* 348 5
+ 1752 99
= 1753 549
+ 1732 114
= 1755 549
imp 1756 191
imp 1754 1757
imp 1751 1758
= 902 1270
imp 1760 76
all 1761
imp 1762 76
* 737 5
+ 1764 114
= 1765 503
* 737 1
+ 1767 347
= 1768 503
imp 1769 191
imp 1766 1770
imp 1763 1771
all 1772
= 958 1182
imp 1774 76
all 1775
imp 1776 76
* 1270 5
+ 1778 347
= 1779 432
* 1270 1
+ 1781 17
= 1782 432
imp 1783 191
imp 1780 1784
imp 1777 1785
all 1786
all 1787
s 439
= 346 1789
imp 1790 76
all 1791
imp 1792 76
* 1182 5
+ 1794 99
= 1795 439
* 1182 1
+ 1797 17
= 1798 439
imp 1799 191
imp 1796 1800
imp 1793 1801
all 1802
all 1803
all 1804
= 354 453
= 357 453
imp 1807 191
imp 1806 1808
imp 352 1809
all 1810
all 1811
all 1812
all 1813
spec 366 347 572
spec 1814 114 1815
spec 1805 17 1816
spec 1788 99 1817
spec 1773 1 1818
spec 1759 5 1819
mp 1747 1820 572
mp 358 1821 572
mp 355 1822 572
mp 95 1743 1823
= 902 737
imp 1825 76
all 1826
imp 1827 76
= 1729 549
= 1733 549
imp 1830 1739
imp 1829 1831
imp 1828 1832
= 958 1270
imp 1834 76
all 1835
imp 1836 76
+ 1764 347
= 1838 503
+ 1767 114
= 1840 503
imp 1841 191
imp 1839 1842
imp 1837 1843
all 1844
+ 1270 1
= 1846 1182
imp 1847 76
all 1848
imp 1849 76
+ 1778 549
= 1851 432
imp 1852 1784
imp 1850 1853
all 1854
all 1855
spec 1805 99 1816
spec 1856 17 1857
spec 1845 5 1858
spec 1833 1 1859
mp 352 1860 572
mp 355 1861 572
mp 358 1862 572
mp 191 1824 1863
subst 332 5 1 1864 1268
subst 225 1 5 1865 1446
refl 1713
law 1867
subst 1735 5 1 1866 1868
= 1 1753
refl 357
law 1871
subst 1870 357 347 572 1872
subst 1731 357 1713 1869 1873
subst 1730 347 1713 1874 572
mp 1714 1727 1875
mp 1712 572 1876
intro 1877
gen 1878
mp 1711 572 1879
intro 1880
dne 1881
mp 37 572 1882
intro 1883
gen 1884
mp 375 572 1885
intro 1886
dne 1887
intro 1888
mp 383 572 572
intro 1890
intro 1891
mp 385 572 1892
intro 1893
dne 1894
mp 383 1889 1895
intro 1896
mp 282 572 572
intro 1898
intro 1899
mp 385 572 1900
intro 1901
dne 1902
mp 282 1897 1903
intro 1904
mp 386 1905 572
intro 1906
mp 376 572 572
intro 1908
intro 1909
mp 378 572 1910
intro 1911
dne 1912
mp 376 1907 1913
intro 1914
mp 371 572 572
intro 1916
intro 1917
mp 378 572 1918
intro 1919
dne 1920
mp 371 1915 1921
intro 1922
mp 379 1923 572
intro 1924
intro 1925
gen 1926
gen 1927
gen 1928
gen 1929
mp 392 1709 1930
intro 1931
s 1729
+ 1933 1
= 1934 1729
imp 1935 76
all 1936
imp 1937 76
spec 168 354 572
+ 1753 1
= 1940 1729
imp 1941 76
all 1942
imp 1943 76
= 1934 1753
imp 1945 76
all 1946
imp 1947 76
* 737 99
+ 1949 347
s 1950
+ 1951 1
* 737 17
+ 1953 114
= 1952 1954
imp 1955 76
all 1956
imp 1957 76
+ 1954 1
= 1959 5
imp 1960 76
all 1961
imp 1962 76
= 1952 5
imp 1964 76
all 1965
imp 1966 76
imp 1963 1967
imp 1958 1968
+ 1271 549
s 1970
+ 1971 1
= 1972 17
imp 1973 76
all 1974
imp 1975 76
= 1972 5
imp 1977 76
all 1978
imp 1979 76
imp 95 1980
imp 1976 1981
all 1982
s 354
spec 112 1984 572
spec 1983 357 1985
spec 1969 354 1986
+ 1728 348
+ 1988 1
= 1989 1753
imp 1990 76
all 1991
imp 1992 76
= 1934 1988
imp 1994 76
all 1995
imp 1996 76
+ 1949 737
= 1952 1998
imp 1999 76
all 2000
imp 2001 76
+ 1998 1
= 2003 5
imp 2004 76
all 2005
imp 2006 76
imp 2007 1967
imp 2002 2008
+ 353 345
spec 1983 2010 1985
spec 2009 357 2011
+ 1728 345
+ 2013 1
= 2014 1988
imp 2015 76
all 2016
imp 2017 76
= 1934 2013
imp 2019 76
all 2020
imp 2021 76
+ 1949 348
= 1952 2023
imp 2024 76
all 2025
imp 2026 76
+ 2023 1
= 2028 5
imp 2029 76
all 2030
imp 2031 76
imp 2032 1967
imp 2027 2033
+ 353 246
spec 1983 2035 1985
spec 2034 2010 2036
= 1984 2035
= 1933 1
imp 2039 1967
spec 97 1984 572
spec 2040 2035 2041
= 1 2013
addS 353 99
law 2044
refl 2035
law 2046
subst 2043 2035 1984 2045 2047
mp 2038 2042 2048
mp 2022 2037 2049
+ 1728 1
= 2051 1728
imp 2052 76
all 2053
imp 2054 76
+ 1949 1
= 2056 1949
imp 2057 76
all 2058
imp 2059 76
= 902 5
imp 2061 76
all 2062
imp 2063 76
+ 1949 5
= 2028 2065
imp 2066 76
all 2067
imp 2068 76
imp 2064 2069
imp 2060 2070
+ 1271 1
= 2072 1271
imp 2073 76
all 2074
imp 2075 76
+ 1271 17
+ 2077 1
+ 1271 5
= 2078 2079
imp 2080 76
all 2081
imp 2082 76
imp 95 2083
imp 2076 2084
all 2085
* 1182 347
+ 2087 1
= 2088 99
imp 2089 76
all 2090
imp 2091 76
+ 2087 17
+ 2093 1
= 2094 122
imp 2095 76
all 2096
imp 2097 76
imp 95 2098
imp 2092 2099
all 2100
all 2101
spec 131 353 572
spec 2102 353 2103
spec 2086 246 2104
spec 2071 345 2105
spec 79 353 572
mp 2055 2106 2107
mp 352 2108 572
mp 2018 2050 2109
mp 1997 2012 2110
+ 1752 1
= 2112 1753
imp 2113 76
all 2114
imp 2115 76
= 1989 1752
imp 2117 76
all 2118
imp 2119 76
= 2003 1953
imp 2121 76
all 2122
imp 2123 76
+ 1953 1
= 2125 5
imp 2126 76
all 2127
imp 2128 76
imp 2129 2007
imp 2124 2130
+ 1271 1270
+ 2132 1
= 2133 17
imp 2134 76
all 2135
imp 2136 76
= 2133 5
imp 2138 76
all 2139
imp 2140 76
imp 95 2141
imp 2137 2142
all 2143
spec 112 2010 572
spec 2144 356 2145
spec 2131 357 2146
* 348 155
+ 2148 1
= 2149 1752
imp 2150 76
all 2151
imp 2152 76
= 1989 2148
imp 2154 76
all 2155
imp 2156 76
* 737 246
= 2003 2158
imp 2159 76
all 2160
imp 2161 76
+ 2158 1
= 2163 5
imp 2164 76
all 2165
imp 2166 76
imp 2167 2007
imp 2162 2168
* 345 6
spec 2144 2170 2145
spec 2169 356 2171
= 2010 2170
= 1988 1
imp 2174 2007
spec 97 2010 572
spec 2175 2170 2176
= 1 2148
mulS 345 5
law 2179
refl 2170
law 2181
subst 2178 2170 2010 2180 2182
mp 2173 2177 2183
mp 2157 2172 2184
= 902 348
imp 2186 76
all 2187
imp 2188 76
= 958 737
imp 2190 76
all 2191
imp 2192 76
= 2163 1764
imp 2194 76
all 2195
imp 2196 76
imp 262 2197
imp 2193 2198
= 1846 1270
imp 2200 76
all 2201
imp 2202 76
* 1270 17
+ 2204 1
= 2205 1778
imp 2206 76
all 2207
imp 2208 76
imp 95 2209
imp 2203 2210
all 2211
+ 1182 1
= 2213 99
imp 2214 76
all 2215
imp 2216 76
* 1182 17
+ 2218 1
= 2219 135
imp 2220 76
all 2221
imp 2222 76
imp 95 2223
imp 2217 2224
all 2225
all 2226
spec 144 345 572
spec 2227 345 2228
spec 2212 6 2229
spec 2199 1 2230
spec 79 345 572
mp 2189 2231 2232
mp 173 2233 572
mp 2153 2185 2234
mp 2120 2147 2235
= 357 357
spec 2114 17 572
mp 2237 2238 1872
intro 2239
mp 2116 2236 2240
mp 1993 2111 2241
mp 1948 1987 2242
= 357 354
= 1753 1
imp 2245 1963
spec 97 357 572
spec 2246 354 2247
= 1 1729
refl 354
law 2250
subst 2249 354 347 572 2251
subst 2245 347 354 2252 572
mp 2244 2248 2253
mp 1944 2243 2254
mp 1938 1939 2255
intro 2256
imp 191 76
spec 208 1 572
spec 207 5 2259
mp 2258 2260 572
mp 173 2257 2261
intro 2262
dne 2263
intro 2264
intro 2265
intro 2266
gen 2267
gen 2268
gen 2269
gen 2270
gen 2271
gen 2272
mp 367 1932 2273
intro 2274
imp 251 76
mp 335 572 572
intro 2277
intro 2278
mp 337 572 2279
intro 2280
dne 2281
mp 119 2282 572
subst 225 1 155 2283 1446
mp 255 572 572
intro 2285
intro 2286
mp 257 572 2287
intro 2288
dne 2289
mp 119 2290 572
subst 577 155 1 2284 2291
intro 2292
= 346 5
imp 2294 76
all 2295
imp 2296 76
imp 2297 76
= 8 114
imp 2299 76
all 2300
imp 2301 76
imp 2298 2302
spec 212 17 572
spec 2303 99 2304
mp 2276 2305 572
mp 119 2293 2306
mp 91 572 2307
intro 2308
mp 333 572 572
intro 2310
intro 2311
mp 337 572 2312
intro 2313
dne 2314
mp 251 2315 572
subst 225 1 17 2316 1446
mp 253 572 572
intro 2318
intro 2319
mp 257 572 2320
intro 2321
dne 2322
mp 251 2323 572
subst 577 17 1 2317 2324
mp 91 572 2325
intro 2326
mp 2276 2309 2327
intro 2328
dne 2329
intro 2330
intro 2331
gen 2332
gen 2333
gen 2334
gen 2335
mp 344 2275 2336
intro 2337
imp 311 76
all 2339
= 1509 17
imp 2341 76
all 2342
imp 2343 76
imp 2344 76
imp 416 2345
imp 2346 76
imp 2347 76
all 2348
imp 2349 76
* 180 5
spec 295 2351 572
spec 2350 17 2352
imp 424 76
all 2354
imp 2355 76
spec 2354 1 572
imp 1516 424
* 544 1
+ 2359 5
= 2360 549
imp 2361 76
all 2362
imp 2363 76
imp 2364 76
imp 548 2365
imp 2366 76
imp 2367 558
all 2368
= 304 503
imp 2370 76
all 2371
imp 2372 76
imp 2373 76
imp 302 2374
imp 2375 76
= 503 313
imp 2377 76
all 2378
imp 2379 76
imp 2380 76
imp 302 2381
imp 2382 76
imp 2376 2383
all 2384
all 2385
spec 324 99 572
spec 2386 17 2387
spec 2369 5 2388
spec 2358 1 2389
mp 311 2390 572
mp 320 2357 2391
intro 2392
mp 2356 572 2393
intro 2394
gen 2395
mp 2340 2353 2396
intro 2397
dne 2398
gen 2399
gen 2400
gen 2401
mp 331 2338 2402
intro 2403
mp 310 572 1666
intro 2405
dne 2406
mp 302 572 2407
mp 308 572 572
intro 2409
intro 2410
mp 310 572 2411
intro 2412
dne 2413
spec 407 1 572
= 347 1
= 1 1679
subst 2417 304 114 572 1690
subst 2416 304 313 1691 2418
mp 314 2415 2419
intro 2420
mp 409 572 2421
intro 2422
gen 2423
mp 307 2414 2424
intro 2425
dne 2426
mp 317 2408 2427
intro 2428
intro 2429
gen 2430
gen 2431
gen 2432
gen 2433
mp 325 2404 2434
intro 2435
= 284 155
imp 2437 76
all 2438
imp 2439 76
imp 2440 76
imp 282 2441
imp 2442 76
imp 2443 76
all 2444
imp 2445 76
imp 294 2446
all 2447
= 7 155
imp 2449 76
all 2450
imp 2451 76
* 155 1
+ 2453 5
= 2454 0
imp 2455 76
all 2456
imp 2457 76
imp 2458 76
imp 2452 2459
imp 2460 76
imp 2461 76
all 2462
imp 2463 76
ind 294
+ 51 0
= 2466 0
imp 2467 76
all 2468
imp 2469 76
imp 2470 76
imp 277 2471
imp 2472 76
spec 2462 0 572
spec 277 1 572
mp 277 572 2475
* 180 0
+ 2477 0
= 2478 0
spec 2468 0 572
* 6 0
+ 2481 0
= 2482 1
mul0 180
law 2484
add0 2477
law 2486
subst 2483 2477 0 2485 2487
mp 2479 2480 2488
intro 2489
mp 2470 2476 2490
intro 2491
mp 2473 2474 2492
intro 2493
mp 2464 2465 2494
= 7 345
imp 2496 76
all 2497
imp 2498 76
+ 356 5
= 2500 246
imp 2501 76
all 2502
imp 2503 76
imp 2504 76
imp 2499 2505
imp 2506 76
imp 2507 76
all 2508
imp 2509 76
mp 288 572 572
intro 2511
intro 2512
mp 290 572 2513
intro 2514
dne 2515
= 7 348
imp 2517 76
all 2518
imp 2519 76
+ 1732 5
= 2521 345
imp 2522 76
all 2523
imp 2524 76
imp 2525 76
imp 2520 2526
imp 2527 76
imp 2528 76
all 2529
imp 2530 76
= 6 246
imp 2532 76
s 155
+ 2534 1
= 2535 345
imp 2536 76
all 2537
imp 2538 76
+ 356 155
= 2540 246
imp 2541 76
all 2542
imp 2543 76
imp 2544 76
imp 2539 2545
imp 2546 76
spec 2529 6 572
= 156 345
imp 2549 76
all 2550
imp 2551 76
= 155 1
imp 2553 76
s 246
+ 2555 1
= 2556 5
imp 2557 76
all 2558
imp 2559 76
imp 2554 2560
imp 262 2561
spec 197 6 572
spec 2562 246 2563
mp 2552 2564 572
mp 2533 2565 572
mp 2539 572 2566
+ 283 6
= 2568 155
spec 2542 1 572
+ 353 155
= 2571 1
s 284
s 1713
= 2574 180
refl 2573
law 2576
subst 2575 284 17 572 2577
addS 283 5
law 2579
subst 2572 2573 155 2578 2580
mp 2569 2570 2581
intro 2582
mp 2544 2567 2583
intro 2584
mp 2547 2548 2585
intro 2586
mp 2531 572 2587
intro 2588
= 215 345
imp 2590 76
all 2591
imp 2592 76
+ 356 0
= 2594 246
imp 2595 76
all 2596
imp 2597 76
imp 2598 76
imp 2593 2599
imp 2600 76
spec 2529 0 572
spec 277 99 572
mp 2593 572 2603
* 246 180
+ 2605 0
= 2606 155
spec 2596 180 572
+ 2170 0
= 2609 1
+ 283 246
= 2010 1
+ 57 1
+ 57 155
= 2613 2614
= 1 345
refl 6
law 2617
subst 334 6 246 572 2618
refl 246
law 2620
subst 2616 246 6 2619 2621
+ 51 6
refl 2623
law 2624
subst 2615 6 246 2622 2625
subst 2612 2568 155 2581 2626
mulS 246 1
law 2628
add0 2605
law 2630
subst 2610 2605 2611 2629 2631
subst 2610 2611 155 2627 2632
mp 2607 2608 2633
intro 2634
mp 2598 2604 2635
intro 2636
mp 2601 2602 2637
intro 2638
mp 2531 572 2639
intro 2640
mp 2533 2589 2641
intro 2642
dne 2643
mp 2531 572 2644
intro 2645
gen 2646
mp 287 2516 2647
intro 2648
dne 2649
intro 2650
mp 290 572 1900
intro 2652
dne 2653
mp 282 2651 2654
mp 2510 572 2655
intro 2656
gen 2657
mp 293 572 2658
intro 2659
dne 2660
intro 2661
gen 2662
mp 2448 2495 2663
gen 2664
mp 296 2436 2665
intro 2666
imp 84 277
spec 162 0 572
spec 2668 1 2669
spec 84 1 572
mp 84 2670 2671
gen 2672
mp 278 2667 2673
intro 2674
subst 332 5 155 2291 1268
s 345
+ 2677 1
= 2678 6
imp 2679 76
all 2680
imp 2681 76
imp 2297 2682
spec 162 155 572
spec 2683 1 2684
mp 262 2685 572
subst 2452 155 5 2676 2686
intro 2687
mp 263 572 2688
= 2556 6
imp 2690 76
all 2691
imp 2692 76
imp 2682 2297
spec 223 155 572
spec 2694 1 2695
subst 2452 5 155 2291 572
mp 2693 2696 2697
intro 2698
mp 264 2689 2699
intro 2700
intro 2701
mp 119 2702 2306
mp 267 572 2703
intro 2704
subst 332 5 17 2324 1268
= 346 17
imp 2707 76
all 2708
imp 2709 76
imp 95 2297
imp 2710 2711
= 902 17
imp 2713 76
all 2714
imp 2715 76
imp 95 2064
imp 2716 2717
all 2718
spec 112 155 572
spec 2719 1 2720
spec 2712 180 2721
mp 262 2722 572
spec 89 1 572
mp 89 2723 2724
subst 2452 17 5 2706 2725
intro 2726
mp 263 572 2727
= 346 347
imp 2729 76
all 2730
imp 2731 76
+ 347 1
= 2733 5
imp 2734 76
all 2735
imp 2736 76
imp 2737 2297
imp 2732 2738
spec 2719 99 2720
spec 2739 1 2740
mp 251 2741 572
mp 245 2742 572
intro 2743
mp 264 2728 2744
intro 2745
mp 267 572 2746
intro 2747
mp 2276 2705 2748
intro 2749
dne 2750
intro 2751
intro 2752
gen 2753
gen 2754
gen 2755
gen 2756
mp 273 2675 2757
intro 2758
imp 206 76
spec 220 1 572
= 215 155
imp 2762 76
all 2763
imp 2764 76
= 215 246
imp 2766 76
all 2767
imp 2768 76
imp 262 219
imp 2769 2770
= 215 17
imp 2772 76
all 2773
imp 2774 76
imp 95 219
imp 2775 2776
all 2777
spec 112 214 572
spec 2778 6 2779
spec 2771 1 2780
= 2 17
imp 2782 76
all 2783
imp 2784 76
spec 2668 5 2669
spec 84 5 572
mp 2785 2786 2787
mp 2765 2781 2788
mp 173 2789 572
mp 219 2761 2790
= 7 114
imp 2792 76
all 2793
imp 2794 76
imp 2795 577
imp 245 583
imp 2797 76
imp 2796 2798
imp 2799 76
imp 2800 76
all 2801
imp 2802 76
spec 2801 1 572
= 156 114
imp 2805 76
all 2806
imp 2807 76
imp 2808 225
= 115 17
imp 2810 76
all 2811
imp 2812 76
imp 2813 769
imp 2814 76
imp 2809 2815
imp 2816 76
subst 332 5 180 572 1268
= 180 180
imp 108 2819
= 180 1
imp 230 2821
spec 168 1 572
imp 245 173
imp 2808 2824
= 247 17
imp 2826 76
all 2827
imp 2828 76
imp 95 262
imp 2829 2830
all 2831
spec 112 180 572
spec 2832 17 2833
spec 2825 1 2834
mp 230 2835 572
mp 108 2836 572
mp 167 2823 2837
intro 2838
dne 2839
intro 2840
mp 2822 572 2841
refl 180
law 2843
intro 2844
mp 2820 2842 2845
intro 2846
subst 2817 180 5 2818 2847
mp 235 2804 2848
intro 2849
intro 2850
= 247 6
imp 2852 76
all 2853
imp 2854 76
imp 1198 245
spec 223 17 572
spec 2856 1 2857
subst 2297 5 180 572 572
mp 2855 2858 2859
mp 108 2851 2860
mp 2803 572 2861
intro 2862
gen 2863
mp 183 2791 2864
intro 2865
dne 2866
intro 2867
imp 577 76
imp 2869 262
imp 108 2870
spec 197 5 572
spec 2871 1 2872
spec 212 1 572
spec 211 5 2874
mp 2760 2875 572
mp 95 2873 2876
subst 332 5 1 572 1268
mp 225 572 2878
intro 2879
mp 174 2877 2880
mp 173 2868 2881
mp 238 572 2882
intro 2883
= 1 1
imp 206 2885
= 1 180
imp 95 2887
imp 2888 76
imp 2886 2889
imp 2890 76
spec 236 1 572
intro 1446
mp 2886 572 2893
= 156 99
imp 2895 76
all 2896
imp 2897 76
imp 108 173
imp 2898 2899
spec 2832 5 2833
spec 2900 1 2901
mp 206 2902 572
mp 95 2903 572
mp 167 2823 2904
intro 2905
dne 2906
intro 2907
mp 2888 2894 2908
intro 2909
mp 2891 2892 2910
intro 2911
mp 238 572 2912
intro 2913
mp 2760 2884 2914
intro 2915
dne 2916
intro 2917
gen 2918
gen 2919
mp 241 2759 2920
intro 2921
+ 17 214
+ 2923 1
+ 5 214
= 2924 2925
imp 2926 76
all 2927
imp 2928 76
+ 114 5
+ 2930 1
= 2931 18
imp 2932 76
all 2933
imp 2934 76
imp 2935 2813
all 2936
spec 153 5 572
spec 2937 1 2938
spec 151 214 2939
= 156 2925
imp 2941 76
all 2942
imp 2943 76
= 2924 155
imp 2945 76
all 2946
imp 2947 76
+ 99 214
+ 2949 1
= 2950 246
imp 2951 76
all 2952
imp 2953 76
= 2950 5
imp 2955 76
all 2956
imp 2957 76
imp 262 2958
imp 2954 2959
+ 1 214
+ 114 214
+ 2962 1
= 2963 17
imp 2964 76
all 2965
imp 2966 76
= 2963 5
imp 2968 76
all 2969
imp 2970 76
imp 95 2971
imp 2967 2972
all 2973
spec 112 2925 572
spec 2974 6 2975
spec 2960 2961 2976
= 2925 6
= 2923 1
imp 2979 2958
spec 97 2925 572
spec 2980 6 2981
+ 214 5
= 25 42
spec 15 5 572
spec 2984 214 2985
= 1 2923
+ 5 0
s 2988
+ 17 0
s 2990
= 2991 180
add0 5
law 2993
refl 2989
law 2995
subst 2992 2988 5 2994 2996
addS 5 0
law 2998
subst 2979 2989 6 2997 2999
refl 2925
law 3001
subst 2987 2925 6 3000 3002
subst 2553 2925 2983 2986 3003
subst 334 6 2983 3004 2618
subst 2979 2983 6 3005 2986
mp 2978 2982 3006
mp 2948 2977 3007
= 7 2925
imp 3009 76
all 3010
imp 3011 76
= 247 155
imp 3013 76
all 3014
imp 3015 76
imp 173 262
imp 3016 3017
all 2712
spec 112 6 572
spec 3019 180 3020
spec 3018 2961 3021
mp 160 3022 572
= 180 2961
= 6 1
imp 3025 173
spec 97 180 572
spec 3026 2961 3027
= 1 2925
spec 15 1 572
spec 14 214 3030
refl 2961
law 3032
subst 3029 2961 215 3031 3033
= 2925 1
+ 1 0
s 3036
= 2989 180
add0 1
law 3039
refl 3037
law 3041
subst 3038 3036 1 3040 3042
addS 1 0
law 3044
subst 3035 3037 180 3043 3045
subst 3029 2961 180 3046 3033
subst 3025 2961 215 3031 3047
subst 3025 215 2961 3034 3048
mp 3024 3028 3049
mp 3012 3023 3050
mp 2944 3008 3051
mp 2929 2940 3052
intro 3053
gen 3054
gen 3055
mp 224 2922 3056
intro 3057
spec 185 1 572
= 0 1
imp 3060 76
imp 219 3061
spec 176 0 572
spec 3062 1 3063
mp 219 3064 572
subst 225 1 0 572 1446
mp 3060 3065 3066
intro 3067
mp 179 3059 3068
intro 3069
gen 3070
mp 221 3058 3071
intro 3072
mp 173 572 2261
intro 3074
dne 3075
intro 3076
gen 3077
gen 3078
mp 213 3073 3079
intro 3080
spec 197 1 572
spec 196 5 3082
imp 108 76
imp 3084 1739
spec 193 5 572
spec 3085 1 3086
mp 187 3087 572
mp 191 3083 3088
imp 577 108
spec 97 5 572
spec 3090 1 3091
subst 225 1 5 572 1446
mp 91 3092 3093
mp 95 572 3094
intro 3095
mp 226 3089 3096
intro 3097
gen 3098
gen 3099
mp 209 3081 3100
intro 3101
= 156 17
imp 3103 76
all 3104
imp 3105 76
spec 168 5 572
spec 3019 1 3020
spec 2831 5 3108
mp 95 2873 572
mp 174 3110 572
mp 173 3109 3111
mp 191 3112 572
mp 3106 3107 3113
intro 3114
dne 3115
intro 3116
intro 3117
gen 3118
gen 3119
mp 202 3102 3120
intro 3121
mp 179 3059 572
= 346 99
imp 3124 76
all 3125
imp 3126 76
spec 3125 1 572
+ 345 5
= 3129 1
= 1 120
refl 122
law 3132
subst 3131 122 17 572 3133
refl 17
law 3135
subst 809 17 122 3134 3136
= 3129 115
+ 214 1716
+ 99 180
+ 114 6
= 1 3141
= 3141 1
+ 99 215
+ 114 2983
= 3145 1
+ 214 100
+ 214 2930
= 3148 215
= 115 1715
spec 15 99 572
spec 3150 1 3151
refl 3147
law 3153
subst 3149 100 1716 3152 3154
+ 114 215
+ 214 115
= 3156 3157
+ 347 8
+ 5 2733
= 3159 3160
all 3161
spec 34 99 572
spec 3162 214 3163
spec 3158 1 3164
subst 3146 3147 3139 3155 3165
= 3141 115
refl 3140
law 3168
subst 3167 180 215 3048 3169
subst 3143 3144 3139 3166 3170
subst 3142 3140 3139 3171 3169
+ 214 99
+ 3173 1
+ 214 114
+ 3175 5
= 3176 1
+ 3175 1
= 3178 3157
+ 2983 1
+ 214 8
= 3180 3181
all 3182
spec 23 214 572
spec 3183 99 3184
spec 3179 1 3185
subst 3177 3147 3139 3155 3186
= 3129 13
= 345 1
spec 3150 214 3151
= 1 2962
= 2962 1
+ 99 0
s 3193
+ 114 0
s 3195
= 3196 180
add0 99
law 3198
refl 3194
law 3200
subst 3197 3193 99 3199 3201
addS 99 0
law 3203
subst 3192 3194 246 3202 3204
refl 2949
law 3206
subst 3191 2949 246 3205 3207
subst 3189 2949 3173 3190 3208
refl 247
law 3210
subst 3188 246 3173 3209 3211
subst 3130 3174 3139 3187 3212
subst 3130 3139 3140 3172 3213
subst 3138 180 5 2818 3214
subst 3130 122 17 3137 3215
mp 2826 3128 3216
intro 3217
mp 3127 572 3218
intro 3219
gen 3220
mp 183 3123 3221
intro 3222
dne 3223
mp 2829 572 3224
intro 3225
= 99 1
= 99 100
= 1 3193
add0 17
law 3230
refl 2990
law 3232
subst 3229 2990 17 3231 3233
subst 3228 0 1 3066 3234
subst 3227 25 5 572 3235
mp 37 572 3236
intro 3237
dne 3238
mp 2829 572 3239
intro 3240
mp 179 3226 3241
intro 3242
dne 3243
mp 2829 572 3244
intro 3245
gen 3246
mp 94 572 3247
intro 3248
dne 3249
intro 3250
intro 3251
gen 3252
gen 3253
mp 198 3122 3254
intro 3255
= 8 155
imp 3257 76
all 3258
imp 3259 76
imp 210 3260
all 3261
imp 193 3262
all 3263
imp 84 76
= 8 0
imp 3266 76
all 3267
imp 3268 76
imp 3265 3269
all 3270
ind 193
mp 84 572 2671
intro 3273
dne 3274
intro 3275
gen 3276
mp 3271 3272 3277
= 25 246
imp 3279 76
all 3280
imp 3281 76
= 8 345
imp 3283 76
all 3284
imp 3285 76
spec 162 1 572
spec 161 17 3287
imp 245 76
imp 3289 2302
spec 3290 1 572
imp 245 1198
spec 162 17 572
spec 3292 1 3293
mp 108 3294 572
subst 2297 180 5 2818 3295
mp 2829 572 3296
intro 3297
mp 3084 3291 3298
mp 1739 3288 3299
subst 3286 180 5 2818 3300
mp 3282 572 3301
intro 3302
gen 3303
mp 183 3123 3304
intro 3305
dne 3306
mp 3260 572 3307
intro 3308
= 8 246
imp 3310 76
all 3311
imp 3312 76
spec 84 6 572
subst 3313 0 1 3066 3314
mp 3260 572 3315
intro 3316
mp 179 3309 3317
intro 3318
dne 3319
intro 3320
gen 3321
intro 3322
gen 3323
mp 3264 3278 3324
mp 194 3256 3325
intro 3326
= 180 0
imp 3328 76
= 6 180
imp 3330 76
all 3331
imp 3332 76
imp 3329 3333
imp 185 3334
all 3335
= 0 0
imp 3337 76
= 0 180
imp 3339 76
all 3340
imp 3341 76
imp 3338 3342
ind 185
refl 0
law 3345
mp 3337 572 3346
intro 3347
dne 3348
intro 3349
mp 3343 3344 3350
spec 3331 1 572
mp 2819 3352 2844
intro 3353
intro 3354
intro 3355
gen 3356
mp 3336 3351 3357
mp 186 3327 3358
intro 3359
mp 173 3109 572
spec 97 1 572
spec 96 5 3362
mp 225 3363 2878
mp 191 3361 3364
mp 3106 3107 3365
intro 3366
intro 3367
gen 3368
gen 3369
mp 177 3360 3370
intro 3371
nz 1
law 3373
+ 5 180
= 3375 2988
+ 1 6
= 3377 3036
= 6 0
imp 3378 3379
+ 1 155
= 3381 13
= 155 5
imp 3382 3383
all 3384
spec 46 180 572
spec 3385 0 3386
spec 3380 5 3387
+ 17 6
= 3389 1
+ 155 5
= 3391 1
= 1 2990
refl 2988
law 3394
subst 3393 2988 5 2994 3395
subst 3392 5 2988 3396 572
+ 214 13
= 1 3391
+ 214 17
+ 3400 5
= 3401 1
+ 214 18
= 3403 215
spec 2984 1 2985
refl 3181
law 3406
subst 3404 8 13 3405 3407
+ 3400 1
+ 214 25
= 3409 3410
spec 3183 5 3184
spec 3411 1 3412
subst 3402 3181 3398 3408 3413
= 3391 13
refl 7
law 3416
subst 3415 6 2983 3004 3417
subst 3392 3180 3398 3414 3418
subst 3399 7 3398 3419 3417
+ 5 215
+ 17 2983
= 3422 1
+ 17 215
= 3424 3410
+ 99 8
+ 5 100
= 3426 3427
all 3428
spec 34 5 572
spec 3429 214 3430
spec 3425 1 3431
subst 3423 3181 3398 3408 3432
= 3389 25
refl 3375
law 3435
subst 3434 180 215 3048 3436
subst 3390 3421 3398 3433 3437
subst 3390 3398 7 3420 3438
subst 3390 7 2988 3397 3439
mp 3376 3388 3440
mp 3328 3374 3441
mp 76 572 3442
intro 3443
gen 3444
mp 166 572 3445
intro 3446
dne 3447
intro 3448
gen 3449
mp 169 3372 3450
intro 3451
spec 3014 1 572
+ 246 5
= 3454 180
= 1 122
refl 25
law 3457
subst 3456 25 5 572 3458
subst 332 5 25 3459 1268
= 3454 1
+ 214 42
s 25
s 122
= 1 3464
= 3464 1
+ 42 214
+ 5 99
+ 3468 214
= 3469 1
+ 1 3400
= 3421 3181
spec 34 1 572
spec 33 214 3473
spec 3472 17 3474
+ 1 2923
+ 5 2949
= 3477 8
= 100 1716
spec 15 17 572
spec 3479 214 3480
refl 3476
law 3482
subst 3478 2923 3400 3481 3483
+ 3468 1
= 3485 3427
spec 23 1 572
spec 22 17 3487
spec 3486 214 3488
subst 3470 3476 3471 3484 3489
subst 3470 3471 3462 3475 3490
s 42
= 1 3469
+ 42 0
s 3494
+ 3468 0
s 3496
= 3497 180
add0 42
law 3499
refl 3495
law 3501
subst 3498 3494 42 3500 3502
addS 42 0
law 3504
subst 3470 3495 3492 3503 3505
refl 3467
law 3507
subst 3493 3467 3492 3506 3508
= 3464 180
spec 3479 1 3480
refl 3463
law 3512
subst 3510 25 42 3511 3513
subst 3466 3492 3467 3509 3514
subst 3466 3467 3462 3491 3515
subst 3465 3463 3462 3516 3513
+ 3173 5
= 3518 1
+ 214 122
= 3520 215
refl 3410
law 3522
subst 3521 25 42 3511 3523
= 3174 3147
spec 3183 17 3184
spec 3525 1 3526
subst 3519 3410 3462 3524 3527
= 3454 13
= 246 1
= 1 2949
= 2949 1
= 3194 180
refl 2991
law 3534
subst 3533 2990 17 3231 3535
addS 17 0
law 3537
subst 3532 2991 155 3536 3538
refl 2923
law 3540
subst 3531 2923 155 3539 3541
subst 3530 2923 3400 3481 3542
refl 156
law 3544
subst 3529 155 3400 3543 3545
subst 3461 3409 3462 3528 3546
subst 3461 3462 3463 3517 3547
subst 3455 25 5 3460 3548
mp 157 3453 3549
intro 3550
mp 3016 572 3551
intro 3552
gen 3553
mp 94 572 3554
intro 3555
dne 3556
intro 3557
gen 3558
gen 3559
mp 163 3452 3560
intro 3561
spec 117 1 572
+ 100 5
= 3564 18
= 2931 100
= 2930 99
imp 3566 3567
+ 347 17
+ 3569 1
= 3570 8
= 3569 5
imp 3571 3572
all 3573
spec 40 100 572
spec 3574 17 3575
spec 3568 5 3576
+ 2930 17
= 3578 1
+ 1 3468
+ 120 5
= 1 3581
= 3581 1
+ 17 114
+ 3584 5
= 3585 1
+ 5 1716
spec 3429 1 3430
spec 32 99 3588
+ 17 2930
= 3590 25
refl 3427
law 3592
subst 3591 100 1716 3152 3593
+ 3584 1
+ 17 115
= 3595 3596
= 146 3426
all 3598
spec 23 5 572
spec 3599 99 3600
spec 3597 1 3601
subst 3586 3427 3587 3594 3602
subst 3586 3587 3580 3589 3603
= 3581 13
spec 3150 5 3151
refl 146
law 3607
subst 3605 122 3468 3606 3608
subst 3583 3485 3580 3604 3609
subst 3582 146 3580 3610 3608
+ 1716 5
+ 5 114
+ 3613 17
= 3614 1
+ 1 122
+ 5 120
= 3617 8
refl 3616
law 3619
subst 3618 122 3468 3606 3620
+ 3613 1
+ 5 115
= 3622 3623
spec 22 99 3487
spec 3624 5 3625
subst 3615 3616 3580 3621 3626
= 3578 42
refl 3564
law 3629
subst 3628 100 1716 3152 3630
subst 3579 3612 3580 3627 3631
subst 3579 3580 146 3611 3632
subst 3579 146 18 572 3633
mp 3565 3577 3634
mp 101 3563 3635
intro 3636
mp 119 572 3637
intro 3638
gen 3639
mp 149 572 3640
intro 3641
dne 3642
intro 3643
gen 3644
gen 3645
gen 3646
mp 154 3562 3647
intro 3648
* 347 99
+ 3650 1
= 3651 133
imp 3652 76
all 3653
imp 3654 76
* 549 114
+ 3656 1
= 3657 3650
imp 3658 76
all 3659
imp 3660 76
* 5 99
* 114 1
+ 3662 3663
+ 3650 3664
= 3665 133
spec 3659 3664 572
* 17 114
+ 3668 57
+ 3656 3669
* 1 99
= 3670 3671
+ 347 5
+ 549 17
= 1 3674
refl 3673
law 3676
subst 3675 3673 114 572 3677
subst 1681 114 3673 3678 1683
* 3674 5
+ 3668 3680
+ 3656 3681
* 3674 1
= 3682 3683
= 1 2930
refl 100
law 3686
subst 3685 100 17 572 3687
subst 809 17 100 3688 3136
= 3682 1
* 1 347
* 99 347
+ 3662 3692
+ 3691 3693
+ 57 3694
* 3673 100
* 3674 2930
= 1 3697
= 3697 1
+ 5 347
* 3700 1716
+ 17 549
* 3702 3613
= 3703 1
+ 57 3662
+ 3691 3692
+ 3705 3706
* 5 17
+ 3708 3668
* 5 549
* 114 549
+ 3710 3711
+ 3709 3712
= 3713 1
+ 3662 3706
+ 57 3715
+ 3668 3712
+ 3708 3717
+ 3708 1
= 3718 3719
+ 3710 1
+ 3668 3721
+ 3668 1
+ 3710 3723
= 3722 3724
+ 3692 8
+ 3692 1
+ 5 3727
= 3726 3728
all 3729
spec 34 3662 572
spec 3730 3691 3731
spec 3725 3692 3732
refl 3716
law 3734
subst 3720 3715 3694 3733 3735
+ 3709 1
+ 3708 3723
= 3737 3738
* 17 99
+ 3740 5
+ 3741 1
+ 3740 8
= 3742 3743
all 3744
spec 23 57 572
spec 3745 3662 3746
spec 3739 3706 3747
subst 3714 3716 3695 3736 3748
* 5 1716
* 347 1716
+ 3750 3751
* 17 3613
* 549 3613
+ 3753 3754
= 3755 1
+ 3705 3751
+ 3709 3754
= 3758 3737
= 3754 1
* 347 1
+ 3761 3650
* 549 5
+ 3763 3656
= 3764 1
+ 3691 3650
+ 3710 3656
= 3767 3721
* 549 1
* 1 549
= 3769 3770
spec 59 347 572
spec 3771 99 3772
refl 3766
law 3774
subst 3768 3650 3692 3773 3775
+ 1 3656
= 3764 3777
spec 3771 1 3772
refl 3762
law 3780
subst 3778 3761 3691 3779 3781
subst 3765 3766 3706 3776 3782
* 549 8
+ 3763 3769
= 3784 3785
* 503 8
* 503 5
* 503 1
+ 3788 3789
= 3787 3790
all 3791
spec 67 347 572
spec 3792 1 3793
spec 3786 99 3794
subst 3760 3762 3706 3783 3795
refl 3757
law 3797
subst 3759 3751 3706 3796 3798
+ 1 3754
= 3755 3800
= 3753 1
+ 52 3662
+ 62 3668
+ 1 3668
= 3804 3805
* 1 17
= 63 3807
spec 59 5 572
spec 3808 1 3809
refl 3803
law 3811
subst 3806 52 57 3810 3812
* 99 8
* 99 1
+ 135 3815
= 3814 3816
all 3817
spec 67 5 572
spec 3818 1 3819
spec 65 99 3820
subst 3802 3803 3705 3813 3821
refl 3752
law 3823
subst 3801 3750 3705 3822 3824
subst 3756 3757 3707 3799 3825
* 3702 1
+ 63 3769
= 3827 3828
* 122 1
+ 3815 52
= 3830 3831
all 3832
spec 73 5 572
spec 3833 347 3834
spec 3829 1716 3835
subst 3704 3752 3707 3826 3836
subst 3704 3707 3695 3749 3837
* 3700 100
* 3702 2930
= 3840 3827
refl 3839
law 3842
subst 3841 100 1716 3152 3843
* 1 2930
= 3697 3845
+ 549 1
+ 1 549
= 3847 3848
spec 15 347 572
spec 3849 5 3850
refl 3696
law 3852
subst 3846 3673 3700 3851 3853
subst 3699 3839 3701 3844 3854
subst 3699 3701 3695 3838 3855
subst 3698 3696 3695 3856 3853
+ 3691 3662
+ 57 3858
+ 3692 3859
+ 3710 3668
+ 3708 3861
+ 3711 3862
= 3863 1
+ 3692 3858
+ 57 3865
+ 3711 3861
+ 3708 3867
= 3868 3719
= 3867 1
+ 3692 3662
+ 3691 3871
+ 3711 3668
+ 3710 3873
= 3874 3721
+ 3711 1
+ 1 3711
= 3876 3877
spec 15 3692 572
spec 3878 3662 3879
refl 3872
law 3881
subst 3875 3871 3693 3880 3882
+ 3711 3721
+ 3710 3876
= 3884 3885
* 347 503
+ 3887 8
+ 3887 1
+ 5 3889
= 3888 3890
all 3891
spec 34 3692 572
spec 3892 3691 3893
spec 3886 3662 3894
subst 3870 3872 3694 3883 3895
refl 3866
law 3897
subst 3869 3865 3694 3896 3898
+ 3711 3719
+ 3708 3876
= 3900 3901
spec 3892 57 3893
spec 3902 3858 3903
subst 3864 3866 3695 3899 3904
* 3673 1
+ 3662 3906
+ 3692 3907
+ 3711 3681
= 3909 3876
= 3681 1
+ 57 3691
+ 3662 3912
+ 3708 3710
+ 3668 3914
= 3915 1
+ 3662 3691
+ 57 3917
+ 3668 3710
+ 3708 3919
= 3920 3719
= 3723 3805
spec 15 3662 572
spec 3922 3691 3923
refl 3918
law 3925
subst 3921 3917 3858 3924 3926
+ 3668 3719
= 3928 3738
spec 3730 57 3731
spec 3929 3691 3930
subst 3916 3918 3859 3927 3931
= 3681 3723
= 3680 1
* 3700 1
* 3702 5
= 3936 1
+ 52 3761
+ 62 3763
= 3939 1
+ 57 3761
+ 3708 3763
= 3942 3719
refl 3941
law 3944
subst 3943 3761 3691 3779 3945
+ 1 3763
= 3939 3947
refl 3938
law 3949
subst 3948 52 57 3810 3950
subst 3940 3941 3912 3946 3951
spec 3829 1 3835
subst 3937 3938 3912 3952 3953
= 3680 57
refl 3906
law 3956
subst 3955 3673 3700 3851 3957
subst 3934 3935 3912 3954 3958
refl 3907
law 3960
subst 3933 3906 3912 3959 3961
subst 3911 3913 3859 3932 3962
refl 3908
law 3964
subst 3910 3907 3859 3963 3965
+ 1 3681
= 3682 3967
+ 3650 3907
refl 3969
law 3970
subst 3968 3650 3692 3773 3971
subst 3690 3908 3860 3966 3972
subst 3690 3860 3695 3905 3973
subst 3690 3695 3696 3857 3974
subst 3684 100 17 3689 3975
subst 3672 3673 114 3679 3976
mp 3666 3667 3977
intro 3978
mp 3661 572 3979
intro 3980
gen 3981
mp 103 572 3982
intro 3983
dne 3984
mp 3655 572 3985
intro 3986
gen 3987
mp 118 572 3988
intro 3989
dne 3990
intro 3991
intro 3992
gen 3993
gen 3994
gen 3995
gen 3996
mp 145 3649 3997
intro 3998
+ 347 99
+ 4000 1
= 4001 120
imp 4002 76
all 4003
imp 4004 76
+ 549 114
+ 4006 1
= 4007 4000
imp 4008 76
all 4009
imp 4010 76
+ 4000 8
= 4012 120
spec 4009 8 572
+ 4006 18
= 4015 1716
+ 3674 1
= 4015 4017
= 4015 1
+ 99 347
+ 5 4020
+ 1 4021
+ 3673 100
+ 3674 2930
= 1 4024
= 4024 1
+ 3700 1716
+ 3702 3613
= 4028 1
+ 1 4020
+ 5 4030
spec 32 4020 3588
+ 347 1716
+ 5 4033
+ 549 3613
+ 17 4035
= 4036 25
= 4035 1
+ 1 4000
+ 5 4006
= 4040 8
spec 3849 99 3850
refl 4039
law 4043
subst 4041 4000 4020 4042 4044
+ 549 8
+ 5 3847
= 4046 4047
+ 503 8
+ 5 509
= 4049 4050
all 4051
spec 34 347 572
spec 4052 1 4053
spec 4048 99 4054
subst 4038 4039 4030 4045 4055
refl 4034
law 4057
subst 4037 4033 4030 4056 4058
+ 3702 1
+ 17 3847
= 4060 4061
spec 3599 347 3600
spec 4062 1716 4063
subst 4029 4034 4031 4059 4064
subst 4029 4031 4022 4032 4065
+ 3700 100
+ 3702 2930
= 4068 4060
refl 4067
law 4070
subst 4069 100 1716 3152 4071
+ 1 2930
= 4024 4073
refl 4023
law 4075
subst 4074 3673 3700 3851 4076
subst 4026 4067 4027 4072 4077
subst 4026 4027 4022 4066 4078
subst 4025 4023 4022 4079 4076
+ 4020 13
+ 114 549
+ 5 17
+ 4082 4083
= 4084 1
+ 1 3700
+ 99 4086
+ 5 3702
+ 114 4088
= 4089 1
+ 99 3700
+ 1 4091
+ 114 3702
+ 5 4093
= 4094 8
+ 114 25
= 4096 3596
spec 3162 5 3163
spec 4097 347 4098
refl 4092
law 4100
subst 4095 4091 4021 4099 4101
+ 114 8
= 4103 3623
spec 3162 1 3163
spec 4104 3700 4105
subst 4090 4092 4022 4102 4106
+ 347 13
+ 99 4108
+ 549 4083
+ 114 4110
= 4111 115
= 4110 1
+ 1 3673
+ 5 3674
= 4115 8
refl 4114
law 4117
subst 4116 3673 3700 3851 4118
spec 4048 5 4054
subst 4113 4114 4086 4119 4120
refl 4109
law 4122
subst 4112 4108 4086 4121 4123
+ 4082 1
+ 114 3847
= 4125 4126
+ 3673 1
= 4128 3159
all 4129
spec 23 99 572
spec 4130 347 4131
spec 4127 13 4132
subst 4085 4109 4087 4124 4133
subst 4085 4087 4022 4107 4134
+ 4020 8
+ 4082 18
= 4137 4125
refl 4136
law 4139
subst 4138 8 13 3405 4140
+ 1 18
= 4015 4142
refl 4012
law 4144
subst 4143 4000 4020 4042 4145
subst 4019 4136 4081 4141 4146
subst 4019 4081 4022 4135 4147
subst 4019 4022 4023 4080 4148
subst 4018 100 17 3689 4149
subst 4016 3673 114 3679 4150
mp 4013 4014 4151
intro 4152
mp 4011 572 4153
intro 4154
gen 4155
mp 103 572 4156
intro 4157
dne 4158
mp 4005 572 4159
intro 4160
gen 4161
mp 118 572 4162
intro 4163
dne 4164
intro 4165
intro 4166
gen 4167
gen 4168
gen 4169
gen 4170
mp 132 3999 4171
intro 4172
= 2733 99
imp 4174 76
all 4175
imp 4176 76
= 4103 17
spec 4175 8 572
+ 347 18
= 4180 1
= 4180 13
= 1 114
= 1 3569
refl 2930
law 4185
subst 4184 2930 99 572 4186
refl 99
law 4188
subst 4183 99 2930 4187 4189
+ 1 3613
+ 3569 5
= 1 4192
= 4192 1
+ 17 347
+ 4195 5
= 4196 1
+ 5 1715
spec 32 114 3588
+ 17 3673
= 4200 25
= 2733 1720
spec 15 114 572
spec 4202 1 4203
refl 3623
law 4205
subst 4201 115 1715 4204 4206
+ 4195 1
+ 17 2733
= 4208 4209
spec 3599 114 3600
spec 4210 1 4211
subst 4197 3623 4198 4207 4212
subst 4197 4198 4191 4199 4213
= 4192 13
spec 4202 5 4203
refl 2931
law 4217
subst 4215 2930 3613 4216 4218
subst 4194 3622 4191 4214 4219
subst 4193 2931 4191 4220 4218
+ 114 13
+ 347 4083
= 4223 1
+ 5 3569
= 4225 8
refl 4073
law 4227
subst 4226 2930 3613 4216 4228
all 4048
spec 34 114 572
spec 4230 1 4231
spec 3161 5 4232
subst 4224 4073 4191 4229 4233
= 4180 2733
refl 4103
law 4236
subst 4235 8 13 3405 4237
subst 4181 4222 4191 4234 4238
subst 4181 4191 2931 4221 4239
subst 4182 2930 99 4190 4240
subst 4181 100 17 3689 4241
mp 4178 4179 4242
intro 4243
mp 4177 572 4244
intro 4245
gen 4246
mp 103 572 4247
intro 4248
dne 4249
mp 2813 572 4250
intro 4251
gen 4252
mp 103 572 4253
intro 4254
dne 4255
intro 4256
intro 4257
gen 4258
gen 4259
gen 4260
mp 113 4173 4261
intro 4262
= 2988 1
spec 93 0 572
= 2990 1
subst 4266 5 1 572 2994
mp 4264 4265 4267
intro 4268
intro 4269
gen 4270
gen 4271
mp 98 4263 4272
intro 4273
= 2961 180
spec 87 214 572
subst 769 180 215 3048 2844
subst 3035 215 180 4277 3031
mp 4275 4276 4278
intro 4279
gen 4280
mp 90 4274 4281
intro 4282
spec 82 1 572
spec 3 1 572
mp 3 4284 4285
intro 4286
gen 4287
mp 85 4283 4288
intro 4289
= 3036 1
spec 77 0 572
mp 4291 4292 3040
intro 4293
gen 4294
mp 80 4290 4295
intro 4296
+ 99 17
* 4298 5
= 4299 1
* 1 18
* 5 4298
= 4302 1
+ 3807 57
+ 3662 3708
= 4305 1
+ 63 57
+ 135 3708
+ 135 1
= 4308 4309
spec 59 1 572
spec 58 5 4311
refl 4307
law 4313
subst 4310 57 52 4312 4314
+ 1 3708
= 4305 4316
spec 58 17 4311
refl 4304
law 4319
subst 4317 3807 63 4318 4320
subst 4306 4307 70 4315 4321
* 5 100
+ 3662 52
= 4323 4324
spec 67 1 572
spec 66 17 4326
spec 4325 5 4327
subst 4303 4304 70 4322 4328
* 4298 1
* 1 4298
= 4330 4331
spec 59 18 572
spec 4332 1 4333
subst 4300 4301 70 4329 4334
gen 4335
gen 4336
gen 4337
mp 74 4297 4338
intro 4339
* 17 3375
* 17 180
+ 62 4342
= 4341 4343
imp 65 4344
all 4345
* 5 3036
* 5 0
+ 52 4348
= 4347 4349
ind 65
* 17 2988
= 4352 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 4356 4357
* 17 0
= 1 4359
mul0 5
law 4361
refl 4348
law 4363
subst 4360 4348 0 4362 4364
refl 4355
law 4366
subst 4358 0 4348 4365 4367
= 1 4356
add0 52
law 4370
subst 4369 4355 52 4371 4367
subst 4354 4355 4349 4368 4372
= 4352 63
refl 4347
law 4375
subst 4374 3036 1 3040 4376
subst 4353 52 4349 4373 4377
mp 4350 4351 4378
* 99 3389
= 4380 1
* 17 9
s 18
* 99 4383
= 4384 1
+ 61 17
* 99 18
+ 4387 99
= 4388 1
+ 64 17
* 99 17
+ 4391 135
+ 4392 99
= 4393 1
+ 63 17
+ 62 4395
+ 135 99
+ 4391 4397
+ 4391 1
= 4398 4399
* 99 6
= 1 4401
mulS 17 1
law 4403
refl 4342
law 4405
subst 4402 4342 4395 4404 4406
refl 4396
law 4408
subst 4400 4395 4342 4407 4409
+ 4392 1
+ 4391 4309
= 4411 4412
* 114 99
+ 4414 5
+ 4415 1
+ 4414 8
= 4416 4417
all 4418
spec 23 62 572
spec 4419 63 4420
spec 4413 17 4421
subst 4394 4396 4343 4410 4422
= 4388 1716
refl 4386
law 4425
subst 4424 61 64 572 4426
subst 4389 4390 4343 4423 4427
mulS 17 8
law 4429
subst 4385 4386 4343 4428 4430
= 4380 3815
addS 5 1
law 4433
refl 4341
law 4435
subst 4432 3375 9 4434 4436
subst 4381 4382 4343 4431 4437
intro 4438
gen 4439
mp 4346 4379 4440
gen 4441
gen 4442
mp 68 4340 4443
intro 4444
* 5 180
= 4446 2351
imp 58 4447
all 4448
* 1 0
= 4450 48
ind 58
= 4348 1
* 0 5
= 1 4454
spec 49 1 572
refl 48
law 4457
subst 4455 48 0 4456 4458
mul0 1
law 4460
subst 4453 0 48 4459 4461
mp 4451 4452 4462
* 17 6
= 4464 1
+ 52 5
+ 62 17
= 4467 1
+ 57 5
* 6 17
= 1 4470
spec 55 1 572
spec 54 5 4472
refl 2351
law 4474
subst 4471 2351 4469 4473 4475
= 4467 42
refl 4466
law 4478
subst 4477 52 57 572 4479
subst 4468 4469 2351 4476 4480
mulS 5 1
law 4482
subst 4465 4466 2351 4481 4483
intro 4484
gen 4485
mp 4449 4463 4486
gen 4487
mp 60 4445 4488
intro 4489
* 6 180
+ 4446 180
= 4491 4492
imp 54 4493
all 4494
+ 4450 0
= 2477 4496
ind 54
= 2481 1
+ 4348 0
= 1 4500
add0 4450
law 4502
refl 4496
law 4504
subst 4501 4496 4450 4503 4505
= 1 4348
refl 4450
law 4508
subst 4507 4450 0 4461 4509
subst 3060 4450 4496 4506 4510
subst 4499 0 4496 4511 2485
mp 4497 4498 4512
* 155 6
= 4514 1
* 155 5
+ 4516 155
= 4517 1
+ 53 6
+ 62 5
+ 4520 155
= 4521 1
+ 53 5
s 4523
+ 4520 17
s 4525
= 4526 1
+ 4466 1
s 4528
+ 4467 5
s 4530
= 4531 1
+ 4466 180
+ 4467 6
= 4534 3377
= 1 4464
refl 4446
law 4537
subst 4536 4446 4466 4483 4538
refl 4533
law 4540
subst 4535 4466 4446 4539 4541
= 1 4534
addS 4466 1
law 4544
subst 4543 4533 4529 4545 4541
subst 4532 4533 4492 4542 4546
= 4526 180
+ 4520 1
+ 4357 5
= 4549 4550
+ 4391 5
+ 4552 1
+ 4399 5
= 4553 4554
all 4555
spec 29 52 572
spec 4556 1 4557
spec 4551 5 4558
refl 4524
law 4560
subst 4548 4523 4528 4559 4561
subst 4527 4529 4492 4547 4562
addS 53 5
law 4564
subst 4522 4524 4492 4563 4565
= 4517 3381
subst 4567 51 53 572 2625
subst 4518 4519 4492 4566 4568
mulS 6 1
law 4570
subst 4515 2623 4492 4569 4571
intro 4572
gen 4573
mp 4495 4513 4574
gen 4575
mp 56 4490 4576
intro 4577
* 0 180
= 4579 0
imp 49 4580
all 4581
* 0 0
= 4583 0
ind 49
mul0 0
law 4586
mp 4584 4585 4587
* 0 6
= 4589 1
+ 48 0
+ 4454 0
= 4592 1
add0 48
law 4594
subst 4593 48 0 572 4595
mulS 0 1
law 4597
subst 4590 4591 0 4596 4598
intro 4599
gen 4600
mp 4582 4588 4601
mp 50 4578 4602
intro 4603
= 100 25
imp 4605 1712
= 115 8
= 114 5
imp 4607 4608
all 4609
spec 40 17 572
spec 4610 5 4611
spec 4606 1 4612
= 122 1
= 3468 1
spec 14 5 3030
subst 4615 13 8 4616 572
subst 4614 42 8 4617 3511
mp 36 4613 4618
intro 4619
gen 4620
gen 4621
gen 4622
mp 47 4604 4623
intro 4624
+ 17 180
= 4626 3375
imp 4627 37
imp 38 4628
all 4629
= 2988 3036
imp 4631 91
ind 38
subst 4266 3036 1 3040 572
subst 577 2988 1 4634 3396
intro 4635
mp 4632 4633 4636
= 3463 9
inj 25 8
law 4639
+ 99 6
= 4641 1
subst 4642 3375 9 4434 572
= 1 4641
addS 17 1
law 4645
refl 4626
law 4647
subst 4644 4626 3463 4646 4648
subst 3466 4626 9 4643 4649
mp 4638 4640 4650
mp 36 572 4651
intro 4652
intro 4653
gen 4654
mp 4630 4637 4655
gen 4656
gen 4657
mp 41 4625 4658
intro 4659
+ 99 18
= 4661 1
+ 4298 5
= 4663 1
+ 4083 1
+ 17 99
+ 4666 1
+ 17 100
= 4667 4668
spec 3599 17 3600
spec 4669 1 4670
= 4663 13
spec 3479 5 3480
refl 19
law 4674
subst 4672 18 4083 4673 4675
subst 4664 4665 31 4671 4676
= 1 4663
+ 4298 1
+ 99 25
= 4679 4680
= 2931 4103
all 4682
spec 23 17 572
spec 4683 5 4684
spec 4681 1 4685
subst 4678 19 20 4686 4675
subst 4662 19 31 4677 4687
gen 4688
gen 4689
gen 4690
mp 35 4660 4691
intro 4692
+ 17 13
+ 122 17
= 1 4695
spec 4683 1 4684
spec 3598 5 4697
refl 26
law 4699
subst 4696 26 4694 4698 4700
= 4661 100
refl 20
law 4703
subst 4702 8 13 3405 4704
subst 4662 4694 26 4701 4705
subst 4664 20 26 4706 4686
gen 4707
gen 4708
gen 4709
mp 30 4693 4710
intro 4711
+ 18 180
+ 17 3375
= 4713 4714
imp 21 4715
all 4716
+ 8 0
+ 5 3036
= 4718 4719
ind 21
+ 18 0
= 4722 1
= 18 25
= 1 2988
refl 3036
law 4726
subst 4725 3036 1 3040 4727
refl 8
law 4729
subst 4724 1 3036 4728 4730
add0 8
law 4732
subst 4723 8 4719 4731 4733
mp 4720 4721 4734
+ 4298 6
= 4736 1
s 19
s 4663
= 4739 1
s 20
s 4661
= 4742 1
+ 17 9
+ 99 4383
= 4745 100
= 1 3389
subst 4747 3375 9 4434 3436
refl 4744
law 4749
subst 4746 9 3375 4748 4750
= 1 4745
addS 17 8
law 4753
subst 4752 4744 4741 4754 4750
subst 4743 4744 4714 4751 4755
= 4739 180
refl 4738
law 4758
subst 4757 19 20 572 4759
subst 4740 4741 4714 4756 4760
addS 18 1
law 4762
subst 4737 4738 4714 4761 4763
intro 4764
gen 4765
mp 4717 4735 4766
gen 4767
gen 4768
mp 24 4712 4769
intro 4770
+ 180 5
= 3375 4772
imp 14 4773
all 4774
= 3036 2
ind 14
+ 0 5
= 1 4778
refl 2
law 4780
subst 4779 2 1 4285 4781
subst 4264 1 2 4782 3040
mp 4776 4777 4783
= 4383 1
s 13
+ 6 17
= 1 4787
spec 11 1 572
spec 10 5 4789
refl 4772
law 4791
subst 4788 4772 4786 4790 4792
= 4383 180
refl 9
law 4795
subst 4794 8 13 572 4796
subst 4785 4786 4772 4793 4797
subst 3390 9 4772 4798 4434
intro 4799
gen 4800
mp 4775 4784 4801
gen 4802
mp 16 4771 4803
intro 4804
+ 6 180
s 3375
= 4806 4807
imp 10 4808
all 4809
+ 180 0
= 4811 3037
ind 10
+ 6 0
= 4814 1
subst 3330 1 3036 4728 2844
add0 180
law 4817
subst 4815 180 3037 4816 4818
mp 4812 4813 4819
+ 155 6
= 4821 1
s 7
s 3391
= 4824 1
s 9
s 4383
= 4827 180
refl 4826
law 4829
subst 4828 9 3375 4748 4830
= 4824 180
refl 4823
law 4833
subst 4832 7 9 572 4834
subst 4825 4826 4807 4831 4835
addS 6 1
law 4837
subst 4822 4823 4807 4836 4838
intro 4839
gen 4840
mp 4810 4820 4841
gen 4842
mp 12 4805 4843
intro 4844
+ 0 180
= 4846 180
imp 3 4847
all 4848
+ 0 0
= 4850 0
ind 3
add0 0
law 4853
mp 4851 4852 4854
+ 0 6
= 4856 1
s 2
s 4778
= 4859 180
refl 4858
law 4861
subst 4860 2 1 572 4862
addS 0 1
law 4864
subst 4857 4858 180 4863 4865
intro 4866
gen 4867
mp 4849 4855 4868
mp 4 4845 4869"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 8 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, (((n5 + n9) = n4) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n5) → False)) → False) → (n11 = n9)) → ((((∀ n13 : Nat, (((n5 + n13) = n9) → False)) → False) → (n11 = (Nat.succ n9))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n6) → False)) → False) → (n12 = n10)) → ((((∀ n13 : Nat, (((n6 + n13) = n10) → False)) → False) → (n12 = (Nat.succ n10))) → False)) → False))))))))) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n5) → False)) → False) → (n11 = n9)) → ((((∀ n13 : Nat, (((n5 + n13) = n9) → False)) → False) → (n11 = (Nat.succ n9))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n13 : Nat, ((n7 = ((n13 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n6) → False)) → False) → (n12 = n10)) → ((((∀ n13 : Nat, (((n6 + n13) = n10) → False)) → False) → (n12 = (Nat.succ n10))) → False)) → False))))))))) → False)) → False) → (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ n4)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, ((n5 + n9) = n4)) → ((((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n9) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → ((((∃ n13 : Nat, (((Nat.succ n9) + n13) = n5)) → (n11 = n9)) ∧ ((∃ n13 : Nat, ((n5 + n13) = n9)) → (n11 = (Nat.succ n9)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = n6)) → (n12 = n10)) ∧ ((∃ n13 : Nat, ((n6 + n13) = n10)) → (n12 = (Nat.succ n10))))))))))))) → ((((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n9) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → ((((∃ n13 : Nat, (((Nat.succ n9) + n13) = n5)) → (n11 = n9)) ∧ ((∃ n13 : Nat, ((n5 + n13) = n9)) → (n11 = (Nat.succ n9)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n13 : Nat, (n7 = ((n13 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = n6)) → (n12 = n10)) ∧ ((∃ n13 : Nat, ((n6 + n13) = n10)) → (n12 = (Nat.succ n10))))))))))))) → (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ n4))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))))))))))))))))))) :=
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
