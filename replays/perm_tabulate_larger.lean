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
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
= 0 10
v n3
= 2 12
imp 11 13
imp 11 6
s 4
+ 16 2
v n7
= 17 18
imp 19 6
all 20
imp 21 6
= 12 0
imp 22 23
+ 18 2
= 25 4
imp 26 6
all 27
imp 28 6
= 12 1
imp 29 30
imp 31 6
imp 24 32
imp 33 6
v n8
* 16 35
s 36
= 3 37
imp 38 6
all 39
imp 40 6
v n9
* 2 37
+ 43 0
= 42 44
imp 45 6
all 46
imp 47 6
imp 48 6
imp 41 49
imp 50 6
v n6
= 3 52
imp 53 6
all 54
imp 55 6
= 4 2
imp 56 57
+ 52 2
= 59 0
imp 60 6
all 61
imp 62 6
s 2
= 4 64
imp 63 65
imp 66 6
imp 58 67
imp 68 6
imp 69 6
imp 51 70
imp 71 6
imp 72 6
imp 34 73
imp 74 6
imp 75 6
all 76
imp 77 6
imp 78 6
all 79
imp 80 6
imp 15 81
imp 82 6
imp 14 83
imp 84 6
imp 85 6
all 86
imp 87 6
imp 9 88
all 89
v n5
= 17 91
imp 92 6
all 93
imp 94 6
* 16 12
s 96
= 3 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 0
= 10 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
= 0 52
= 2 91
imp 111 112
imp 111 6
= 17 42
imp 115 6
all 116
imp 117 6
imp 118 23
+ 42 2
= 120 4
imp 121 6
all 122
imp 123 6
imp 124 30
imp 125 6
imp 119 126
imp 127 6
v n10
* 16 129
s 130
= 3 131
imp 132 6
all 133
imp 134 6
v n11
* 2 131
+ 137 0
= 136 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 135 143
imp 144 6
= 3 35
imp 146 6
all 147
imp 148 6
imp 149 57
+ 35 2
= 151 0
imp 152 6
all 153
imp 154 6
imp 155 65
imp 156 6
imp 150 157
imp 158 6
imp 159 6
imp 145 160
imp 161 6
imp 162 6
imp 128 163
imp 164 6
imp 165 6
all 166
imp 167 6
imp 168 6
all 169
imp 170 6
imp 114 171
imp 172 6
imp 113 173
imp 174 6
imp 110 175
imp 95 176
all 177
all 178
imp 179 6
all 180
imp 181 6
imp 182 6
all 183
imp 184 6
imp 90 185
all 186
all 187
all 188
all 189
all 190"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
= 5 127
= 1 112
imp 758 759
imp 758 89
= 169 519
imp 762 89
all 763
imp 764 89
= 112 5
imp 765 766
+ 519 1
= 768 17
imp 769 89
all 770
imp 771 89
= 112 6
imp 772 773
imp 774 89
imp 767 775
imp 776 89
= 7 512
imp 778 89
all 779
imp 780 89
= 17 1
imp 781 782
+ 512 1
= 784 5
imp 785 89
all 786
imp 787 89
= 17 193
imp 788 789
imp 790 89
imp 783 791
imp 792 89
imp 793 89
imp 732 794
imp 795 89
imp 796 89
imp 777 797
imp 798 89
imp 799 89
all 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 761 805
imp 806 89
imp 760 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 379 812
all 813
= 5 512
= 1 364
imp 815 816
imp 815 89
= 169 723
imp 819 89
all 820
imp 821 89
imp 822 766
+ 723 1
= 824 17
imp 825 89
all 826
imp 827 89
imp 828 773
imp 829 89
imp 823 830
imp 831 89
v n10
* 168 833
s 834
= 7 835
imp 836 89
all 837
imp 838 89
v n11
* 1 835
+ 841 5
= 840 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 839 847
imp 848 89
= 7 690
imp 850 89
all 851
imp 852 89
imp 853 782
+ 690 1
= 855 5
imp 856 89
all 857
imp 858 89
imp 859 789
imp 860 89
imp 854 861
imp 862 89
imp 863 89
imp 849 864
imp 865 89
imp 866 89
imp 832 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
imp 818 875
imp 876 89
imp 817 877
imp 878 89
imp 325 879
imp 511 880
all 881
all 882
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 814 889
= 7 168
imp 891 89
all 892
imp 893 89
imp 894 812
all 895
= 169 563
imp 897 89
all 898
imp 899 89
imp 900 880
all 901
all 902
imp 903 89
all 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 896 909
imp 890 910
all 911
= 7 0
imp 913 89
all 914
imp 915 89
= 5 112
= 1 17
imp 917 918
imp 917 89
imp 683 766
= 784 17
imp 922 89
all 923
imp 924 89
imp 925 773
imp 926 89
imp 921 927
imp 928 89
= 7 364
imp 930 89
all 931
imp 932 89
imp 933 782
+ 364 1
= 935 5
imp 936 89
all 937
imp 938 89
imp 939 789
imp 940 89
imp 934 941
imp 942 89
imp 943 89
imp 699 944
imp 945 89
imp 946 89
imp 929 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 920 955
imp 956 89
imp 919 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 916 962
all 963
= 169 0
imp 965 89
all 966
imp 967 89
= 5 364
= 1 127
imp 969 970
imp 969 89
= 169 690
imp 973 89
all 974
imp 975 89
imp 976 766
= 855 17
imp 978 89
all 979
imp 980 89
imp 981 773
imp 982 89
imp 977 983
imp 984 89
* 168 723
s 986
= 7 987
imp 988 89
all 989
imp 990 89
* 1 987
+ 992 5
= 833 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 991 998
imp 999 89
= 7 519
imp 1001 89
all 1002
imp 1003 89
imp 1004 782
= 768 5
imp 1006 89
all 1007
imp 1008 89
imp 1009 789
imp 1010 89
imp 1005 1011
imp 1012 89
imp 1013 89
imp 1000 1014
imp 1015 89
imp 1016 89
imp 985 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 972 1025
imp 1026 89
imp 971 1027
imp 1028 89
imp 325 1029
imp 968 1030
all 1031
all 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 964 1039
ind 890
= 0 318
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 307 1046
imp 1047 89
imp 1048 809
imp 968 1049
all 1050
all 1051
imp 1052 89
all 1053
imp 1054 89
hyp
spec 1037 0 1056
* 168 0
s 1058
= 7 1059
imp 1060 89
all 1061
imp 1062 89
* 1 1059
+ 1064 5
= 0 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 1063 1070
imp 1071 89
imp 1072 959
imp 968 1073
all 1074
all 1075
spec 1053 0 1056
= 169 17
imp 1078 89
all 1079
imp 1080 89
spec 181 5 1056
= 2 17
imp 1083 89
all 1084
imp 1085 89
= 665 0
imp 1087 89
all 1088
imp 1089 89
= 665 5
imp 1091 89
all 1092
imp 1093 89
imp 97 1094
imp 1090 1095
= 562 17
imp 1097 89
all 1098
imp 1099 89
= 562 5
imp 1101 89
all 1102
imp 1103 89
imp 108 1104
imp 1100 1105
all 1106
spec 125 6 1056
spec 1107 0 1108
spec 1096 5 1109
mp 968 1110 1056
spec 97 5 1056
mp 1086 1111 1112
mp 1081 1082 1113
intro 1114
dne 1115
intro 1116
intro 1117
gen 1118
gen 1119
mp 1076 1077 1120
intro 1121
mp 1055 1057 1122
intro 1123
intro 1124
mp 1040 1041 1125
imp 1029 89
all 1127
imp 1128 89
imp 287 1129
spec 1130 1 1056
= 25 168
imp 1132 89
all 1133
imp 1134 89
imp 121 186
imp 740 1136
= 665 17
imp 1138 89
all 1139
imp 1140 89
imp 108 1094
imp 1141 1142
all 1143
spec 125 193 1056
spec 1144 5 1145
spec 1137 6 1146
mp 379 1147 1056
spec 102 5 1056
mp 1135 1148 1149
mp 894 1131 1150
intro 1151
gen 1152
mp 814 1056 1153
s 512
= 169 1155
imp 1156 89
all 1157
imp 1158 89
= 5 519
= 1 512
imp 1160 1161
imp 1160 89
= 169 833
imp 1164 89
all 1165
imp 1166 89
imp 1167 766
+ 833 1
= 1169 17
imp 1170 89
all 1171
imp 1172 89
imp 1173 773
imp 1174 89
imp 1168 1175
imp 1176 89
* 168 840
s 1178
= 7 1179
imp 1180 89
all 1181
imp 1182 89
v n12
* 1 1179
+ 1185 5
= 1184 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1183 1191
imp 1192 89
= 7 723
imp 1194 89
all 1195
imp 1196 89
imp 1197 782
= 824 5
imp 1199 89
all 1200
imp 1201 89
imp 1202 789
imp 1203 89
imp 1198 1204
imp 1205 89
imp 1206 89
imp 1193 1207
imp 1208 89
imp 1209 89
imp 1177 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1163 1218
imp 1219 89
imp 1162 1220
imp 1221 89
imp 325 1222
imp 1159 1223
all 1224
all 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
s 519
= 169 1233
imp 1234 89
all 1235
imp 1236 89
= 5 690
= 1 519
imp 1238 1239
imp 1238 89
= 169 840
imp 1242 89
all 1243
imp 1244 89
imp 1245 766
+ 840 1
= 1247 17
imp 1248 89
all 1249
imp 1250 89
imp 1251 773
imp 1252 89
imp 1246 1253
imp 1254 89
* 168 1184
s 1256
= 7 1257
imp 1258 89
all 1259
imp 1260 89
v n13
* 1 1257
+ 1263 5
= 1262 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 1261 1269
imp 1270 89
= 7 833
imp 1272 89
all 1273
imp 1274 89
imp 1275 782
= 1169 5
imp 1277 89
all 1278
imp 1279 89
imp 1280 789
imp 1281 89
imp 1276 1282
imp 1283 89
imp 1284 89
imp 1271 1285
imp 1286 89
imp 1287 89
imp 1255 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1241 1296
imp 1297 89
imp 1240 1298
imp 1299 89
imp 325 1300
imp 1237 1301
all 1302
all 1303
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
= 112 364
imp 1311 970
imp 1311 89
= 364 5
imp 976 1314
= 364 6
imp 981 1316
imp 1317 89
imp 1315 1318
imp 1319 89
imp 1320 1017
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1313 1328
imp 1329 89
imp 1312 1330
imp 1331 89
imp 1332 89
all 1333
= 665 283
imp 1335 89
all 1336
imp 1337 89
= 7 561
imp 1339 89
all 1340
imp 1341 89
imp 879 89
all 1343
imp 1344 89
imp 1342 1345
spec 1346 17 1056
spec 92 168 1056
mp 1338 1347 1348
s 690
= 169 1350
imp 1351 89
all 1352
imp 1353 89
= 5 723
= 1 690
imp 1355 1356
imp 1355 89
= 169 1184
imp 1359 89
all 1360
imp 1361 89
imp 1362 766
+ 1184 1
= 1364 17
imp 1365 89
all 1366
imp 1367 89
imp 1368 773
imp 1369 89
imp 1363 1370
imp 1371 89
* 168 1262
s 1373
= 7 1374
imp 1375 89
all 1376
imp 1377 89
v n14
* 1 1374
+ 1380 5
= 1379 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1378 1386
imp 1387 89
= 7 840
imp 1389 89
all 1390
imp 1391 89
imp 1392 782
= 1247 5
imp 1394 89
all 1395
imp 1396 89
imp 1397 789
imp 1398 89
imp 1393 1399
imp 1400 89
imp 1401 89
imp 1388 1402
imp 1403 89
imp 1404 89
imp 1372 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1358 1413
imp 1414 89
imp 1357 1415
imp 1416 89
imp 325 1417
imp 1354 1418
all 1419
all 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
* 1155 5
s 1428
= 665 1429
imp 1430 89
all 1431
imp 1432 89
* 1 1429
+ 1434 112
= 17 1435
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 1433 1440
imp 1441 89
imp 528 325
imp 976 1443
all 1444
all 1445
imp 1446 89
imp 1442 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
* 1233 5
s 1455
= 665 1456
imp 1457 89
all 1458
imp 1459 89
* 1 1456
+ 1461 112
= 17 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1460 1467
imp 1468 89
imp 822 700
all 1470
all 1471
imp 1472 89
imp 1469 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 732 325
imp 683 1482
all 1483
all 1484
imp 1485 89
imp 679 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
all 1494
= 833 692
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
imp 689 1500
imp 1501 89
imp 1502 325
imp 683 1503
all 1504
all 1505
imp 1506 89
imp 679 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
all 1515
all 1516
spec 715 17 1056
spec 1517 5 1518
spec 1495 112 1519
spec 1481 1 1520
s 723
= 169 1522
imp 1523 89
all 1524
imp 1525 89
= 5 833
= 1 723
imp 1527 1528
imp 1527 89
= 169 1262
imp 1531 89
all 1532
imp 1533 89
imp 1534 766
+ 1262 1
= 1536 17
imp 1537 89
all 1538
imp 1539 89
imp 1540 773
imp 1541 89
imp 1535 1542
imp 1543 89
* 168 1379
s 1545
= 7 1546
imp 1547 89
all 1548
imp 1549 89
v n15
* 1 1546
+ 1552 5
= 1551 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1550 1558
imp 1559 89
= 7 1184
imp 1561 89
all 1562
imp 1563 89
imp 1564 782
= 1364 5
imp 1566 89
all 1567
imp 1568 89
imp 1569 789
imp 1570 89
imp 1565 1571
imp 1572 89
imp 1573 89
imp 1560 1574
imp 1575 89
imp 1576 89
imp 1544 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1530 1585
imp 1586 89
imp 1529 1587
imp 1588 89
imp 325 1589
imp 1526 1590
all 1591
all 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
s 833
= 169 1600
imp 1601 89
all 1602
imp 1603 89
= 5 840
= 1 833
imp 1605 1606
imp 1605 89
= 169 1379
imp 1609 89
all 1610
imp 1611 89
imp 1612 766
+ 1379 1
= 1614 17
imp 1615 89
all 1616
imp 1617 89
imp 1618 773
imp 1619 89
imp 1613 1620
imp 1621 89
* 168 1551
s 1623
= 7 1624
imp 1625 89
all 1626
imp 1627 89
v n16
* 1 1624
+ 1630 5
= 1629 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1628 1636
imp 1637 89
= 7 1262
imp 1639 89
all 1640
imp 1641 89
imp 1642 782
= 1536 5
imp 1644 89
all 1645
imp 1646 89
imp 1647 789
imp 1648 89
imp 1643 1649
imp 1650 89
imp 1651 89
imp 1638 1652
imp 1653 89
imp 1654 89
imp 1622 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1608 1663
imp 1664 89
imp 1607 1665
imp 1666 89
imp 325 1667
imp 1604 1668
all 1669
all 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
= 364 318
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 307 1682
imp 1683 89
imp 1684 1589
imp 1526 1685
all 1686
all 1687
imp 1688 89
all 1689
imp 1690 89
spec 1675 5 1056
spec 1689 1 1056
= 665 723
imp 1694 89
all 1695
imp 1696 89
* 283 519
s 1698
= 7 1699
imp 1700 89
all 1701
imp 1702 89
* 1 1699
+ 1704 5
= 690 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1703 1710
imp 1711 89
= 17 833
imp 1713 1528
imp 1713 89
= 127 5
imp 1534 1716
= 127 6
imp 1540 1718
imp 1719 89
imp 1717 1720
imp 1721 89
imp 1722 1577
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1715 1730
imp 1731 89
imp 1714 1732
imp 1733 89
imp 1712 1734
imp 1697 1735
imp 732 1667
imp 1167 1737
all 1738
spec 1739 5 1056
spec 1736 1 1740
mp 976 1741 1056
= 7 381
imp 1743 89
all 1744
imp 1745 89
* 1 381
+ 1747 5
= 512 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1746 1753
imp 1754 89
imp 732 1755
imp 1167 1756
all 1757
all 1758
imp 1000 528
imp 1245 1760
all 1761
all 1762
imp 624 1712
imp 1697 1764
imp 1763 1765
imp 849 699
imp 1362 1767
all 1768
all 1769
imp 1755 732
imp 1167 1771
imp 1770 1772
all 1773
imp 1193 732
imp 511 1775
all 1776
all 1777
imp 528 1000
imp 740 1779
imp 1778 1780
all 1781
all 1782
= 833 521
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 518 1788
imp 1789 89
imp 1271 1790
imp 511 1791
all 1792
all 1793
= 690 643
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 641 1799
imp 1800 89
imp 1801 849
imp 740 1802
imp 1794 1803
all 1804
all 1805
all 1806
imp 1388 528
imp 511 1808
all 1809
all 1810
imp 747 1193
imp 740 1812
imp 1811 1813
all 1814
all 1815
all 1816
all 1817
= 1551 725
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 722 1823
imp 1824 89
imp 1825 528
imp 511 1826
all 1827
all 1828
= 1262 521
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 518 1834
imp 1835 89
imp 747 1836
imp 740 1837
imp 1829 1838
all 1839
all 1840
all 1841
all 1842
all 1843
spec 756 512 1056
spec 1844 364 1845
spec 1818 112 1846
spec 1807 17 1847
spec 1783 519 1848
spec 1774 5 1849
spec 1766 1 1850
mp 1759 1851 1056
mp 976 1852 1056
mp 325 1853 1056
mp 528 1742 1854
intro 1855
= 25 690
imp 1857 89
all 1858
imp 1859 89
imp 782 89
imp 1861 1094
imp 121 1862
spec 210 5 1056
spec 1863 519 1864
= 665 6
imp 1866 89
all 1867
imp 1868 89
imp 1869 121
spec 252 5 1056
spec 1870 519 1871
mp 1354 1872 1056
mp 1860 1865 1873
mp 1163 1874 1056
mp 976 1856 1875
mp 1417 1056 1876
intro 1877
imp 1606 1355
imp 1606 89
imp 1534 37
= 17 6
imp 1540 1882
imp 1883 89
imp 1881 1884
imp 1885 89
= 112 1
imp 1564 1887
= 112 193
imp 1569 1889
imp 1890 89
imp 1888 1891
imp 1892 89
imp 1893 89
imp 1560 1894
imp 1895 89
imp 1896 89
imp 1886 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1880 1905
imp 1906 89
imp 1879 1907
imp 1908 89
refl 5
law 1910
subst 918 5 519 1056 1911
= 690 833
imp 1913 1528
imp 1913 89
= 833 5
imp 1534 1916
= 833 6
imp 1540 1918
imp 1919 89
imp 1917 1920
imp 1921 89
imp 1922 1577
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1915 1930
imp 1931 89
imp 1914 1932
imp 1933 89
* 1350 112
s 1935
= 7 1936
imp 1937 89
all 1938
imp 1939 89
* 1 1936
+ 1941 5
= 127 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 1940 1947
imp 1948 89
+ 563 1
= 1950 1936
imp 1951 89
all 1952
imp 1953 89
+ 1941 364
= 127 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1954 1960
imp 1961 89
+ 1155 1
* 1522 127
s 1964
= 1963 1965
imp 1966 89
all 1967
imp 1968 89
* 1 1965
+ 1970 512
= 364 1971
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
imp 1969 1976
imp 1977 89
= 7 1965
imp 1979 89
all 1980
imp 1981 89
+ 1970 5
= 364 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1982 1988
imp 1989 89
= 364 1
imp 1990 1991
imp 1978 1992
* 1600 364
s 1994
= 169 1995
imp 1996 89
all 1997
imp 1998 89
* 1 1995
+ 2000 17
= 512 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 1999 2006
imp 2007 89
= 7 1995
imp 2009 89
all 2010
imp 2011 89
+ 2000 5
= 512 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2012 2018
imp 2019 89
imp 2020 104
imp 2008 2021
all 2022
* 283 512
s 2024
= 169 2025
imp 2026 89
all 2027
imp 2028 89
* 1 2025
+ 2030 17
= 519 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2029 2036
imp 2037 89
= 7 2025
imp 2039 89
all 2040
imp 2041 89
+ 2030 5
= 519 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2042 2048
imp 2049 89
imp 2050 104
imp 2038 2051
all 2052
all 2053
= 690 462
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 460 2059
imp 2060 89
= 690 617
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 616 2066
imp 2067 89
imp 2068 104
imp 2061 2069
all 2070
all 2071
all 2072
spec 630 112 1056
spec 2073 17 2074
spec 2054 519 2075
spec 2023 127 2076
spec 1993 1 2077
mp 1962 2078 1056
= 169 425
imp 2080 89
all 2081
imp 2082 89
* 1 425
+ 2084 17
= 364 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2083 2090
imp 2091 89
subst 2092 5 519 1056 1056
mp 1949 2079 2093
subst 1934 127 1 2094 1056
subst 1909 519 5 1912 2095
mp 1417 1056 2096
intro 2097
mp 1163 1878 2098
intro 2099
dne 2100
intro 2101
intro 2102
gen 2103
gen 2104
mp 1421 1693 2105
intro 2106
mp 1691 1692 2107
intro 2108
intro 2109
mp 1446 1056 1056
intro 2111
intro 2112
mp 1448 1056 2113
intro 2114
dne 2115
mp 1446 2110 2116
intro 2117
mp 1442 1056 1056
intro 2119
intro 2120
mp 1448 1056 2121
intro 2122
dne 2123
mp 1442 2118 2124
intro 2125
mp 1449 2126 1056
mp 1677 1056 2127
intro 2128
gen 2129
mp 1451 1056 2130
intro 2131
dne 2132
mp 1599 1056 2133
intro 2134
gen 2135
mp 1454 1521 2136
intro 2137
dne 2138
mp 1427 1056 2139
intro 2140
gen 2141
mp 1334 1349 2142
intro 2143
dne 2144
mp 1310 1056 2145
intro 2146
gen 2147
mp 885 1056 2148
intro 2149
dne 2150
mp 1232 1056 2151
intro 2152
gen 2153
mp 888 1154 2154
intro 2155
dne 2156
intro 2157
intro 2158
gen 2159
mp 912 1126 2160
gen 2161
gen 2162
gen 2163
gen 2164
intro 2165
imp 1712 89
all 2167
imp 732 89
all 2169
imp 2170 89
= 833 318
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 307 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
all 2181
spec 335 512 1056
spec 2182 364 2183
spec 2171 5 2184
= 169 1699
imp 2186 89
all 2187
imp 2188 89
+ 1704 17
= 690 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2189 2195
imp 2196 89
* 561 690
s 2198
= 7 2199
imp 2200 89
all 2201
imp 2202 89
* 1 2199
+ 2204 5
= 723 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2203 2210
imp 2211 89
= 169 384
imp 2213 89
all 2214
imp 2215 89
* 1 384
+ 2217 17
= 512 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 2216 2223
imp 2224 89
= 7 384
imp 2226 89
all 2227
imp 2228 89
+ 2217 5
= 512 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2229 2235
imp 2236 89
* 561 512
s 2238
= 169 2239
imp 2240 89
all 2241
imp 2242 89
* 1 2239
+ 2244 17
= 519 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 2243 2250
imp 2251 89
= 7 2239
imp 2253 89
all 2254
imp 2255 89
+ 2244 5
= 519 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
imp 2264 104
imp 2252 2265
* 563 519
s 2267
= 169 2268
imp 2269 89
all 2270
imp 2271 89
* 1 2268
+ 2273 17
= 690 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2272 2279
imp 2280 89
= 7 2268
imp 2282 89
all 2283
imp 2284 89
+ 2273 5
= 690 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2285 2291
imp 2292 89
imp 2293 104
imp 2281 2294
all 2295
* 283 690
s 2297
= 169 2298
imp 2299 89
all 2300
imp 2301 89
* 1 2298
+ 2303 17
= 723 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2302 2309
imp 2310 89
= 7 2298
imp 2312 89
all 2313
imp 2314 89
+ 2303 5
= 723 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2315 2321
imp 2322 89
imp 2323 104
imp 2311 2324
all 2325
all 2326
= 833 462
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 460 2332
imp 2333 89
= 833 617
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 616 2339
imp 2340 89
imp 2341 104
imp 2334 2342
all 2343
all 2344
all 2345
spec 630 364 1056
spec 2346 127 2347
spec 2327 17 2348
spec 2296 1 2349
spec 2266 5 2350
= 665 127
imp 2352 89
all 2353
imp 2354 89
= 562 364
imp 2356 89
all 2357
imp 2358 89
imp 2212 2264
imp 2359 2360
imp 1000 699
imp 683 2362
all 2363
spec 2364 17 1056
spec 2361 1 2365
mp 2355 2366 1056
mp 1712 2367 1056
mp 2237 2351 2368
mp 2225 2369 1056
subst 2212 1 5 2370 1056
mp 2197 1056 2371
intro 2372
gen 2373
mp 2168 2185 2374
intro 2375
dne 2376
intro 2377
intro 2378
intro 2379
gen 2380
gen 2381
gen 2382
gen 2383
gen 2384
gen 2385
gen 2386
mp 757 2166 2387
intro 2388
imp 363 268
imp 229 2390
all 2391
+ 364 17
+ 2393 1
= 2394 5
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
imp 2401 89
imp 229 2402
imp 2403 89
imp 2404 89
all 2405
+ 512 112
+ 2407 1
= 2408 5
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 271 2413
imp 2414 89
imp 2415 89
imp 229 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
spec 281 113 1056
spec 2421 5 2422
* 563 5
s 2424
= 562 2425
imp 2426 89
all 2427
imp 2428 89
* 1 2425
+ 2430 127
= 17 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2429 2436
imp 2437 89
imp 765 1482
all 2439
all 2440
imp 2441 89
imp 2438 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 699 650
imp 683 2451
all 2452
all 2453
imp 2454 89
all 2455
= 8 364
imp 2457 89
all 2458
imp 2459 89
imp 2460 268
imp 229 2461
all 2462
imp 732 650
imp 765 2464
all 2465
all 2466
imp 2467 89
all 2468
imp 2469 89
imp 788 2470
imp 2463 2471
imp 229 2472
imp 1000 650
imp 511 2474
all 2475
all 2476
imp 2477 89
all 2478
imp 2479 89
imp 1009 2480
imp 271 2481
imp 229 2482
all 2483
= 840 521
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 518 2489
imp 2490 89
imp 2491 650
imp 511 2492
all 2493
all 2494
imp 2495 89
all 2496
imp 2497 89
imp 859 2498
imp 271 2499
imp 229 2500
all 2501
all 2502
spec 663 127 1056
spec 2503 112 2504
spec 2484 17 2505
spec 2473 1 2506
mp 229 2507 1056
mp 2392 2508 1056
= 935 2393
imp 2510 89
all 2511
imp 2512 89
= 784 2407
imp 2514 89
all 2515
imp 2516 89
imp 2412 788
imp 2517 2518
imp 108 1009
imp 772 2520
all 2521
+ 127 5
spec 125 127 1056
spec 2522 2523 2524
spec 2519 1 2525
= 2523 2523
spec 2511 5 1056
refl 2523
law 2529
mp 2527 2528 2530
intro 2531
mp 2513 2526 2532
mp 2398 2533 1056
mp 939 2509 2534
= 1950 1429
imp 2536 89
all 2537
imp 2538 89
+ 1434 364
= 17 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2539 2545
imp 2546 89
imp 1000 325
imp 976 2548
all 2549
all 2550
imp 2551 89
imp 2547 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
* 563 112
s 2561
= 562 2562
imp 2563 89
all 2564
imp 2565 89
* 1 2562
+ 2567 127
= 5 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2566 2573
imp 2574 89
= 127 1748
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 1746 2580
imp 2581 89
= 112 1748
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 1746 2587
imp 2588 89
imp 2582 2589
imp 765 2590
all 2591
all 2592
imp 2593 89
imp 2575 2594
imp 2595 89
imp 2596 89
all 2597
imp 2460 416
imp 229 2599
all 2600
= 8 512
imp 2602 89
all 2603
imp 2604 89
imp 2605 497
imp 229 2606
all 2607
* 1155 127
s 2609
= 169 2610
imp 2611 89
all 2612
imp 2613 89
* 1 2610
+ 2615 17
= 5 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2614 2621
imp 2622 89
= 364 521
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 518 2628
imp 2629 89
imp 2630 535
imp 976 2631
all 2632
all 2633
imp 2634 89
imp 2623 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 264 2640
imp 2608 2641
imp 493 2642
imp 264 368
imp 229 2644
all 2645
= 5 2218
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2216 2651
imp 2652 89
= 512 692
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 689 2658
imp 2659 89
= 112 692
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 689 2665
imp 2666 89
imp 2660 2667
imp 511 2668
all 2669
all 2670
imp 2671 89
imp 2653 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 363 2677
imp 2646 2678
imp 359 2679
all 2680
spec 551 1 1056
spec 550 5 2682
spec 2681 112 2683
spec 2643 17 2684
mp 225 2685 1056
mp 2601 2686 1056
= 2408 17
imp 2688 89
all 2689
imp 2690 89
= 113 2407
imp 2692 89
all 2693
imp 2694 89
+ 519 127
= 128 2696
imp 2697 89
all 2698
imp 2699 89
+ 2696 1
= 2701 5
imp 2702 89
all 2703
imp 2704 89
imp 2705 635
imp 2700 2706
= 935 17
imp 2708 89
all 2709
imp 2710 89
imp 108 939
imp 2711 2712
all 2713
spec 125 17 1056
spec 2714 2393 2715
spec 2707 5 2716
+ 17 364
= 2718 2393
spec 2693 364 1056
+ 1 112
= 113 2721
spec 15 17 1056
spec 2722 364 2723
mp 2719 2720 2724
intro 2725
mp 2695 2717 2726
mp 2691 2727 1056
mp 117 2687 2728
= 1963 1456
imp 2730 89
all 2731
imp 2732 89
+ 1461 512
= 17 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2733 2739
imp 2740 89
imp 849 325
imp 822 2742
all 2743
all 2744
imp 2745 89
imp 2741 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
spec 2752 1 1056
imp 732 2589
imp 765 2756
all 2757
all 2758
imp 2759 89
imp 2575 2760
imp 2761 89
spec 2555 17 1056
mp 2575 1056 1056
= 665 690
imp 2765 89
all 2766
imp 2767 89
= 364 2043
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2042 2773
imp 2774 89
= 127 2043
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
imp 2042 2780
imp 2781 89
imp 2775 2782
imp 2768 2783
= 364 692
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 689 2789
imp 2790 89
imp 2660 2791
imp 822 2792
all 2793
spec 2794 5 1056
spec 2784 1 2795
mp 765 2796 1056
* 283 723
s 2798
= 7 2799
imp 2800 89
all 2801
imp 2802 89
* 1 2799
+ 2804 5
= 833 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2803 2810
imp 2811 89
imp 2812 2775
imp 2768 2813
imp 849 2660
imp 822 2815
all 2816
spec 2817 5 1056
spec 2814 1 2818
mp 765 2819 1056
mp 732 2820 1056
mp 2582 2797 2821
intro 2822
intro 2823
gen 2824
gen 2825
mp 2759 2764 2826
intro 2827
mp 2762 2763 2828
intro 2829
mp 2557 2755 2830
intro 2831
intro 2832
mp 2593 1056 1056
intro 2834
intro 2835
mp 2595 1056 2836
intro 2837
dne 2838
mp 2593 2833 2839
intro 2840
intro 2764
intro 2842
mp 2595 1056 2843
intro 2844
dne 2845
mp 2575 2841 2846
intro 2847
mp 2596 2848 1056
mp 2754 1056 2849
intro 2850
gen 2851
mp 2598 2729 2852
intro 2853
dne 2854
mp 2560 1056 2855
intro 2856
gen 2857
mp 2456 2535 2858
intro 2859
dne 2860
intro 2861
mp 2398 1056 1056
intro 2863
intro 2864
mp 2400 1056 2865
intro 2866
dne 2867
mp 2398 2862 2868
intro 2869
mp 2392 1056 1056
intro 2871
intro 2872
mp 2400 1056 2873
intro 2874
dne 2875
mp 2392 2870 2876
intro 2877
mp 2401 1056 1056
intro 2879
intro 2880
mp 2403 1056 2881
intro 2882
dne 2883
mp 2401 2878 2884
intro 2885
mp 229 1056 1056
intro 2887
intro 2888
mp 2403 1056 2889
intro 2890
dne 2891
mp 229 2886 2892
intro 2893
mp 2404 2894 1056
mp 2450 1056 2895
intro 2896
gen 2897
mp 2406 2423 2898
intro 2899
dne 2900
gen 2901
gen 2902
gen 2903
gen 2904
mp 716 2389 2905
intro 2906
= 169 127
imp 2908 89
all 2909
imp 2910 89
imp 699 2589
imp 2911 2912
all 2913
all 2914
imp 2915 89
all 2916
imp 2917 89
imp 264 2918
all 2919
= 25 17
imp 2921 89
all 2922
imp 2923 89
spec 2919 5 1056
spec 92 5 1056
mp 2924 2925 2926
intro 2927
= 169 561
imp 2929 89
all 2930
imp 2931 89
imp 2932 2912
all 2933
all 2934
imp 2935 89
all 2936
imp 2937 89
imp 423 2938
imp 2919 2939
all 2940
imp 968 651
all 2942
all 2943
imp 2944 89
all 2945
imp 2946 89
imp 1086 2947
ind 2919
imp 1755 1048
imp 968 2950
all 2951
all 2952
spec 2945 0 1056
mp 2953 2954 1120
intro 2955
intro 2956
mp 2948 2949 2957
mp 264 1056 1056
imp 732 535
imp 900 2960
all 2961
all 2962
imp 2963 89
all 2964
imp 2965 89
imp 2050 89
all 2967
imp 699 89
all 2969
imp 2970 89
= 723 318
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 307 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
all 2981
spec 335 364 1056
spec 2982 127 2983
spec 2971 5 2984
imp 1000 2667
imp 1159 2986
all 2987
all 2988
imp 2989 89
all 2990
imp 2991 89
* 561 364
s 2993
= 169 2994
imp 2995 89
all 2996
imp 2997 89
* 1 2994
+ 2999 17
= 5 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2998 3005
imp 3006 89
imp 2791 2667
imp 683 3008
all 3009
all 3010
imp 3011 89
imp 3007 3012
imp 3013 89
imp 3014 89
all 3015
= 216 364
imp 3017 89
all 3018
imp 3019 89
= 59 512
imp 3021 89
all 3022
imp 3023 89
imp 2460 3024
imp 229 3025
all 3026
* 563 512
s 3028
= 169 3029
imp 3030 89
all 3031
imp 3032 89
* 1 3029
+ 3034 17
= 5 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3033 3040
imp 3041 89
= 512 725
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 722 3047
imp 3048 89
= 112 725
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 722 3054
imp 3055 89
imp 3049 3056
imp 765 3057
all 3058
all 3059
imp 3060 89
imp 3042 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 2460 3066
imp 3027 3067
imp 3020 3068
= 216 512
imp 3070 89
all 3071
imp 3072 89
= 59 519
imp 3074 89
all 3075
imp 3076 89
imp 264 3077
imp 229 3078
all 3079
= 5 2190
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
imp 2189 3085
imp 3086 89
= 519 993
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 991 3092
imp 3093 89
= 112 993
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 991 3099
imp 3100 89
imp 3094 3101
imp 511 3102
all 3103
all 3104
imp 3105 89
imp 3087 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 2605 3111
imp 3080 3112
imp 3073 3113
all 3114
= 690 521
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 518 3120
imp 3121 89
imp 3122 535
imp 511 3123
all 3124
all 3125
imp 3126 89
imp 507 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 264 3132
imp 500 3133
imp 493 3134
all 3135
all 3136
spec 551 5 1056
spec 3137 112 3138
spec 3115 17 3139
spec 3069 1 3140
mp 359 3141 1056
= 8 519
imp 3143 89
all 3144
imp 3145 89
imp 3146 3024
imp 229 3147
spec 3148 1 1056
mp 229 3149 1056
= 128 512
imp 3151 89
all 3152
imp 3153 89
= 25 364
imp 3155 89
all 3156
imp 3157 89
imp 939 108
imp 3158 3159
spec 125 1 1056
spec 124 112 3161
spec 3160 364 3162
mp 363 3163 1056
mp 3154 3164 1056
mp 2605 3150 3165
intro 3166
intro 3167
gen 3168
mp 371 3142 3169
= 768 127
imp 3171 89
all 3172
imp 3173 89
imp 859 108
imp 1860 3175
spec 124 512 3161
spec 3176 112 3177
* 561 519
s 3179
= 7 3180
imp 3181 89
all 3182
imp 3183 89
* 1 3180
+ 3185 5
= 690 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3184 3191
imp 3192 89
= 8 690
imp 3194 89
all 3195
imp 3196 89
imp 3193 3197
= 8 723
imp 3199 89
all 3200
imp 3201 89
imp 732 3202
all 3203
= 8 833
imp 3205 89
all 3206
imp 3207 89
imp 2178 3208
all 3209
all 3210
spec 556 512 1056
spec 3211 364 3212
spec 3204 17 3213
spec 3198 1 3214
mp 2050 3215 1056
mp 3146 3178 3216
mp 3174 3217 1056
mp 363 3170 3218
imp 849 3056
imp 1237 3220
all 3221
all 3222
imp 3223 89
all 3224
imp 3225 89
spec 3224 1 1056
= 665 519
imp 3228 89
all 3229
imp 3230 89
= 512 2316
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 2315 3236
imp 3237 89
= 127 2316
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 2315 3243
imp 3244 89
imp 3238 3245
imp 3231 3246
= 364 993
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
imp 991 3252
imp 3253 89
imp 3094 3254
imp 976 3255
all 3256
spec 3257 5 1056
spec 3247 1 3258
mp 683 3259 1056
* 283 833
s 3261
= 7 3262
imp 3263 89
all 3264
imp 3265 89
* 1 3262
+ 3267 5
= 840 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3266 3273
imp 3274 89
imp 3275 3238
imp 3231 3276
imp 1193 3094
imp 976 3278
all 3279
spec 3280 5 1056
spec 3277 1 3281
mp 683 3282 1056
mp 1000 3283 1056
mp 2791 3260 3284
intro 3285
= 25 512
imp 3287 89
all 3288
imp 3289 89
spec 1863 364 1864
spec 1870 364 1871
mp 1159 3292 1056
mp 3290 3291 3293
mp 972 3294 1056
mp 683 3286 3295
mp 2667 1056 3296
intro 3297
* 6 690
s 3299
= 169 3300
imp 3301 89
all 3302
imp 3303 89
* 1 3300
+ 3305 17
= 127 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3304 3311
imp 3312 89
subst 918 5 364 1056 1911
* 1155 723
s 3315
= 7 3316
imp 3317 89
all 3318
imp 3319 89
* 1 3316
+ 3321 5
= 833 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3320 3327
imp 3328 89
* 1233 690
s 3330
= 7 3331
imp 3332 89
all 3333
imp 3334 89
* 1 3331
+ 3336 5
= 127 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 3335 3342
imp 3343 89
= 562 3316
imp 3345 89
all 3346
imp 3347 89
+ 3321 127
= 833 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3348 3354
imp 3355 89
* 1233 833
s 3357
= 1950 3358
imp 3359 89
all 3360
imp 3361 89
* 1 3358
+ 3363 364
= 840 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3362 3369
imp 3370 89
= 7 3358
imp 3372 89
all 3373
imp 3374 89
+ 3363 5
= 840 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3375 3381
imp 3382 89
= 127 1
imp 3383 3384
imp 3371 3385
* 1350 840
s 3387
= 169 3388
imp 3389 89
all 3390
imp 3391 89
* 1 3388
+ 3393 17
= 1184 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3392 3399
imp 3400 89
= 7 3388
imp 3402 89
all 3403
imp 3404 89
+ 3393 5
= 1184 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3405 3411
imp 3412 89
imp 3413 104
imp 3401 3414
all 3415
* 283 1184
s 3417
= 169 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 17
= 1262 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
= 7 3418
imp 3432 89
all 3433
imp 3434 89
+ 3423 5
= 1262 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3435 3441
imp 3442 89
imp 3443 104
imp 3431 3444
all 3445
all 3446
= 1379 462
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 460 3452
imp 3453 89
= 1379 617
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 616 3459
imp 3460 89
imp 3461 104
imp 3454 3462
all 3463
all 3464
all 3465
spec 630 723 1056
spec 3466 690 3467
spec 3447 364 3468
spec 3416 112 3469
spec 3386 1 3470
mp 3356 3471 1056
mp 3329 3472 1056
subst 3344 112 1 3473 1056
intro 3474
* 6 833
s 3476
= 169 3477
imp 3478 89
all 3479
imp 3480 89
* 1 3477
+ 3482 17
= 840 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3481 3488
imp 3489 89
refl 364
law 3491
subst 1161 364 5 3314 3492
subst 3490 5 364 3493 1056
mp 3329 3475 3494
subst 3313 364 5 3314 3495
mp 2667 1056 3496
intro 3497
mp 972 3298 3498
intro 3499
dne 3500
intro 3501
intro 3502
gen 3503
gen 3504
mp 2989 3227 3505
intro 3506
intro 3507
mp 3011 1056 1056
intro 3509
intro 3510
mp 3013 1056 3511
intro 3512
dne 3513
mp 3011 3508 3514
intro 3515
mp 3007 1056 1056
intro 3517
intro 3518
mp 3013 1056 3519
intro 3520
dne 3521
mp 3007 3516 3522
intro 3523
mp 3014 3524 1056
mp 3226 1056 3525
intro 3526
gen 3527
mp 3016 3219 3528
intro 3529
dne 3530
mp 2992 1056 3531
intro 3532
gen 3533
mp 2968 2985 3534
intro 3535
dne 3536
mp 2966 1056 3537
intro 3538
gen 3539
mp 2917 2959 3540
intro 3541
dne 3542
intro 3543
imp 186 108
imp 1135 3545
spec 124 193 3161
spec 3546 17 3547
spec 102 1 1056
mp 102 3548 3549
mp 423 3550 1056
mp 264 3544 3551
intro 3552
intro 3553
gen 3554
mp 2941 2958 3555
mp 2920 2928 3556
intro 3557
intro 3558
intro 3559
gen 3560
gen 3561
gen 3562
gen 3563
mp 664 2907 3564
intro 3565
+ 470 5
= 3567 364
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 616 3572
imp 3573 89
+ 470 17
= 3575 364
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 460 3580
imp 3581 89
= 665 2994
imp 3583 89
all 3584
imp 3585 89
* 2994 1
+ 3587 112
= 3588 512
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3586 3593
imp 3594 89
= 7 2994
imp 3596 89
all 3597
imp 3598 89
+ 3587 5
= 3600 512
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3599 3605
imp 3606 89
imp 3607 782
imp 3595 3608
* 3029 1
+ 3610 17
= 3611 519
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 3033 3616
imp 3617 89
= 7 3029
imp 3619 89
all 3620
imp 3621 89
+ 3610 5
= 3623 519
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3622 3628
imp 3629 89
imp 3630 104
imp 3618 3631
all 3632
= 587 690
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 586 3638
imp 3639 89
= 289 690
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 287 3645
imp 3646 89
imp 3647 104
imp 3640 3648
all 3649
all 3650
spec 606 127 1056
spec 3651 302 3652
spec 3633 5 3653
spec 3609 1 3654
+ 2999 5
= 512 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3599 3661
imp 3662 89
imp 3663 3607
* 514 1
+ 3665 5
= 3666 519
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 518 3671
imp 3672 89
imp 528 3673
all 3674
= 690 318
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 307 3680
imp 3681 89
= 309 690
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 307 3687
imp 3688 89
imp 3682 3689
all 3690
all 3691
spec 611 127 1056
spec 3692 112 3693
spec 3675 17 3694
spec 3664 5 3695
mp 469 3696 1056
mp 3582 3655 3697
spec 3664 1 3695
mp 624 3699 1056
mp 3574 3698 3700
intro 3701
intro 3702
gen 3703
gen 3704
gen 3705
gen 3706
gen 3707
mp 631 3566 3708
intro 3709
mp 307 1056 1056
intro 3711
intro 3712
mp 324 1056 3713
intro 3714
dne 3715
mp 307 1056 3716
mp 322 1056 1056
intro 3718
intro 3719
mp 324 1056 3720
intro 3721
dne 3722
spec 3577 1 1056
* 428 5
+ 3725 17
= 3726 1
refl 127
law 3728
subst 816 127 318 1056 3729
= 3726 42
= 470 461
spec 66 303 1056
spec 3732 1 3733
refl 309
law 3735
subst 3731 308 317 3734 3736
subst 3727 318 127 3730 3737
mp 310 3724 3738
intro 3739
mp 3579 1056 3740
intro 3741
gen 3742
mp 321 3723 3743
intro 3744
dne 3745
mp 313 3717 3746
intro 3747
intro 3748
gen 3749
gen 3750
gen 3751
gen 3752
mp 612 3710 3753
intro 3754
imp 573 89
all 3756
= 112 17
+ 568 17
= 569 3759
+ 1 127
= 3761 2721
= 127 112
imp 3762 3763
+ 1 364
= 3765 13
imp 3766 1314
all 3767
spec 46 112 1056
spec 3768 17 3769
spec 3764 568 3770
* 563 17
+ 3772 127
= 3773 1
= 512 1
* 563 1
+ 3776 112
+ 3772 112
= 3777 3778
= 1 5
imp 264 782
imp 121 3781
spec 214 5 1056
spec 3782 1 3783
= 665 563
imp 3785 89
all 3786
imp 3787 89
= 562 1155
imp 3789 89
all 3790
imp 3791 89
+ 2424 112
= 3793 512
+ 3776 127
= 3795 512
imp 3796 204
imp 3794 3797
imp 3792 3798
= 1950 1233
imp 3800 89
all 3801
imp 3802 89
+ 1428 127
= 3804 519
* 1155 1
+ 3806 364
= 3807 519
imp 3808 204
imp 3805 3809
imp 3803 3810
all 3811
= 1963 1350
imp 3813 89
all 3814
imp 3815 89
+ 1455 364
= 3817 690
* 1233 1
+ 3819 17
= 3820 690
imp 3821 204
imp 3818 3822
imp 3816 3823
all 3824
all 3825
= 562 1522
imp 3827 89
all 3828
imp 3829 89
* 1350 5
+ 3831 112
= 3832 723
* 1350 1
+ 3834 17
= 3835 723
imp 3836 204
imp 3833 3837
imp 3830 3838
all 3839
all 3840
all 3841
= 569 833
= 572 833
imp 3844 204
imp 3843 3845
imp 567 3846
all 3847
all 3848
all 3849
all 3850
spec 581 364 1056
spec 3851 127 3852
spec 3842 17 3853
spec 3826 112 3854
spec 3812 1 3855
spec 3799 5 3856
mp 3788 3857 1056
mp 573 3858 1056
mp 570 3859 1056
mp 108 3784 3860
= 1950 1155
imp 3862 89
all 3863
imp 3864 89
= 3773 512
= 3777 512
imp 3867 264
imp 3866 3868
imp 3865 3869
= 1963 1233
imp 3871 89
all 3872
imp 3873 89
+ 1428 364
= 3875 519
+ 3806 127
= 3877 519
imp 3878 204
imp 3876 3879
imp 3874 3880
all 3881
+ 1233 1
= 3883 1350
imp 3884 89
all 3885
imp 3886 89
+ 1455 512
= 3888 690
imp 3889 3822
imp 3887 3890
all 3891
all 3892
spec 3842 112 3853
spec 3893 17 3894
spec 3882 5 3895
spec 3870 1 3896
mp 567 3897 1056
mp 570 3898 1056
mp 573 3899 1056
mp 204 3861 3900
subst 918 5 1 3901 1911
refl 1
law 3903
subst 3780 1 5 3902 3904
refl 3759
law 3906
subst 3779 5 1 3905 3907
= 1 3793
refl 572
law 3910
subst 3909 572 364 1056 3911
subst 3775 572 3759 3908 3912
subst 3774 364 3759 3913 1056
mp 3760 3771 3914
mp 3758 1056 3915
intro 3916
gen 3917
mp 3757 1056 3918
intro 3919
dne 3920
mp 37 1056 3921
intro 3922
gen 3923
mp 590 1056 3924
intro 3925
dne 3926
intro 3927
mp 598 1056 1056
intro 3929
intro 3930
mp 600 1056 3931
intro 3932
dne 3933
mp 598 3928 3934
intro 3935
mp 287 1056 1056
intro 3937
intro 3938
mp 600 1056 3939
intro 3940
dne 3941
mp 287 3936 3942
intro 3943
mp 601 3944 1056
intro 3945
mp 591 1056 1056
intro 3947
intro 3948
mp 593 1056 3949
intro 3950
dne 3951
mp 591 3946 3952
intro 3953
mp 586 1056 1056
intro 3955
intro 3956
mp 593 1056 3957
intro 3958
dne 3959
mp 586 3954 3960
intro 3961
mp 594 3962 1056
intro 3963
intro 3964
gen 3965
gen 3966
gen 3967
gen 3968
mp 607 3755 3969
intro 3970
s 3773
+ 3972 1
= 3973 3773
imp 3974 89
all 3975
imp 3976 89
spec 181 569 1056
+ 3793 1
= 3979 3773
imp 3980 89
all 3981
imp 3982 89
= 3973 3793
imp 3984 89
all 3985
imp 3986 89
* 1155 112
+ 3988 364
s 3989
+ 3990 1
* 1155 17
+ 3992 127
= 3991 3993
imp 3994 89
all 3995
imp 3996 89
+ 3993 1
= 3998 5
imp 3999 89
all 4000
imp 4001 89
= 3991 5
imp 4003 89
all 4004
imp 4005 89
imp 4002 4006
imp 3997 4007
* 1233 127
+ 4009 512
s 4010
+ 4011 1
= 4012 17
imp 4013 89
all 4014
imp 4015 89
= 4012 5
imp 4017 89
all 4018
imp 4019 89
imp 108 4020
imp 4016 4021
all 4022
s 569
spec 125 4024 1056
spec 4023 572 4025
spec 4008 569 4026
+ 3772 563
+ 4028 1
= 4029 3793
imp 4030 89
all 4031
imp 4032 89
= 3973 4028
imp 4034 89
all 4035
imp 4036 89
+ 3988 1155
= 3991 4038
imp 4039 89
all 4040
imp 4041 89
+ 4038 1
= 4043 5
imp 4044 89
all 4045
imp 4046 89
imp 4047 4006
imp 4042 4048
+ 568 561
spec 4023 4050 4025
spec 4049 572 4051
+ 3772 561
+ 4053 1
= 4054 4028
imp 4055 89
all 4056
imp 4057 89
= 3973 4053
imp 4059 89
all 4060
imp 4061 89
+ 3988 563
= 3991 4063
imp 4064 89
all 4065
imp 4066 89
+ 4063 1
= 4068 5
imp 4069 89
all 4070
imp 4071 89
imp 4072 4006
imp 4067 4073
+ 568 283
spec 4023 4075 4025
spec 4074 4050 4076
= 4024 4075
= 3972 1
imp 4079 4006
spec 110 4024 1056
spec 4080 4075 4081
= 1 4053
addS 568 112
law 4084
refl 4075
law 4086
subst 4083 4075 4024 4085 4087
mp 4078 4082 4088
mp 4062 4077 4089
+ 3772 1
= 4091 3772
imp 4092 89
all 4093
imp 4094 89
+ 3988 1
= 4096 3988
imp 4097 89
all 4098
imp 4099 89
= 1950 5
imp 4101 89
all 4102
imp 4103 89
+ 3988 5
= 4068 4105
imp 4106 89
all 4107
imp 4108 89
imp 4104 4109
imp 4100 4110
+ 4009 1
= 4112 4009
imp 4113 89
all 4114
imp 4115 89
+ 4009 17
+ 4117 1
+ 4009 5
= 4118 4119
imp 4120 89
all 4121
imp 4122 89
imp 108 4123
imp 4116 4124
all 4125
* 1350 364
+ 4127 1
= 4128 112
imp 4129 89
all 4130
imp 4131 89
+ 4127 17
+ 4133 1
= 4134 135
imp 4135 89
all 4136
imp 4137 89
imp 108 4138
imp 4132 4139
all 4140
all 4141
spec 144 568 1056
spec 4142 568 4143
spec 4126 283 4144
spec 4111 561 4145
spec 92 568 1056
mp 4095 4146 4147
mp 567 4148 1056
mp 4058 4090 4149
mp 4037 4052 4150
+ 2424 1
= 4152 3793
imp 4153 89
all 4154
imp 4155 89
= 4029 2424
imp 4157 89
all 4158
imp 4159 89
= 4043 3992
imp 4161 89
all 4162
imp 4163 89
+ 3992 1
= 4165 5
imp 4166 89
all 4167
imp 4168 89
imp 4169 4047
imp 4164 4170
+ 4009 1233
+ 4172 1
= 4173 17
imp 4174 89
all 4175
imp 4176 89
= 4173 5
imp 4178 89
all 4179
imp 4180 89
imp 108 4181
imp 4177 4182
all 4183
spec 125 4050 1056
spec 4184 571 4185
spec 4171 572 4186
* 563 168
+ 4188 1
= 4189 2424
imp 4190 89
all 4191
imp 4192 89
= 4029 4188
imp 4194 89
all 4195
imp 4196 89
* 1155 283
= 4043 4198
imp 4199 89
all 4200
imp 4201 89
+ 4198 1
= 4203 5
imp 4204 89
all 4205
imp 4206 89
imp 4207 4047
imp 4202 4208
* 561 6
spec 4184 4210 4185
spec 4209 571 4211
= 4050 4210
= 4028 1
imp 4214 4047
spec 110 4050 1056
spec 4215 4210 4216
= 1 4188
mulS 561 5
law 4219
refl 4210
law 4221
subst 4218 4210 4050 4220 4222
mp 4213 4217 4223
mp 4197 4212 4224
= 1950 563
imp 4226 89
all 4227
imp 4228 89
= 1963 1155
imp 4230 89
all 4231
imp 4232 89
= 4203 1428
imp 4234 89
all 4235
imp 4236 89
imp 1094 4237
imp 4233 4238
= 3883 1233
imp 4240 89
all 4241
imp 4242 89
* 1233 17
+ 4244 1
= 4245 1455
imp 4246 89
all 4247
imp 4248 89
imp 108 4249
imp 4243 4250
all 4251
+ 1350 1
= 4253 112
imp 4254 89
all 4255
imp 4256 89
* 1350 17
+ 4258 1
= 4259 148
imp 4260 89
all 4261
imp 4262 89
imp 108 4263
imp 4257 4264
all 4265
all 4266
spec 157 561 1056
spec 4267 561 4268
spec 4252 6 4269
spec 4239 1 4270
spec 92 561 1056
mp 4229 4271 4272
mp 186 4273 1056
mp 4193 4225 4274
mp 4160 4187 4275
= 572 572
spec 4154 17 1056
mp 4277 4278 3911
intro 4279
mp 4156 4276 4280
mp 4033 4151 4281
mp 3987 4027 4282
= 572 569
= 3793 1
imp 4285 4002
spec 110 572 1056
spec 4286 569 4287
= 1 3773
refl 569
law 4290
subst 4289 569 364 1056 4291
subst 4285 364 569 4292 1056
mp 4284 4288 4293
mp 3983 4283 4294
mp 3977 3978 4295
intro 4296
imp 204 89
spec 559 1 1056
spec 558 5 4299
mp 4298 4300 1056
mp 186 4297 4301
intro 4302
dne 4303
intro 4304
intro 4305
intro 4306
gen 4307
gen 4308
gen 4309
gen 4310
gen 4311
gen 4312
mp 582 3971 4313
intro 4314
imp 3780 89
spec 210 1 1056
spec 209 5 4317
imp 272 264
spec 206 5 1056
spec 4319 1 4320
mp 200 4321 1056
mp 204 4318 4322
imp 782 121
spec 110 5 1056
spec 4324 1 4325
subst 3780 1 5 1056 3904
mp 104 4326 4327
mp 108 1056 4328
intro 4329
mp 4316 4323 4330
intro 4331
gen 4332
gen 4333
mp 560 4315 4334
intro 4335
+ 5 317
= 4337 127
spec 3156 317 1056
* 5 428
+ 17 4340
= 4341 1
= 25 42
spec 15 5 1056
spec 4343 317 4344
subst 4342 318 127 3730 4345
mp 4338 4339 4346
intro 4347
mp 3158 1056 4348
intro 4349
gen 4350
mp 321 3723 4351
intro 4352
dne 4353
intro 4354
gen 4355
gen 4356
gen 4357
gen 4358
mp 557 4336 4359
intro 4360
= 7 127
imp 4362 89
all 4363
imp 4364 89
* 6 364
s 4366
* 4367 1
* 2994 17
s 4369
= 4368 4370
imp 4371 89
all 4372
imp 4373 89
imp 4365 4374
all 4375
imp 4376 89
all 4377
imp 204 368
imp 229 4379
all 4380
* 6 512
s 4382
* 4383 1
* 2025 17
s 4385
= 4384 4386
imp 4387 89
all 4388
imp 4389 89
imp 423 4390
all 4391
imp 4392 89
all 4393
imp 4394 89
imp 4381 4395
imp 359 4396
spec 442 17 1056
spec 4397 5 4398
mp 493 4399 1056
mp 500 4400 1056
+ 2999 112
= 5 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 3586 4407
imp 4408 89
imp 699 2667
imp 683 4410
all 4411
all 4412
imp 4413 89
imp 4409 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
s 3725
* 427 364
+ 4421 17
* 4420 4422
+ 364 4423
= 4424 462
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 460 4429
imp 4430 89
* 3029 112
s 4432
* 3028 519
+ 4434 127
* 4433 4435
+ 519 4436
= 4437 521
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 518 4442
imp 4443 89
imp 528 4444
imp 511 4445
all 4446
all 4447
imp 4448 89
imp 4431 4449
imp 4450 89
s 308
* 302 127
+ 4453 5
* 4452 4454
+ 127 4455
spec 4417 4456 1056
= 25 427
imp 4458 89
all 4459
imp 4460 89
imp 121 1869
spec 175 5 1056
spec 4462 302 4463
= 128 427
imp 4465 89
all 4466
imp 4467 89
= 25 127
imp 4469 89
all 4470
imp 4471 89
= 113 364
imp 4473 89
all 4474
imp 4475 89
imp 939 121
imp 4476 4477
= 128 17
imp 4479 89
all 4480
imp 4481 89
imp 108 635
imp 4482 4483
all 4484
spec 125 5 1056
spec 4485 112 4486
spec 4478 302 4487
mp 4472 4488 1056
* 51 127
+ 4490 1
= 4491 427
imp 4492 89
all 4493
imp 4494 89
= 128 4490
imp 4496 89
all 4497
imp 4498 89
* 51 364
= 935 4500
imp 4501 89
all 4502
imp 4503 89
+ 4500 1
= 4505 5
imp 4506 89
all 4507
imp 4508 89
imp 4509 939
imp 4504 4510
imp 108 788
imp 925 4512
all 4513
* 51 112
spec 125 112 1056
spec 4514 4515 4516
spec 4511 302 4517
= 112 4515
imp 3384 939
spec 110 112 1056
spec 4520 4515 4521
= 1 4490
spec 56 112 1056
refl 4515
law 4525
subst 4523 4515 112 4524 4526
mp 4519 4522 4527
mp 4499 4518 4528
= 128 127
imp 4530 89
all 4531
imp 4532 89
= 216 283
imp 4534 89
all 4535
imp 4536 89
= 216 561
imp 4538 89
all 4539
imp 4540 89
= 4505 568
imp 4542 89
all 4543
imp 4544 89
imp 939 4545
imp 4541 4546
= 216 563
imp 4548 89
all 4549
imp 4550 89
* 51 17
+ 4552 1
= 4553 2424
imp 4554 89
all 4555
imp 4556 89
imp 108 4557
imp 4551 4558
all 4559
= 4553 148
imp 4561 89
all 4562
imp 4563 89
imp 108 4564
imp 493 4565
all 4566
all 4567
spec 157 51 1056
spec 4568 168 4569
spec 4560 112 4570
spec 4547 112 4571
spec 220 17 1056
mp 4537 4572 4573
spec 92 112 1056
mp 4533 4574 4575
mp 4495 4529 4576
mp 4468 4489 4577
mp 4461 4464 4578
mp 460 1056 4579
* 1 4454
+ 4581 127
* 4582 303
+ 4583 5
= 4456 4584
spec 4426 4582 1056
s 470
* 4587 4422
+ 364 4588
* 1 4422
+ 4590 364
* 4591 428
+ 4592 17
= 4589 4593
s 3587
* 2993 512
+ 4596 5
* 4595 4597
+ 512 4598
* 1 4597
+ 4600 512
* 4601 2994
+ 4602 5
= 4599 4603
all 4604
s 3610
* 3028 17
+ 4607 5
* 4606 4608
+ 17 4609
* 1 4608
+ 4611 17
* 4612 3029
+ 4613 5
= 4610 4614
all 4615
all 4616
spec 455 302 1056
spec 4617 127 4618
spec 4605 5 4619
spec 4594 1 4620
mp 4585 4586 4621
intro 4622
mp 4428 4580 4623
intro 4624
mp 4431 1056 4625
= 3665 4436
imp 4627 89
all 4628
imp 4629 89
* 1699 1
= 4631 5
imp 4632 89
all 4633
imp 4634 89
+ 690 5
= 4636 2190
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 2189 4641
imp 4642 89
imp 4635 4643
imp 2197 4644
+ 4596 112
* 4370 4646
= 169 2199
imp 4648 89
all 4649
imp 4650 89
+ 2204 17
= 723 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4651 4657
imp 4658 89
* 2199 1
= 4660 5
imp 4661 89
all 4662
imp 4663 89
+ 723 5
= 4665 4652
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 4651 4670
imp 4671 89
imp 4664 4672
imp 4659 4673
all 4674
= 169 2799
imp 4676 89
all 4677
imp 4678 89
+ 2804 17
= 833 4680
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
imp 4679 4685
imp 4686 89
* 2799 1
= 4688 5
imp 4689 89
all 4690
imp 4691 89
+ 833 5
= 4693 4680
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4679 4698
imp 4699 89
imp 4692 4700
imp 4687 4701
all 4702
all 4703
= 840 462
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 460 4709
imp 4710 89
+ 840 5
= 4712 462
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 460 4717
imp 4718 89
imp 474 4719
imp 4711 4720
all 4721
all 4722
all 4723
spec 488 512 1056
spec 4724 364 4725
spec 4704 5 4726
spec 4675 1 4727
spec 4645 4647 4728
mp 528 4729 1056
= 3665 4433
imp 4731 89
all 4732
imp 4733 89
* 1155 519
s 4735
* 4736 127
s 4737
= 4631 4738
imp 4739 89
all 4740
imp 4741 89
* 4738 5
= 4631 4743
imp 4744 89
all 4745
imp 4746 89
imp 4742 4747
= 4660 17
imp 4749 89
all 4750
imp 4751 89
= 4660 69
imp 4753 89
all 4754
imp 4755 89
imp 4752 4756
all 4757
spec 249 4367 1056
spec 4758 4370 4759
spec 4748 4646 4760
* 6 519
s 4762
* 4763 1
= 4764 4738
imp 4765 89
all 4766
imp 4767 89
imp 781 4768
spec 4769 5 1056
mp 511 4770 1056
mp 4734 4761 4771
mp 4630 4730 4772
intro 4773
intro 4774
gen 4775
gen 4776
mp 4448 4626 4777
intro 4778
mp 4451 4457 4779
intro 4780
mp 4419 1056 4781
intro 4782
gen 4783
mp 4378 4401 4784
intro 4785
dne 4786
intro 4787
intro 4788
intro 4789
gen 4790
gen 4791
gen 4792
gen 4793
mp 552 4361 4794
intro 4795
mp 460 1056 1056
intro 4797
intro 4798
mp 468 1056 4799
intro 4800
dne 4801
mp 460 1056 4802
mp 466 1056 1056
intro 4804
intro 4805
mp 468 1056 4806
intro 4807
dne 4808
+ 512 17
= 4810 4402
imp 4811 89
all 4812
imp 4813 89
= 3587 17
imp 4815 89
all 4816
+ 519 112
+ 3034 127
= 4818 4819
imp 4820 89
all 4821
imp 4822 89
* 8 2994
+ 4824 112
= 4810 4825
spec 4821 8 1056
* 18 3029
+ 4828 127
= 2721 4829
* 5 2994
+ 4831 112
refl 512
law 4833
subst 1239 512 4832 1056 4834
* 17 3029
+ 4836 127
+ 4837 1
= 4838 4829
* 3029 5
= 1 4840
refl 3587
law 4842
subst 4841 3587 17 1056 4843
refl 17
law 4845
subst 759 17 3587 4844 4846
+ 4837 4840
= 4848 1
* 127 364
* 1 4850
* 1 364
* 5 4850
* 5 364
+ 4854 112
+ 4853 4855
+ 5 4856
+ 4852 4857
+ 4851 4858
+ 1 4859
= 1 4829
= 4829 1
+ 4853 4854
+ 5 4863
+ 4852 4864
+ 4851 4865
+ 1 4866
+ 4867 112
* 364 512
* 5 4869
* 5 512
* 17 4869
* 17 512
+ 4872 4873
+ 17 4874
+ 4871 4875
+ 4870 4876
+ 5 4877
+ 4878 127
= 4879 1
+ 4866 112
+ 1 4881
+ 4877 127
+ 5 4883
= 4884 8
= 4883 1
+ 4865 112
+ 4851 4887
+ 4876 127
+ 4870 4889
+ 4870 1
= 4890 4891
= 4889 1
+ 4864 112
+ 4852 4894
+ 4875 127
+ 4871 4896
+ 4871 1
= 4897 4898
= 4896 1
+ 4863 112
+ 5 4901
+ 4874 127
+ 17 4903
= 4904 25
+ 4874 1
+ 4873 1
+ 4872 4907
= 4906 4908
* 512 519
* 112 4910
+ 4911 5
+ 4912 1
+ 4911 8
= 4913 4914
all 4915
spec 23 4853 1056
spec 4916 4854 4917
spec 4909 112 4918
refl 4902
law 4920
subst 4905 4901 4856 4919 4921
+ 4875 1
+ 17 4906
= 4923 4924
+ 112 8
= 159 4926
all 4927
spec 23 5 1056
spec 4928 4863 4929
spec 4925 112 4930
subst 4900 4902 4857 4922 4931
refl 4895
law 4933
subst 4899 4894 4857 4932 4934
+ 4876 1
+ 4871 4923
= 4936 4937
* 17 519
+ 4939 5
+ 4940 1
+ 4939 8
= 4941 4942
all 4943
spec 23 4852 1056
spec 4944 4864 4945
spec 4938 112 4946
subst 4893 4895 4858 4935 4947
refl 4888
law 4949
subst 4892 4887 4858 4948 4950
+ 4877 1
+ 4870 4936
= 4952 4953
* 17 4910
+ 4955 5
+ 4956 1
+ 4955 8
= 4957 4958
all 4959
spec 23 4851 1056
spec 4960 4865 4961
spec 4954 112 4962
subst 4886 4888 4859 4951 4963
refl 4882
law 4965
subst 4885 4881 4859 4964 4966
+ 4878 1
+ 5 4952
= 4968 4969
spec 23 1 1056
spec 22 4866 4971
spec 4970 112 4972
subst 4880 4882 4860 4967 4973
= 4829 3761
= 4828 1
+ 4850 364
+ 51 4977
* 13 4978
+ 5 17
+ 4869 512
+ 51 4981
* 4980 4982
= 4983 1
+ 4851 4852
+ 1 4985
+ 4986 4864
+ 4870 4871
+ 5 4988
+ 4989 4875
= 4990 1
+ 4985 4864
+ 1 4992
+ 4988 4875
+ 5 4994
= 4995 8
+ 4988 1
+ 4870 4898
= 4997 4998
spec 4960 4852 4961
spec 4999 4864 5000
refl 4993
law 5002
subst 4996 4992 4866 5001 5003
+ 4989 1
+ 5 4997
= 5005 5006
spec 22 4985 4971
spec 5007 4864 5008
subst 4991 4993 4867 5004 5009
* 1 4978
* 5 4978
+ 5011 5012
* 5 4982
* 17 4982
+ 5014 5015
= 5016 1
+ 4986 5012
+ 4989 5015
= 5019 5005
= 5015 1
* 5 51
* 5 4977
+ 5022 5023
* 17 51
* 17 4981
+ 5025 5026
= 5027 1
+ 5 5023
+ 17 5026
= 5030 25
+ 4869 1
* 17 5032
+ 4872 70
= 5033 5034
* 112 8
+ 148 238
= 5036 5037
all 5038
spec 74 5 1056
spec 5039 4850 5040
spec 5035 364 5041
refl 5029
law 5043
subst 5031 5023 4863 5042 5044
+ 1 5026
= 5027 5046
spec 53 5 1056
refl 5024
law 5049
subst 5047 5022 5 5048 5050
subst 5028 5029 4864 5045 5051
* 17 216
+ 5025 70
= 5053 5054
spec 5039 51 5040
spec 5055 4977 5056
subst 5021 5024 4864 5052 5057
refl 5018
law 5059
subst 5020 5012 4864 5058 5060
+ 1 5015
= 5016 5062
= 5014 1
* 1 4977
+ 52 5065
* 5 4981
+ 5022 5067
= 5068 1
+ 1 5065
+ 5 5067
= 5071 8
* 5 5032
+ 4870 59
= 5073 5074
spec 74 1 1056
spec 73 4850 5076
spec 5075 364 5077
refl 5070
law 5079
subst 5072 5065 4985 5078 5080
+ 1 5067
= 5068 5082
spec 53 1 1056
refl 5066
law 5085
subst 5083 52 1 5084 5086
subst 5069 5070 4986 5081 5087
* 5 216
+ 5022 59
= 5089 5090
spec 73 51 5076
spec 5091 4977 5092
subst 5064 5066 4986 5088 5093
refl 5013
law 5095
subst 5063 5011 4986 5094 5096
subst 5017 5018 4987 5061 5097
* 4980 1
+ 59 70
= 5099 5100
spec 80 1 1056
spec 79 5 5102
spec 5101 4978 5103
subst 4984 5013 4987 5098 5104
subst 4984 4987 4867 5010 5105
* 13 2994
* 4980 3029
= 5108 5099
= 3029 1
+ 4977 51
+ 4981 51
= 5112 1
+ 51 364
+ 4850 5114
+ 4869 216
+ 51 5032
= 5116 5117
+ 4910 8
+ 4910 1
+ 5 5120
= 5119 5121
all 5122
spec 34 4850 1056
spec 5123 51 5124
spec 5118 364 5125
+ 364 51
+ 4850 5127
+ 512 51
+ 4869 5129
= 5130 5032
+ 1 512
= 784 5132
spec 15 364 1056
spec 5133 51 5134
refl 5128
law 5136
subst 5131 5127 5114 5135 5137
+ 4981 1
+ 4869 784
= 5139 5140
+ 4910 5
+ 5142 1
= 5143 5119
all 5144
spec 23 4850 1056
spec 5145 364 5146
spec 5141 51 5147
subst 5113 5128 5115 5138 5148
subst 5113 5115 4978 5126 5149
s 4977
= 1 5112
+ 4977 0
s 5153
+ 4981 0
s 5155
= 5156 193
add0 4977
law 5158
refl 5154
law 5160
subst 5157 5153 4977 5159 5161
addS 4977 0
law 5163
subst 5113 5154 5151 5162 5164
refl 5111
law 5166
subst 5152 5111 5151 5165 5167
= 3029 193
= 3028 1
+ 51 127
* 5171 364
* 5114 512
= 5173 1
+ 364 4850
spec 5133 4850 5134
+ 4500 4850
* 51 512
+ 5178 4869
+ 1 4869
= 5179 5180
spec 56 364 1056
refl 5177
law 5183
subst 5181 4500 364 5182 5184
* 5114 1
* 364 1
+ 55 5187
= 5186 5188
+ 51 5
* 5190 1
+ 55 59
= 5191 5192
all 5193
spec 80 51 1056
spec 5194 127 5195
spec 5189 364 5196
subst 5174 5177 5175 5185 5197
subst 5174 5175 4977 5176 5198
* 1 512
= 3028 5200
= 563 1
+ 127 51
= 935 3765
spec 15 127 1056
spec 5204 51 5205
= 1 5127
= 5127 1
+ 127 0
s 5209
+ 364 0
s 5211
= 5212 193
add0 127
law 5214
refl 5210
law 5216
subst 5213 5209 127 5215 5217
addS 127 0
law 5219
subst 5208 5210 561 5218 5220
refl 5203
law 5222
subst 5207 5203 561 5221 5223
subst 5202 5203 5171 5206 5224
refl 2993
law 5226
subst 5201 561 5171 5225 5227
subst 5170 5172 4977 5199 5228
refl 2994
law 5230
subst 5169 2993 4977 5229 5231
subst 5110 5151 5111 5168 5232
subst 5110 5111 4978 5150 5233
refl 5107
law 5235
subst 5109 2994 4978 5234 5236
= 4828 3034
spec 4343 1 4344
refl 4824
law 5240
subst 5238 8 13 5239 5241
subst 4976 5107 4979 5237 5242
subst 4976 4979 4867 5106 5243
refl 4825
law 5245
subst 4975 4824 4867 5244 5246
subst 4862 4868 4860 4974 5247
subst 4861 4825 4860 5248 5246
+ 4857 4986
+ 4873 127
+ 4872 5251
+ 17 5252
+ 5253 4989
= 5254 1
+ 4852 4856
+ 4851 5256
+ 1 5257
+ 5 5258
+ 4871 5252
+ 4870 5260
+ 5 5261
+ 17 5262
= 5263 1
+ 5 5257
+ 1 5265
+ 17 5261
+ 5 5267
= 5268 8
= 5267 1
+ 5 5256
+ 4851 5271
+ 17 5260
+ 4870 5273
= 5274 4891
+ 17 4898
+ 4871 25
= 5276 5277
+ 5 113
= 4926 5279
all 5280
spec 34 5 1056
spec 5281 4852 5282
spec 5278 4856 5283
refl 5272
law 5285
subst 5275 5271 4858 5284 5286
+ 17 4891
+ 4870 25
= 5288 5289
spec 5281 4851 5282
spec 5290 5256 5291
subst 5270 5272 4859 5287 5292
refl 5266
law 5294
subst 5269 5265 4859 5293 5295
spec 5281 1 5282
spec 32 5257 5297
subst 5264 5266 4860 5296 5298
+ 4856 4986
+ 5 5300
+ 5252 4989
+ 17 5302
= 5303 25
= 5302 1
+ 4852 4855
+ 4851 5306
+ 1 5307
+ 4853 5308
+ 4871 5251
+ 4870 5310
+ 5 5311
+ 4872 5312
= 5313 1
+ 4853 5307
+ 1 5315
+ 4872 5311
+ 5 5317
= 5318 8
= 5317 1
+ 4853 5306
+ 4851 5321
+ 4872 5310
+ 4870 5323
= 5324 4891
+ 4872 4898
+ 4872 1
+ 4871 5327
= 5326 5328
+ 4911 1
+ 5 5330
= 4914 5331
all 5332
spec 34 4853 1056
spec 5333 4852 5334
spec 5329 4855 5335
refl 5322
law 5337
subst 5325 5321 5256 5336 5338
+ 4872 4891
+ 4870 5327
= 5340 5341
spec 5333 4851 5334
spec 5342 5306 5343
subst 5320 5322 5257 5339 5344
refl 5316
law 5346
subst 5319 5315 5257 5345 5347
+ 4872 8
+ 5 5327
= 5349 5350
spec 5333 1 5334
spec 5351 5307 5352
subst 5314 5316 5258 5348 5353
+ 4855 4986
+ 4853 5355
+ 5251 4989
+ 4872 5357
= 5358 5327
= 5357 1
+ 4852 112
+ 4851 5361
+ 1 5362
+ 4854 5363
+ 4871 127
+ 4870 5365
+ 5 5366
+ 4873 5367
= 5368 1
+ 4854 5362
+ 1 5370
+ 4873 5366
+ 5 5372
= 5373 8
= 5372 1
+ 4854 5361
+ 4851 5376
+ 4873 5365
+ 4870 5378
= 5379 4891
+ 4873 4898
+ 4871 4907
= 5381 5382
* 112 519
+ 5384 8
+ 5384 1
+ 5 5386
= 5385 5387
all 5388
spec 34 4854 1056
spec 5389 4852 5390
spec 5383 112 5391
refl 5377
law 5393
subst 5380 5376 5306 5392 5394
+ 4873 4891
+ 4870 4907
= 5396 5397
spec 5389 4851 5390
spec 5398 5361 5399
subst 5375 5377 5307 5395 5400
refl 5371
law 5402
subst 5374 5370 5307 5401 5403
+ 4873 8
+ 5 4907
= 5405 5406
spec 5389 1 5390
spec 5407 5362 5408
subst 5369 5371 5308 5404 5409
+ 112 4986
+ 4854 5411
+ 127 4989
+ 4873 5413
= 5414 4907
= 5413 1
+ 112 4985
+ 1 5417
+ 127 4988
+ 5 5419
= 5420 8
= 5419 1
+ 112 4852
+ 4851 5423
+ 127 4871
+ 4870 5425
= 5426 4891
= 128 3761
spec 15 112 1056
spec 5428 4852 5429
refl 5424
law 5431
subst 5427 5423 5361 5430 5432
+ 127 4891
+ 4870 128
= 5434 5435
+ 364 8
+ 5 935
= 5437 5438
all 5439
spec 34 112 1056
spec 5440 4851 5441
spec 5436 4852 5442
subst 5422 5424 5362 5433 5443
refl 5418
law 5445
subst 5421 5417 5362 5444 5446
+ 127 8
+ 5 128
= 5448 5449
spec 5440 1 5441
spec 5450 4985 5451
subst 5416 5418 5363 5447 5452
refl 5412
law 5454
subst 5415 5411 5363 5453 5455
+ 5251 1
+ 4873 128
= 5457 5458
+ 5384 5
+ 5460 1
= 5461 5385
all 5462
spec 23 4854 1056
spec 5463 112 5464
spec 5459 4986 5465
subst 5360 5412 5364 5456 5466
subst 5360 5364 5308 5410 5467
refl 5356
law 5469
subst 5359 5355 5308 5468 5470
+ 5252 1
+ 4872 5457
= 5472 5473
spec 4916 4855 4917
spec 5474 4986 5475
subst 5305 5356 5309 5471 5476
subst 5305 5309 5258 5354 5477
refl 5301
law 5479
subst 5304 5300 5258 5478 5480
+ 5253 1
+ 17 5472
= 5482 5483
spec 4928 4856 4929
spec 5484 4986 5485
subst 5255 5301 5259 5481 5486
subst 5255 5259 4860 5299 5487
+ 4857 3587
+ 5253 4840
= 5490 5482
= 4840 1
* 4978 1
* 4982 5
= 5494 1
* 4977 1
+ 55 5496
* 51 5
* 4981 5
+ 5498 5499
= 5500 1
+ 1 5496
+ 5 5499
= 5503 8
= 5499 1
* 4850 1
+ 5506 5187
* 4869 5
* 512 5
+ 5508 5509
= 5510 1
+ 4851 5187
+ 4870 5509
= 5513 4891
* 512 1
= 5515 5200
spec 66 364 1056
spec 5516 1 5517
refl 5512
law 5519
subst 5514 5187 4852 5518 5520
+ 1 5509
= 5510 5522
= 5508 1
* 127 4852
* 364 4871
= 5526 1
* 1 127
* 5528 364
* 4854 1
* 5 5187
= 5530 5531
spec 86 1 1056
spec 85 127 5533
spec 5532 364 5534
* 127 1
* 5536 364
* 364 5
* 5538 512
= 5539 5200
= 5187 4852
spec 66 127 1056
spec 5541 1 5542
refl 5537
law 5544
subst 5540 5536 5528 5543 5545
= 1 5539
* 5538 1
* 364 59
= 5548 5549
* 5509 1
* 512 59
= 5551 5552
all 5553
spec 86 127 1056
spec 5554 1 5555
spec 5550 364 5556
subst 5547 5537 5525 5557 5545
subst 5527 5537 5529 5546 5558
subst 5527 5529 4851 5535 5559
* 127 5187
* 364 5509
= 5562 5187
refl 5561
law 5564
subst 5563 5187 4852 5518 5565
* 4869 1
* 364 5515
= 5567 5568
spec 5554 364 5555
spec 5569 1 5570
subst 5524 5561 5525 5566 5571
subst 5524 5525 4851 5560 5572
refl 5507
law 5574
subst 5523 5506 4851 5573 5575
subst 5511 5512 4985 5521 5576
* 4981 1
+ 5567 5515
= 5578 5579
* 5142 1
* 4910 1
+ 5582 59
= 5581 5583
all 5584
spec 80 4850 1056
spec 5585 364 5586
spec 5580 1 5587
subst 5505 5507 4985 5577 5588
refl 5502
law 5590
subst 5504 5496 4985 5589 5591
+ 1 5499
= 5500 5593
spec 56 1 1056
refl 5497
law 5596
subst 5594 55 1 5595 5597
subst 5501 5502 4986 5592 5598
* 4982 1
+ 55 5578
= 5600 5601
spec 5194 4977 5195
spec 5602 1 5603
subst 5495 5497 4986 5599 5604
= 4840 64
subst 5606 2994 4978 5234 4843
subst 5492 5493 4986 5605 5607
refl 5489
law 5609
subst 5491 3587 4986 5608 5610
+ 1 4840
= 4848 5612
= 4837 1
= 4837 3761
= 4836 1
= 4836 70
refl 4831
law 5618
subst 5617 2994 4978 5234 5619
subst 5616 5012 4864 5058 5620
refl 4832
law 5622
subst 5615 4831 4864 5621 5623
subst 5614 4894 4857 4932 5624
+ 4832 3587
refl 5626
law 5627
subst 5613 4832 4857 5625 5628
subst 4849 5489 5250 5611 5629
subst 4849 5250 4860 5488 5630
subst 4849 4860 4825 5249 5631
subst 4839 3587 17 4847 5632
subst 4830 4832 512 4835 5633
mp 4826 4827 5634
intro 5635
mp 4823 1056 5636
intro 5637
gen 5638
mp 4817 1056 5639
intro 5640
dne 5641
mp 4814 1056 5642
intro 5643
gen 5644
mp 465 4809 5645
intro 5646
dne 5647
mp 479 4803 5648
intro 5649
intro 5650
intro 5651
gen 5652
gen 5653
gen 5654
gen 5655
gen 5656
mp 489 4796 5657
intro 5658
* 127 112
+ 5660 17
* 666 5661
+ 112 5662
= 5663 1
* 5 112
* 1 5665
* 17 112
* 1 5667
* 112 112
* 17 5669
* 1 5670
+ 17 5667
+ 5 5672
+ 5671 5673
+ 5668 5674
+ 5666 5675
+ 64 5676
* 5 5661
+ 5678 112
* 5679 561
+ 5680 17
= 1 5681
= 5681 1
+ 5671 5672
+ 5668 5684
+ 5666 5685
+ 64 5686
+ 5687 5
* 5 17
* 17 127
* 5 5690
* 112 127
* 5 5692
* 127 127
* 112 5694
* 5 5695
+ 112 5692
+ 5696 5697
+ 5693 5698
+ 5691 5699
+ 5689 5700
+ 5701 17
= 5702 1
+ 5686 5
+ 64 5704
+ 5700 17
+ 5689 5706
+ 5689 1
= 5707 5708
= 5706 1
+ 5685 5
+ 5666 5711
+ 5699 17
+ 5691 5713
+ 5691 1
= 5714 5715
= 5713 1
+ 5684 5
+ 5668 5718
+ 5698 17
+ 5693 5720
+ 5693 1
= 5721 5722
= 5720 1
+ 5672 5
+ 5671 5725
+ 5697 17
+ 5696 5727
+ 5696 1
= 5728 5729
= 5727 1
+ 5 5667
+ 17 5732
+ 112 25
+ 17 113
= 5734 5735
all 5450
spec 34 17 1056
spec 5737 5 5738
spec 5736 5667 5739
+ 5667 5
+ 17 5741
+ 5692 17
+ 112 5743
= 5744 113
+ 5692 1
+ 1 5692
= 5746 5747
spec 15 5667 1056
spec 5748 5 5749
refl 5742
law 5751
subst 5745 5741 5732 5750 5752
+ 5697 1
+ 112 5746
= 5754 5755
+ 2523 1
= 5757 5448
all 5758
spec 23 17 1056
spec 5759 5667 5760
spec 5756 5 5761
subst 5731 5742 5733 5753 5762
subst 5731 5733 5673 5740 5763
refl 5726
law 5765
subst 5730 5725 5673 5764 5766
+ 5698 1
+ 5696 5754
= 5768 5769
* 364 364
* 127 5771
* 17 5772
+ 5773 5
+ 5774 1
+ 5773 8
= 5775 5776
all 5777
spec 23 5671 1056
spec 5778 5672 5779
spec 5770 5 5780
subst 5724 5726 5674 5767 5781
refl 5719
law 5783
subst 5723 5718 5674 5782 5784
+ 5699 1
+ 5693 5768
= 5786 5787
* 17 4850
+ 5789 5
+ 5790 1
+ 5789 8
= 5791 5792
all 5793
spec 23 5668 1056
spec 5794 5684 5795
spec 5788 5 5796
subst 5717 5719 5675 5785 5797
refl 5712
law 5799
subst 5716 5711 5675 5798 5800
+ 5700 1
+ 5691 5786
= 5802 5803
* 112 364
* 17 5805
+ 5806 5
+ 5807 1
+ 5806 8
= 5808 5809
all 5810
spec 23 5666 1056
spec 5811 5685 5812
spec 5804 5 5813
subst 5710 5712 5676 5801 5814
refl 5705
law 5816
subst 5709 5704 5676 5815 5817
+ 5701 1
+ 5689 5802
= 5819 5820
+ 5741 1
+ 5667 8
= 5822 5823
all 5824
spec 23 64 1056
spec 5825 5686 5826
spec 5821 5 5827
subst 5703 5705 5677 5818 5828
= 5681 42
= 5680 1
+ 5668 17
+ 64 5832
+ 51 112
* 5833 5834
+ 5693 112
+ 5689 5836
* 5837 5171
= 5838 1
+ 64 5666
+ 5840 5685
+ 5689 5691
+ 5842 1
+ 5689 5715
= 5843 5844
spec 5825 5666 5826
spec 5845 5685 5846
* 64 5834
* 5832 5834
+ 5848 5849
* 5689 5171
* 5836 5171
+ 5851 5852
= 5853 1
+ 5840 5849
+ 5842 5852
= 5856 5843
= 5852 1
+ 5668 5671
+ 5859 5672
+ 5693 5696
+ 5861 1
+ 5693 5729
= 5862 5863
spec 5794 5671 5795
spec 5864 5672 5865
* 5668 5834
* 17 5834
+ 5867 5868
* 5693 5171
* 112 5171
+ 5870 5871
= 5872 1
+ 5859 5868
+ 5861 5871
= 5875 5862
= 5871 1
+ 5025 5667
* 112 51
+ 5879 5692
= 5880 5747
spec 53 17 1056
refl 5878
law 5883
subst 5881 5025 17 5882 5884
* 112 216
+ 5879 238
= 5886 5887
* 127 8
* 127 5
+ 5890 5536
= 5889 5891
all 5892
spec 74 17 1056
spec 5893 51 5894
spec 5888 112 5895
subst 5877 5878 5672 5885 5896
refl 5874
law 5898
subst 5876 5868 5672 5897 5899
+ 1 5871
= 5872 5901
= 5870 1
* 5668 51
* 5668 112
+ 5904 5905
* 5693 51
* 5693 127
+ 5907 5908
= 5909 1
+ 5668 5905
+ 5693 5908
= 5912 5722
= 5908 1
* 5667 112
* 1 5915
* 5692 127
* 5 5917
= 5918 59
* 5692 1
* 112 5536
= 5920 5921
* 5890 1
* 127 59
= 5923 5924
all 5925
spec 86 17 1056
spec 5926 112 5927
spec 5922 112 5928
refl 5916
law 5930
subst 5919 5915 5670 5929 5931
* 5693 1
* 5 5920
= 5933 5934
spec 85 5667 5533
spec 5935 112 5936
subst 5914 5916 5671 5932 5937
refl 5911
law 5939
subst 5913 5905 5671 5938 5940
+ 1 5908
= 5909 5942
spec 53 5668 1056
refl 5906
law 5945
subst 5943 5904 5668 5944 5946
subst 5910 5911 5859 5941 5947
* 5693 216
+ 5907 5933
= 5949 5950
* 5789 8
* 5789 5
* 5789 1
+ 5953 5954
= 5952 5955
all 5956
spec 74 5668 1056
spec 5957 51 5958
spec 5951 112 5959
subst 5903 5906 5859 5948 5960
refl 5869
law 5962
subst 5902 5867 5859 5961 5963
subst 5873 5874 5860 5900 5964
* 5836 1
+ 5933 238
= 5966 5967
* 5790 1
+ 5954 59
= 5969 5970
all 5971
spec 80 5668 1056
spec 5972 17 5973
spec 5968 5834 5974
subst 5858 5869 5860 5965 5975
subst 5858 5860 5685 5866 5976
refl 5855
law 5978
subst 5857 5849 5685 5977 5979
+ 1 5852
= 5853 5981
= 5851 1
* 64 51
* 64 112
+ 5984 5985
* 5689 51
* 5689 127
+ 5987 5988
= 5989 1
+ 64 5985
+ 5689 5988
= 5992 5708
* 5689 1
* 5 70
= 5994 5995
spec 85 5 5533
spec 5996 112 5997
refl 5991
law 5999
subst 5993 5985 5666 5998 6000
+ 1 5988
= 5989 6002
spec 53 64 1056
refl 5986
law 6005
subst 6003 5984 64 6004 6006
subst 5990 5991 5840 6001 6007
* 5689 216
+ 5987 5994
= 6009 6010
* 5667 8
* 5667 5
* 5667 1
+ 6013 6014
= 6012 6015
all 6016
spec 74 64 1056
spec 6017 51 6018
spec 6011 112 6019
subst 5983 5986 5840 6008 6020
refl 5850
law 6022
subst 5982 5848 5840 6021 6023
subst 5854 5855 5841 5980 6024
* 5837 1
+ 5994 5966
= 6026 6027
* 5741 1
+ 6014 59
= 6029 6030
all 6031
spec 80 64 1056
spec 6032 5832 6033
spec 6028 5834 6034
subst 5839 5850 5841 6025 6035
subst 5839 5841 5687 5847 6036
* 5833 283
* 5837 561
= 6039 6026
= 561 1
+ 112 51
spec 5428 51 5429
= 1 5203
= 5203 1
+ 112 0
s 6046
= 5210 193
add0 112
law 6049
refl 6047
law 6051
subst 6048 6046 112 6050 6052
addS 112 0
law 6054
subst 6045 6047 283 6053 6055
refl 6042
law 6057
subst 6044 6042 283 6056 6058
subst 6041 6042 5834 6043 6059
refl 6038
law 6061
subst 6040 283 5834 6060 6062
* 1 561
= 5680 6064
= 5679 1
+ 64 5668
+ 6067 17
+ 5689 5693
+ 6069 1
+ 5689 5722
= 6070 6071
spec 5825 5668 5826
spec 6072 17 6073
= 5679 2721
= 5678 1
* 1 5732
* 5 25
+ 5689 59
= 6078 6079
spec 73 5 5076
spec 6080 5667 6081
= 5678 59
= 5661 1
= 5661 42
= 5536 5528
spec 66 112 1056
spec 6086 17 6087
refl 445
law 6089
subst 6085 348 5667 6088 6090
subst 6084 5741 5732 5750 6091
refl 448
law 6093
subst 6083 445 5732 6092 6094
subst 6076 6077 6067 6082 6095
refl 449
law 6097
subst 6075 448 6067 6096 6098
subst 6066 6068 5833 6074 6099
refl 450
law 6101
subst 6065 449 5833 6100 6102
subst 5831 6038 5835 6063 6103
subst 5831 5835 5687 6037 6104
refl 451
law 6106
subst 5830 450 5687 6105 6107
subst 5683 5688 5677 5829 6108
subst 5682 451 5677 6109 6107
+ 5671 5732
+ 5668 6111
+ 5666 6112
+ 64 6113
+ 17 6114
+ 17 5692
+ 5696 6116
+ 5693 6117
+ 5691 6118
+ 5689 6119
+ 112 6120
= 6121 1
+ 17 6113
+ 64 6123
+ 112 6119
+ 5689 6125
= 6126 5708
= 6125 1
+ 17 6112
+ 5666 6129
+ 112 6118
+ 5691 6131
= 6132 5715
= 6131 1
+ 17 6111
+ 5668 6135
+ 112 6117
+ 5693 6137
= 6138 5722
= 6137 1
+ 5671 5733
+ 112 6116
+ 5696 6142
= 6143 5729
refl 6141
law 6145
subst 6144 5733 5673 5740 6146
+ 112 5729
+ 5696 113
= 6148 6149
spec 5737 5671 5738
spec 6150 5732 6151
subst 6140 6141 5674 6147 6152
refl 6136
law 6154
subst 6139 6135 5674 6153 6155
+ 112 5722
+ 5693 113
= 6157 6158
spec 5737 5668 5738
spec 6159 6111 6160
subst 6134 6136 5675 6156 6161
refl 6130
law 6163
subst 6133 6129 5675 6162 6164
+ 112 5715
+ 5691 113
= 6166 6167
spec 5737 5666 5738
spec 6168 6112 6169
subst 6128 6130 5676 6165 6170
refl 6124
law 6172
subst 6127 6123 5676 6171 6173
+ 112 5708
+ 5689 113
= 6175 6176
spec 5737 64 5738
spec 6177 6113 6178
subst 6122 6124 5677 6174 6179
= 5663 113
= 5662 1
* 1 112
+ 1 6183
+ 51 6184
* 6185 5732
* 5 127
+ 5 6187
+ 51 6188
* 6189 6116
= 6190 1
+ 5666 5859
+ 64 6192
+ 5732 6193
+ 5691 5861
+ 5689 6195
+ 6116 6196
= 6197 1
+ 5671 5667
+ 5668 6199
+ 5666 6200
+ 64 6201
+ 5 6202
+ 5696 5692
+ 5693 6204
+ 5691 6205
+ 5689 6206
+ 17 6207
= 6208 1
+ 5 6201
+ 64 6210
+ 17 6206
+ 5689 6212
= 6213 5708
= 6212 1
+ 5 6200
+ 5666 6216
+ 17 6205
+ 5691 6218
= 6219 5715
= 6218 1
+ 5 6199
+ 5668 6222
+ 17 6204
+ 5693 6224
= 6225 5722
+ 17 5729
+ 5696 25
= 6227 6228
spec 5281 5671 5282
spec 6229 5667 6230
refl 6223
law 6232
subst 6226 6222 6111 6231 6233
+ 17 5722
+ 5693 25
= 6235 6236
spec 5281 5668 5282
spec 6237 6199 6238
subst 6221 6223 6112 6234 6239
refl 6217
law 6241
subst 6220 6216 6112 6240 6242
+ 17 5715
+ 5691 25
= 6244 6245
spec 5281 5666 5282
spec 6246 6200 6247
subst 6215 6217 6113 6243 6248
refl 6211
law 6250
subst 6214 6210 6113 6249 6251
+ 17 5708
+ 5689 25
= 6253 6254
spec 5281 64 5282
spec 6255 6201 6256
subst 6209 6211 6114 6252 6257
+ 5667 6193
+ 5 6259
+ 5692 6196
+ 17 6261
= 6262 25
= 6261 1
+ 5667 6192
+ 64 6265
+ 5692 6195
+ 5689 6267
= 6268 5708
= 6267 1
+ 5667 5859
+ 5666 6271
+ 5692 5861
+ 5691 6273
= 6274 5715
= 6273 1
+ 5667 5671
+ 5668 6277
+ 5692 5696
+ 5693 6279
= 6280 5722
spec 5748 5671 5749
refl 6278
law 6283
subst 6281 6277 6199 6282 6284
+ 5692 5722
+ 5693 5746
= 6286 6287
+ 4850 8
+ 4850 1
+ 5 6290
= 6289 6291
all 6292
spec 34 5667 1056
spec 6293 5668 6294
spec 6288 5671 6295
subst 6276 6278 6200 6285 6296
refl 6272
law 6298
subst 6275 6271 6200 6297 6299
+ 5692 5715
+ 5691 5746
= 6301 6302
spec 6293 5666 6294
spec 6303 5859 6304
subst 6270 6272 6201 6300 6305
refl 6266
law 6307
subst 6269 6265 6201 6306 6308
+ 5692 5708
+ 5689 5746
= 6310 6311
spec 6293 64 6294
spec 6312 6192 6313
subst 6264 6266 6202 6309 6314
refl 6260
law 6316
subst 6263 6259 6202 6315 6317
+ 6116 1
+ 17 5746
= 6319 6320
spec 4928 5667 4929
spec 6321 6193 6322
subst 6198 6260 6203 6318 6323
subst 6198 6203 6114 6258 6324
* 51 5732
* 6184 5732
+ 6326 6327
* 51 6116
* 6188 6116
+ 6329 6330
= 6331 1
+ 5732 6327
+ 6116 6330
= 6334 6319
= 6330 1
+ 5666 5671
+ 6067 6337
+ 5691 5696
+ 6069 6339
= 6340 1
+ 5668 6337
+ 64 6342
+ 5693 6339
+ 5689 6344
= 6345 5708
+ 5693 5715
+ 5691 5722
= 6347 6348
+ 5789 1
+ 5 6350
= 5792 6351
all 6352
spec 34 5668 1056
spec 6353 5666 6354
spec 6349 5671 6355
refl 6343
law 6357
subst 6346 6342 6192 6356 6358
spec 6072 6337 6073
subst 6341 6343 6193 6359 6360
* 6183 5732
+ 6077 6362
* 5 6116
* 6187 6116
+ 6364 6365
= 6366 1
+ 6067 6362
+ 6069 6365
= 6369 6070
= 6365 1
* 6183 5
* 6183 5667
+ 6372 6373
* 6187 17
* 6187 5692
+ 6375 6376
= 6377 1
+ 5666 6373
+ 5691 6376
= 6380 5715
= 6376 1
* 112 5667
* 1 6383
* 127 5692
* 5 6385
= 6386 59
= 6385 1
* 348 112
* 5660 127
= 6390 5528
refl 6389
law 6392
subst 6391 348 5667 6088 6393
= 1 6390
* 5660 1
* 127 238
= 6396 6397
all 5550
spec 86 112 1056
spec 6399 17 6400
spec 6398 112 6401
subst 6395 6389 6383 6402 6393
subst 6388 6389 5915 6394 6403
subst 6388 5915 5670 5929 6404
refl 6384
law 6406
subst 6387 6383 5670 6405 6407
* 6187 1
* 5 5536
= 6409 6410
spec 85 112 5533
spec 6411 5667 6412
subst 6382 6384 5671 6408 6413
refl 6379
law 6415
subst 6381 6373 5671 6414 6416
+ 1 6376
= 6377 6418
= 6375 1
* 1 148
* 5 146
= 6422 59
spec 6086 5 6087
refl 6421
law 6425
subst 6423 148 5665 6424 6426
spec 6411 5 6412
subst 6420 6421 5666 6427 6428
refl 6374
law 6430
subst 6419 6372 5666 6429 6431
subst 6378 6379 6337 6417 6432
* 6187 25
+ 6375 6409
= 6434 6435
* 17 364
* 6437 8
* 6437 5
* 6437 1
+ 6439 6440
= 6438 6441
all 6442
spec 74 6183 1056
spec 6443 5 6444
spec 6436 5667 6445
subst 6371 6374 6337 6433 6446
refl 6368
law 6448
subst 6370 6362 6337 6447 6449
+ 1 6365
= 6366 6451
refl 6363
law 6453
subst 6452 6077 6067 6082 6454
subst 6367 6368 6338 6450 6455
* 6188 1
+ 59 6409
= 6457 6458
spec 79 6183 5102
spec 6459 5732 6460
subst 6336 6363 6338 6456 6461
subst 6336 6338 6193 6361 6462
refl 6333
law 6464
subst 6335 6327 6193 6463 6465
+ 1 6330
= 6331 6467
= 6329 1
* 51 5667
+ 5498 6470
* 51 5692
+ 4552 6472
= 6473 1
+ 5 6470
+ 17 6472
= 6476 25
spec 56 5667 1056
refl 6475
law 6479
subst 6477 6470 5667 6478 6480
+ 1 6472
= 6473 6482
spec 56 5 1056
refl 6471
law 6485
subst 6483 5498 5 6484 6486
subst 6474 6475 5732 6481 6487
* 51 25
+ 4552 55
= 6489 6490
* 51 8
+ 5498 55
= 6492 6493
all 6494
spec 74 51 1056
spec 6495 5 6496
spec 6491 5667 6497
subst 6469 6471 5732 6488 6498
refl 6328
law 6500
subst 6468 6326 5732 6499 6501
subst 6332 6333 6194 6466 6502
* 6189 1
+ 55 6457
= 6504 6505
spec 5194 6184 5195
spec 6506 5732 6507
subst 6191 6328 6194 6503 6508
subst 6191 6194 6114 6325 6509
* 6185 445
* 6189 5661
= 6512 6504
refl 6511
law 6514
subst 6513 445 5732 6092 6515
* 1 5661
= 5662 6517
= 666 1
+ 6184 51
+ 6188 51
= 6521 1
+ 51 6183
+ 1 6523
+ 5 216
+ 51 8
= 6525 6526
spec 34 1 1056
spec 33 51 6528
spec 6527 6183 6529
+ 6183 51
+ 1 6531
+ 6187 51
+ 5 6533
= 6534 8
+ 6187 1
+ 1 6187
= 6536 6537
spec 15 6183 1056
spec 6538 51 6539
refl 6532
law 6541
subst 6535 6531 6523 6540 6542
+ 6188 1
+ 5 6536
= 6544 6545
spec 22 6183 4971
spec 6546 51 6547
subst 6522 6532 6524 6543 6548
subst 6522 6524 6185 6530 6549
s 6184
= 1 6521
+ 6184 0
s 6553
+ 6188 0
s 6555
= 6556 193
add0 6184
law 6558
refl 6554
law 6560
subst 6557 6553 6184 6559 6561
addS 6184 0
law 6563
subst 6522 6554 6551 6562 6564
refl 6520
law 6566
subst 6552 6520 6551 6565 6567
= 666 193
= 568 1
* 5834 1
* 5171 5
= 6572 1
+ 55 238
+ 5498 5890
= 6575 1
+ 1 238
+ 5 5890
= 6578 8
spec 6086 1 6087
refl 6577
law 6581
subst 6579 238 6183 6580 6582
+ 1 5890
= 6575 6584
refl 6574
law 6586
subst 6585 55 1 5595 6587
subst 6576 6577 6184 6583 6588
* 5171 1
+ 55 5536
= 6590 6591
spec 5194 112 5195
spec 6592 1 6593
subst 6573 6574 6184 6589 6594
= 568 64
refl 288
law 6597
subst 6596 283 5834 6060 6598
subst 6570 6571 6184 6595 6599
refl 444
law 6601
subst 6569 288 6184 6600 6602
subst 6519 6551 6520 6568 6603
subst 6519 6520 6185 6550 6604
refl 446
law 6606
subst 6518 444 6185 6605 6607
subst 6182 6511 6186 6516 6608
subst 6182 6186 6114 6510 6609
refl 447
law 6611
subst 6181 446 6114 6610 6612
subst 5664 6115 5677 6180 6613
subst 5664 5677 451 6110 6614
gen 6615
gen 6616
gen 6617
gen 6618
mp 456 5659 6619
intro 6620
imp 423 4374
all 6622
imp 6623 89
all 6624
imp 6625 89
imp 204 6626
all 6627
spec 6627 1 1056
spec 92 1 1056
mp 92 6629 6630
intro 6631
imp 287 4374
all 6633
imp 6634 89
all 6635
imp 6636 89
imp 379 6637
imp 6627 6638
all 6639
imp 916 434
all 6641
imp 6642 89
all 6643
imp 6644 89
imp 97 6645
ind 6627
* 6 112
s 6648
* 6649 1
* 303 0
s 6651
= 6650 6652
imp 6653 89
all 6654
imp 6655 89
imp 916 6656
all 6657
spec 6643 0 1056
spec 181 1 1056
imp 97 186
imp 968 6661
spec 1144 0 1145
spec 6662 1 6663
mp 916 6664 1056
spec 97 1 1056
mp 97 6665 6666
mp 180 6660 6667
intro 6668
dne 6669
intro 6670
gen 6671
mp 6658 6659 6672
intro 6673
intro 6674
mp 6646 6647 6675
spec 3546 5 3547
mp 102 6677 3549
mp 379 6678 1056
mp 204 1056 6679
* 3029 17
s 6681
= 4384 6682
imp 6683 89
all 6684
imp 6685 89
imp 1342 6686
all 6687
imp 6688 89
all 6689
imp 6690 89
* 384 5
= 6692 4595
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
all 6697
= 113 112
imp 6699 89
all 6700
imp 6701 89
* 514 5
= 6703 4606
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 4365 6710
imp 4533 6711
imp 3027 6712
imp 3020 6713
imp 2605 3077
imp 229 6715
all 6716
* 685 5
s 4631
= 6718 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 379 6726
imp 3158 6727
imp 6717 6728
imp 3073 6729
all 6730
= 216 519
imp 6732 89
all 6733
imp 6734 89
= 59 690
imp 6736 89
all 6737
imp 6738 89
imp 363 6739
imp 229 6740
all 6741
* 718 5
* 2298 1
s 6744
= 6743 6745
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 379 6752
imp 375 6753
imp 6742 6754
imp 6735 6755
all 6756
all 6757
spec 400 112 1056
spec 6758 17 6759
spec 6731 17 6760
spec 6714 5 6761
mp 359 6762 1056
mp 371 6763 1056
spec 92 17 1056
mp 6702 6764 6765
mp 740 6766 1056
= 7 563
imp 6768 89
all 6769
imp 6770 89
* 4736 17
s 6772
= 4764 6773
imp 6774 89
all 6775
imp 6776 89
imp 6771 6777
all 6778
imp 6779 89
all 6780
imp 6781 89
= 7 1155
imp 6783 89
all 6784
imp 6785 89
* 3300 1
* 3331 17
s 6788
= 6787 6789
imp 6790 89
all 6791
imp 6792 89
imp 6786 6793
all 6794
imp 6795 89
all 6796
imp 6797 89
* 127 6773
+ 6799 17
* 4736 6800
s 6801
= 4764 6802
imp 6803 89
all 6804
imp 6805 89
imp 6771 6806
all 6807
* 17 4595
+ 6809 1
spec 6796 6810 1056
* 718 1
= 6812 5
imp 6813 89
all 6814
imp 6815 89
s 4840
* 4433 6817
* 112 6817
+ 6819 5
* 3029 6820
s 6821
= 1 6802
* 4736 1
s 6824
* 127 6825
+ 6826 1
* 4736 6827
s 6828
* 4738 6825
= 6829 6830
* 3331 1
s 6832
* 5 6833
+ 6834 1
* 3331 6835
s 6836
* 3331 5
s 6838
* 6839 6833
= 6837 6840
all 6841
spec 411 3029 1056
spec 6842 112 6843
spec 6831 5 6844
refl 6822
law 6846
subst 6823 6822 6818 6845 6847
imp 970 89
* 4738 6773
= 4764 6850
imp 6851 89
all 6852
imp 6853 89
* 3331 364
s 6855
= 6812 6856
imp 6857 89
all 6858
imp 6859 89
* 6856 5
= 6812 6861
imp 6862 89
all 6863
imp 6864 89
imp 6860 6865
= 4688 17
imp 6867 89
all 6868
imp 6869 89
= 4688 69
imp 6871 89
all 6872
imp 6873 89
imp 6870 6874
all 6875
* 193 512
s 6877
spec 249 6878 1056
spec 6876 4433 6879
spec 6866 6817 6880
= 6787 6856
imp 6882 89
all 6883
imp 6884 89
imp 781 6885
spec 6886 1 1056
spec 209 127 4317
spec 252 1 1056
spec 251 127 6889
mp 6771 6890 1056
mp 2460 6888 6891
mp 6849 6892 1056
mp 933 6887 6893
mp 4768 6881 6894
mp 6854 1056 6895
intro 6896
* 3331 112
s 6898
* 6856 6899
= 6787 6900
imp 6901 89
all 6902
imp 6903 89
subst 3780 1 127 1056 3904
* 1155 690
s 6906
* 6907 1
= 6908 5
imp 6909 89
all 6910
imp 6911 89
* 6817 4433
= 1 6850
* 4738 1
* 1 4738
= 6915 6916
spec 66 4433 1056
spec 6917 6817 6918
refl 6818
law 6920
subst 6914 6818 6913 6919 6921
* 2268 1
= 6923 6773
imp 6924 89
all 6925
imp 6926 89
= 6908 6899
imp 6928 89
all 6929
imp 6930 89
* 6899 5
= 6908 6932
imp 6933 89
all 6934
imp 6935 89
imp 6931 6936
* 1233 723
s 6938
* 6939 1
= 6940 17
imp 6941 89
all 6942
imp 6943 89
= 6940 69
imp 6945 89
all 6946
imp 6947 89
imp 6944 6948
all 6949
spec 249 2239 1056
spec 6950 6817 6951
spec 6937 4433 6952
* 2239 17
= 6954 6817
spec 6925 17 1056
mp 6955 6956 1056
intro 6957
mp 6927 6953 6958
subst 6912 6913 6818 6922 6959
subst 6904 127 1 6905 6960
mp 6854 1056 6961
intro 6962
mp 6849 6897 6963
intro 6964
dne 6965
subst 6816 6818 6822 6848 6966
intro 6967
gen 6968
mp 6808 6811 6969
intro 6970
mp 6798 1056 6971
intro 6972
gen 6973
mp 6695 1056 6974
intro 6975
dne 6976
mp 6782 1056 6977
intro 6978
gen 6979
mp 6698 6767 6980
intro 6981
dne 6982
mp 6691 1056 6983
intro 6984
gen 6985
mp 6625 6680 6986
intro 6987
dne 6988
intro 6989
intro 6990
gen 6991
mp 6640 6676 6992
mp 6628 6632 6993
intro 6994
intro 6995
gen 6996
gen 6997
mp 443 6621 6998
intro 6999
s 148
* 17 7001
+ 7002 5
* 112 7003
s 7004
= 7005 1
* 17 17
* 5 7007
* 1 7008
* 1 17
+ 7010 5689
+ 7009 7011
+ 51 7012
s 348
* 7014 7001
= 1 7015
= 7015 1
+ 51 5689
+ 51 7010
* 7018 7019
+ 51 5667
+ 51 5665
* 7021 7022
= 7023 1
+ 7009 5689
+ 7019 7025
* 5 5670
+ 7027 5667
+ 7022 7028
= 7029 1
+ 7010 7025
+ 51 7031
+ 5665 7028
+ 51 7033
= 7034 216
+ 7027 1
+ 5665 7036
+ 5665 1
+ 7027 7038
= 7037 7039
+ 5690 8
+ 5690 1
+ 5 7042
= 7041 7043
all 7044
spec 34 7010 1056
spec 7045 7009 7046
spec 7040 5689 7047
refl 7032
law 7049
subst 7035 7031 7012 7048 7050
+ 7022 1
+ 51 7038
= 7052 7053
+ 5190 1
= 7055 6526
all 7056
spec 23 51 1056
spec 7057 7010 7058
spec 7054 7025 7059
subst 7030 7032 7013 7051 7060
* 51 7019
* 5689 7019
+ 7062 7063
* 51 7022
* 5667 7022
+ 7065 7066
= 7067 1
+ 7019 7063
+ 7022 7066
= 7070 7052
= 7066 1
+ 5689 7009
+ 5667 1
+ 1 5667
= 7074 7075
spec 15 5689 1056
spec 7076 7009 7077
* 5689 7010
+ 5987 7079
* 5667 51
* 5667 5665
+ 7081 7082
= 7083 1
+ 5689 7079
+ 5667 7082
= 7086 7074
= 7082 1
* 1 7007
* 5 7089
* 5 5669
* 17 7091
= 7092 1
* 64 7007
spec 5996 7007 5997
* 59 7007
* 69 5669
* 1 5669
= 7097 7098
= 70 7010
spec 66 5 1056
spec 7100 1 7101
refl 7096
law 7103
subst 7099 59 64 7102 7104
= 1 7097
* 148 1
* 112 59
= 7107 7108
all 7109
spec 86 5 1056
spec 7110 1 7111
spec 84 7007 7112
subst 7106 7096 7090 7113 7104
subst 7093 7096 7094 7105 7114
subst 7093 7094 7009 7095 7115
* 17 7010
* 5 7117
* 112 5665
* 17 7119
= 7120 70
= 7119 1
* 7010 17
* 5665 1
* 5 238
= 7124 7125
spec 85 17 5533
spec 7126 17 7127
* 70 17
* 148 112
= 7130 6183
= 238 6183
spec 66 17 1056
spec 7132 1 7133
refl 7129
law 7135
subst 7131 70 7010 7134 7136
= 1 7130
spec 5926 1 5927
spec 7109 17 7139
subst 7138 7129 7117 7140 7136
subst 7122 7129 7123 7137 7141
subst 7122 7123 7089 7128 7142
refl 7118
law 7144
subst 7121 7117 7089 7143 7145
* 17 238
= 6014 7147
spec 7110 17 7111
spec 7148 7010 7149
subst 7088 7118 7090 7146 7150
subst 7088 7090 7009 7116 7151
refl 7085
law 7153
subst 7087 7079 7009 7152 7154
+ 1 7082
= 7083 7156
spec 53 5689 1056
refl 7080
law 7159
subst 7157 5987 5689 7158 7160
subst 7084 7085 7073 7155 7161
* 5667 216
+ 7081 6014
= 7163 7164
* 5692 8
* 5692 5
+ 7167 5920
= 7166 7168
all 7169
spec 74 5689 1056
spec 7170 51 7171
spec 7165 7010 7172
subst 7072 7080 7073 7162 7173
subst 7072 7073 7025 7078 7174
refl 7069
law 7176
subst 7071 7063 7025 7175 7177
+ 1 7066
= 7067 7179
= 7065 1
* 51 51
* 51 7010
+ 7182 7183
* 51 5665
+ 7182 7185
= 7186 1
+ 51 7183
+ 51 7185
= 7189 216
spec 56 7010 1056
refl 7188
law 7192
subst 7190 7183 7010 7191 7193
+ 1 7185
= 7186 7195
spec 56 51 1056
refl 7184
law 7198
subst 7196 7182 51 7197 7199
subst 7187 7188 7019 7194 7200
* 51 216
+ 7182 55
= 7202 7203
spec 6495 51 6496
spec 7204 7010 7205
subst 7181 7184 7019 7201 7206
refl 7064
law 7208
subst 7180 7062 7019 7207 7209
subst 7068 7069 7026 7178 7210
* 7021 1
+ 55 6014
= 7212 7213
spec 5194 5689 5195
spec 7214 7019 7215
subst 7024 7064 7026 7211 7216
subst 7024 7026 7013 7061 7217
* 7018 402
* 7021 7001
= 7220 7212
= 7001 1
+ 7010 51
+ 1 5665
= 7038 7224
spec 15 7010 1056
spec 7225 51 7226
s 7010
+ 5665 51
= 1 7229
= 7229 1
+ 7010 0
s 7232
+ 5665 0
s 7234
= 7235 193
add0 7010
law 7237
refl 7233
law 7239
subst 7236 7232 7010 7238 7240
addS 7010 0
law 7242
subst 7231 7233 7228 7241 7243
refl 7223
law 7245
subst 7230 7223 7228 7244 7246
= 7001 193
refl 402
law 7249
subst 7248 70 7010 7134 7250
subst 7222 7228 7223 7247 7251
subst 7222 7223 7019 7227 7252
refl 7219
law 7254
subst 7221 402 7019 7253 7255
* 1 7001
= 7015 7257
= 7014 1
+ 5689 51
spec 7076 51 7077
s 5689
+ 5667 51
= 1 7263
= 7263 1
+ 5689 0
s 7266
+ 5667 0
s 7268
= 7269 193
add0 5689
law 7271
refl 7267
law 7273
subst 7270 7266 5689 7272 7274
addS 5689 0
law 7276
subst 7265 7267 7262 7275 7277
refl 7260
law 7279
subst 7264 7260 7262 7278 7280
= 7014 193
spec 7132 5 7133
refl 407
law 7284
subst 7282 69 5689 7283 7285
subst 7259 7262 7260 7281 7286
subst 7259 7260 7018 7261 7287
refl 408
law 7289
subst 7258 407 7018 7288 7290
subst 7017 7219 7020 7256 7291
subst 7017 7020 7013 7218 7292
subst 7016 408 7013 7293 7290
+ 7012 51
+ 5665 5667
+ 7027 7296
+ 7297 51
= 7298 1
+ 51 7011
+ 7009 7300
+ 7027 216
+ 51 7036
= 7302 7303
* 17 5695
+ 7305 8
+ 7305 1
+ 5 7307
= 7306 7308
all 7309
spec 34 7009 1056
spec 7310 51 7311
spec 7304 7011 7312
+ 7011 51
+ 7009 7314
+ 7296 51
+ 7027 7316
= 7317 7036
= 7316 1
+ 7010 7018
+ 5665 216
= 7321 7053
spec 7045 51 7046
spec 7322 5689 7323
+ 7010 7260
+ 5665 7263
= 7326 7038
refl 7325
law 7328
subst 7327 7260 7018 7261 7329
+ 7296 1
+ 5665 7074
= 7331 7332
+ 5690 5
+ 7334 1
= 7335 7041
all 7336
spec 23 7010 1056
spec 7337 5689 7338
spec 7333 51 7339
subst 7319 7325 7320 7330 7340
subst 7319 7320 7300 7324 7341
refl 7315
law 7343
subst 7318 7314 7300 7342 7344
+ 7297 1
+ 7027 7331
= 7346 7347
+ 7305 5
+ 7349 1
= 7350 7306
all 7351
spec 23 7009 1056
spec 7352 7011 7353
spec 7348 51 7354
subst 7299 7315 7301 7345 7355
subst 7299 7301 7013 7313 7356
s 7012
= 1 7298
+ 7012 0
s 7360
+ 7297 0
s 7362
= 7363 193
add0 7012
law 7365
refl 7361
law 7367
subst 7364 7360 7012 7366 7368
addS 7012 0
law 7370
subst 7299 7361 7358 7369 7371
refl 7295
law 7373
subst 7359 7295 7358 7372 7374
= 7005 193
= 7004 1
* 1 5689
+ 7378 5
+ 1 7379
* 17 7380
* 5 5667
+ 7382 17
+ 5 7383
* 112 7384
= 7385 1
* 17 7379
+ 70 7387
* 112 7383
+ 148 7389
= 7390 1
+ 7010 7387
+ 5665 7389
= 7393 7038
= 7389 1
* 17 7378
+ 7396 69
* 112 7382
+ 7398 348
= 7399 1
+ 7009 69
+ 7027 348
= 7402 7036
refl 7401
law 7404
subst 7403 69 5689 7283 7405
+ 1 348
= 7399 7407
= 7398 1
* 17 5689
* 1 7410
* 5 6383
= 7412 59
= 6383 1
* 5689 17
spec 7148 17 7149
* 69 17
= 6389 6183
refl 7417
law 7419
subst 7418 69 5689 7283 7420
= 1 6389
* 348 1
* 112 70
= 7423 7424
spec 5926 5 5927
spec 7425 17 7426
subst 7422 7417 7410 7427 7420
subst 7414 7417 7415 7421 7428
subst 7414 7415 7008 7416 7429
refl 7411
law 7431
subst 7413 7410 7008 7430 7432
* 7010 5689
spec 7126 5689 7127
* 70 5689
* 148 5667
= 7437 5668
refl 7436
law 7439
subst 7438 70 7010 7134 7440
= 1 7437
spec 7109 5689 7139
subst 7442 7436 7396 7443 7440
subst 7409 7436 7434 7441 7444
subst 7409 7434 7411 7435 7445
subst 7409 7411 7009 7433 7446
refl 7397
law 7448
subst 7408 7396 7009 7447 7449
subst 7400 7401 7025 7406 7450
+ 7382 1
* 112 7452
+ 7398 238
= 7453 7454
spec 5893 7378 5894
spec 7455 5 7456
subst 7395 7397 7025 7451 7457
refl 7392
law 7459
subst 7394 7387 7025 7458 7460
+ 1 7389
= 7390 7462
refl 7388
law 7464
subst 7463 70 7010 7134 7465
subst 7391 7392 7031 7461 7466
spec 5893 1 5894
spec 5038 7379 7468
subst 7386 7388 7031 7467 7469
subst 7386 7031 7012 7048 7470
= 7004 238
= 7003 1
+ 7379 1
+ 7383 5
= 7475 1
+ 7378 13
+ 7382 8
+ 5 7452
= 7478 7479
* 17 5692
+ 7481 8
+ 7481 1
+ 5 7483
= 7482 7484
all 7485
spec 34 7378 1056
spec 7486 1 7487
spec 7480 5 7488
+ 7378 8
+ 7382 18
= 7491 7452
refl 7490
law 7493
subst 7492 8 13 5239 7494
+ 7383 1
+ 7382 25
= 7496 7497
+ 7481 5
+ 7499 1
= 7500 7482
all 7501
spec 23 7378 1056
spec 7502 5 7503
spec 7498 1 7504
subst 7476 7490 7477 7495 7505
subst 7476 7477 7380 7489 7506
= 7003 13
= 7002 1
* 5 7019
* 17 7022
= 7511 1
+ 5 7378
spec 4343 7378 4344
* 5 7010
+ 5022 7515
* 17 5665
+ 5025 7517
= 7518 1
+ 5 7515
+ 17 7517
= 7521 25
= 7517 1
* 64 17
spec 5996 17 5997
* 59 17
* 69 112
= 7527 6183
refl 7526
law 7529
subst 7528 59 64 7102 7530
= 1 7527
spec 84 17 7112
subst 7532 7526 7515 7533 7530
subst 7523 7526 7524 7531 7534
subst 7523 7524 7378 7525 7535
refl 7520
law 7537
subst 7522 7515 7378 7536 7538
+ 1 7517
= 7518 7540
refl 7516
law 7542
subst 7541 5022 5 5048 7543
subst 7519 7520 7513 7539 7544
spec 5055 7010 5056
subst 7512 7516 7513 7545 7546
subst 7512 7513 7379 7514 7547
= 7002 70
refl 403
law 7550
subst 7549 402 7019 7253 7551
subst 7509 7510 7379 7548 7552
refl 404
law 7554
subst 7508 403 7379 7553 7555
subst 7473 7474 7380 7507 7556
refl 405
law 7558
subst 7472 404 7380 7557 7559
subst 7377 7381 7012 7471 7560
refl 406
law 7562
subst 7376 405 7012 7561 7563
subst 7006 7358 7295 7375 7564
subst 7006 7295 7013 7357 7565
subst 7006 7013 408 7294 7566
gen 7567
gen 7568
gen 7569
mp 412 7000 7570
intro 7571
* 2025 5
* 2239 1
s 7574
= 7573 7575
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
= 58 364
imp 7583 89
all 7584
spec 3026 193 1056
spec 220 1 1056
mp 220 7586 7587
= 113 127
imp 7589 89
all 7590
imp 7591 89
imp 635 186
imp 2911 7593
spec 1144 17 1145
spec 7594 112 7595
+ 193 5
= 7597 17
spec 421 5 1056
+ 6 17
= 7600 1
+ 51 13
+ 168 5
= 1 7603
= 7603 1
+ 51 17
+ 7606 5
= 7607 1
+ 51 18
= 7609 216
refl 6526
law 7611
subst 7610 8 13 5239 7612
+ 7606 1
+ 51 25
= 7614 7615
spec 7057 5 7058
spec 7616 1 7617
subst 7608 6526 7602 7613 7618
= 7603 13
= 168 1
+ 5 51
spec 4343 51 4344
+ 17 51
= 1 7624
= 7624 1
+ 5 0
s 7627
+ 17 0
s 7629
= 7630 193
add0 5
law 7632
refl 7628
law 7634
subst 7631 7627 5 7633 7635
addS 5 0
law 7637
subst 7626 7628 6 7636 7638
refl 7622
law 7640
subst 7625 7622 6 7639 7641
subst 7621 7622 5190 7623 7642
refl 7
law 7644
subst 7620 6 5190 7643 7645
subst 7605 7055 7602 7619 7646
subst 7604 7 7602 7647 7645
+ 216 5
spec 7057 1 7058
spec 7056 5 7650
= 7600 42
= 6 1
+ 1 51
spec 15 1 1056
spec 14 51 7655
= 1 7622
= 7622 1
+ 1 0
s 7659
= 7628 193
add0 1
law 7662
refl 7660
law 7664
subst 7661 7659 1 7663 7665
addS 1 0
law 7667
subst 7658 7660 193 7666 7668
refl 7654
law 7670
subst 7657 7654 193 7669 7671
subst 7653 7654 216 7656 7672
refl 7597
law 7674
subst 7652 193 216 7673 7675
subst 7601 7649 7602 7651 7676
subst 7601 7602 7 7648 7677
subst 7601 7 17 1056 7678
mp 7598 7599 7679
intro 7680
mp 423 7596 7681
mp 7592 7682 1056
mp 4365 7588 7683
* 3180 5
s 6923
= 7685 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
* 2025 1
* 2024 2024
* 2024 7695
s 7696
= 7694 7697
imp 7698 89
all 7699
= 216 2024
imp 7701 89
all 7702
imp 7703 89
spec 346 380 1056
= 216 568
imp 7706 89
all 7707
imp 7708 89
imp 229 7709
imp 4541 7710
spec 236 168 1056
spec 7711 364 7712
mp 4537 7713 4573
mp 3073 7714 1056
mp 7704 7705 7715
* 563 690
s 7717
* 7718 5
s 6908
= 7719 7720
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
* 561 17
* 561 3179
* 7728 7729
+ 7730 5
* 3180 7731
= 7732 7686
imp 7733 89
all 7734
imp 7735 89
* 283 5
* 283 2024
* 7737 7738
+ 7739 1
spec 7725 7740 1056
* 2025 7740
* 2239 7739
s 7743
= 7742 7744
spec 7734 7739 1056
= 7732 1
* 2025 7739
+ 7748 7694
* 3180 7730
+ 7750 7685
= 7751 1
+ 7748 7697
* 3179 3179
* 3179 7754
s 7755
+ 7750 7756
= 7757 1
* 513 7739
s 7759
+ 7748 7760
* 1698 7730
s 7762
+ 7750 7763
= 7764 1
+ 2025 513
* 7766 7739
s 7767
+ 3180 1698
* 7769 7730
s 7770
* 1 7730
s 7772
= 7771 7773
= 1 2268
= 2268 1
+ 283 168
* 7777 512
s 7778
+ 561 283
* 7780 519
s 7781
= 7782 1
+ 2024 513
s 7784
= 1 7769
+ 3180 1
+ 3179 1
s 7788
= 7787 7789
spec 11 2024 1056
spec 7790 513 7791
refl 7766
law 7793
subst 7786 7766 7785 7792 7794
= 7782 193
* 7780 1
+ 571 288
= 7797 7798
+ 563 5
* 7800 1
+ 3776 59
= 7801 7802
all 7803
spec 80 283 1056
spec 7804 168 7805
spec 7799 512 7806
refl 7779
law 7808
subst 7796 7778 7784 7807 7809
subst 7783 7785 7766 7795 7810
* 1 519
s 7812
= 2268 7813
+ 283 17
s 7815
= 1 7780
addS 283 17
law 7818
refl 7777
law 7820
subst 7817 7777 7816 7819 7821
= 563 193
+ 561 112
= 1 7824
refl 7815
law 7826
subst 7825 7815 127 1056 7827
refl 561
law 7829
subst 7823 127 7815 7828 7830
subst 5202 7816 7777 7822 7831
refl 2239
law 7833
subst 7814 561 7777 7832 7834
subst 7776 7779 7766 7811 7835
subst 7775 2239 7766 7836 7834
refl 7768
law 7838
subst 7774 7766 2239 7837 7839
+ 7748 7759
s 7841
+ 7750 7762
s 7843
= 7844 193
= 1 7770
* 7769 1
* 3180 1
* 1698 1
+ 7848 7849
= 7847 7850
+ 7718 5
* 7852 1
* 7718 1
+ 7854 59
= 7853 7855
all 7856
spec 80 2025 1056
spec 7857 513 7858
spec 7851 7739 7859
refl 7767
law 7861
subst 7846 7767 7841 7860 7862
refl 7842
law 7864
subst 7845 7841 7767 7863 7865
addS 7748 7759
law 7867
subst 7765 7842 7768 7866 7868
subst 7765 7768 7744 7840 7869
+ 7750 193
= 7757 7871
= 1 7762
= 7762 1
* 168 7737
* 512 7738
* 7875 7876
* 519 7729
* 1 7878
= 7879 7755
* 283 7728
= 1 7881
= 7881 1
* 168 5
* 283 7884
* 283 17
* 561 7886
= 7887 571
refl 7885
law 7889
subst 7888 7884 512 1056 7890
+ 7382 5665
+ 5689 7892
+ 5 7893
= 1 7887
= 7887 1
+ 5 5689
* 5834 7897
* 5171 5672
= 7899 1
+ 7897 7892
+ 5672 1
+ 17 7074
= 7902 7903
spec 4928 5689 4929
spec 7904 7892 7905
* 51 7897
* 112 7897
+ 7907 7908
* 51 5672
* 127 5672
+ 7910 7911
= 7912 1
+ 7897 7908
+ 5672 7911
= 7915 7902
= 7911 1
+ 5665 7382
+ 1 5690
= 7042 7919
spec 15 5665 1056
spec 7920 7382 7921
* 112 5689
+ 148 7923
* 127 5667
+ 146 7925
= 7926 1
+ 5665 7923
+ 5690 7925
= 7929 7042
= 7925 1
* 5 348
* 17 5660
= 7933 70
refl 7932
law 7935
subst 7934 348 5667 6088 7936
* 5665 17
* 5690 1
* 17 5536
= 7939 7940
spec 7110 112 7111
spec 7941 17 7942
* 148 17
* 146 112
= 7945 6183
refl 7944
law 7947
subst 7946 148 5665 6424 7948
= 1 7945
* 146 1
* 127 70
= 7951 7952
spec 6399 5 6400
spec 7953 17 7954
subst 7950 7944 7923 7955 7948
subst 7931 7944 7938 7949 7956
subst 7931 7938 7932 7943 7957
subst 7931 7932 7382 7937 7958
refl 7928
law 7960
subst 7930 7923 7382 7959 7961
+ 1 7925
= 7926 7963
refl 7924
law 7965
subst 7964 148 5665 6424 7966
subst 7927 7928 7918 7962 7967
* 127 25
+ 146 5536
= 7969 7970
* 364 8
+ 5538 5187
= 7972 7973
all 7974
spec 74 112 1056
spec 7975 5 7976
spec 7971 5689 7977
subst 7917 7924 7918 7968 7978
subst 7917 7918 7892 7922 7979
refl 7914
law 7981
subst 7916 7908 7892 7980 7982
+ 1 7911
= 7912 7984
= 7910 1
* 51 5689
+ 5498 7987
+ 4552 6470
= 7989 1
+ 5 7987
+ 17 6470
= 7992 25
spec 56 5689 1056
refl 7991
law 7995
subst 7993 7987 5689 7994 7996
+ 1 6470
= 7989 7998
refl 7988
law 8000
subst 7999 5498 5 6484 8001
subst 7990 7991 7897 7997 8002
spec 6491 5689 6497
subst 7986 7988 7897 8003 8004
refl 7909
law 8006
subst 7985 7907 7897 8005 8007
subst 7913 7914 7901 7983 8008
spec 6592 7897 6593
subst 7900 7909 7901 8009 8010
subst 7900 7901 7894 7906 8011
* 5834 7884
* 5171 7886
= 8014 6590
= 7886 1
* 7606 5
* 5834 17
= 8018 1
+ 5498 69
+ 4552 348
= 8021 1
+ 5 69
+ 17 348
= 8024 25
refl 8023
law 8026
subst 8025 69 5689 7283 8027
= 8021 7407
refl 8020
law 8030
subst 8029 5498 5 6484 8031
subst 8022 8023 7897 8028 8032
= 6571 6574
spec 5194 17 5195
spec 8034 5 8035
subst 8019 8020 7897 8033 8036
= 7886 7010
= 283 1
spec 2722 51 2723
= 1 6042
= 6042 1
= 6047 193
add0 17
law 8044
refl 7630
law 8046
subst 8043 7629 17 8045 8047
addS 17 0
law 8049
subst 8042 7630 168 8048 8050
refl 7624
law 8052
subst 8041 7624 168 8051 8053
subst 8039 7624 7606 8040 8054
refl 7884
law 8056
subst 8038 168 7606 8055 8057
subst 8016 8017 7897 8037 8058
refl 8013
law 8060
subst 8015 7884 7897 8059 8061
* 1 7886
= 7887 8063
subst 8064 283 5834 6060 7890
subst 7896 8013 7898 8062 8065
subst 7896 7898 7894 8012 8066
subst 7895 7885 7894 8067 7890
+ 5 5665
* 7606 8069
+ 17 5690
* 5834 8071
= 8072 1
+ 5689 7382
+ 8069 8074
+ 5667 7481
+ 8071 8076
= 8077 1
+ 5665 8074
+ 5 8079
+ 5690 8076
+ 17 8081
= 8082 25
= 8081 1
+ 5689 7918
+ 5690 7481
+ 5667 8086
= 8087 7074
refl 8085
law 8089
subst 8088 7918 7892 7922 8090
+ 5690 7074
+ 5667 7042
= 8092 8093
+ 5805 8
+ 5805 1
+ 5 8096
= 8095 8097
all 8098
spec 34 5665 1056
spec 8099 5689 8100
spec 8094 7382 8101
subst 8084 8085 7893 8091 8102
refl 8080
law 8104
subst 8083 8079 7893 8103 8105
+ 8071 1
+ 17 7042
= 8107 8108
spec 4928 5665 4929
spec 8109 8074 8110
subst 8078 8080 7894 8106 8111
* 51 8069
* 17 8069
+ 8113 8114
* 51 8071
* 112 8071
+ 8116 8117
= 8118 1
+ 8069 8114
+ 8071 8117
= 8121 8107
= 8117 1
+ 69 7517
* 112 5690
+ 348 8125
= 8126 1
+ 5689 7517
+ 5667 8125
= 8129 7074
= 8125 1
* 5689 112
spec 7148 112 7149
* 348 127
= 8134 5528
refl 7527
law 8136
subst 8135 69 5689 7283 8137
= 1 8134
spec 7425 112 7426
subst 8139 7527 7517 8140 8137
subst 8131 7527 8132 8138 8141
subst 8131 8132 7382 8133 8142
refl 8128
law 8144
subst 8130 7517 7382 8143 8145
+ 1 8125
= 8126 8147
refl 8124
law 8149
subst 8148 69 5689 7283 8150
subst 8127 8128 8074 8146 8151
* 112 25
+ 348 238
= 8153 8154
spec 5893 5 5894
spec 8155 5665 8156
subst 8123 8124 8074 8152 8157
refl 8120
law 8159
subst 8122 8114 8074 8158 8160
+ 1 8117
= 8118 8162
= 8116 1
+ 5498 7185
* 51 5690
+ 4552 8166
= 8167 1
+ 5 7185
+ 17 8166
= 8170 25
spec 56 5665 1056
refl 8169
law 8173
subst 8171 7185 5665 8172 8174
+ 1 8166
= 8167 8176
refl 8165
law 8178
subst 8177 5498 5 6484 8179
subst 8168 8169 8069 8175 8180
spec 6491 5665 6497
subst 8164 8165 8069 8181 8182
refl 8115
law 8184
subst 8163 8113 8069 8183 8185
subst 8119 8120 8075 8161 8186
spec 8034 8069 8035
subst 8073 8115 8075 8187 8188
subst 8073 8075 7894 8112 8189
* 7606 7737
* 5834 7728
= 8192 6571
= 7728 1
* 5834 5
* 5171 17
= 8196 1
+ 5498 148
+ 4552 146
= 8199 1
+ 5 148
+ 17 146
= 8202 25
refl 8201
law 8204
subst 8203 148 5665 6424 8205
+ 1 146
= 8199 8207
refl 8198
law 8209
subst 8208 5498 5 6484 8210
subst 8200 8201 8069 8206 8211
spec 6592 5 6593
subst 8197 8198 8069 8212 8213
= 7728 7010
refl 7737
law 8216
subst 8215 283 5834 6060 8217
subst 8194 8195 8069 8214 8218
refl 8191
law 8220
subst 8193 7737 8069 8219 8221
* 1 7728
= 7881 8223
refl 7875
law 8225
subst 8224 168 7606 8055 8226
subst 7883 8191 8070 8222 8227
subst 7883 8070 7894 8190 8228
subst 7883 7894 7885 8068 8229
subst 7883 7885 2024 7891 8230
subst 7882 7875 2024 8231 8226
* 3179 1
= 8233 7755
= 1 7878
= 7878 1
* 512 283
* 8237 2024
* 519 561
* 8239 3179
* 1 3179
= 8240 8241
* 519 1
= 8243 7812
spec 66 512 1056
spec 8244 283 8245
refl 8238
law 8247
subst 8242 8237 2024 8246 8248
= 1 8240
* 8239 1
* 519 571
= 8251 8252
* 690 5
* 8254 1
* 690 59
= 8255 8256
all 8257
spec 86 512 1056
spec 8258 283 8259
spec 8253 2024 8260
subst 8250 8238 7876 8261 8248
subst 8236 8238 7695 8249 8262
refl 7876
law 8264
subst 8235 7876 7695 8263 8265
refl 7696
law 8267
subst 8234 7695 7876 8266 8268
subst 7880 2024 7875 8232 8269
* 7728 1
* 1698 8271
* 7881 8243
= 8272 8273
* 2198 59
* 690 1
* 568 8276
= 8275 8277
all 8278
* 3772 59
* 2424 70
= 8280 8281
all 8282
all 8283
spec 354 168 1056
spec 8284 512 8285
spec 8279 7737 8286
spec 8274 7738 8287
subst 7874 7877 7696 8270 8288
refl 7759
law 8290
subst 7873 7759 7696 8289 8291
refl 7753
law 8293
subst 7872 7696 7759 8292 8294
subst 7758 7761 7744 7870 8295
+ 7750 1
= 7751 8297
refl 7749
law 8299
subst 8298 7694 7697 1056 8300
subst 7752 7753 7744 8296 8301
+ 7730 1
* 3180 8303
+ 7750 7848
= 8304 8305
* 7718 8
+ 7719 7854
= 8307 8308
all 8309
spec 74 2025 1056
spec 8310 7739 8311
spec 8306 1 8312
subst 7747 7749 7744 8302 8313
mp 7745 7746 8314
intro 8315
mp 7736 7741 8316
intro 8317
mp 7727 1056 8318
intro 8319
gen 8320
mp 7700 7716 8321
intro 8322
dne 8323
mp 7693 1056 8324
intro 8325
gen 8326
mp 7585 7684 8327
intro 8328
dne 8329
mp 7582 1056 8330
intro 8331
gen 8332
mp 378 1056 8333
intro 8334
dne 8335
intro 8336
intro 8337
intro 8338
intro 8339
gen 8340
gen 8341
gen 8342
gen 8343
mp 401 7572 8344
intro 8345
* 5660 69
= 8347 1
* 112 83
* 112 69
* 127 8350
= 8351 1
* 112 5995
* 146 148
= 1 8354
spec 7953 70 7954
refl 350
law 8357
subst 8355 350 8353 8356 8358
= 8351 5536
= 8350 1
* 17 148
= 1 8362
= 8362 1
= 8362 70
refl 5995
law 8366
subst 8365 70 7010 7134 8367
subst 8364 7515 7378 7536 8368
subst 8363 5995 7378 8369 8367
* 17 64
= 7923 1
* 1 69
= 7932 59
refl 8373
law 8375
subst 8374 69 5689 7283 8376
* 7010 5
spec 7126 5 7127
* 70 5
= 7944 7010
refl 8380
law 8382
subst 8381 70 7010 7134 8383
= 1 7944
spec 7109 5 7139
subst 8385 8380 8371 8386 8383
subst 8372 8380 8378 8384 8387
subst 8372 8378 8373 8379 8388
subst 8372 8373 7378 8377 8389
= 8350 238
refl 83
law 8392
subst 8391 59 64 7102 8393
subst 8361 8371 7378 8390 8394
subst 8361 7378 5995 8370 8395
refl 8349
law 8397
subst 8360 83 5995 8396 8398
subst 8352 8353 350 8359 8399
spec 6398 59 6401
subst 8348 8349 350 8400 8401
gen 8402
gen 8403
gen 8404
gen 8405
mp 355 8346 8406
intro 8407
spec 337 1 1056
mp 229 8409 1056
* 168 1
* 17 7007
s 8412
= 8411 8413
imp 8414 89
all 8415
imp 8416 89
s 59
* 6 8418
= 8419 341
spec 8415 8418 1056
s 64
* 193 8422
* 1 1
* 1 8424
s 8425
= 8423 8426
subst 918 5 193 1056 1911
s 6
* 6 5
s 8430
* 8429 8431
= 8432 1
+ 8424 8425
+ 8424 8434
+ 8424 8435
+ 1 8436
+ 1 8437
+ 1 8438
+ 51 8439
+ 51 8440
* 193 193
* 193 8442
s 8443
* 6 6
* 6 8445
s 8446
= 1 8447
= 8447 1
+ 8440 51
+ 339 340
+ 339 8451
+ 339 8452
+ 5 8453
+ 5 8454
+ 5 8455
+ 51 8456
+ 8457 51
= 8458 1
+ 8439 51
+ 51 8460
+ 8456 51
+ 51 8462
= 8463 216
= 8462 1
+ 51 8438
+ 1 8466
spec 6527 8438 6529
+ 8438 51
+ 1 8469
+ 8455 51
+ 5 8471
= 8472 8
= 8471 1
+ 51 8437
+ 1 8475
spec 6527 8437 6529
+ 8437 51
+ 1 8478
+ 8454 51
+ 5 8480
= 8481 8
= 8480 1
+ 51 8436
+ 1 8484
spec 6527 8436 6529
+ 8436 51
+ 1 8487
+ 8453 51
+ 5 8489
= 8490 8
= 8489 1
+ 51 8435
+ 8424 8493
+ 339 216
+ 339 1
+ 51 8496
= 8495 8497
+ 7007 8
+ 7007 1
+ 5 8500
= 8499 8501
all 8502
spec 34 8424 1056
spec 8503 51 8504
spec 8498 8435 8505
+ 8435 51
+ 8424 8507
+ 8452 51
+ 339 8509
= 8510 8496
= 8509 1
+ 51 8434
+ 8424 8513
spec 8498 8434 8505
+ 8434 51
+ 8424 8516
+ 8451 51
+ 339 8518
= 8519 8496
= 8518 1
+ 51 8425
+ 8424 8522
spec 8498 8425 8505
+ 8425 51
+ 8424 8525
+ 340 51
+ 339 8527
= 8528 8496
+ 340 1
+ 1 340
= 8530 8531
spec 15 8425 1056
spec 8532 51 8533
refl 8526
law 8535
subst 8529 8525 8522 8534 8536
+ 8451 1
+ 339 8530
= 8538 8539
+ 7007 5
+ 8541 1
= 8542 8499
all 8543
spec 23 8424 1056
spec 8544 8425 8545
spec 8540 51 8546
subst 8521 8526 8523 8537 8547
subst 8521 8523 8513 8524 8548
refl 8517
law 8550
subst 8520 8516 8513 8549 8551
+ 8452 1
+ 339 8538
= 8553 8554
spec 8544 8434 8545
spec 8555 51 8556
subst 8512 8517 8514 8552 8557
subst 8512 8514 8493 8515 8558
refl 8508
law 8560
subst 8511 8507 8493 8559 8561
+ 8453 1
+ 339 8553
= 8563 8564
spec 8544 8435 8545
spec 8565 51 8566
subst 8492 8508 8494 8562 8567
subst 8492 8494 8484 8506 8568
refl 8488
law 8570
subst 8491 8487 8484 8569 8571
+ 8454 1
+ 5 8563
= 8573 8574
spec 22 8436 4971
spec 8575 51 8576
subst 8483 8488 8485 8572 8577
subst 8483 8485 8475 8486 8578
refl 8479
law 8580
subst 8482 8478 8475 8579 8581
+ 8455 1
+ 5 8573
= 8583 8584
spec 22 8437 4971
spec 8585 51 8586
subst 8474 8479 8476 8582 8587
subst 8474 8476 8466 8477 8588
refl 8470
law 8590
subst 8473 8469 8466 8589 8591
+ 8456 1
+ 5 8583
= 8593 8594
spec 22 8438 4971
spec 8595 51 8596
subst 8465 8470 8467 8592 8597
subst 8465 8467 8440 8468 8598
refl 8461
law 8600
subst 8464 8460 8440 8599 8601
+ 8457 1
+ 51 8593
= 8603 8604
spec 7057 8439 7058
spec 8605 51 8606
subst 8459 8461 8441 8602 8607
s 8440
= 1 8458
+ 8440 0
s 8611
+ 8457 0
s 8613
= 8614 193
add0 8440
law 8616
refl 8612
law 8618
subst 8615 8611 8440 8617 8619
addS 8440 0
law 8621
subst 8459 8612 8609 8620 8622
refl 8450
law 8624
subst 8610 8450 8609 8623 8625
= 8447 193
= 8446 1
+ 1 8424
+ 1 8629
+ 51 8630
* 216 8631
+ 5 339
+ 5 8633
+ 51 8634
* 5190 8635
= 8636 1
+ 1 8435
+ 8631 8638
+ 5 8452
+ 8635 8640
= 8641 1
+ 8630 8638
+ 51 8643
+ 8634 8640
+ 51 8645
= 8646 216
= 8645 1
+ 8629 8638
+ 1 8649
+ 8633 8640
+ 5 8651
= 8652 8
= 8651 1
+ 8424 8638
+ 1 8655
+ 339 8640
+ 5 8657
= 8658 8
+ 339 8
+ 5 8496
= 8660 8661
spec 8503 1 8504
spec 8662 8435 8663
refl 8656
law 8665
subst 8659 8655 8437 8664 8666
+ 8633 1
= 8668 8661
spec 22 8424 4971
spec 8669 8638 8670
subst 8654 8656 8438 8667 8671
refl 8650
law 8673
subst 8653 8649 8438 8672 8674
+ 8634 1
+ 5 8668
= 8676 8677
spec 22 8629 4971
spec 8678 8638 8679
subst 8648 8650 8439 8675 8680
refl 8644
law 8682
subst 8647 8643 8439 8681 8683
+ 8635 1
+ 51 8676
= 8685 8686
spec 7057 8630 7058
spec 8687 8638 8688
subst 8642 8644 8440 8684 8689
* 51 8631
* 1 8631
+ 8691 8692
* 51 8635
* 5 8635
+ 8694 8695
= 8696 1
+ 8631 8692
+ 8635 8695
= 8699 8685
= 8695 1
* 1 8630
+ 52 8702
* 5 8634
+ 5022 8704
= 8705 1
+ 1 8702
+ 5 8704
= 8708 8
= 8704 1
* 1 8629
+ 8424 8711
* 5 8633
+ 339 8713
= 8714 8496
* 5 8
+ 339 59
= 8716 8717
spec 73 1 5076
spec 8718 8424 8719
refl 8712
law 8721
subst 8715 8711 8434 8720 8722
spec 8718 8629 8719
subst 8710 8712 8435 8723 8724
refl 8707
law 8726
subst 8709 8702 8435 8725 8727
+ 1 8704
= 8705 8729
refl 8703
law 8731
subst 8730 52 1 5084 8732
subst 8706 8707 8638 8728 8733
spec 5091 8630 5092
subst 8701 8703 8638 8734 8735
refl 8698
law 8737
subst 8700 8692 8638 8736 8738
+ 1 8695
= 8696 8740
= 8694 1
* 51 8630
+ 7182 8743
* 51 8634
+ 7182 8745
= 8746 1
+ 51 8743
+ 51 8745
= 8749 216
= 8745 1
* 51 8629
+ 55 8752
* 51 8633
+ 5498 8754
= 8755 1
+ 1 8752
+ 5 8754
= 8758 8
= 8754 1
* 51 8424
+ 55 8761
* 51 339
+ 5498 8763
= 8764 1
+ 1 8761
+ 5 8763
= 8767 8
spec 56 8424 1056
refl 8766
law 8770
subst 8768 8761 8424 8769 8771
+ 1 8763
= 8764 8773
refl 8762
law 8775
subst 8774 55 1 5595 8776
subst 8765 8766 8629 8772 8777
spec 6495 1 6496
spec 6494 8424 8779
subst 8760 8762 8629 8778 8780
refl 8757
law 8782
subst 8759 8752 8629 8781 8783
+ 1 8754
= 8755 8785
refl 8753
law 8787
subst 8786 55 1 5595 8788
subst 8756 8757 8630 8784 8789
spec 6494 8629 8779
subst 8751 8753 8630 8790 8791
refl 8748
law 8793
subst 8750 8743 8630 8792 8794
+ 1 8745
= 8746 8796
refl 8744
law 8798
subst 8797 7182 51 7197 8799
subst 8747 8748 8631 8795 8800
spec 7204 8630 7205
subst 8742 8744 8631 8801 8802
refl 8693
law 8804
subst 8741 8691 8631 8803 8805
subst 8697 8698 8639 8739 8806
spec 5194 1 5195
spec 5193 8631 8808
subst 8637 8693 8639 8807 8809
subst 8637 8639 8440 8690 8810
* 216 8442
* 5190 8445
= 8813 5191
= 8445 1
* 216 216
* 5190 5190
= 8817 1
+ 216 8629
spec 7056 8629 7650
* 1 216
+ 7202 8821
* 51 5190
* 5 5190
+ 8823 8824
= 8825 1
+ 216 8821
+ 5190 8824
= 8828 7055
= 8824 1
+ 52 8424
+ 5022 339
+ 1 339
= 8832 8833
refl 8831
law 8835
subst 8834 52 1 5084 8836
spec 5091 1 5092
subst 8830 8831 8629 8837 8838
refl 8827
law 8840
subst 8829 8821 8629 8839 8841
+ 1 8824
= 8825 8843
= 8823 1
+ 7182 5498
= 8846 1
+ 51 55
+ 51 5498
= 8849 216
refl 8848
law 8851
subst 8850 55 1 5595 8852
+ 1 5498
= 8846 8854
refl 7203
law 8856
subst 8855 7182 51 7197 8857
subst 8847 8848 216 8853 8858
spec 7204 1 7205
subst 8845 7203 216 8859 8860
refl 8822
law 8862
subst 8844 7202 216 8861 8863
subst 8826 8827 8819 8842 8864
spec 5193 216 8808
subst 8818 8822 8819 8865 8866
subst 8818 8819 8631 8820 8867
* 216 193
* 5190 6
= 8870 5191
refl 8869
law 8872
subst 8871 193 216 7673 8873
* 1 6
= 8445 8875
refl 8442
law 8877
subst 8876 193 216 7673 8878
subst 8815 8869 8816 8874 8879
subst 8815 8816 8631 8868 8880
refl 8812
law 8882
subst 8814 8442 8631 8881 8883
* 1 8445
= 8446 8885
refl 8443
law 8887
subst 8886 193 216 7673 8888
subst 8628 8812 8632 8884 8889
subst 8628 8632 8440 8811 8890
refl 8444
law 8892
subst 8627 8443 8440 8891 8893
subst 8449 8609 8450 8626 8894
subst 8449 8450 8441 8608 8895
subst 8448 8444 8441 8896 8893
+ 51 216
+ 51 8629
* 8898 8899
+ 51 5190
+ 51 8633
* 8901 8902
= 8903 1
+ 1 8638
+ 51 8905
+ 8899 8906
+ 5 8640
+ 51 8908
+ 8902 8909
= 8910 1
+ 8629 8906
+ 51 8912
+ 8633 8909
+ 51 8914
= 8915 216
= 8914 1
+ 8424 8906
+ 1 8918
+ 339 8909
+ 5 8920
= 8921 8
= 8920 1
+ 8424 8905
+ 51 8924
+ 339 8908
+ 51 8926
= 8927 216
= 8926 1
spec 8662 8638 8663
subst 8929 8656 8438 8667 8930
refl 8925
law 8932
subst 8928 8924 8438 8931 8933
spec 8498 8905 8505
subst 8923 8925 8466 8934 8935
refl 8919
law 8937
subst 8922 8918 8466 8936 8938
spec 8669 8906 8670
subst 8917 8919 8467 8939 8940
subst 8917 8467 8440 8468 8941
refl 8913
law 8943
subst 8916 8912 8440 8942 8944
+ 8902 1
+ 51 8668
= 8946 8947
spec 7057 8629 7058
spec 8948 8906 8949
subst 8911 8913 8441 8945 8950
* 51 8899
* 216 8899
+ 8952 8953
* 51 8902
* 5190 8902
+ 8955 8956
= 8957 1
+ 8899 8953
+ 8902 8956
= 8960 8946
= 8956 1
+ 1 8434
+ 8899 8963
+ 5 8451
+ 8902 8965
= 8966 1
+ 8629 8963
+ 51 8968
+ 8633 8965
+ 51 8970
= 8971 216
= 8970 1
+ 8424 8963
+ 1 8974
+ 339 8965
+ 5 8976
= 8977 8
spec 8662 8434 8663
refl 8975
law 8980
subst 8978 8974 8638 8979 8981
spec 8669 8963 8670
subst 8973 8975 8905 8982 8983
refl 8969
law 8985
subst 8972 8968 8905 8984 8986
spec 8948 8963 8949
subst 8967 8969 8906 8987 8988
* 1 8899
+ 8952 8990
* 5 8902
+ 8955 8992
= 8993 1
+ 8899 8990
+ 8902 8992
= 8996 8946
= 8992 1
+ 52 8711
+ 5022 8713
= 9000 1
+ 1 8711
+ 5 8713
= 9003 8
refl 9002
law 9005
subst 9004 8711 8434 8720 9006
+ 1 8713
= 9000 9008
refl 8999
law 9010
subst 9009 52 1 5084 9011
subst 9001 9002 8963 9007 9012
spec 5091 8629 5092
subst 8998 8999 8963 9013 9014
refl 8995
law 9016
subst 8997 8990 8963 9015 9017
+ 1 8992
= 8993 9019
= 8955 1
+ 7182 8752
+ 7182 8754
= 9023 1
+ 51 8752
+ 51 8754
= 9026 216
refl 9025
law 9028
subst 9027 8752 8629 8781 9029
= 9023 8785
refl 9022
law 9032
subst 9031 7182 51 7197 9033
subst 9024 9025 8899 9030 9034
spec 7204 8629 7205
subst 9021 9022 8899 9035 9036
refl 8991
law 9038
subst 9020 8952 8899 9037 9039
subst 8994 8995 8964 9018 9040
spec 5193 8899 8808
subst 8962 8991 8964 9041 9042
subst 8962 8964 8906 8989 9043
refl 8959
law 9045
subst 8961 8953 8906 9044 9046
+ 1 8956
= 8957 9048
refl 8954
law 9050
subst 9049 8952 8899 9037 9051
subst 8958 8959 8907 9047 9052
* 8901 1
+ 55 5191
= 9054 9055
spec 5194 216 5195
spec 9056 8899 9057
subst 8904 8954 8907 9053 9058
subst 8904 8907 8441 8951 9059
* 193 1
s 9061
* 8898 9062
* 8901 8431
= 9064 9054
= 8431 1
+ 8629 51
+ 8633 51
= 9068 1
+ 51 8424
+ 1 9070
spec 6527 8424 6529
+ 8424 51
+ 1 9073
+ 339 51
+ 5 9075
= 9076 8
= 8496 8833
spec 15 8424 1056
spec 9078 51 9079
refl 9074
law 9081
subst 9077 9073 9070 9080 9082
spec 8669 51 8670
subst 9069 9074 9071 9083 9084
subst 9069 9071 8899 9072 9085
s 8629
= 1 9068
+ 8629 0
s 9089
+ 8633 0
s 9091
= 9092 193
add0 8629
law 9094
refl 9090
law 9096
subst 9093 9089 8629 9095 9097
addS 8629 0
law 9099
subst 9069 9090 9087 9098 9100
refl 9067
law 9102
subst 9088 9067 9087 9101 9103
= 8431 193
= 8430 1
* 216 1
* 5190 5
= 9108 1
+ 55 8424
+ 5498 339
= 9111 8833
refl 9110
law 9113
subst 9112 55 1 5595 9114
spec 5193 1 8808
subst 9109 9110 8629 9115 9116
= 8430 64
refl 9061
law 9119
subst 9118 193 216 7673 9120
subst 9106 9107 8629 9117 9121
refl 9062
law 9123
subst 9105 9061 8629 9122 9124
subst 9066 9087 9067 9104 9125
subst 9066 9067 8899 9086 9126
refl 9063
law 9128
subst 9065 9062 8899 9127 9129
* 1 8431
= 8432 9131
s 193
= 8429 1
+ 216 51
+ 5190 51
= 9136 1
+ 51 7654
+ 51 7622
= 9139 216
refl 9138
law 9141
subst 9140 7654 216 7656 9142
spec 7056 51 7650
subst 9137 9138 8898 9143 9144
s 216
= 1 9136
+ 216 0
s 9148
+ 5190 0
s 9150
= 9151 193
add0 216
law 9153
refl 9149
law 9155
subst 9152 9148 216 9154 9156
addS 216 0
law 9158
subst 9137 9149 9146 9157 9159
refl 9135
law 9161
subst 9147 9135 9146 9160 9162
= 8429 193
refl 9133
law 9165
subst 9164 193 216 7673 9166
subst 9134 9146 9135 9163 9167
subst 9134 9135 8898 9145 9168
* 9133 9062
refl 9170
law 9171
subst 9132 9133 8898 9169 9172
subst 8433 9063 8900 9130 9173
subst 8433 8900 8441 9060 9174
subst 8433 8441 8444 8897 9175
subst 8427 193 5 8428 9176
mp 8420 8421 9177
intro 9178
mp 8417 1056 9179
intro 9180
gen 9181
mp 196 8410 9182
intro 9183
dne 9184
intro 9185
gen 9186
mp 347 8408 9187
intro 9188
spec 198 1 1056
= 0 1
imp 9191 89
imp 229 9192
spec 189 0 1056
spec 9193 1 9194
mp 229 9195 1056
subst 3780 1 0 1056 3904
mp 9191 9196 9197
intro 9198
mp 192 9190 9199
intro 9200
gen 9201
mp 338 9189 9202
intro 9203
imp 316 89
all 9205
= 3567 17
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
imp 616 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
* 193 5
spec 300 9217 1056
spec 9216 17 9218
imp 624 89
all 9220
imp 9221 89
spec 9220 1 1056
imp 3574 624
* 381 1
+ 9225 5
= 9226 512
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 1746 9231
imp 9232 89
imp 9233 1755
all 9234
= 309 519
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 307 9240
imp 9241 89
= 519 318
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
imp 307 9247
imp 9248 89
imp 9242 9249
all 9250
all 9251
spec 329 112 1056
spec 9252 17 9253
spec 9235 5 9254
spec 9224 1 9255
mp 316 9256 1056
mp 325 9223 9257
intro 9258
mp 9222 1056 9259
intro 9260
gen 9261
mp 9206 9219 9262
intro 9263
dne 9264
gen 9265
gen 9266
gen 9267
mp 336 9204 9268
intro 9269
mp 315 1056 3713
intro 9271
dne 9272
mp 307 1056 9273
mp 313 1056 1056
intro 9275
intro 9276
mp 315 1056 9277
intro 9278
dne 9279
spec 464 1 1056
= 1 3726
subst 9282 309 127 1056 3736
subst 1991 309 318 3737 9283
mp 319 9281 9284
intro 9285
mp 466 1056 9286
intro 9287
gen 9288
mp 312 9280 9289
intro 9290
dne 9291
mp 322 9274 9292
intro 9293
intro 9294
gen 9295
gen 9296
gen 9297
gen 9298
mp 330 9270 9299
intro 9300
= 289 168
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 287 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 299 9311
all 9312
+ 8411 5
= 9314 0
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
imp 894 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
ind 299
+ 58 0
= 9326 0
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
imp 220 9331
imp 9332 89
spec 9322 0 1056
mp 220 1056 7587
* 193 0
+ 9336 0
= 9337 0
spec 9328 0 1056
* 6 0
+ 9340 0
= 9341 1
mul0 193
law 9343
add0 9336
law 9345
subst 9342 9336 0 9344 9346
mp 9338 9339 9347
intro 9348
mp 9330 9335 9349
intro 9350
mp 9333 9334 9351
intro 9352
mp 9324 9325 9353
+ 571 5
= 9355 283
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
imp 1342 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
mp 293 1056 1056
intro 9366
intro 9367
mp 295 1056 9368
intro 9369
dne 9370
+ 3776 5
= 9372 561
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 6771 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
= 6 283
imp 9383 89
s 168
+ 9385 1
= 9386 561
imp 9387 89
all 9388
imp 9389 89
+ 571 168
= 9391 283
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
imp 9390 9396
imp 9397 89
spec 9380 6 1056
imp 7621 89
s 283
+ 9401 1
= 9402 5
imp 9403 89
all 9404
imp 9405 89
imp 9400 9406
imp 1094 9407
spec 210 6 1056
spec 9408 283 9409
mp 2932 9410 1056
mp 9384 9411 1056
mp 9390 1056 9412
+ 288 6
= 9414 168
spec 9393 1 1056
+ 568 168
= 9417 1
s 289
s 3759
= 9420 193
refl 9419
law 9422
subst 9421 289 17 1056 9423
addS 288 5
law 9425
subst 9418 9419 168 9424 9426
mp 9415 9416 9427
intro 9428
mp 9395 9413 9429
intro 9430
mp 9398 9399 9431
intro 9432
mp 9382 1056 9433
intro 9434
+ 571 0
= 9436 283
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 4541 9441
imp 9442 89
spec 9380 0 1056
spec 220 112 1056
mp 4541 1056 9445
* 283 193
+ 9447 0
= 9448 168
spec 9438 193 1056
+ 4210 0
= 9451 1
+ 288 283
= 4050 1
+ 64 1
+ 64 168
= 9455 9456
= 1 561
= 1 168
refl 6
law 9460
subst 9459 6 283 1056 9461
refl 283
law 9463
subst 9458 283 6 9462 9464
+ 58 6
refl 9466
law 9467
subst 9457 6 283 9465 9468
subst 9454 9414 168 9427 9469
mulS 283 1
law 9471
add0 9447
law 9473
subst 9452 9447 9453 9472 9474
subst 9452 9453 168 9470 9475
mp 9449 9450 9476
intro 9477
mp 9440 9446 9478
intro 9479
mp 9443 9444 9480
intro 9481
mp 9382 1056 9482
intro 9483
mp 9384 9435 9484
intro 9485
dne 9486
mp 9382 1056 9487
intro 9488
gen 9489
mp 292 9371 9490
intro 9491
dne 9492
intro 9493
mp 295 1056 3939
intro 9495
dne 9496
mp 287 9494 9497
mp 9365 1056 9498
intro 9499
gen 9500
mp 298 1056 9501
intro 9502
dne 9503
intro 9504
gen 9505
mp 9313 9354 9506
gen 9507
mp 301 9301 9508
intro 9509
= 8 283
imp 9511 89
all 9512
imp 9513 89
imp 9514 268
imp 229 9515
all 9516
imp 9517 272
imp 9518 89
imp 9519 89
imp 229 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
imp 280 9525
all 9526
= 8 0
imp 9528 89
all 9529
imp 9530 89
imp 9531 268
imp 229 9532
all 9533
imp 9534 200
imp 9535 89
imp 9536 89
imp 229 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
ind 280
= 59 168
imp 9544 89
all 9545
imp 9546 89
imp 9531 9547
imp 229 9548
all 9549
imp 102 89
imp 9550 9551
imp 9552 89
imp 9553 89
imp 220 9554
imp 9555 89
spec 9540 193 1056
= 216 0
imp 9558 89
all 9559
imp 9560 89
spec 181 0 1056
imp 108 229
imp 225 9563
all 9564
spec 125 51 1056
spec 9565 1 9566
spec 9564 0 9567
mp 229 9568 1056
mp 9531 9569 1056
mp 9561 9562 9570
intro 9571
dne 9572
intro 9573
intro 9574
gen 9575
mp 9550 1056 9576
mp 102 9577 3549
intro 9578
mp 9553 9335 9579
intro 9580
mp 9556 9557 9581
intro 9582
mp 9542 9543 9583
= 8 561
imp 9585 89
all 9586
imp 9587 89
imp 9588 268
imp 229 9589
all 9590
imp 635 89
imp 9591 9592
imp 9593 89
imp 9594 89
imp 229 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
* 5 168
= 216 9601
imp 9602 89
all 9603
imp 9604 89
* 17 283
= 59 9606
imp 9607 89
all 9608
imp 9609 89
imp 9514 9610
imp 229 9611
all 9612
= 113 9601
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
imp 9613 9618
imp 9619 89
imp 9620 89
imp 9605 9621
imp 9622 89
spec 9598 8875 1056
= 216 168
imp 9625 89
all 9626
imp 9627 89
spec 236 1 1056
spec 235 6 9629
mp 229 9630 1056
spec 220 5 1056
mp 9628 9631 9632
mp 9605 1056 9633
imp 9459 89
= 70 112
imp 9636 89
all 9637
imp 9638 89
= 70 148
imp 9640 89
all 9641
imp 9642 89
imp 9639 9643
spec 249 1 1056
spec 248 5 9645
spec 9644 168 9646
imp 363 416
imp 229 9648
spec 9649 1 1056
mp 229 9650 1056
spec 251 17 6889
spec 209 168 4317
mp 9514 9653 1056
mp 9635 9654 1056
mp 287 9652 9655
mp 264 9651 9656
mp 268 9647 9657
mp 9610 1056 9658
intro 9659
= 64 9601
spec 9608 5 1056
= 7010 9606
subst 3780 1 168 1056 3904
* 1 283
= 288 9665
spec 66 168 1056
spec 9666 5 9667
subst 9663 168 1 9664 9668
mp 9661 9662 9669
intro 9670
mp 9610 1056 9671
intro 9672
mp 9635 9660 9673
intro 9674
dne 9675
intro 9676
intro 9677
gen 9678
mp 9613 1056 9679
= 8 9601
imp 9681 89
all 9682
imp 9683 89
spec 2714 1 2715
spec 4484 8875 9685
mp 121 9686 1056
spec 259 1 1056
spec 258 6 9688
mp 9628 9689 9632
mp 9684 9687 9690
mp 9617 9680 9691
intro 9692
mp 9620 9634 9693
intro 9694
mp 9623 9624 9695
intro 9696
intro 9697
mp 121 1056 1056
intro 9699
intro 9700
mp 273 1056 9701
intro 9702
dne 9703
mp 121 9698 9704
intro 9705
mp 271 1056 1056
intro 9707
intro 9708
mp 273 1056 9709
intro 9710
dne 9711
mp 271 9706 9712
intro 9713
mp 274 1056 1056
intro 9715
intro 9716
mp 276 1056 9717
intro 9718
dne 9719
mp 274 9714 9720
intro 9721
mp 276 1056 2889
intro 9723
dne 9724
mp 229 9722 9725
intro 9726
mp 277 9727 1056
mp 9600 1056 9728
intro 9729
gen 9730
mp 279 1056 9731
intro 9732
dne 9733
intro 9734
gen 9735
mp 9527 9584 9736
gen 9737
mp 282 9510 9738
intro 9739
+ 5025 1
= 9741 69
imp 9742 89
all 9743
imp 9744 89
= 25 5025
imp 9746 89
all 9747
imp 9748 89
= 113 5879
imp 9750 89
all 9751
imp 9752 89
+ 5879 1
= 9754 5
imp 9755 89
all 9756
imp 9757 89
imp 9758 121
imp 9753 9759
spec 4485 5022 4486
spec 9760 59 9761
= 5 5022
spec 4324 5022 4325
= 1 5025
refl 5022
law 9766
subst 9765 5022 5 5048 9767
mp 9763 9764 9768
mp 9749 9762 9769
= 9754 148
imp 9771 89
all 9772
imp 9773 89
imp 229 9774
imp 6702 9775
= 147 5890
imp 9777 89
all 9778
imp 9779 89
imp 108 9780
imp 4533 9781
all 9782
= 935 112
imp 9784 89
all 9785
imp 9786 89
* 364 17
+ 9788 1
= 9789 148
imp 9790 89
all 9791
imp 9792 89
imp 108 9793
imp 9787 9794
all 9795
all 9796
spec 157 5 1056
spec 9797 5 9798
spec 9783 51 9799
spec 9776 1 9800
mp 2924 9801 2926
mp 229 9802 1056
mp 9745 9770 9803
intro 9804
gen 9805
gen 9806
mp 260 9740 9807
intro 9808
+ 7624 1
= 9810 7622
imp 9811 89
all 9812
imp 9813 89
= 5757 18
imp 9815 89
all 9816
imp 9817 89
imp 9818 4482
all 9819
spec 166 5 1056
spec 9820 1 9821
spec 164 51 9822
= 169 7622
imp 9824 89
all 9825
imp 9826 89
= 9810 168
imp 9828 89
all 9829
imp 9830 89
+ 6042 1
= 9832 283
imp 9833 89
all 9834
imp 9835 89
= 9832 5
imp 9837 89
all 9838
imp 9839 89
imp 1094 9840
imp 9836 9841
+ 5203 1
= 9843 17
imp 9844 89
all 9845
imp 9846 89
= 9843 5
imp 9848 89
all 9849
imp 9850 89
imp 108 9851
imp 9847 9852
all 9853
spec 125 7622 1056
spec 9854 6 9855
spec 9842 7654 9856
= 7622 6
imp 7626 9840
spec 110 7622 1056
spec 9859 6 9860
subst 9459 6 5190 7643 9461
subst 7626 5190 6 9862 7623
mp 9858 9861 9863
mp 9831 9857 9864
= 7 7622
imp 9866 89
all 9867
imp 9868 89
= 665 168
imp 9870 89
all 9871
imp 9872 89
imp 186 1094
imp 9873 9874
spec 1107 193 1108
spec 9875 7654 9876
mp 173 9877 1056
= 193 7654
imp 7653 186
spec 110 193 1056
spec 9880 7654 9881
subst 7657 7654 216 7656 7671
subst 7653 216 7654 9883 7673
mp 9879 9882 9884
mp 9869 9878 9885
mp 9827 9865 9886
mp 9814 9823 9887
intro 9888
gen 9889
gen 9890
mp 253 9809 9891
intro 9892
= 5536 348
imp 9894 89
all 9895
imp 9896 89
* 112 64
= 9898 69
spec 9895 64 1056
* 127 5689
= 9901 1
* 238 5
* 5890 17
= 9904 7010
refl 9903
law 9906
subst 9905 238 17 1056 9907
= 1 9904
spec 6399 1 6400
spec 5925 5 9910
subst 9909 9903 9898 9911 9907
subst 9902 9903 69 9908 9912
mp 9899 9900 9913
intro 9914
mp 9897 1056 9915
intro 9916
gen 9917
mp 241 1056 9918
intro 9919
dne 9920
intro 9921
gen 9922
gen 9923
gen 9924
mp 250 9893 9925
intro 9926
+ 7182 1
= 9928 69
imp 9929 89
all 9930
imp 9931 89
= 216 7182
imp 9933 89
all 9934
imp 9935 89
= 9928 5
imp 9937 89
all 9938
imp 9939 89
imp 9940 229
imp 9936 9941
spec 9565 7182 9566
spec 9942 59 9943
= 51 7182
= 51 1
imp 9946 229
spec 110 51 1056
spec 9947 7182 9948
= 1 7182
refl 7182
law 9951
subst 9950 7182 51 7197 9952
mp 9945 9949 9953
mp 9936 9944 9954
= 9928 148
imp 9956 89
all 9957
imp 9958 89
imp 229 9959
imp 493 9960
= 4553 5890
imp 9962 89
all 9963
imp 9964 89
imp 108 9965
imp 359 9966
all 9967
spec 4568 5 4569
spec 9968 51 9969
spec 9961 1 9970
mp 225 9971 1056
mp 229 9972 1056
mp 9932 9955 9973
intro 9974
intro 9975
gen 9976
gen 9977
mp 237 9927 9978
intro 9979
imp 97 220
spec 175 0 1056
spec 9981 1 9982
mp 97 9983 6666
gen 9984
mp 221 9980 9985
intro 9986
spec 1107 1 1108
spec 1143 5 9988
spec 1863 1 1864
mp 108 9990 1056
mp 187 9991 1056
mp 186 9989 9992
mp 204 9993 1056
mp 1081 1082 9994
intro 9995
dne 9996
intro 9997
intro 9998
gen 9999
gen 10000
mp 215 9987 10001
intro 10002
mp 192 9190 1056
= 562 112
imp 10005 89
all 10006
imp 10007 89
spec 10006 1 1056
+ 561 5
= 10010 1
= 1 133
refl 135
law 10013
subst 10012 135 17 1056 10014
subst 759 17 135 10015 4846
= 10010 128
+ 51 2721
+ 112 193
+ 127 6
= 1 10020
= 10020 1
+ 112 216
+ 127 5190
= 10024 1
+ 51 113
+ 51 2523
= 10027 216
spec 5428 1 5429
refl 10026
law 10030
subst 10028 113 2721 10029 10031
+ 127 216
+ 51 128
= 10033 10034
spec 5440 51 5441
spec 10035 1 10036
subst 10025 10026 10018 10032 10037
= 10020 128
refl 10019
law 10040
subst 10039 193 216 7673 10041
subst 10022 10023 10018 10038 10042
subst 10021 10019 10018 10043 10041
+ 5834 1
+ 5171 5
= 10046 1
+ 5171 1
= 10048 10034
spec 7057 112 7058
spec 10049 1 10050
subst 10047 10026 10018 10032 10051
= 10010 13
refl 665
law 10054
subst 10053 283 5834 6060 10055
subst 10011 10045 10018 10052 10056
subst 10011 10018 10019 10044 10057
subst 10017 193 5 8428 10058
subst 10011 135 17 10016 10059
mp 1138 10009 10060
intro 10061
mp 10008 1056 10062
intro 10063
gen 10064
mp 196 10004 10065
intro 10066
dne 10067
mp 1141 1056 10068
intro 10069
= 112 113
= 1 6046
refl 7629
law 10073
subst 10072 7629 17 8045 10074
subst 10071 0 1 9197 10075
subst 1887 25 5 1056 10076
mp 37 1056 10077
intro 10078
dne 10079
mp 1141 1056 10080
intro 10081
mp 192 10070 10082
intro 10083
dne 10084
mp 1141 1056 10085
intro 10086
gen 10087
mp 107 1056 10088
intro 10089
dne 10090
intro 10091
intro 10092
gen 10093
gen 10094
mp 211 10003 10095
intro 10096
imp 186 89
= 8 168
imp 10099 89
all 10100
imp 10101 89
imp 10098 10102
all 10103
imp 206 10104
all 10105
imp 97 89
imp 10107 9531
all 10108
ind 206
mp 97 1056 6666
intro 10111
dne 10112
intro 10113
gen 10114
mp 10109 10110 10115
= 25 283
imp 10117 89
all 10118
imp 10119 89
spec 175 1 1056
spec 174 17 10121
imp 9592 363
spec 10123 1 1056
= 562 6
imp 10125 89
all 10126
imp 10127 89
imp 635 10128
spec 175 17 1056
spec 10129 1 10130
mp 121 10131 1056
subst 1104 193 5 8428 10132
mp 1141 1056 10133
intro 10134
mp 272 10124 10135
mp 264 10122 10136
subst 9588 193 5 8428 10137
mp 10120 1056 10138
intro 10139
gen 10140
mp 196 10004 10141
intro 10142
dne 10143
mp 10102 1056 10144
intro 10145
spec 97 6 1056
subst 9514 0 1 9197 10147
mp 10102 1056 10148
intro 10149
mp 192 10146 10150
intro 10151
dne 10152
intro 10153
gen 10154
intro 10155
gen 10156
mp 10106 10116 10157
mp 207 10097 10158
intro 10159
= 193 0
imp 10161 89
= 6 193
imp 10163 89
all 10164
imp 10165 89
imp 10162 10166
imp 198 10167
all 10168
= 0 0
imp 10170 89
= 0 193
imp 10172 89
all 10173
imp 10174 89
imp 10171 10175
ind 198
refl 0
law 10178
mp 10170 1056 10179
intro 10180
dne 10181
intro 10182
mp 10176 10177 10183
= 193 193
spec 10164 1 1056
refl 193
law 10187
mp 10185 10186 10188
intro 10189
intro 10190
intro 10191
gen 10192
mp 10169 10184 10193
mp 199 10160 10194
intro 10195
mp 186 9989 1056
spec 110 1 1056
spec 109 5 10198
subst 918 5 1 1056 1911
mp 3780 10199 10200
mp 204 10197 10201
mp 1081 1082 10202
intro 10203
intro 10204
gen 10205
gen 10206
mp 190 10196 10207
intro 10208
nz 1
law 10210
+ 5 193
= 10212 7627
+ 1 6
= 10214 7659
= 6 0
imp 10215 10216
+ 1 168
= 10218 13
= 168 5
imp 10219 10220
all 10221
spec 46 193 1056
spec 10222 0 10223
spec 10217 5 10224
+ 17 6
= 10226 1
= 1 7629
refl 7627
law 10229
subst 10228 7627 5 7633 10230
subst 7605 5 7627 10231 1056
+ 17 5190
= 10233 1
+ 17 216
= 10235 7615
spec 5281 51 5282
spec 10236 1 10237
subst 10234 6526 7602 7613 10238
= 10226 25
refl 10212
law 10241
subst 10240 193 216 7673 10242
subst 10227 6525 7602 10239 10243
subst 10227 7602 7 7648 10244
subst 10227 7 7627 10232 10245
mp 10213 10225 10246
mp 10161 10211 10247
mp 89 1056 10248
intro 10249
gen 10250
mp 179 1056 10251
intro 10252
dne 10253
intro 10254
gen 10255
mp 182 10209 10256
intro 10257
spec 9871 1 1056
+ 283 5
= 10260 193
= 1 135
refl 25
law 10263
subst 10262 25 5 1056 10264
subst 918 5 25 10265 1911
= 10260 1
+ 51 42
s 25
s 135
= 1 10270
= 10270 1
+ 42 51
+ 5 112
+ 10274 51
= 10275 1
+ 1 7606
spec 6527 17 6529
+ 1 7624
+ 5 6042
= 10280 8
refl 10279
law 10282
subst 10281 7624 7606 8040 10283
+ 10274 1
= 10285 5279
spec 22 17 4971
spec 10286 51 10287
subst 10276 10279 10277 10284 10288
subst 10276 10277 10268 10278 10289
s 42
= 1 10275
+ 42 0
s 10293
+ 10274 0
s 10295
= 10296 193
add0 42
law 10298
refl 10294
law 10300
subst 10297 10293 42 10299 10301
addS 42 0
law 10303
subst 10276 10294 10291 10302 10304
refl 10273
law 10306
subst 10292 10273 10291 10305 10307
= 10270 193
spec 2722 1 2723
refl 10269
law 10311
subst 10309 25 42 10310 10312
subst 10272 10291 10273 10308 10313
subst 10272 10273 10268 10290 10314
subst 10271 10269 10268 10315 10312
+ 5834 5
= 10317 1
+ 51 135
= 10319 216
refl 7615
law 10321
subst 10320 25 42 10310 10322
= 10045 10026
spec 7057 17 7058
spec 10324 1 10325
subst 10318 7615 10268 10323 10326
= 10260 13
refl 169
law 10329
subst 10328 168 7606 8055 10330
subst 10267 7614 10268 10327 10331
subst 10267 10268 10269 10316 10332
subst 10261 25 5 10266 10333
mp 170 10259 10334
intro 10335
mp 9873 1056 10336
intro 10337
gen 10338
mp 107 1056 10339
intro 10340
dne 10341
intro 10342
gen 10343
gen 10344
mp 176 10258 10345
intro 10346
spec 130 1 1056
+ 113 5
= 10349 18
= 5757 113
= 2523 112
imp 10351 10352
= 2394 8
= 2393 5
imp 10354 10355
all 10356
spec 40 113 1056
spec 10357 17 10358
spec 10353 5 10359
+ 2523 17
= 10361 1
+ 1 10274
+ 133 5
= 1 10364
= 10364 1
+ 17 127
+ 10367 5
= 10368 1
+ 5 2721
spec 32 112 5297
+ 17 2523
= 10372 25
refl 5279
law 10374
subst 10373 113 2721 10029 10375
+ 10367 1
+ 17 128
= 10377 10378
spec 4928 112 4929
spec 10379 1 10380
subst 10369 5279 10370 10376 10381
subst 10369 10370 10363 10371 10382
= 10364 13
spec 5428 5 5429
refl 159
law 10386
subst 10384 135 10274 10385 10387
subst 10366 10285 10363 10383 10388
subst 10365 159 10363 10389 10387
+ 2721 5
+ 5 127
+ 10392 17
= 10393 1
+ 1 135
+ 5 133
= 10396 8
refl 10395
law 10398
subst 10397 135 10274 10385 10399
+ 10392 1
= 10401 5449
spec 22 112 4971
spec 10402 5 10403
subst 10394 10395 10363 10400 10404
= 10361 42
refl 10349
law 10407
subst 10406 113 2721 10029 10408
subst 10362 10391 10363 10405 10409
subst 10362 10363 159 10390 10410
subst 10362 159 18 1056 10411
mp 10350 10360 10412
mp 114 10348 10413
intro 10414
mp 132 1056 10415
intro 10416
gen 10417
mp 162 1056 10418
intro 10419
dne 10420
intro 10421
gen 10422
gen 10423
gen 10424
mp 167 10347 10425
intro 10426
* 364 112
+ 10428 1
= 10429 146
imp 10430 89
all 10431
imp 10432 89
* 512 127
+ 10434 1
= 10435 10428
imp 10436 89
all 10437
imp 10438 89
+ 5665 5536
+ 10428 10440
= 10441 146
spec 10437 10440 1056
+ 5690 64
+ 10434 10444
= 10445 6183
= 1 4810
refl 475
law 10448
subst 10447 475 127 1056 10449
subst 816 127 475 10450 3729
* 4810 5
+ 5690 10452
+ 10434 10453
* 4810 1
= 10454 10455
= 1 2523
refl 113
law 10458
subst 10457 113 17 1056 10459
subst 759 17 113 10460 4846
= 10454 1
+ 5665 5805
+ 4852 10463
+ 64 10464
* 475 113
* 4810 2523
= 1 10467
= 10467 1
+ 5 364
* 10470 2721
+ 17 512
* 10472 10392
= 10473 1
+ 64 5665
+ 4852 5805
+ 10475 10476
+ 5689 5690
* 127 512
+ 4871 10479
+ 10478 10480
= 10481 1
+ 5665 10476
+ 64 10483
+ 5690 10480
+ 5689 10485
= 10486 5708
+ 5690 4898
+ 4871 7042
= 10488 10489
spec 8099 4852 8100
spec 10490 5805 10491
refl 10484
law 10493
subst 10487 10483 10464 10492 10494
+ 10478 1
+ 5689 7042
= 10496 10497
spec 5825 5665 5826
spec 10498 10476 10499
subst 10482 10484 10465 10495 10500
* 5 2721
* 364 2721
+ 10502 10503
* 17 10392
* 512 10392
+ 10505 10506
= 10507 1
+ 10475 10503
+ 10478 10506
= 10510 10496
= 10506 1
+ 5187 10428
+ 5509 10434
= 10514 1
+ 4852 10428
+ 4871 10434
= 10517 4898
spec 5516 112 5517
refl 10516
law 10520
subst 10518 10428 5805 10519 10521
+ 1 10434
= 10514 10523
refl 10513
law 10525
subst 10524 5187 4852 5518 10526
subst 10515 10516 10476 10522 10527
* 512 8
+ 5509 5515
= 10529 10530
* 519 8
* 519 5
+ 10533 8243
= 10532 10534
all 10535
spec 74 364 1056
spec 10536 1 10537
spec 10531 112 10538
subst 10512 10513 10476 10528 10539
refl 10509
law 10541
subst 10511 10503 10476 10540 10542
+ 1 10506
= 10507 10544
= 10505 1
+ 59 5665
+ 69 5690
= 10548 7919
refl 10547
law 10550
subst 10549 59 64 7102 10551
spec 5039 1 5040
spec 72 112 10553
subst 10546 10547 10475 10552 10554
refl 10504
law 10556
subst 10545 10502 10475 10555 10557
subst 10508 10509 10477 10543 10558
* 10472 1
+ 70 5515
= 10560 10561
* 135 1
+ 238 59
= 10563 10564
all 10565
spec 80 5 1056
spec 10566 364 10567
spec 10562 2721 10568
subst 10474 10504 10477 10559 10569
subst 10474 10477 10465 10501 10570
* 10470 113
* 10472 2523
= 10573 10560
refl 10572
law 10575
subst 10574 113 2721 10029 10576
* 1 2523
= 10467 10578
spec 5133 5 5134
refl 10466
law 10581
subst 10579 475 10470 10580 10582
subst 10469 10572 10471 10577 10583
subst 10469 10471 10465 10571 10584
subst 10468 10466 10465 10585 10582
+ 4852 5665
+ 64 10587
+ 5805 10588
+ 4871 5690
+ 5689 10590
+ 10479 10591
= 10592 1
+ 5805 10587
+ 64 10594
+ 10479 10590
+ 5689 10596
= 10597 5708
= 10596 1
+ 5805 5665
+ 4852 10600
+ 10479 5690
+ 4871 10602
= 10603 4898
+ 10479 1
+ 1 10479
= 10605 10606
spec 15 5805 1056
spec 10607 5665 10608
refl 10601
law 10610
subst 10604 10600 10463 10609 10611
+ 10479 4898
+ 4871 10605
= 10613 10614
* 364 519
+ 10616 8
+ 10616 1
+ 5 10618
= 10617 10619
all 10620
spec 34 5805 1056
spec 10621 4852 10622
spec 10615 5665 10623
subst 10599 10601 10464 10612 10624
refl 10595
law 10626
subst 10598 10594 10464 10625 10627
+ 10479 5708
+ 5689 10605
= 10629 10630
spec 10621 64 10622
spec 10631 10587 10632
subst 10593 10595 10465 10628 10633
* 475 1
+ 5665 10635
+ 5805 10636
+ 10479 10453
= 10638 10605
= 10453 1
+ 64 4852
+ 5665 10641
+ 5689 4871
+ 5690 10643
= 10644 1
+ 5665 4852
+ 64 10646
+ 5690 4871
+ 5689 10648
= 10649 5708
spec 7920 4852 7921
refl 10647
law 10652
subst 10650 10646 10587 10651 10653
+ 5690 5708
= 10655 10497
spec 8099 64 8100
spec 10656 4852 10657
subst 10645 10647 10588 10654 10658
= 10453 7042
= 10452 1
* 10470 1
* 10472 5
= 10663 1
+ 59 5187
+ 69 5509
= 10666 1
+ 64 5187
+ 5689 5509
= 10669 5708
refl 10668
law 10671
subst 10670 5187 4852 5518 10672
= 10666 5522
refl 10665
law 10675
subst 10674 59 64 7102 10676
subst 10667 10668 10641 10673 10677
spec 10562 1 10568
subst 10664 10665 10641 10678 10679
= 10452 64
refl 10635
law 10682
subst 10681 475 10470 10580 10683
subst 10661 10662 10641 10680 10684
refl 10636
law 10686
subst 10660 10635 10641 10685 10687
subst 10640 10642 10588 10659 10688
refl 10637
law 10690
subst 10639 10636 10588 10689 10691
+ 1 10453
= 10454 10693
+ 10428 10636
refl 10695
law 10696
subst 10694 10428 5805 10519 10697
subst 10462 10637 10589 10692 10698
subst 10462 10589 10465 10634 10699
subst 10462 10465 10466 10586 10700
subst 10456 113 17 10461 10701
subst 10446 475 127 10451 10702
mp 10442 10443 10703
intro 10704
mp 10439 1056 10705
intro 10706
gen 10707
mp 116 1056 10708
intro 10709
dne 10710
mp 10433 1056 10711
intro 10712
gen 10713
mp 131 1056 10714
intro 10715
dne 10716
intro 10717
intro 10718
gen 10719
gen 10720
gen 10721
gen 10722
mp 158 10427 10723
intro 10724
+ 364 112
+ 10726 1
= 10727 133
imp 10728 89
all 10729
imp 10730 89
+ 512 127
+ 10732 1
= 10733 10726
imp 10734 89
all 10735
imp 10736 89
+ 10726 8
= 10738 133
spec 10735 8 1056
+ 10732 18
= 10741 2721
+ 4810 1
= 10741 10743
= 10741 1
+ 112 364
+ 5 10746
+ 1 10747
+ 475 113
+ 4810 2523
= 1 10750
= 10750 1
+ 10470 2721
+ 10472 10392
= 10754 1
+ 1 10746
+ 5 10756
spec 32 10746 5297
+ 364 2721
+ 5 10759
+ 512 10392
+ 17 10761
= 10762 25
= 10761 1
+ 1 10726
+ 5 10732
= 10766 8
spec 5133 112 5134
refl 10765
law 10769
subst 10767 10726 10746 10768 10770
+ 512 8
+ 5 784
= 10772 10773
+ 519 8
+ 5 768
= 10775 10776
all 10777
spec 34 364 1056
spec 10778 1 10779
spec 10774 112 10780
subst 10764 10765 10756 10771 10781
refl 10760
law 10783
subst 10763 10759 10756 10782 10784
+ 10472 1
+ 17 784
= 10786 10787
spec 4928 364 4929
spec 10788 2721 10789
subst 10755 10760 10757 10785 10790
subst 10755 10757 10748 10758 10791
+ 10470 113
+ 10472 2523
= 10794 10786
refl 10793
law 10796
subst 10795 113 2721 10029 10797
+ 1 2523
= 10750 10799
refl 10749
law 10801
subst 10800 475 10470 10580 10802
subst 10752 10793 10753 10798 10803
subst 10752 10753 10748 10792 10804
subst 10751 10749 10748 10805 10802
+ 10746 13
+ 127 512
+ 10808 4980
= 10809 1
+ 1 10470
+ 112 10811
+ 5 10472
+ 127 10813
= 10814 1
+ 112 10470
+ 1 10816
+ 127 10472
+ 5 10818
= 10819 8
+ 127 25
= 10821 10378
spec 5440 5 5441
spec 10822 364 10823
refl 10817
law 10825
subst 10820 10816 10747 10824 10826
spec 5450 10470 5451
subst 10815 10817 10748 10827 10828
+ 364 13
+ 112 10830
+ 512 4980
+ 127 10832
= 10833 128
= 10832 1
+ 1 475
+ 5 4810
= 10837 8
refl 10836
law 10839
subst 10838 475 10470 10580 10840
spec 10774 5 10780
subst 10835 10836 10811 10841 10842
refl 10831
law 10844
subst 10834 10830 10811 10843 10845
+ 10808 1
+ 127 784
= 10847 10848
+ 475 1
= 10850 5437
all 10851
spec 23 112 1056
spec 10852 364 10853
spec 10849 13 10854
subst 10810 10831 10812 10846 10855
subst 10810 10812 10748 10829 10856
+ 10746 8
+ 10808 18
= 10859 10847
refl 10858
law 10861
subst 10860 8 13 5239 10862
+ 1 18
= 10741 10864
refl 10738
law 10866
subst 10865 10726 10746 10768 10867
subst 10745 10858 10807 10863 10868
subst 10745 10807 10748 10857 10869
subst 10745 10748 10749 10806 10870
subst 10744 113 17 10461 10871
subst 10742 475 127 10451 10872
mp 10739 10740 10873
intro 10874
mp 10737 1056 10875
intro 10876
gen 10877
mp 116 1056 10878
intro 10879
dne 10880
mp 10731 1056 10881
intro 10882
gen 10883
mp 131 1056 10884
intro 10885
dne 10886
intro 10887
intro 10888
gen 10889
gen 10890
gen 10891
gen 10892
mp 145 10725 10893
intro 10894
= 5448 17
spec 9785 8 1056
+ 364 18
= 10898 1
= 10898 13
= 1 2393
subst 10901 2523 112 1056 2530
refl 112
law 10903
subst 970 112 2523 10902 10904
+ 1 10392
+ 2393 5
= 1 10907
= 10907 1
+ 2718 5
= 10910 1
+ 5 3761
spec 32 127 5297
+ 17 475
= 10914 25
spec 5204 1 5205
refl 5449
law 10917
subst 10915 128 3761 10916 10918
+ 2718 1
+ 17 935
= 10920 10921
spec 4928 127 4929
spec 10922 1 10923
subst 10911 5449 10912 10919 10924
subst 10911 10912 10906 10913 10925
= 10907 13
spec 5204 5 5205
refl 5757
law 10929
subst 10927 2523 10392 10928 10930
subst 10909 10401 10906 10926 10931
subst 10908 5757 10906 10932 10930
+ 127 13
+ 364 4980
= 10935 1
+ 5 2393
= 10937 8
refl 10799
law 10939
subst 10938 2523 10392 10928 10940
all 10774
spec 34 127 1056
spec 10942 1 10943
spec 5439 5 10944
subst 10936 10799 10906 10941 10945
= 10898 935
refl 5448
law 10948
subst 10947 8 13 5239 10949
subst 10899 10934 10906 10946 10950
subst 10899 10906 5757 10933 10951
subst 10900 2523 112 10905 10952
subst 10899 113 17 10461 10953
mp 10896 10897 10954
intro 10955
mp 9787 1056 10956
intro 10957
gen 10958
mp 116 1056 10959
intro 10960
dne 10961
mp 4482 1056 10962
intro 10963
gen 10964
mp 116 1056 10965
intro 10966
dne 10967
intro 10968
intro 10969
gen 10970
gen 10971
gen 10972
mp 126 10895 10973
intro 10974
= 7627 1
spec 106 0 1056
= 7629 1
subst 10978 5 1 1056 7633
mp 10976 10977 10979
intro 10980
intro 10981
gen 10982
gen 10983
mp 111 10975 10984
intro 10985
= 7654 193
spec 100 51 1056
= 1 6
subst 10989 193 216 7673 10188
subst 7658 216 193 10990 7656
mp 10987 10988 10991
intro 10992
gen 10993
mp 103 10986 10994
intro 10995
spec 95 1 1056
spec 3 1 1056
mp 3 10997 10998
intro 10999
gen 11000
mp 98 10996 11001
intro 11002
= 7659 1
spec 90 0 1056
mp 11004 11005 7663
intro 11006
gen 11007
mp 93 11003 11008
intro 11009
* 69 193
* 5 193
* 17 11012
= 11011 11013
imp 84 11014
all 11015
* 59 0
* 1 0
* 5 11018
= 11017 11019
ind 84
* 69 0
= 11022 1
* 5 0
* 17 0
= 11025 70
= 1 11024
mul0 1
law 11028
refl 11018
law 11030
subst 11027 11018 0 11029 11031
refl 11024
law 11033
subst 11026 0 11018 11032 11034
= 1 11025
mul0 5
law 11037
subst 11036 11024 0 11038 11034
subst 9191 11024 11019 11035 11039
mul0 59
law 11041
subst 11023 0 11019 11040 11042
mp 11020 11021 11043
* 348 6
= 11045 1
+ 82 69
* 348 5
+ 11048 348
= 11049 1
+ 83 69
+ 8350 348
= 11052 1
+ 59 5
* 17 11054
+ 69 17
* 112 11056
= 11057 238
* 17 6
= 1 11059
mulS 5 1
law 11061
refl 11012
law 11063
subst 11060 11012 11054 11062 11064
refl 11055
law 11066
subst 11058 11054 11012 11065 11067
= 1 11057
+ 69 1
* 112 11070
+ 8350 238
= 11071 11072
spec 5893 59 5894
spec 11073 5 11074
subst 11069 11055 11051 11075 11067
subst 11053 11055 11013 11068 11076
= 11049 7407
refl 11047
law 11079
subst 11078 82 83 1056 11080
subst 11050 11051 11013 11077 11081
mulS 69 1
law 11083
subst 11046 11047 11013 11082 11084
intro 11085
gen 11086
mp 11016 11044 11087
gen 11088
gen 11089
mp 87 11010 11090
intro 11091
+ 112 17
* 11093 5
= 11094 1
* 1 18
* 5 11093
= 11097 1
+ 7010 64
+ 5665 5689
= 11100 1
+ 70 64
+ 148 5689
+ 148 1
= 11103 11104
spec 66 1 1056
spec 65 5 11106
refl 11102
law 11108
subst 11105 64 59 11107 11109
+ 1 5689
= 11100 11111
spec 65 17 11106
refl 11099
law 11114
subst 11112 7010 70 11113 11115
subst 11101 11102 77 11110 11116
* 5 113
+ 5665 59
= 11118 11119
spec 73 17 5076
spec 11120 5 11121
subst 11098 11099 77 11117 11122
* 11093 1
* 1 11093
= 11124 11125
spec 66 18 1056
spec 11126 1 11127
subst 11095 11096 77 11123 11128
gen 11129
gen 11130
gen 11131
mp 81 11092 11132
intro 11133
* 17 10212
* 17 193
+ 69 11136
= 11135 11137
imp 72 11138
all 11139
* 5 7659
+ 59 11024
= 11141 11142
ind 72
* 17 7627
= 11145 1
= 69 1
+ 59 0
+ 69 0
= 11149 11070
refl 11148
law 11151
subst 11150 0 11024 11039 11152
= 1 11149
add0 59
law 11155
subst 11154 11148 59 11156 11152
subst 11147 11148 11142 11153 11157
= 11145 70
refl 11141
law 11160
subst 11159 7659 1 7663 11161
subst 11146 59 11142 11158 11162
mp 11143 11144 11163
* 112 10226
= 11165 1
* 17 9
s 18
* 112 11168
= 11169 1
+ 68 17
* 112 18
+ 11172 112
= 11173 1
+ 71 17
+ 348 148
+ 11176 112
= 11177 1
+ 70 17
+ 69 11179
+ 148 112
+ 348 11181
+ 348 1
= 11182 11183
* 112 6
= 1 11185
mulS 17 1
law 11187
refl 11136
law 11189
subst 11186 11136 11179 11188 11190
refl 11180
law 11192
subst 11184 11179 11136 11191 11193
+ 11176 1
+ 348 11104
= 11195 11196
+ 5660 5
+ 11198 1
+ 5660 8
= 11199 11200
all 11201
spec 23 69 1056
spec 11202 70 11203
spec 11197 17 11204
subst 11178 11180 11137 11194 11205
= 11173 2721
refl 11171
law 11208
subst 11207 68 71 1056 11209
subst 11174 11175 11137 11206 11210
mulS 17 8
law 11212
subst 11170 11171 11137 11211 11213
= 11165 238
addS 5 1
law 11216
refl 11135
law 11218
subst 11215 10212 9 11217 11219
subst 11166 11167 11137 11214 11220
intro 11221
gen 11222
mp 11140 11164 11223
gen 11224
gen 11225
mp 75 11134 11226
intro 11227
= 11012 9217
imp 65 11229
all 11230
= 11018 48
ind 65
= 11024 1
* 0 5
= 1 11235
spec 49 1 1056
refl 48
law 11238
subst 11236 48 0 11237 11239
subst 11234 0 48 11240 11029
mp 11232 11233 11241
= 11059 1
= 11056 1
+ 64 5
* 6 17
= 1 11246
spec 62 1 1056
spec 61 5 11248
refl 9217
law 11250
subst 11247 9217 11245 11249 11251
= 11056 42
refl 11054
law 11254
subst 11253 59 64 1056 11255
subst 11244 11245 9217 11252 11256
subst 11243 11054 9217 11257 11062
intro 11258
gen 11259
mp 11231 11242 11260
gen 11261
mp 67 11228 11262
intro 11263
* 6 193
+ 11012 193
= 11265 11266
imp 61 11267
all 11268
+ 11018 0
= 9336 11270
ind 61
= 9340 1
+ 11024 0
= 1 11274
add0 11018
law 11276
refl 11270
law 11278
subst 11275 11270 11018 11277 11279
subst 9191 11018 11270 11280 11032
subst 11273 0 11270 11281 9344
mp 11271 11272 11282
* 168 6
= 11284 1
+ 7884 168
= 11286 1
+ 60 6
+ 69 5
+ 11289 168
= 11290 1
+ 60 5
s 11292
+ 11289 17
s 11294
= 11295 1
+ 11054 1
s 11297
+ 11056 5
s 11299
= 11300 1
+ 11054 193
+ 11056 6
= 11303 10214
refl 11302
law 11305
subst 11304 11054 11012 11065 11306
= 1 11303
addS 11054 1
law 11309
subst 11308 11302 11298 11310 11306
subst 11301 11302 11266 11307 11311
= 11295 193
+ 11289 1
+ 11070 5
= 11314 11315
+ 445 1
+ 11183 5
= 11317 11318
all 11319
spec 29 59 1056
spec 11320 1 11321
spec 11316 5 11322
refl 11293
law 11324
subst 11313 11292 11297 11323 11325
subst 11296 11298 11266 11312 11326
addS 60 5
law 11328
subst 11291 11293 11266 11327 11329
= 11286 10218
subst 11331 58 60 1056 9468
subst 11287 11288 11266 11330 11332
mulS 6 1
law 11334
subst 11285 9466 11266 11333 11335
intro 11336
gen 11337
mp 11269 11283 11338
gen 11339
mp 63 11264 11340
intro 11341
* 51 193
= 11343 193
imp 56 11344
all 11345
* 51 0
= 11347 0
ind 56
mul0 51
law 11350
mp 11348 11349 11351
* 51 6
= 11353 1
+ 55 51
+ 5498 51
= 11356 1
+ 55 0
s 11358
+ 5498 0
s 11360
= 11361 1
s 55
s 5498
= 11364 193
refl 11363
law 11366
subst 11365 55 1 1056 11367
= 11361 193
add0 55
law 11370
refl 11359
law 11372
subst 11369 11358 55 11371 11373
subst 11362 11363 193 11368 11374
addS 55 0
law 11376
subst 11357 11359 193 11375 11377
mulS 51 1
law 11379
subst 11354 11355 193 11378 11380
intro 11381
gen 11382
mp 11346 11352 11383
mp 57 11342 11384
intro 11385
= 5022 1
+ 11018 1
+ 11024 5
= 11389 1
= 11389 13
refl 11388
law 11392
subst 11391 11018 0 11029 11393
subst 11390 2 1 10998 11394
mulS 1 0
law 11396
subst 11387 11388 1 11395 11397
gen 11398
mp 54 11386 11399
intro 11400
* 0 193
= 11402 0
imp 49 11403
all 11404
* 0 0
= 11406 0
ind 49
mul0 0
law 11409
mp 11407 11408 11410
* 0 6
= 11412 1
+ 48 0
+ 11235 0
= 11415 1
add0 48
law 11417
subst 11416 48 0 1056 11418
mulS 0 1
law 11420
subst 11413 11414 0 11419 11421
intro 11422
gen 11423
mp 11405 11411 11424
mp 50 11401 11425
intro 11426
= 113 25
imp 11428 3758
= 128 8
imp 11430 1716
all 11431
spec 40 17 1056
spec 11432 5 11433
spec 11429 1 11434
= 135 1
= 10274 1
spec 14 5 7655
subst 11437 13 8 11438 1056
subst 11436 42 8 11439 10310
mp 36 11435 11440
intro 11441
gen 11442
gen 11443
gen 11444
mp 47 11427 11445
intro 11446
+ 17 193
= 11448 10212
imp 11449 37
imp 38 11450
all 11451
= 7627 7659
imp 11453 104
ind 38
subst 10978 7659 1 7663 1056
subst 782 7627 1 11456 10231
intro 11457
mp 11454 11455 11458
= 10269 9
inj 25 8
law 11461
+ 112 6
= 11463 1
subst 11464 10212 9 11217 1056
= 1 11463
addS 17 1
law 11467
refl 11448
law 11469
subst 11466 11448 10269 11468 11470
subst 10272 11448 9 11465 11471
mp 11460 11462 11472
mp 36 1056 11473
intro 11474
intro 11475
gen 11476
mp 11452 11459 11477
gen 11478
gen 11479
mp 41 11447 11480
intro 11481
+ 112 18
= 11483 1
+ 11093 5
= 11485 1
+ 4980 1
+ 17 112
+ 11488 1
= 11489 5735
spec 4928 17 4929
spec 11490 1 11491
= 11485 13
spec 2722 5 2723
refl 19
law 11495
subst 11493 18 4980 11494 11496
subst 11486 11487 31 11492 11497
= 1 11485
+ 11093 1
= 11500 5734
spec 5759 5 5760
spec 11501 1 11502
subst 11499 19 20 11503 11496
subst 11484 19 31 11498 11504
gen 11505
gen 11506
gen 11507
mp 35 11482 11508
intro 11509
+ 17 13
+ 135 17
= 1 11512
spec 5759 1 5760
spec 4927 5 11514
refl 26
law 11516
subst 11513 26 11511 11515 11517
= 11483 113
refl 20
law 11520
subst 11519 8 13 5239 11521
subst 11484 11511 26 11518 11522
subst 11486 20 26 11523 11503
gen 11524
gen 11525
gen 11526
mp 30 11510 11527
intro 11528
+ 18 193
+ 17 10212
= 11530 11531
imp 21 11532
all 11533
+ 8 0
+ 5 7659
= 11535 11536
ind 21
+ 18 0
= 11539 1
= 18 25
= 1 7627
refl 7659
law 11543
subst 11542 7659 1 7663 11544
refl 8
law 11546
subst 11541 1 7659 11545 11547
add0 8
law 11549
subst 11540 8 11536 11548 11550
mp 11537 11538 11551
+ 11093 6
= 11553 1
s 19
s 11485
= 11556 1
s 20
s 11483
= 11559 1
+ 17 9
+ 112 11168
= 11562 113
= 1 10226
subst 11564 10212 9 11217 10242
refl 11561
law 11566
subst 11563 9 10212 11565 11567
= 1 11562
addS 17 8
law 11570
subst 11569 11561 11558 11571 11567
subst 11560 11561 11531 11568 11572
= 11556 193
refl 11555
law 11575
subst 11574 19 20 1056 11576
subst 11557 11558 11531 11573 11577
addS 18 1
law 11579
subst 11554 11555 11531 11578 11580
intro 11581
gen 11582
mp 11534 11552 11583
gen 11584
gen 11585
mp 24 11529 11586
intro 11587
= 10212 7597
imp 14 11589
all 11590
= 7659 2
ind 14
+ 0 5
= 1 11594
refl 2
law 11596
subst 11595 2 1 10998 11597
subst 10976 1 2 11598 7663
mp 11592 11593 11599
= 11168 1
s 13
= 1 7600
spec 11 1 1056
spec 10 5 11604
subst 11603 7597 11602 11605 7675
= 11168 193
refl 9
law 11608
subst 11607 8 13 1056 11609
subst 11601 11602 7597 11606 11610
subst 10227 9 7597 11611 11217
intro 11612
gen 11613
mp 11591 11600 11614
gen 11615
mp 16 11588 11616
intro 11617
+ 6 193
s 10212
= 11619 11620
imp 10 11621
all 11622
+ 193 0
= 11624 7660
ind 10
+ 6 0
= 11627 1
subst 10163 1 7659 11545 10188
add0 193
law 11630
subst 11628 193 7660 11629 11631
mp 11625 11626 11632
+ 168 6
= 11634 1
s 7
s 7603
= 11637 1
s 9
s 11168
= 11640 193
refl 11639
law 11642
subst 11641 9 10212 11565 11643
= 11637 193
refl 11636
law 11646
subst 11645 7 9 1056 11647
subst 11638 11639 11620 11644 11648
addS 6 1
law 11650
subst 11635 11636 11620 11649 11651
intro 11652
gen 11653
mp 11623 11633 11654
gen 11655
mp 12 11618 11656
intro 11657
+ 0 193
= 11659 193
imp 3 11660
all 11661
+ 0 0
= 11663 0
ind 3
add0 0
law 11666
mp 11664 11665 11667
+ 0 6
= 11669 1
s 2
s 11594
= 11672 193
refl 11671
law 11674
subst 11673 2 1 1056 11675
addS 0 1
law 11677
subst 11670 11671 193 11676 11678
intro 11679
gen 11680
mp 11662 11668 11681
mp 4 11658 11682"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((((n5 = n2) → (n6 = n3)) → ((((n5 = n2) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (n5 = n7)) → ((((∀ n9 : Nat, (((n2 + n9) = n7) → False)) → False) → (n5 = (Nat.succ n7))) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → (n6 = n8)) → ((((∀ n9 : Nat, (((n3 + n9) = n8) → False)) → False) → (n6 = (Nat.succ n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False))) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((n7 = n2) → (n8 = n3)) → ((((n7 = n2) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (n7 = n9)) → ((((∀ n11 : Nat, (((n2 + n11) = n9) → False)) → False) → (n7 = (Nat.succ n9))) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → (n8 = n10)) → ((((∀ n11 : Nat, (((n3 + n11) = n10) → False)) → False) → (n8 = (Nat.succ n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → (∃ n6 : Nat, (((n5 = n2) → (n6 = n3)) ∧ (((n5 = n2) → False) → (∃ n7 : Nat, (∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (n5 = n7)) ∧ ((∃ n9 : Nat, ((n2 + n9) = n7)) → (n5 = (Nat.succ n7)))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (n6 = n8)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n8)) → (n6 = (Nat.succ n8))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((n7 = n2) → (n8 = n3)) ∧ (((n7 = n2) → False) → (∃ n9 : Nat, (∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (n7 = n9)) ∧ ((∃ n11 : Nat, ((n2 + n11) = n9)) → (n7 = (Nat.succ n9)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) → (n8 = n10)) ∧ ((∃ n11 : Nat, ((n3 + n11) = n10)) → (n8 = (Nat.succ n10)))))))))))))))))))))) :=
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
