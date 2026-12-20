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
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
v n9
* 5 103
s 104
+ 105 3
= 106 55
imp 107 9
all 108
imp 109 9
+ 60 104
= 39 111
imp 112 9
all 113
imp 114 9
imp 115 9
imp 110 116
imp 117 9
imp 48 118
imp 29 119
all 120
all 121
imp 122 91
imp 123 9
imp 124 9
imp 22 125
imp 126 9
imp 127 9
all 128
imp 129 9
imp 130 9
all 131
imp 132 9
v n8
+ 134 25
= 24 135
imp 136 9
all 137
imp 138 9
imp 139 119
all 140
all 141
v n5
* 143 32
s 144
+ 145 3
+ 25 39
s 147
* 148 5
s 149
= 146 150
imp 151 9
all 152
imp 153 9
* 3 150
+ 155 144
= 13 156
imp 157 9
all 158
imp 159 9
imp 160 9
imp 154 161
imp 162 9
imp 163 9
imp 142 164
imp 165 9
imp 166 9
imp 22 167
imp 168 9
imp 169 9
all 170
imp 171 9
imp 172 9
all 173
imp 174 9
imp 133 175
all 176
all 177
imp 102 178
all 179
all 180
all 181"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
+ 51 1
= 415 6
imp 416 89
all 417
imp 418 89
all 419
= 264 17
imp 421 89
all 422
imp 423 89
imp 424 89
imp 263 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
all 431
imp 301 292
all 433
all 434
all 435
all 436
imp 292 89
all 438
imp 439 89
all 440
all 441
all 442
s 362
= 169 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
= 452 368
imp 453 89
all 454
imp 455 89
+ 373 450
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 292 464
imp 448 465
all 466
all 467
s 223
* 469 5
s 470
= 386 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 357 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 449
imp 497 89
all 498
imp 499 89
v n8
* 5 501
s 502
+ 503 1
= 504 368
imp 505 89
all 506
imp 507 89
+ 373 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 292 516
imp 500 517
all 518
all 519
* 226 5
s 521
= 386 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 112
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
imp 520 536
imp 537 89
imp 538 89
imp 357 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 1 112
= 5 548
imp 549 89
imp 547 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 496 555
all 556
all 557
all 558
= 415 17
imp 560 89
all 561
imp 562 89
= 415 5
imp 564 89
all 565
imp 566 89
= 415 69
imp 568 89
all 569
imp 570 89
imp 567 571
imp 563 572
all 573
all 574
* 112 1
= 576 17
imp 577 89
all 578
imp 579 89
= 576 69
imp 581 89
all 582
imp 583 89
imp 580 584
all 585
all 586
all 587
imp 173 108
all 589
all 590
= 25 69
imp 592 89
all 593
imp 594 89
imp 567 595
all 596
all 597
= 8 112
imp 599 89
all 600
imp 601 89
= 59 17
imp 603 89
all 604
imp 605 89
imp 602 606
imp 567 607
all 608
imp 121 89
imp 609 610
imp 611 89
imp 612 89
imp 567 613
imp 614 89
imp 615 89
all 616
imp 617 89
all 618
all 619
imp 567 197
all 621
* 5 5
* 5 623
s 624
= 58 625
imp 626 89
all 627
imp 628 89
imp 567 629
all 630
* 112 17
* 632 59
* 148 70
= 633 634
all 635
all 636
all 637
all 638
= 415 127
imp 640 89
all 641
imp 642 89
= 8 127
imp 644 89
all 645
imp 646 89
= 59 225
imp 648 89
all 649
imp 650 89
imp 647 651
imp 567 652
all 653
= 25 112
imp 655 89
all 656
imp 657 89
* 168 225
s 659
* 660 5
* 246 225
s 662
* 663 1
s 664
= 661 665
imp 666 89
all 667
imp 668 89
imp 669 89
all 670
imp 671 89
imp 219 672
imp 658 673
imp 654 674
imp 643 675
all 676
all 677
all 678
all 679
s 70
* 5 681
+ 682 1
* 17 683
s 684
s 69
* 686 681
= 685 687
all 688
all 689
all 690
= 59 112
imp 692 89
all 693
imp 694 89
imp 204 695
imp 567 696
all 697
= 7 112
imp 699 89
all 700
imp 701 89
* 6 127
s 703
* 704 1
* 308 17
s 706
= 705 707
imp 708 89
all 709
imp 710 89
imp 702 711
all 712
imp 713 89
all 714
imp 715 89
imp 698 716
imp 563 717
all 718
all 719
s 251
+ 632 5
* 721 722
+ 17 723
* 1 722
+ 725 17
* 726 246
+ 727 5
= 724 728
all 729
all 730
all 731
all 732
* 308 1
= 734 5
imp 735 89
all 736
imp 737 89
+ 225 5
= 739 314
imp 740 89
all 741
imp 742 89
imp 743 89
imp 312 744
imp 745 89
imp 738 746
imp 321 747
all 748
all 749
all 750
all 751
all 752
= 415 112
imp 754 89
all 755
imp 756 89
= 59 127
imp 758 89
all 759
imp 760 89
imp 602 761
imp 567 762
all 763
= 5 314
imp 765 89
all 766
imp 767 89
imp 768 89
imp 312 769
imp 770 89
= 169 225
imp 772 89
all 773
imp 774 89
* 168 362
s 776
= 7 777
imp 778 89
all 779
imp 780 89
* 1 777
+ 782 5
= 449 783
imp 784 89
all 785
imp 786 89
imp 787 89
imp 781 788
imp 789 89
= 112 783
imp 791 89
all 792
imp 793 89
imp 794 89
imp 781 795
imp 796 89
imp 790 797
imp 775 798
all 799
all 800
imp 801 89
imp 771 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 602 807
imp 764 808
imp 757 809
all 810
all 811
all 812
all 813
imp 292 647
all 815
all 816
all 817
all 818
= 128 5
imp 820 89
all 821
imp 822 89
* 168 127
s 824
= 7 825
imp 826 89
all 827
imp 828 89
* 1 825
+ 830 5
= 112 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 829 836
imp 837 89
imp 790 838
imp 775 839
all 840
all 841
imp 842 89
all 843
imp 844 89
imp 823 845
imp 609 846
imp 567 847
all 848
all 849
all 850
all 851
s 231
= 386 853
imp 854 89
all 855
imp 856 89
* 1 853
+ 858 112
= 17 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 857 864
imp 865 89
= 169 362
imp 867 89
all 868
imp 869 89
* 168 449
s 871
= 7 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 5
= 501 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
imp 885 292
imp 870 886
all 887
all 888
imp 889 89
imp 866 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
all 898
all 899
all 900
all 901
* 168 501
s 903
= 7 904
imp 905 89
all 906
imp 907 89
v n9
* 1 904
+ 910 5
= 909 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 908 916
imp 917 89
imp 918 790
imp 775 919
all 920
all 921
= 169 112
imp 923 89
all 924
imp 925 89
= 225 831
imp 927 89
all 928
imp 929 89
imp 930 89
imp 829 931
imp 932 89
imp 933 790
imp 926 934
imp 922 935
all 936
all 937
all 938
all 939
all 940
all 941
all 942
imp 870 465
all 944
all 945
imp 866 89
imp 946 947
imp 948 89
imp 949 89
imp 357 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 955 89
all 956
imp 957 89
* 112 225
s 959
+ 960 1
= 961 471
imp 962 89
all 963
imp 964 89
+ 476 959
= 17 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 965 971
imp 972 89
imp 973 89
imp 468 974
imp 975 89
imp 976 89
imp 357 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 958 985
all 986
all 987
all 988
* 5 909
s 990
+ 991 1
= 992 368
imp 993 89
all 994
imp 995 89
+ 373 990
= 127 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 292 1004
imp 870 1005
all 1006
all 1007
imp 1008 947
imp 1009 89
imp 1010 89
imp 357 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
+ 501 362
= 169 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 1005
all 1025
all 1026
* 225 112
s 1028
+ 1029 1
+ 362 127
s 1031
* 1032 5
s 1033
= 1030 1034
imp 1035 89
all 1036
imp 1037 89
* 1 1034
+ 1039 1028
= 17 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1038 1045
imp 1046 89
imp 1047 89
imp 1027 1048
imp 1049 89
imp 1050 89
imp 357 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1019 1059
all 1060
imp 448 1005
all 1062
all 1063
imp 1064 485
imp 1065 89
imp 1066 89
imp 357 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
+ 501 444
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 1005
all 1081
all 1082
+ 362 223
s 1084
* 1085 5
s 1086
= 1030 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 1028
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 357 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1075 1112
all 1113
imp 1061 1114
all 1115
imp 361 517
all 1117
all 1118
imp 1119 399
imp 1120 89
imp 1121 89
imp 357 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
+ 449 0
= 169 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 517
all 1136
all 1137
* 127 112
s 1139
+ 1140 1
+ 225 0
s 1142
* 1143 5
s 1144
= 1141 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 1139
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 89
imp 1138 1159
imp 1160 89
imp 1161 89
imp 357 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1130 1170
all 1171
ind 1061
+ 501 0
= 169 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 1005
all 1179
all 1180
+ 362 0
s 1182
* 1183 5
s 1184
= 386 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 112
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1181 1199
imp 1200 89
imp 1201 89
imp 357 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
= 1 69
= 70 17
= 1 5
imp 361 1005
all 1214
all 1215
imp 1216 399
imp 1217 89
imp 1218 89
imp 357 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 411
hyp
spec 413 112 1229
spec 1228 1 1230
mp 1130 1231 1229
refl 1
law 1233
subst 1213 1 51 1232 1234
spec 53 5 1229
subst 1212 51 1 1235 1236
refl 59
law 1238
subst 1211 59 5 1237 1239
imp 775 1005
all 1241
all 1242
+ 226 1
* 246 5
s 1245
= 1244 1246
imp 1247 89
all 1248
imp 1249 89
* 1 1246
+ 1251 225
= 17 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1250 1257
imp 1258 89
imp 1259 89
imp 1243 1260
imp 1261 89
imp 1262 89
imp 357 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
+ 17 0
+ 112 0
= 1 1273
add0 17
law 1275
refl 1272
law 1277
subst 1274 1272 17 1276 1278
subst 1271 17 1272 1279 1229
subst 1210 5 59 1240 1280
intro 1281
gen 1282
mp 1172 1173 1283
v n10
* 5 1285
s 1286
+ 1287 1
= 1288 368
imp 1289 89
all 1290
imp 1291 89
+ 373 1286
= 127 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1292 1298
imp 1299 89
imp 292 1300
imp 500 1301
all 1302
all 1303
imp 1304 536
imp 1305 89
imp 1306 89
imp 357 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
* 1 225
= 5 1316
imp 1317 89
imp 1315 1318
imp 1319 89
imp 1320 89
all 1321
s 449
= 169 1323
imp 1324 89
all 1325
imp 1326 89
imp 1327 1301
all 1328
all 1329
s 226
* 1331 5
s 1332
= 386 1333
imp 1334 89
all 1335
imp 1336 89
* 1 1333
+ 1338 112
= 17 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1337 1344
imp 1345 89
imp 1346 89
imp 1330 1347
imp 1348 89
imp 1349 89
imp 357 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
= 169 501
imp 1359 89
all 1360
imp 1361 89
v n11
* 5 1363
s 1364
+ 1365 1
= 1366 368
imp 1367 89
all 1368
imp 1369 89
+ 373 1364
= 127 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1370 1376
imp 1377 89
imp 292 1378
imp 1362 1379
all 1380
all 1381
* 444 5
s 1383
= 386 1384
imp 1385 89
all 1386
imp 1387 89
* 1 1384
+ 1389 112
= 17 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 1388 1395
imp 1396 89
imp 1397 89
imp 1382 1398
imp 1399 89
imp 1400 89
imp 357 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
* 1 362
= 5 1410
imp 1411 89
imp 1409 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1358 1417
imp 448 1379
all 1419
all 1420
imp 1421 485
imp 1422 89
imp 1423 89
imp 357 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
v n12
* 5 1433
s 1434
+ 1435 1
= 1436 368
imp 1437 89
all 1438
imp 1439 89
+ 373 1434
= 127 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1440 1446
imp 1447 89
imp 292 1448
imp 500 1449
all 1450
all 1451
imp 1452 536
imp 1453 89
imp 1454 89
imp 357 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
* 1 449
= 5 1464
imp 1465 89
imp 1463 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1432 1471
all 1472
spec 558 127 1229
spec 1473 5 1474
spec 1418 1 1475
mp 1075 1476 1229
+ 909 1323
= 169 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 1301
all 1483
all 1484
* 362 127
s 1486
+ 1487 1
+ 449 226
s 1489
* 1490 5
s 1491
= 1488 1492
imp 1493 89
all 1494
imp 1495 89
* 1 1492
+ 1497 1486
= 17 1498
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1496 1503
imp 1504 89
imp 1505 89
imp 1485 1506
imp 1507 89
imp 1508 89
imp 357 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
s 501
+ 1285 1518
= 169 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 1379
all 1524
all 1525
s 1076
* 1527 5
s 1528
= 386 1529
imp 1530 89
all 1531
imp 1532 89
* 1 1529
+ 1534 112
= 17 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1533 1540
imp 1541 89
imp 1542 89
imp 1526 1543
imp 1544 89
imp 1545 89
imp 357 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
* 576 225
* 127 5
* 1556 362
= 1557 1
* 112 1316
* 127 363
* 127 1
= 1560 1561
= 1 17
refl 5
law 1564
subst 1563 5 1316 1229 1565
refl 1559
law 1567
subst 1562 1316 5 1566 1568
* 1 959
= 1 1560
= 1560 1
* 548 225
* 5 127
* 1574 1
* 5 1561
= 1575 1576
spec 86 1 1229
spec 85 112 1578
spec 1577 225 1579
= 1557 1410
* 1 127
= 1561 1582
spec 66 112 1229
spec 1583 1 1584
refl 1555
law 1586
subst 1581 576 548 1585 1587
= 1 1557
* 1556 1
* 127 59
= 1590 1591
* 225 5
* 1593 1
* 225 59
= 1594 1595
all 1596
spec 86 112 1229
spec 1597 1 1598
spec 1592 225 1599
subst 1589 1555 1559 1600 1587
subst 1572 1555 1573 1588 1601
subst 1572 1573 1570 1580 1602
subst 1571 1559 1570 1603 1568
subst 1558 1573 1570 1580 1588
subst 1558 1570 1559 1604 1605
subst 1558 1559 148 1569 1606
imp 775 1379
all 1608
all 1609
* 449 127
* 1611 909
s 1612
+ 1613 1
= 1614 1246
imp 1615 89
all 1616
imp 1617 89
+ 1251 1612
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1618 1624
imp 1625 89
imp 1626 89
imp 1610 1627
imp 1628 89
imp 1629 89
imp 357 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
s 133
+ 127 168
+ 225 112
s 1641
= 1642 1
+ 17 127
+ 51 1644
+ 225 246
= 1 1646
= 1646 1
+ 51 17
+ 127 1649
+ 51 112
+ 225 1651
= 1652 1
+ 51 133
+ 51 1641
= 1655 415
+ 225 1
+ 1 225
= 1657 1658
spec 15 127 1229
spec 1659 17 1660
refl 1654
law 1662
subst 1656 133 1644 1661 1663
+ 225 415
+ 51 1657
= 1665 1666
+ 362 8
+ 362 1
+ 5 1669
= 1668 1670
all 1671
spec 34 127 1229
spec 1672 51 1673
spec 1667 17 1674
subst 1653 1654 1645 1664 1675
= 1646 1657
= 246 1
+ 17 51
+ 1 112
= 113 1680
spec 15 17 1229
spec 1681 51 1682
+ 112 51
= 1 1684
= 1684 1
s 1272
s 1273
= 1688 193
refl 1687
law 1690
subst 1689 1272 17 1276 1691
addS 17 0
law 1693
subst 1686 1687 168 1692 1694
refl 1679
law 1696
subst 1685 1679 168 1695 1697
subst 1678 1679 1649 1683 1698
refl 1640
law 1700
subst 1677 168 1649 1699 1701
subst 1648 1650 1645 1676 1702
subst 1647 1640 1645 1703 1701
+ 1644 51
+ 112 225
+ 1706 51
= 1707 1
+ 51 127
+ 17 1709
+ 112 415
+ 51 113
= 1711 1712
+ 127 8
+ 5 128
= 1714 1715
all 1716
spec 34 17 1229
spec 1717 51 1718
spec 1713 127 1719
+ 127 51
+ 17 1721
+ 225 51
+ 112 1723
= 1724 113
spec 1659 51 1660
refl 1722
law 1727
subst 1725 1721 1709 1726 1728
+ 1706 1
+ 112 1657
= 1730 1731
+ 127 5
+ 1733 1
= 1734 1714
all 1735
spec 23 17 1229
spec 1736 127 1737
spec 1732 51 1738
subst 1708 1722 1710 1729 1739
subst 1708 1710 1645 1720 1740
s 1644
= 1 1707
+ 1644 0
s 1744
+ 1706 0
s 1746
= 1747 193
add0 1644
law 1749
refl 1745
law 1751
subst 1748 1744 1644 1750 1752
addS 1644 0
law 1754
subst 1708 1745 1742 1753 1755
refl 1705
law 1757
subst 1743 1705 1742 1756 1758
= 1642 193
refl 1639
law 1761
subst 1760 133 1644 1661 1762
subst 1643 1742 1705 1759 1763
subst 1643 1705 1645 1741 1764
subst 1643 1645 1640 1704 1765
+ 909 449
= 169 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 1301
all 1772
all 1773
* 362 112
s 1775
+ 1776 1
+ 449 225
s 1778
* 1779 5
s 1780
= 1777 1781
imp 1782 89
all 1783
imp 1784 89
* 1 1781
+ 1786 1775
= 17 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1785 1792
imp 1793 89
imp 1794 89
imp 1774 1795
imp 1796 89
imp 1797 89
imp 357 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
+ 1285 501
= 169 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 1379
all 1812
all 1813
s 1020
* 1815 5
s 1816
= 386 1817
imp 1818 89
all 1819
imp 1820 89
* 1 1817
+ 1822 112
= 17 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
imp 1821 1828
imp 1829 89
imp 1830 89
imp 1814 1831
imp 1832 89
imp 1833 89
imp 357 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
s 1807
= 169 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 1379
all 1848
all 1849
* 112 909
s 1851
+ 1852 1
s 1815
* 1854 5
s 1855
= 1853 1856
imp 1857 89
all 1858
imp 1859 89
* 1 1856
+ 1861 1851
= 17 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1860 1867
imp 1868 89
imp 1869 89
imp 1850 1870
imp 1871 89
imp 1872 89
imp 357 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1842 1881
imp 870 1449
all 1883
all 1884
imp 1885 947
imp 1886 89
imp 1887 89
imp 357 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 448 1449
all 1897
all 1898
* 112 1285
s 1900
+ 1901 1
= 1902 471
imp 1903 89
all 1904
imp 1905 89
+ 476 1900
= 17 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1906 1912
imp 1913 89
imp 1914 89
imp 1899 1915
imp 1916 89
imp 1917 89
imp 357 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1896 1926
all 1927
spec 988 225 1229
spec 1928 133 1929
spec 1882 576 1930
* 449 112
s 1932
+ 1933 1
= 1934 1817
imp 1935 89
all 1936
imp 1937 89
+ 1822 1932
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
imp 1946 89
imp 1814 1947
imp 1948 89
imp 1949 89
imp 357 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1409 1958
spec 1959 1 1229
mp 1315 1960 1229
mp 1806 1931 1961
subst 1638 1639 1640 1766 1962
subst 1554 1555 148 1607 1963
intro 1964
mp 1317 1229 1229
intro 1966
intro 1967
mp 1319 1229 1968
intro 1969
dne 1970
mp 1317 1965 1971
intro 1972
mp 1315 1229 1229
intro 1974
intro 1975
mp 1319 1229 1976
intro 1977
dne 1978
mp 1315 1973 1979
intro 1980
mp 1320 1981 1229
mp 1517 1229 1982
intro 1983
gen 1984
mp 1322 1477 1985
intro 1986
dne 1987
intro 1988
gen 1989
intro 1990
gen 1991
mp 1116 1284 1992
intro 1993
gen 1994
gen 1995
gen 1996
intro 1997
imp 1327 517
all 1999
all 2000
* 127 362
s 2002
+ 2003 1
= 2004 1333
imp 2005 89
all 2006
imp 2007 89
+ 1338 2002
= 17 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 2008 2014
imp 2015 89
imp 2016 89
imp 2001 2017
imp 2018 89
imp 2019 89
imp 357 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
= 169 1518
imp 2029 89
all 2030
imp 2031 89
imp 2032 1005
all 2033
all 2034
* 225 449
s 2036
+ 2037 1
s 444
* 2039 5
s 2040
= 2038 2041
imp 2042 89
all 2043
imp 2044 89
* 1 2041
+ 2046 2036
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2045 2052
imp 2053 89
imp 2054 89
imp 2035 2055
imp 2056 89
imp 2057 89
imp 357 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
= 7 660
imp 2067 89
all 2068
imp 2069 89
* 1 660
+ 2071 5
= 362 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2070 2077
imp 2078 89
imp 2079 292
imp 2032 2080
all 2081
all 2082
imp 2083 89
imp 2054 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
s 1323
* 2092 5
s 2093
= 386 2094
imp 2095 89
all 2096
imp 2097 89
* 1 2094
+ 2099 112
= 17 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2098 2105
imp 2106 89
s 909
= 169 2108
imp 2109 89
all 2110
imp 2111 89
imp 790 292
imp 2112 2113
all 2114
all 2115
imp 2116 89
imp 2107 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
* 17 127
= 909 878
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
imp 876 2131
imp 2132 89
imp 2133 292
imp 870 2134
all 2135
all 2136
imp 2137 89
imp 866 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
all 2146
all 2147
spec 901 5 1229
spec 2148 1 2149
spec 899 246 2150
spec 2125 2126 2151
imp 2112 1301
all 2153
all 2154
* 362 501
s 2156
+ 2157 1
= 2158 2094
imp 2159 89
all 2160
imp 2161 89
+ 2099 2156
= 17 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2162 2168
imp 2169 89
imp 2170 89
imp 2155 2171
imp 2172 89
imp 2173 89
imp 357 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
s 1285
= 169 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 1379
all 2188
all 2189
* 449 909
s 2191
+ 2192 1
s 1518
* 2194 5
s 2195
= 2193 2196
imp 2197 89
all 2198
imp 2199 89
* 1 2196
+ 2201 2191
= 17 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2200 2207
imp 2208 89
imp 2209 89
imp 2190 2210
imp 2211 89
imp 2212 89
imp 357 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
= 112 350
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 348 2226
imp 2227 89
= 225 285
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 283 2233
imp 2234 89
= 225 1293
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 1292 2240
imp 2241 89
imp 2235 2242
imp 2112 2243
all 2244
all 2245
= 112 2163
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2162 2251
imp 2252 89
imp 2253 89
imp 2246 2254
imp 2255 89
imp 2256 89
imp 2228 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
spec 2219 5 1229
spec 2260 1 1229
* 51 112
s 2265
= 342 2266
imp 2267 89
all 2268
imp 2269 89
* 1 2266
+ 2271 51
= 127 2272
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
imp 2270 2277
imp 2278 89
= 415 444
imp 2280 89
all 2281
imp 2282 89
= 415 1323
imp 2284 89
all 2285
imp 2286 89
* 51 127
s 2288
= 7 2289
imp 2290 89
all 2291
imp 2292 89
* 1 2289
+ 2294 5
= 225 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
* 51 17
s 2303
= 7 2304
imp 2305 89
all 2306
imp 2307 89
* 1 2304
+ 2309 5
= 112 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 2308 2315
imp 2316 89
imp 2302 2317
imp 2287 2318
spec 2082 0 1229
spec 2319 51 2320
spec 419 225 1229
mp 2283 2321 2322
mp 2279 2323 1229
mp 357 1229 2324
= 5 449
imp 2326 89
* 366 225
s 2328
= 992 2329
imp 2330 89
all 2331
imp 2332 89
* 1 2329
+ 2334 990
= 362 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2333 2340
imp 2341 89
+ 366 1
= 2343 1518
imp 2344 89
all 2345
imp 2346 89
s 246
+ 2348 1
= 2349 2108
imp 2350 89
all 2351
imp 2352 89
* 2348 362
s 2354
= 7 2355
imp 2356 89
all 2357
imp 2358 89
* 1 2355
+ 2360 5
= 449 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2359 2366
imp 2367 89
* 2348 127
s 2369
= 7 2370
imp 2371 89
all 2372
imp 2373 89
* 1 2370
+ 2375 5
= 225 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 2374 2381
imp 2382 89
imp 2368 2383
imp 2353 2384
* 1 501
imp 885 2079
imp 2187 2387
all 2388
spec 2389 6 1229
spec 2385 2386 2390
= 386 5
imp 2392 89
all 2393
imp 2394 89
= 2349 6
imp 2396 89
all 2397
imp 2398 89
imp 2395 2399
spec 175 6 1229
spec 2400 449 2401
mp 1362 2402 1229
mp 2347 2391 2403
= 386 909
imp 2405 89
all 2406
imp 2407 89
* 246 362
s 2409
= 7 2410
imp 2411 89
all 2412
imp 2413 89
* 1 2410
+ 2415 5
= 449 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2414 2421
imp 2422 89
= 1288 2355
imp 2424 89
all 2425
imp 2426 89
+ 2360 1286
= 449 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2427 2433
imp 2434 89
imp 2423 2435
imp 2408 2436
= 169 1285
imp 2438 89
all 2439
imp 2440 89
* 366 449
s 2442
= 1366 2443
imp 2444 89
all 2445
imp 2446 89
* 1 2443
+ 2448 1364
= 501 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2447 2454
imp 2455 89
imp 885 2456
imp 2441 2457
all 2458
spec 2459 5 1229
spec 2437 1 2460
mp 1362 2461 1229
all 2389
s 1363
= 169 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 919
all 2469
all 2470
= 386 2108
imp 2472 89
all 2473
imp 2474 89
imp 333 2423
imp 2475 2476
imp 2471 2477
s 1433
= 169 2479
imp 2480 89
all 2481
imp 2482 89
* 168 909
s 2484
= 7 2485
imp 2486 89
all 2487
imp 2488 89
* 1 2485
+ 2490 5
= 1285 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2489 2496
imp 2497 89
imp 2498 885
imp 2483 2499
all 2500
all 2501
imp 2079 885
imp 2187 2503
imp 2502 2504
all 2505
* 168 1285
s 2507
= 7 2508
imp 2509 89
all 2510
imp 2511 89
* 1 2508
+ 2513 5
= 1363 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2512 2519
imp 2520 89
imp 2521 918
imp 775 2522
all 2523
all 2524
imp 790 918
imp 926 2526
imp 2525 2527
all 2528
all 2529
* 168 1363
s 2531
= 7 2532
imp 2533 89
all 2534
imp 2535 89
* 1 2532
+ 2537 5
= 1433 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2536 2543
imp 2544 89
= 1285 783
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 781 2550
imp 2551 89
imp 2545 2552
imp 775 2553
all 2554
all 2555
= 501 831
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 829 2561
imp 2562 89
imp 2563 2498
imp 926 2564
imp 2556 2565
all 2566
all 2567
all 2568
* 168 1433
s 2570
= 7 2571
imp 2572 89
all 2573
imp 2574 89
v n13
* 1 2571
+ 2577 5
= 2576 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2575 2583
imp 2584 89
imp 2585 790
imp 775 2586
all 2587
all 2588
imp 933 2521
imp 926 2590
imp 2589 2591
all 2592
all 2593
all 2594
all 2595
v n14
= 2597 911
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 908 2602
imp 2603 89
imp 2604 790
imp 775 2605
all 2606
all 2607
= 1433 783
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 781 2613
imp 2614 89
imp 933 2615
imp 926 2616
imp 2608 2617
all 2618
all 2619
all 2620
all 2621
all 2622
spec 942 225 1229
spec 2623 127 2624
spec 2596 112 2625
spec 2569 17 2626
spec 2530 1323 2627
spec 2506 5 2628
spec 2478 1 2629
mp 2463 2630 1229
mp 2032 2631 1229
mp 292 2632 1229
mp 2079 2462 2633
mp 2342 2404 2634
intro 2635
= 25 501
imp 2637 89
all 2638
imp 2639 89
= 17 1
imp 2641 89
imp 2642 2395
imp 121 2643
spec 210 5 1229
spec 2644 449 2645
= 386 6
imp 2647 89
all 2648
imp 2649 89
imp 2650 121
spec 590 5 1229
spec 2651 449 2652
mp 2032 2653 1229
mp 2640 2646 2654
mp 2327 2655 1229
mp 1362 2636 2656
mp 1004 1229 2657
intro 2658
* 17 1285
s 2660
+ 2661 1
s 6
* 2663 127
s 2664
= 2662 2665
imp 2666 89
all 2667
imp 2668 89
* 1 2665
+ 2670 2660
= 225 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2669 2676
imp 2677 89
subst 1563 5 449 1229 1565
s 2108
* 2680 127
s 2681
= 1288 2682
imp 2683 89
all 2684
imp 2685 89
* 1 2682
+ 2687 1286
= 225 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2686 2693
imp 2694 89
* 1518 112
s 2696
= 7 2697
imp 2698 89
all 2699
imp 2700 89
* 1 2697
+ 2702 5
= 127 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 2701 2708
imp 2709 89
+ 1323 1
= 2711 2697
imp 2712 89
all 2713
imp 2714 89
+ 2702 449
= 127 2716
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 2715 2721
imp 2722 89
+ 1518 1
* 2108 127
s 2725
= 2724 2726
imp 2727 89
all 2728
imp 2729 89
* 1 2726
+ 2731 501
= 225 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 2730 2737
imp 2738 89
= 7 2726
imp 2740 89
all 2741
imp 2742 89
+ 2731 5
= 225 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2743 2749
imp 2750 89
= 449 1
imp 2751 2752
imp 2739 2753
* 2183 225
s 2755
= 169 2756
imp 2757 89
all 2758
imp 2759 89
* 1 2756
+ 2761 17
= 362 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2760 2767
imp 2768 89
= 7 2756
imp 2770 89
all 2771
imp 2772 89
+ 2761 5
= 362 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2773 2779
imp 2780 89
imp 2781 104
imp 2769 2782
all 2783
= 169 2410
imp 2785 89
all 2786
imp 2787 89
+ 2415 17
= 449 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2788 2794
imp 2795 89
imp 2423 104
imp 2796 2797
all 2798
all 2799
= 501 314
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 312 2805
imp 2806 89
= 501 326
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 325 2812
imp 2813 89
imp 2814 104
imp 2807 2815
all 2816
all 2817
all 2818
spec 339 112 1229
spec 2819 17 2820
spec 2800 449 2821
spec 2784 362 2822
spec 2754 1 2823
* 1518 225
s 2825
= 2711 2826
imp 2827 89
all 2828
imp 2829 89
* 1 2826
+ 2831 449
= 362 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 2830 2837
imp 2838 89
= 2724 1518
imp 2840 89
all 2841
imp 2842 89
+ 2108 1
= 2844 2108
imp 2845 89
all 2846
imp 2847 89
* 2108 362
s 2849
= 7 2850
imp 2851 89
all 2852
imp 2853 89
* 1 2850
+ 2855 5
= 449 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2854 2861
imp 2862 89
imp 2863 2751
imp 2848 2864
spec 2389 449 1229
spec 2865 362 2866
spec 92 1323 1229
mp 2843 2867 2868
mp 2839 2869 1229
mp 2723 2824 2870
= 169 704
imp 2872 89
all 2873
imp 2874 89
* 1 704
+ 2876 17
= 225 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2875 2882
imp 2883 89
subst 2884 5 449 1229 1229
mp 2710 2871 2885
subst 2695 362 1 2886 1229
subst 2678 449 5 2679 2887
mp 1004 1229 2888
intro 2889
mp 2327 2659 2890
intro 2891
dne 2892
intro 2893
intro 2894
gen 2895
gen 2896
mp 2035 1229 2897
mp 2054 2898 1229
intro 2899
mp 2057 2325 2900
intro 2901
mp 2060 2264 2902
intro 2903
mp 2262 2263 2904
intro 2905
intro 2906
mp 2083 1229 1229
intro 2908
intro 2909
mp 2085 1229 2910
intro 2911
dne 2912
mp 2083 2907 2913
intro 2914
mp 2054 1229 1229
intro 2916
intro 2917
mp 2085 1229 2918
intro 2919
dne 2920
mp 2054 2915 2921
intro 2922
mp 2086 2923 1229
mp 2221 1229 2924
intro 2925
gen 2926
mp 2088 1229 2927
intro 2928
dne 2929
mp 2182 1229 2930
intro 2931
gen 2932
mp 2091 2152 2933
intro 2934
dne 2935
intro 2936
mp 866 1229 1229
intro 2938
intro 2939
mp 948 1229 2940
intro 2941
dne 2942
mp 866 2937 2943
intro 2944
mp 946 1229 1229
intro 2946
intro 2947
mp 948 1229 2948
intro 2949
dne 2950
mp 946 2945 2951
intro 2952
mp 949 1229 1229
intro 2954
intro 2955
mp 951 1229 2956
intro 2957
dne 2958
mp 949 2953 2959
intro 2960
mp 357 1229 1229
intro 2962
intro 2963
mp 951 1229 2964
intro 2965
dne 2966
mp 357 2961 2967
intro 2968
mp 952 2969 1229
mp 2066 1229 2970
intro 2971
gen 2972
mp 954 1229 2973
intro 2974
dne 2975
mp 2028 1229 2976
intro 2977
gen 2978
mp 957 1229 2979
intro 2980
dne 2981
intro 2982
gen 2983
gen 2984
gen 2985
mp 989 1998 2986
intro 2987
* 246 449
s 2989
= 7 2990
imp 2991 89
all 2992
imp 2993 89
* 1 2990
+ 2995 5
= 501 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2994 3001
imp 3002 89
imp 3003 89
all 3004
imp 918 89
all 3006
imp 3007 89
= 1285 285
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 283 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
all 3018
spec 442 362 1229
spec 3019 225 3020
spec 3008 5 3021
= 169 2990
imp 3023 89
all 3024
imp 3025 89
+ 2995 17
= 501 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3026 3032
imp 3033 89
* 223 501
s 3035
= 7 3036
imp 3037 89
all 3038
imp 3039 89
* 1 3036
+ 3041 5
= 909 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3040 3047
imp 3048 89
= 169 663
imp 3050 89
all 3051
imp 3052 89
* 1 663
+ 3054 17
= 362 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
= 7 663
imp 3063 89
all 3064
imp 3065 89
+ 3054 5
= 362 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3066 3072
imp 3073 89
* 223 362
s 3075
= 169 3076
imp 3077 89
all 3078
imp 3079 89
* 1 3076
+ 3081 17
= 449 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3080 3087
imp 3088 89
= 7 3076
imp 3090 89
all 3091
imp 3092 89
+ 3081 5
= 449 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3093 3099
imp 3100 89
imp 3101 104
imp 3089 3102
* 226 449
s 3104
= 169 3105
imp 3106 89
all 3107
imp 3108 89
* 1 3105
+ 3110 17
= 501 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3109 3116
imp 3117 89
= 7 3105
imp 3119 89
all 3120
imp 3121 89
+ 3110 5
= 501 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3122 3128
imp 3129 89
imp 3130 104
imp 3118 3131
all 3132
* 246 501
s 3134
= 169 3135
imp 3136 89
all 3137
imp 3138 89
* 1 3135
+ 3140 17
= 909 3141
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
imp 3139 3146
imp 3147 89
= 7 3135
imp 3149 89
all 3150
imp 3151 89
+ 3140 5
= 909 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3152 3158
imp 3159 89
imp 3160 104
imp 3148 3161
all 3162
all 3163
= 1285 314
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 312 3169
imp 3170 89
= 1285 326
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 325 3176
imp 3177 89
imp 3178 104
imp 3171 3179
all 3180
all 3181
all 3182
spec 339 225 1229
spec 3183 127 3184
spec 3164 17 3185
spec 3133 1 3186
spec 3103 5 3187
= 386 127
imp 3189 89
all 3190
imp 3191 89
= 224 225
imp 3193 89
all 3194
imp 3195 89
imp 3049 3101
imp 3196 3197
imp 870 2499
all 3199
spec 3200 17 1229
spec 3198 1 3201
mp 3192 3202 1229
mp 3003 3203 1229
mp 3074 3188 3204
mp 3062 3205 1229
subst 3049 1 5 3206 1229
mp 3034 1229 3207
intro 3208
gen 3209
mp 3005 3022 3210
intro 3211
dne 3212
intro 3213
intro 3214
intro 3215
gen 3216
gen 3217
gen 3218
gen 3219
gen 3220
gen 3221
gen 3222
mp 943 2988 3223
intro 3224
imp 647 606
imp 567 3226
all 3227
+ 225 17
+ 3229 1
= 3230 5
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3228 3235
imp 3236 89
imp 3237 89
imp 567 3238
imp 3239 89
imp 3240 89
all 3241
+ 362 112
+ 3243 1
= 3244 5
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 609 3249
imp 3250 89
imp 3251 89
imp 567 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
spec 619 113 1229
spec 3257 5 3258
= 224 522
imp 3260 89
all 3261
imp 3262 89
+ 527 127
= 17 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 3263 3269
imp 3270 89
imp 918 292
imp 500 3272
all 3273
all 3274
imp 3275 89
imp 3271 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 885 838
imp 870 3285
all 3286
all 3287
imp 3288 89
all 3289
= 1657 5
imp 3291 89
all 3292
imp 3293 89
= 8 225
imp 3295 89
all 3296
imp 3297 89
imp 3298 606
imp 567 3299
all 3300
= 1669 5
imp 3302 89
all 3303
imp 3304 89
imp 918 838
imp 500 3306
all 3307
all 3308
imp 3309 89
all 3310
imp 3311 89
imp 3305 3312
imp 3301 3313
imp 567 3314
+ 449 1
= 3316 5
imp 3317 89
all 3318
imp 3319 89
imp 2498 838
imp 775 3321
all 3322
all 3323
imp 3324 89
all 3325
imp 3326 89
imp 3320 3327
imp 609 3328
imp 567 3329
all 3330
+ 501 1
= 3332 5
imp 3333 89
all 3334
imp 3335 89
= 1363 783
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 781 3341
imp 3342 89
imp 3343 838
imp 775 3344
all 3345
all 3346
imp 3347 89
all 3348
imp 3349 89
imp 3336 3350
imp 609 3351
imp 567 3352
all 3353
all 3354
spec 851 127 1229
spec 3355 112 3356
spec 3331 17 3357
spec 3315 1 3358
mp 567 3359 1229
mp 3228 3360 1229
= 1657 3229
imp 3362 89
all 3363
imp 3364 89
= 1669 3243
imp 3366 89
all 3367
imp 3368 89
imp 3248 3305
imp 3369 3370
= 3316 17
imp 3372 89
all 3373
imp 3374 89
imp 108 3320
imp 3375 3376
all 3377
spec 125 127 1229
spec 3378 1733 3379
spec 3371 1 3380
= 1733 1733
spec 3363 5 1229
refl 1733
law 3384
mp 3382 3383 3385
intro 3386
mp 3365 3381 3387
mp 3234 3388 1229
mp 3294 3361 3389
= 1244 1384
imp 3391 89
all 3392
imp 3393 89
+ 1389 225
= 17 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3394 3400
imp 3401 89
imp 2498 292
imp 1362 3403
all 3404
all 3405
imp 3406 89
imp 3402 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
* 226 112
s 3416
= 224 3417
imp 3418 89
all 3419
imp 3420 89
* 1 3417
+ 3422 127
= 5 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 3421 3428
imp 3429 89
= 127 2072
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 2070 3435
imp 3436 89
= 112 2072
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 2070 3442
imp 3443 89
imp 3437 3444
imp 500 3445
all 3446
all 3447
imp 3448 89
imp 3430 3449
imp 3450 89
imp 3451 89
all 3452
imp 3298 695
imp 567 3454
all 3455
= 8 362
imp 3457 89
all 3458
imp 3459 89
imp 3460 761
imp 567 3461
all 3462
* 444 127
s 3464
= 169 3465
imp 3466 89
all 3467
imp 3468 89
* 1 3465
+ 3470 17
= 5 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3469 3476
imp 3477 89
= 225 783
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 781 3483
imp 3484 89
imp 3485 797
imp 1362 3486
all 3487
all 3488
imp 3489 89
imp 3478 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 602 3495
imp 3463 3496
imp 757 3497
imp 602 651
imp 567 3499
all 3500
= 5 3055
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3053 3506
imp 3507 89
= 362 878
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 876 3513
imp 3514 89
= 112 878
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 876 3520
imp 3521 89
imp 3515 3522
imp 775 3523
all 3524
all 3525
imp 3526 89
imp 3508 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 647 3532
imp 3501 3533
imp 643 3534
all 3535
spec 813 1 1229
spec 812 5 3537
spec 3536 112 3538
spec 3498 17 3539
mp 563 3540 1229
mp 3456 3541 1229
= 3244 17
imp 3543 89
all 3544
imp 3545 89
= 113 3243
imp 3547 89
all 3548
imp 3549 89
+ 449 127
= 128 3551
imp 3552 89
all 3553
imp 3554 89
+ 3551 1
= 3556 5
imp 3557 89
all 3558
imp 3559 89
imp 3560 823
imp 3555 3561
= 1657 17
imp 3563 89
all 3564
imp 3565 89
imp 108 3294
imp 3566 3567
all 3568
spec 125 17 1229
spec 3569 3229 3570
spec 3562 5 3571
+ 17 225
= 3573 3229
spec 3548 225 1229
spec 1681 225 1682
mp 3574 3575 3576
intro 3577
mp 3550 3572 3578
mp 3546 3579 1229
mp 117 3542 3580
+ 444 1
* 1323 5
s 3583
= 3582 3584
imp 3585 89
all 3586
imp 3587 89
* 1 3584
+ 3589 362
= 17 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3588 3595
imp 3596 89
= 169 909
imp 3598 89
all 3599
imp 3600 89
imp 2521 292
imp 3601 3602
all 3603
all 3604
imp 3605 89
imp 3597 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
spec 3612 1 1229
imp 918 3444
imp 500 3616
all 3617
all 3618
imp 3619 89
imp 3430 3620
imp 3621 89
spec 3410 17 1229
mp 3430 1229 1229
= 386 501
imp 3625 89
all 3626
imp 3627 89
= 225 2416
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 2414 3633
imp 3634 89
= 127 2416
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 2414 3640
imp 3641 89
imp 3635 3642
imp 3628 3643
= 225 878
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 876 3649
imp 3650 89
imp 3515 3651
imp 3601 3652
all 3653
spec 3654 5 1229
spec 3644 1 3655
mp 500 3656 1229
* 246 909
s 3658
= 7 3659
imp 3660 89
all 3661
imp 3662 89
* 1 3659
+ 3664 5
= 1285 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3663 3670
imp 3671 89
imp 3672 3635
imp 3628 3673
imp 2521 3515
imp 3601 3675
all 3676
spec 3677 5 1229
spec 3674 1 3678
mp 500 3679 1229
mp 918 3680 1229
mp 3437 3657 3681
intro 3682
intro 3683
gen 3684
gen 3685
mp 3619 3624 3686
intro 3687
mp 3622 3623 3688
intro 3689
mp 3412 3615 3690
intro 3691
intro 3692
mp 3448 1229 1229
intro 3694
intro 3695
mp 3450 1229 3696
intro 3697
dne 3698
mp 3448 3693 3699
intro 3700
intro 3624
intro 3702
mp 3450 1229 3703
intro 3704
dne 3705
mp 3430 3701 3706
intro 3707
mp 3451 3708 1229
mp 3614 1229 3709
intro 3710
gen 3711
mp 3453 3581 3712
intro 3713
dne 3714
mp 3415 1229 3715
intro 3716
gen 3717
mp 3290 3390 3718
intro 3719
dne 3720
intro 3721
mp 3234 1229 1229
intro 3723
intro 3724
mp 3236 1229 3725
intro 3726
dne 3727
mp 3234 3722 3728
intro 3729
mp 3228 1229 1229
intro 3731
intro 3732
mp 3236 1229 3733
intro 3734
dne 3735
mp 3228 3730 3736
intro 3737
mp 3237 1229 1229
intro 3739
intro 3740
mp 3239 1229 3741
intro 3742
dne 3743
mp 3237 3738 3744
intro 3745
mp 567 1229 1229
intro 3747
intro 3748
mp 3239 1229 3749
intro 3750
dne 3751
mp 567 3746 3752
intro 3753
mp 3240 3754 1229
mp 3284 1229 3755
intro 3756
gen 3757
mp 3242 3259 3758
intro 3759
dne 3760
gen 3761
gen 3762
gen 3763
gen 3764
mp 902 3225 3765
intro 3766
= 169 127
imp 3768 89
all 3769
imp 3770 89
imp 885 3444
imp 3771 3772
all 3773
all 3774
imp 3775 89
all 3776
imp 3777 89
imp 602 3778
all 3779
= 25 17
imp 3781 89
all 3782
imp 3783 89
spec 3779 5 1229
spec 92 5 1229
mp 3784 3785 3786
intro 3787
= 169 223
imp 3789 89
all 3790
imp 3791 89
imp 3792 3772
all 3793
all 3794
imp 3795 89
all 3796
imp 3797 89
imp 702 3798
imp 3779 3799
all 3800
= 2 17
imp 3802 89
all 3803
imp 3804 89
imp 361 839
all 3806
all 3807
imp 3808 89
all 3809
imp 3810 89
imp 3805 3811
ind 3779
= 0 285
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 283 3818
imp 3819 89
imp 2079 3820
imp 361 3821
all 3822
all 3823
spec 3809 0 1229
= 169 17
imp 3826 89
all 3827
imp 3828 89
spec 181 5 1229
= 386 0
imp 3831 89
all 3832
imp 3833 89
imp 97 2395
imp 3834 3835
= 224 17
imp 3837 89
all 3838
imp 3839 89
= 224 5
imp 3841 89
all 3842
imp 3843 89
imp 108 3844
imp 3840 3845
all 3846
spec 125 6 1229
spec 3847 0 3848
spec 3836 5 3849
mp 361 3850 1229
spec 97 5 1229
mp 3805 3851 3852
mp 3829 3830 3853
intro 3854
dne 3855
intro 3856
intro 3857
gen 3858
gen 3859
mp 3824 3825 3860
intro 3861
intro 3862
mp 3812 3813 3863
mp 602 1229 1229
= 169 226
imp 3866 89
all 3867
imp 3868 89
imp 918 797
imp 3869 3870
all 3871
all 3872
imp 3873 89
all 3874
imp 3875 89
imp 2423 89
all 3877
imp 885 89
all 3879
imp 3880 89
= 909 285
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 283 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
all 3891
spec 442 225 1229
spec 3892 127 3893
spec 3881 5 3894
imp 2498 3522
imp 448 3896
all 3897
all 3898
imp 3899 89
all 3900
imp 3901 89
* 223 225
s 3903
= 169 3904
imp 3905 89
all 3906
imp 3907 89
* 1 3904
+ 3909 17
= 5 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3908 3915
imp 3916 89
imp 3651 3522
imp 870 3918
all 3919
all 3920
imp 3921 89
imp 3917 3922
imp 3923 89
imp 3924 89
all 3925
= 415 225
imp 3927 89
all 3928
imp 3929 89
= 59 362
imp 3931 89
all 3932
imp 3933 89
imp 3298 3934
imp 567 3935
all 3936
* 226 362
s 3938
= 169 3939
imp 3940 89
all 3941
imp 3942 89
* 1 3939
+ 3944 17
= 5 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 3943 3950
imp 3951 89
= 362 911
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 908 3957
imp 3958 89
= 112 911
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 908 3964
imp 3965 89
imp 3959 3966
imp 500 3967
all 3968
all 3969
imp 3970 89
imp 3952 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3298 3976
imp 3937 3977
imp 3930 3978
= 415 362
imp 3980 89
all 3981
imp 3982 89
= 59 449
imp 3984 89
all 3985
imp 3986 89
imp 602 3987
imp 567 3988
all 3989
= 5 3027
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3026 3995
imp 3996 89
= 449 2491
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 2489 4002
imp 4003 89
= 112 2491
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 2489 4009
imp 4010 89
imp 4004 4011
imp 775 4012
all 4013
all 4014
imp 4015 89
imp 3997 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 3460 4021
imp 3990 4022
imp 3983 4023
all 4024
= 501 783
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 781 4030
imp 4031 89
imp 4032 797
imp 775 4033
all 4034
all 4035
imp 4036 89
imp 771 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 602 4042
imp 764 4043
imp 757 4044
all 4045
all 4046
spec 813 5 1229
spec 4047 112 4048
spec 4025 17 4049
spec 3979 1 4050
mp 643 4051 1229
= 8 449
imp 4053 89
all 4054
imp 4055 89
imp 4056 3934
imp 567 4057
spec 4058 1 1229
mp 567 4059 1229
= 128 362
imp 4061 89
all 4062
imp 4063 89
= 25 225
imp 4065 89
all 4066
imp 4067 89
imp 3294 108
imp 4068 4069
spec 125 1 1229
spec 124 112 4071
spec 4070 225 4072
mp 647 4073 1229
mp 4064 4074 1229
mp 3460 4060 4075
intro 4076
intro 4077
gen 4078
mp 654 4052 4079
= 3316 127
imp 4081 89
all 4082
imp 4083 89
imp 3336 108
imp 2640 4085
spec 124 362 4071
spec 4086 112 4087
* 223 449
s 4089
= 7 4090
imp 4091 89
all 4092
imp 4093 89
* 1 4090
+ 4095 5
= 501 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
imp 4094 4101
imp 4102 89
= 8 501
imp 4104 89
all 4105
imp 4106 89
imp 4103 4107
= 8 909
imp 4109 89
all 4110
imp 4111 89
imp 918 4112
all 4113
= 8 1285
imp 4115 89
all 4116
imp 4117 89
imp 3015 4118
all 4119
all 4120
spec 818 362 1229
spec 4121 225 4122
spec 4114 17 4123
spec 4108 1 4124
mp 2423 4125 1229
mp 4056 4088 4126
mp 4084 4127 1229
mp 647 4080 4128
imp 2521 3966
imp 1327 4130
all 4131
all 4132
imp 4133 89
all 4134
imp 4135 89
spec 4134 1 1229
= 5 225
imp 4138 89
= 386 449
imp 4140 89
all 4141
imp 4142 89
= 362 3153
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 3152 4148
imp 4149 89
= 127 3153
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 3152 4155
imp 4156 89
imp 4150 4157
imp 4143 4158
= 225 2491
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 2489 4164
imp 4165 89
imp 4004 4166
imp 1362 4167
all 4168
spec 4169 5 1229
spec 4159 1 4170
mp 870 4171 1229
* 246 1285
s 4173
= 7 4174
imp 4175 89
all 4176
imp 4177 89
* 1 4174
+ 4179 5
= 1363 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 4178 4185
imp 4186 89
imp 4187 4150
imp 4143 4188
imp 2545 4004
imp 1362 4190
all 4191
spec 4192 5 1229
spec 4189 1 4193
mp 870 4194 1229
mp 2498 4195 1229
mp 3651 4172 4196
intro 4197
= 25 362
imp 4199 89
all 4200
imp 4201 89
spec 2644 225 2645
spec 2651 225 2652
mp 448 4204 1229
mp 4202 4203 4205
mp 4139 4206 1229
mp 870 4198 4207
mp 3522 1229 4208
intro 4209
* 6 501
s 4211
= 169 4212
imp 4213 89
all 4214
imp 4215 89
* 1 4212
+ 4217 17
= 127 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4216 4223
imp 4224 89
subst 1563 5 225 1229 1565
* 444 909
s 4227
= 7 4228
imp 4229 89
all 4230
imp 4231 89
* 1 4228
+ 4233 5
= 1285 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4232 4239
imp 4240 89
* 1323 501
s 4242
= 7 4243
imp 4244 89
all 4245
imp 4246 89
* 1 4243
+ 4248 5
= 127 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4247 4254
imp 4255 89
= 224 4228
imp 4257 89
all 4258
imp 4259 89
+ 4233 127
= 1285 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 4260 4266
imp 4267 89
* 1323 1285
s 4269
= 1244 4270
imp 4271 89
all 4272
imp 4273 89
* 1 4270
+ 4275 225
= 1363 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4274 4281
imp 4282 89
= 7 4270
imp 4284 89
all 4285
imp 4286 89
+ 4275 5
= 1363 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 4287 4293
imp 4294 89
= 127 1
imp 4295 4296
imp 4283 4297
* 1518 1363
s 4299
= 169 4300
imp 4301 89
all 4302
imp 4303 89
* 1 4300
+ 4305 17
= 1433 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 4304 4311
imp 4312 89
= 7 4300
imp 4314 89
all 4315
imp 4316 89
+ 4305 5
= 1433 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4317 4323
imp 4324 89
imp 4325 104
imp 4313 4326
all 4327
* 246 1433
s 4329
= 169 4330
imp 4331 89
all 4332
imp 4333 89
* 1 4330
+ 4335 17
= 2576 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 4334 4341
imp 4342 89
= 7 4330
imp 4344 89
all 4345
imp 4346 89
+ 4335 5
= 2576 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4347 4353
imp 4354 89
imp 4355 104
imp 4343 4356
all 4357
all 4358
= 2597 314
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 312 4364
imp 4365 89
= 2597 326
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 325 4371
imp 4372 89
imp 4373 104
imp 4366 4374
all 4375
all 4376
all 4377
spec 339 909 1229
spec 4378 501 4379
spec 4359 225 4380
spec 4328 112 4381
spec 4298 1 4382
mp 4268 4383 1229
mp 4241 4384 1229
subst 4256 112 1 4385 1229
intro 4386
* 6 1285
s 4388
= 169 4389
imp 4390 89
all 4391
imp 4392 89
* 1 4389
+ 4394 17
= 1363 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
= 1 362
refl 225
law 4404
subst 4403 225 5 4226 4405
subst 4402 5 225 4406 1229
mp 4241 4387 4407
subst 4225 225 5 4226 4408
mp 3522 1229 4409
intro 4410
mp 4139 4210 4411
intro 4412
dne 4413
intro 4414
intro 4415
gen 4416
gen 4417
mp 3899 4137 4418
intro 4419
intro 4420
mp 3921 1229 1229
intro 4422
intro 4423
mp 3923 1229 4424
intro 4425
dne 4426
mp 3921 4421 4427
intro 4428
mp 3917 1229 1229
intro 4430
intro 4431
mp 3923 1229 4432
intro 4433
dne 4434
mp 3917 4429 4435
intro 4436
mp 3924 4437 1229
mp 4136 1229 4438
intro 4439
gen 4440
mp 3926 4129 4441
intro 4442
dne 4443
mp 3902 1229 4444
intro 4445
gen 4446
mp 3878 3895 4447
intro 4448
dne 4449
mp 3876 1229 4450
intro 4451
gen 4452
mp 3777 3865 4453
intro 4454
dne 4455
intro 4456
= 25 168
imp 4458 89
all 4459
imp 4460 89
imp 186 108
imp 4461 4462
spec 124 193 4071
spec 4463 17 4464
spec 102 1 1229
mp 102 4465 4466
mp 702 4467 1229
mp 602 4457 4468
intro 4469
intro 4470
gen 4471
mp 3801 3864 4472
mp 3780 3788 4473
intro 4474
intro 4475
intro 4476
gen 4477
gen 4478
gen 4479
gen 4480
mp 852 3767 4481
intro 4482
mp 289 1229 1229
intro 4484
intro 4485
mp 291 1229 4486
intro 4487
dne 4488
+ 5 284
= 4490 127
spec 4066 284 1229
* 5 308
+ 17 4493
= 4494 1
= 1 225
refl 127
law 4497
subst 4496 127 285 1229 4498
= 25 42
spec 15 5 1229
spec 4500 284 4501
subst 4495 285 127 4499 4502
mp 4491 4492 4503
intro 4504
mp 4068 1229 4505
intro 4506
gen 4507
mp 288 4489 4508
intro 4509
dne 4510
intro 4511
gen 4512
gen 4513
gen 4514
gen 4515
mp 819 4483 4516
intro 4517
= 7 127
imp 4519 89
all 4520
imp 4521 89
* 6 225
s 4523
* 4524 1
* 3904 17
s 4526
= 4525 4527
imp 4528 89
all 4529
imp 4530 89
imp 4522 4531
all 4532
imp 4533 89
all 4534
imp 204 651
imp 567 4536
all 4537
* 6 362
s 4539
* 4540 1
* 2410 17
s 4542
= 4541 4543
imp 4544 89
all 4545
imp 4546 89
imp 702 4547
all 4548
imp 4549 89
all 4550
imp 4551 89
imp 4538 4552
imp 643 4553
spec 719 17 1229
spec 4554 5 4555
mp 757 4556 1229
mp 764 4557 1229
= 386 3904
imp 4559 89
all 4560
imp 4561 89
+ 3909 112
= 5 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 4562 4568
imp 4569 89
imp 885 3522
imp 870 4571
all 4572
all 4573
imp 4574 89
imp 4570 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
* 308 5
s 4581
* 307 225
+ 4583 17
* 4582 4584
+ 225 4585
= 4586 314
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 312 4591
imp 4592 89
* 3939 112
s 4594
* 3938 449
+ 4596 127
* 4595 4597
+ 449 4598
= 4599 783
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 781 4604
imp 4605 89
imp 790 4606
imp 775 4607
all 4608
all 4609
imp 4610 89
imp 4593 4611
imp 4612 89
s 293
* 278 127
+ 4615 5
* 4614 4616
+ 127 4617
spec 4578 4618 1229
= 25 307
imp 4620 89
all 4621
imp 4622 89
imp 121 2650
spec 175 5 1229
spec 4624 278 4625
= 128 307
imp 4627 89
all 4628
imp 4629 89
= 25 127
imp 4631 89
all 4632
imp 4633 89
= 113 225
imp 4635 89
all 4636
imp 4637 89
imp 3294 121
imp 4638 4639
= 128 17
imp 4641 89
all 4642
imp 4643 89
imp 108 823
imp 4644 4645
all 4646
spec 125 5 1229
spec 4647 112 4648
spec 4640 278 4649
mp 4634 4650 1229
+ 2288 1
= 4652 307
imp 4653 89
all 4654
imp 4655 89
= 128 2288
imp 4657 89
all 4658
imp 4659 89
* 51 225
= 1657 4661
imp 4662 89
all 4663
imp 4664 89
+ 4661 1
= 4666 5
imp 4667 89
all 4668
imp 4669 89
imp 4670 3294
imp 4665 4671
= 1669 17
imp 4673 89
all 4674
imp 4675 89
imp 108 3305
imp 4676 4677
all 4678
spec 125 112 1229
spec 4679 2265 4680
spec 4672 278 4681
= 112 2265
imp 4296 3294
spec 110 112 1229
spec 4684 2265 4685
= 1 2288
spec 56 112 1229
refl 2265
law 4689
subst 4687 2265 112 4688 4690
mp 4683 4686 4691
mp 4660 4682 4692
= 128 127
imp 4694 89
all 4695
imp 4696 89
= 415 246
imp 4698 89
all 4699
imp 4700 89
= 415 223
imp 4702 89
all 4703
imp 4704 89
= 4666 231
imp 4706 89
all 4707
imp 4708 89
imp 3294 4709
imp 4705 4710
= 415 226
imp 4712 89
all 4713
imp 4714 89
+ 2303 1
= 4716 521
imp 4717 89
all 4718
imp 4719 89
imp 108 4720
imp 4715 4721
all 4722
= 4716 148
imp 4724 89
all 4725
imp 4726 89
imp 108 4727
imp 757 4728
all 4729
all 4730
spec 157 51 1229
spec 4731 168 4732
spec 4723 112 4733
spec 4711 112 4734
spec 419 17 1229
mp 4701 4735 4736
spec 92 112 1229
mp 4697 4737 4738
mp 4656 4693 4739
mp 4630 4651 4740
mp 4623 4626 4741
mp 312 1229 4742
* 1 4616
+ 4744 127
* 4745 279
+ 4746 5
= 4618 4747
spec 4588 4745 1229
s 734
* 4750 4584
+ 225 4751
* 1 4584
+ 4753 225
* 4754 308
+ 4755 17
= 4752 4756
* 3904 1
s 4758
* 3903 362
+ 4760 5
* 4759 4761
+ 362 4762
* 1 4761
+ 4764 362
* 4765 3904
+ 4766 5
= 4763 4767
all 4768
* 3939 1
s 4770
* 3938 17
+ 4772 5
* 4771 4773
+ 17 4774
* 1 4773
+ 4776 17
* 4777 3939
+ 4778 5
= 4775 4779
all 4780
all 4781
spec 732 278 1229
spec 4782 127 4783
spec 4769 5 4784
spec 4757 1 4785
mp 4748 4749 4786
intro 4787
mp 4590 4743 4788
intro 4789
mp 4593 1229 4790
* 777 1
= 4792 4598
imp 4793 89
all 4794
imp 4795 89
* 2990 1
= 4797 5
imp 4798 89
all 4799
imp 4800 89
+ 501 5
= 4802 3027
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 3026 4807
imp 4808 89
imp 4801 4809
imp 3034 4810
+ 4760 112
* 4527 4812
= 169 3036
imp 4814 89
all 4815
imp 4816 89
+ 3041 17
= 909 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4817 4823
imp 4824 89
* 3036 1
= 4826 5
imp 4827 89
all 4828
imp 4829 89
+ 909 5
= 4831 4818
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
imp 4817 4836
imp 4837 89
imp 4830 4838
imp 4825 4839
all 4840
= 169 3659
imp 4842 89
all 4843
imp 4844 89
+ 3664 17
= 1285 4846
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 4845 4851
imp 4852 89
* 3659 1
= 4854 5
imp 4855 89
all 4856
imp 4857 89
+ 1285 5
= 4859 4846
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 4845 4864
imp 4865 89
imp 4858 4866
imp 4853 4867
all 4868
all 4869
= 1363 314
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 312 4875
imp 4876 89
+ 1363 5
= 4878 314
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 312 4883
imp 4884 89
imp 738 4885
imp 4877 4886
all 4887
all 4888
all 4889
spec 752 362 1229
spec 4890 225 4891
spec 4870 5 4892
spec 4841 1 4893
spec 4811 4813 4894
mp 790 4895 1229
= 4792 4595
imp 4897 89
all 4898
imp 4899 89
* 444 449
s 4901
* 4902 127
s 4903
= 4797 4904
imp 4905 89
all 4906
imp 4907 89
* 4904 5
= 4797 4909
imp 4910 89
all 4911
imp 4912 89
imp 4908 4913
= 4826 17
imp 4915 89
all 4916
imp 4917 89
= 4826 69
imp 4919 89
all 4920
imp 4921 89
imp 4918 4922
all 4923
spec 587 4524 1229
spec 4924 4527 4925
spec 4914 4812 4926
= 7 362
imp 4928 89
all 4929
imp 4930 89
* 6 449
s 4932
* 4933 1
= 4934 4904
imp 4935 89
all 4936
imp 4937 89
imp 4931 4938
spec 4939 5 1229
mp 775 4940 1229
mp 4900 4927 4941
mp 4796 4896 4942
intro 4943
intro 4944
gen 4945
gen 4946
mp 4610 4791 4947
intro 4948
mp 4613 4619 4949
intro 4950
mp 4580 1229 4951
intro 4952
gen 4953
mp 4535 4558 4954
intro 4955
dne 4956
intro 4957
intro 4958
intro 4959
gen 4960
gen 4961
gen 4962
gen 4963
mp 814 4518 4964
intro 4965
mp 312 1229 1229
intro 4967
intro 4968
mp 320 1229 4969
intro 4970
dne 4971
mp 312 1229 4972
mp 318 1229 1229
intro 4974
intro 4975
mp 320 1229 4976
intro 4977
dne 4978
+ 362 17
= 4980 4563
imp 4981 89
all 4982
imp 4983 89
= 4758 17
imp 4985 89
all 4986
+ 449 112
+ 3944 127
= 4988 4989
imp 4990 89
all 4991
imp 4992 89
* 8 3904
+ 4994 112
= 4980 4995
spec 4991 8 1229
* 18 3939
+ 4998 127
= 1680 4999
* 5 3904
+ 5001 112
= 1 449
refl 362
law 5004
subst 5003 362 5002 1229 5005
* 17 3939
+ 5007 127
+ 5008 1
= 5009 4999
= 1 112
* 3939 5
= 1 5012
refl 4758
law 5014
subst 5013 4758 17 1229 5015
refl 17
law 5017
subst 5011 17 4758 5016 5018
+ 5008 5012
= 5020 1
* 127 225
* 1 5022
* 5 5022
* 5 225
+ 5025 112
+ 5024 5026
+ 5 5027
+ 1316 5028
+ 5023 5029
+ 1 5030
= 1 4999
= 4999 1
+ 5024 5025
+ 5 5034
+ 1316 5035
+ 5023 5036
+ 1 5037
+ 5038 112
* 225 362
* 5 5040
* 17 5040
* 17 362
+ 5042 5043
+ 17 5044
+ 363 5045
+ 5041 5046
+ 5 5047
+ 5048 127
= 5049 1
+ 5037 112
+ 1 5051
+ 5047 127
+ 5 5053
= 5054 8
= 5053 1
+ 5036 112
+ 5023 5057
+ 5046 127
+ 5041 5059
+ 5041 1
= 5060 5061
= 5059 1
+ 5035 112
+ 1316 5064
+ 5045 127
+ 363 5066
+ 363 1
= 5067 5068
= 5066 1
+ 5034 112
+ 5 5071
+ 5044 127
+ 17 5073
= 5074 25
+ 5044 1
+ 5043 1
+ 5042 5077
= 5076 5078
* 362 449
* 112 5080
+ 5081 5
+ 5082 1
+ 5081 8
= 5083 5084
all 5085
spec 23 5024 1229
spec 5086 5025 5087
spec 5079 112 5088
refl 5072
law 5090
subst 5075 5071 5027 5089 5091
+ 5045 1
+ 17 5076
= 5093 5094
+ 112 8
= 159 5096
all 5097
spec 23 5 1229
spec 5098 5034 5099
spec 5095 112 5100
subst 5070 5072 5028 5092 5101
refl 5065
law 5103
subst 5069 5064 5028 5102 5104
+ 5046 1
+ 363 5093
= 5106 5107
* 17 449
+ 5109 5
+ 5110 1
+ 5109 8
= 5111 5112
all 5113
spec 23 1316 1229
spec 5114 5035 5115
spec 5108 112 5116
subst 5063 5065 5029 5105 5117
refl 5058
law 5119
subst 5062 5057 5029 5118 5120
+ 5047 1
+ 5041 5106
= 5122 5123
* 17 5080
+ 5125 5
+ 5126 1
+ 5125 8
= 5127 5128
all 5129
spec 23 5023 1229
spec 5130 5036 5131
spec 5124 112 5132
subst 5056 5058 5030 5121 5133
refl 5052
law 5135
subst 5055 5051 5030 5134 5136
+ 5048 1
+ 5 5122
= 5138 5139
spec 23 1 1229
spec 22 5037 5141
spec 5140 112 5142
subst 5050 5052 5031 5137 5143
+ 1 127
= 4999 5145
= 4998 1
+ 5022 225
+ 51 5148
* 13 5149
+ 5 17
+ 5040 362
+ 51 5152
* 5151 5153
= 5154 1
+ 5023 1316
+ 1 5156
+ 5157 5035
+ 5041 363
+ 5 5159
+ 5160 5045
= 5161 1
+ 5156 5035
+ 1 5163
+ 5159 5045
+ 5 5165
= 5166 8
+ 5159 1
+ 5041 5068
= 5168 5169
spec 5130 1316 5131
spec 5170 5035 5171
refl 5164
law 5173
subst 5167 5163 5037 5172 5174
+ 5160 1
+ 5 5168
= 5176 5177
spec 22 5156 5141
spec 5178 5035 5179
subst 5162 5164 5038 5175 5180
* 1 5149
* 5 5149
+ 5182 5183
* 5 5153
* 17 5153
+ 5185 5186
= 5187 1
+ 5157 5183
+ 5160 5186
= 5190 5176
= 5186 1
* 5 51
* 5 5148
+ 5193 5194
* 17 51
* 17 5152
+ 5196 5197
= 5198 1
+ 5 5194
+ 17 5197
= 5201 25
+ 5040 1
* 17 5203
+ 5042 70
= 5204 5205
* 112 8
+ 148 576
= 5207 5208
all 5209
spec 74 5 1229
spec 5210 5022 5211
spec 5206 225 5212
refl 5200
law 5214
subst 5202 5194 5034 5213 5215
+ 1 5197
= 5198 5217
refl 5195
law 5219
subst 5218 5193 5 1236 5220
subst 5199 5200 5035 5216 5221
* 17 415
+ 5196 70
= 5223 5224
spec 5210 51 5211
spec 5225 5148 5226
subst 5192 5195 5035 5222 5227
refl 5189
law 5229
subst 5191 5183 5035 5228 5230
+ 1 5186
= 5187 5232
= 5185 1
* 1 5148
+ 52 5235
* 5 5152
+ 5193 5237
= 5238 1
+ 1 5235
+ 5 5237
= 5241 8
* 5 5203
+ 5041 59
= 5243 5244
spec 74 1 1229
spec 73 5022 5246
spec 5245 225 5247
refl 5240
law 5249
subst 5242 5235 5156 5248 5250
+ 1 5237
= 5238 5252
spec 53 1 1229
refl 5236
law 5255
subst 5253 52 1 5254 5256
subst 5239 5240 5157 5251 5257
* 5 415
+ 5193 59
= 5259 5260
spec 73 51 5246
spec 5261 5148 5262
subst 5234 5236 5157 5258 5263
refl 5184
law 5265
subst 5233 5182 5157 5264 5266
subst 5188 5189 5158 5231 5267
* 5151 1
+ 59 70
= 5269 5270
spec 80 1 1229
spec 79 5 5272
spec 5271 5149 5273
subst 5155 5184 5158 5268 5274
subst 5155 5158 5038 5181 5275
* 13 3904
* 5151 3939
= 5278 5269
= 3939 1
+ 5148 51
+ 5152 51
= 5282 1
+ 51 225
+ 5022 5284
+ 5040 415
+ 51 5203
= 5286 5287
+ 5080 8
+ 5080 1
+ 5 5290
= 5289 5291
all 5292
spec 34 5022 1229
spec 5293 51 5294
spec 5288 225 5295
+ 5022 1723
+ 362 51
+ 5040 5298
= 5299 5203
+ 1 362
= 1669 5301
spec 15 225 1229
spec 5302 51 5303
refl 5297
law 5305
subst 5300 1723 5284 5304 5306
+ 5152 1
+ 5040 1669
= 5308 5309
+ 5080 5
+ 5311 1
= 5312 5289
all 5313
spec 23 5022 1229
spec 5314 225 5315
spec 5310 51 5316
subst 5283 5297 5285 5307 5317
subst 5283 5285 5149 5296 5318
s 5148
= 1 5282
+ 5148 0
s 5322
+ 5152 0
s 5324
= 5325 193
add0 5148
law 5327
refl 5323
law 5329
subst 5326 5322 5148 5328 5330
addS 5148 0
law 5332
subst 5283 5323 5320 5331 5333
refl 5281
law 5335
subst 5321 5281 5320 5334 5336
= 3939 193
= 3938 1
* 1709 225
* 5284 362
= 5341 1
+ 225 5022
spec 5302 5022 5303
+ 4661 5022
* 51 362
+ 5346 5040
+ 1 5040
= 5347 5348
spec 56 225 1229
refl 5345
law 5351
subst 5349 4661 225 5350 5352
* 5284 1
* 225 1
+ 55 5355
= 5354 5356
+ 51 5
* 5358 1
+ 55 59
= 5359 5360
all 5361
spec 80 51 1229
spec 5362 127 5363
spec 5357 225 5364
subst 5342 5345 5343 5353 5365
subst 5342 5343 5148 5344 5366
= 3938 1410
= 226 1
= 1 1723
= 1723 1
+ 127 0
s 5372
= 1143 193
add0 127
law 5375
refl 5373
law 5377
subst 5374 5372 127 5376 5378
addS 127 0
law 5380
subst 5371 5373 223 5379 5381
refl 1721
law 5383
subst 5370 1721 223 5382 5384
subst 5369 1721 1709 1726 5385
refl 3903
law 5387
subst 5368 223 1709 5386 5388
subst 5339 5340 5148 5367 5389
refl 3904
law 5391
subst 5338 3903 5148 5390 5392
subst 5280 5320 5281 5337 5393
subst 5280 5281 5149 5319 5394
refl 5277
law 5396
subst 5279 3904 5149 5395 5397
= 4998 3944
spec 4500 1 4501
refl 4994
law 5401
subst 5399 8 13 5400 5402
subst 5147 5277 5150 5398 5403
subst 5147 5150 5038 5276 5404
refl 4995
law 5406
subst 5146 4994 5038 5405 5407
subst 5033 5039 5031 5144 5408
subst 5032 4995 5031 5409 5407
+ 5028 5157
+ 5043 127
+ 5042 5412
+ 17 5413
+ 5414 5160
= 5415 1
+ 1316 5027
+ 5023 5417
+ 1 5418
+ 5 5419
+ 363 5413
+ 5041 5421
+ 5 5422
+ 17 5423
= 5424 1
+ 5 5418
+ 1 5426
+ 17 5422
+ 5 5428
= 5429 8
= 5428 1
+ 5 5417
+ 5023 5432
+ 17 5421
+ 5041 5434
= 5435 5061
+ 17 5068
+ 363 25
= 5437 5438
+ 5 113
= 5096 5440
all 5441
spec 34 5 1229
spec 5442 1316 5443
spec 5439 5027 5444
refl 5433
law 5446
subst 5436 5432 5029 5445 5447
+ 17 5061
+ 5041 25
= 5449 5450
spec 5442 5023 5443
spec 5451 5417 5452
subst 5431 5433 5030 5448 5453
refl 5427
law 5455
subst 5430 5426 5030 5454 5456
spec 5442 1 5443
spec 32 5418 5458
subst 5425 5427 5031 5457 5459
+ 5027 5157
+ 5 5461
+ 5413 5160
+ 17 5463
= 5464 25
= 5463 1
+ 1316 5026
+ 5023 5467
+ 1 5468
+ 5024 5469
+ 363 5412
+ 5041 5471
+ 5 5472
+ 5042 5473
= 5474 1
+ 5024 5468
+ 1 5476
+ 5042 5472
+ 5 5478
= 5479 8
= 5478 1
+ 5024 5467
+ 5023 5482
+ 5042 5471
+ 5041 5484
= 5485 5061
+ 5042 5068
+ 5042 1
+ 363 5488
= 5487 5489
+ 5081 1
+ 5 5491
= 5084 5492
all 5493
spec 34 5024 1229
spec 5494 1316 5495
spec 5490 5026 5496
refl 5483
law 5498
subst 5486 5482 5417 5497 5499
+ 5042 5061
+ 5041 5488
= 5501 5502
spec 5494 5023 5495
spec 5503 5467 5504
subst 5481 5483 5418 5500 5505
refl 5477
law 5507
subst 5480 5476 5418 5506 5508
+ 5042 8
+ 5 5488
= 5510 5511
spec 5494 1 5495
spec 5512 5468 5513
subst 5475 5477 5419 5509 5514
+ 5026 5157
+ 5024 5516
+ 5412 5160
+ 5042 5518
= 5519 5488
= 5518 1
+ 1316 112
+ 5023 5522
+ 1 5523
+ 5025 5524
+ 363 127
+ 5041 5526
+ 5 5527
+ 5043 5528
= 5529 1
+ 5025 5523
+ 1 5531
+ 5043 5527
+ 5 5533
= 5534 8
= 5533 1
+ 5025 5522
+ 5023 5537
+ 5043 5526
+ 5041 5539
= 5540 5061
+ 5043 5068
+ 363 5077
= 5542 5543
* 112 449
+ 5545 8
+ 5545 1
+ 5 5547
= 5546 5548
all 5549
spec 34 5025 1229
spec 5550 1316 5551
spec 5544 112 5552
refl 5538
law 5554
subst 5541 5537 5467 5553 5555
+ 5043 5061
+ 5041 5077
= 5557 5558
spec 5550 5023 5551
spec 5559 5522 5560
subst 5536 5538 5468 5556 5561
refl 5532
law 5563
subst 5535 5531 5468 5562 5564
+ 5043 8
+ 5 5077
= 5566 5567
spec 5550 1 5551
spec 5568 5523 5569
subst 5530 5532 5469 5565 5570
+ 112 5157
+ 5025 5572
+ 127 5160
+ 5043 5574
= 5575 5077
= 5574 1
+ 112 5156
+ 1 5578
+ 127 5159
+ 5 5580
= 5581 8
= 5580 1
+ 112 1316
+ 5023 5584
+ 127 363
+ 5041 5586
= 5587 5061
= 128 5145
spec 15 112 1229
spec 5589 1316 5590
refl 5585
law 5592
subst 5588 5584 5522 5591 5593
+ 127 5061
+ 5041 128
= 5595 5596
+ 225 8
+ 5 1657
= 5598 5599
all 5600
spec 34 112 1229
spec 5601 5023 5602
spec 5597 1316 5603
subst 5583 5585 5523 5594 5604
refl 5579
law 5606
subst 5582 5578 5523 5605 5607
spec 5601 1 5602
spec 1716 5156 5609
subst 5577 5579 5524 5608 5610
refl 5573
law 5612
subst 5576 5572 5524 5611 5613
+ 5412 1
+ 5043 128
= 5615 5616
+ 5545 5
+ 5618 1
= 5619 5546
all 5620
spec 23 5025 1229
spec 5621 112 5622
spec 5617 5157 5623
subst 5521 5573 5525 5614 5624
subst 5521 5525 5469 5571 5625
refl 5517
law 5627
subst 5520 5516 5469 5626 5628
+ 5413 1
+ 5042 5615
= 5630 5631
spec 5086 5026 5087
spec 5632 5157 5633
subst 5466 5517 5470 5629 5634
subst 5466 5470 5419 5515 5635
refl 5462
law 5637
subst 5465 5461 5419 5636 5638
+ 5414 1
+ 17 5630
= 5640 5641
spec 5098 5027 5099
spec 5642 5157 5643
subst 5416 5462 5420 5639 5644
subst 5416 5420 5031 5460 5645
+ 5028 4758
+ 5414 5012
= 5648 5640
= 5012 1
* 5149 1
* 5153 5
= 5652 1
* 5148 1
+ 55 5654
* 5152 5
+ 343 5656
= 5657 1
+ 1 5654
+ 5 5656
= 5660 8
= 5656 1
* 5022 1
+ 5663 5355
* 5040 5
* 362 5
+ 5665 5666
= 5667 1
+ 5023 5355
+ 5041 5666
= 5670 5061
* 362 1
= 5672 1410
spec 66 225 1229
spec 5673 1 5674
refl 5669
law 5676
subst 5671 5355 1316 5675 5677
+ 1 5666
= 5667 5679
= 5665 1
* 127 1316
* 225 363
= 5683 1
* 1582 225
* 5025 1
* 5 5355
= 5686 5687
spec 85 127 1578
spec 5688 225 5689
* 1561 225
* 1593 362
= 5692 1410
= 5355 1316
spec 66 127 1229
spec 5694 1 5695
refl 5691
law 5697
subst 5693 1561 1582 5696 5698
= 1 5692
* 5666 1
* 362 59
= 5701 5702
all 5703
spec 86 127 1229
spec 5704 1 5705
spec 1596 225 5706
subst 5700 5691 5682 5707 5698
subst 5684 5691 5685 5699 5708
subst 5684 5685 5023 5690 5709
* 127 5355
* 225 5666
= 5712 5355
refl 5711
law 5714
subst 5713 5355 1316 5675 5715
* 5040 1
* 225 5672
= 5717 5718
spec 5704 225 5705
spec 5719 1 5720
subst 5681 5711 5682 5716 5721
subst 5681 5682 5023 5710 5722
refl 5664
law 5724
subst 5680 5663 5023 5723 5725
subst 5668 5669 5156 5678 5726
* 5152 1
+ 5717 5672
= 5728 5729
* 5311 1
* 5080 1
+ 5732 59
= 5731 5733
all 5734
spec 80 5022 1229
spec 5735 225 5736
spec 5730 1 5737
subst 5662 5664 5156 5727 5738
refl 5659
law 5740
subst 5661 5654 5156 5739 5741
+ 1 5656
= 5657 5743
spec 56 1 1229
refl 5655
law 5746
subst 5744 55 1 5745 5747
subst 5658 5659 5157 5742 5748
* 5153 1
+ 55 5728
= 5750 5751
spec 5362 5148 5363
spec 5752 1 5753
subst 5653 5655 5157 5749 5754
= 5012 64
subst 5756 3904 5149 5395 5015
subst 5650 5651 5157 5755 5757
refl 5647
law 5759
subst 5649 4758 5157 5758 5760
+ 1 5012
= 5020 5762
= 5008 1
= 5008 5145
= 5007 1
= 5007 70
refl 5001
law 5768
subst 5767 3904 5149 5395 5769
subst 5766 5183 5035 5228 5770
refl 5002
law 5772
subst 5765 5001 5035 5771 5773
subst 5764 5064 5028 5102 5774
+ 5002 4758
refl 5776
law 5777
subst 5763 5002 5028 5775 5778
subst 5021 5647 5411 5761 5779
subst 5021 5411 5031 5646 5780
subst 5021 5031 4995 5410 5781
subst 5010 4758 17 5019 5782
subst 5000 5002 362 5006 5783
mp 4996 4997 5784
intro 5785
mp 4993 1229 5786
intro 5787
gen 5788
mp 4987 1229 5789
intro 5790
dne 5791
mp 4984 1229 5792
intro 5793
gen 5794
mp 317 4979 5795
intro 5796
dne 5797
mp 743 4973 5798
intro 5799
intro 5800
intro 5801
gen 5802
gen 5803
gen 5804
gen 5805
gen 5806
mp 753 4966 5807
intro 5808
+ 1139 17
* 853 5810
+ 112 5811
= 5812 1
* 5 112
* 1 5814
* 17 112
* 1 5816
* 112 112
* 17 5818
* 1 5819
+ 17 5816
+ 5 5821
+ 5820 5822
+ 5817 5823
+ 5815 5824
+ 64 5825
* 5 5810
+ 5827 112
* 5828 223
+ 5829 17
= 1 5830
= 5830 1
+ 5820 5821
+ 5817 5833
+ 5815 5834
+ 64 5835
+ 5836 5
* 5 17
* 5 2126
* 112 127
* 5 5840
* 127 127
* 112 5842
* 5 5843
+ 112 5840
+ 5844 5845
+ 5841 5846
+ 5839 5847
+ 5838 5848
+ 5849 17
= 5850 1
+ 5835 5
+ 64 5852
+ 5848 17
+ 5838 5854
+ 5838 1
= 5855 5856
= 5854 1
+ 5834 5
+ 5815 5859
+ 5847 17
+ 5839 5861
+ 5839 1
= 5862 5863
= 5861 1
+ 5833 5
+ 5817 5866
+ 5846 17
+ 5841 5868
+ 5841 1
= 5869 5870
= 5868 1
+ 5821 5
+ 5820 5873
+ 5845 17
+ 5844 5875
+ 5844 1
= 5876 5877
= 5875 1
+ 5 5816
+ 17 5880
+ 112 25
+ 17 113
= 5882 5883
spec 1717 5 1718
spec 5884 5816 5885
+ 5816 5
+ 17 5887
+ 5840 17
+ 112 5889
= 5890 113
+ 5840 1
+ 1 5840
= 5892 5893
spec 15 5816 1229
spec 5894 5 5895
refl 5888
law 5897
subst 5891 5887 5880 5896 5898
+ 5845 1
+ 112 5892
= 5900 5901
spec 1736 5816 1737
spec 5902 5 5903
subst 5879 5888 5881 5899 5904
subst 5879 5881 5822 5886 5905
refl 5874
law 5907
subst 5878 5873 5822 5906 5908
+ 5846 1
+ 5844 5900
= 5910 5911
* 225 225
* 127 5913
* 17 5914
+ 5915 5
+ 5916 1
+ 5915 8
= 5917 5918
all 5919
spec 23 5820 1229
spec 5920 5821 5921
spec 5912 5 5922
subst 5872 5874 5823 5909 5923
refl 5867
law 5925
subst 5871 5866 5823 5924 5926
+ 5847 1
+ 5841 5910
= 5928 5929
* 17 5022
+ 5931 5
+ 5932 1
+ 5931 8
= 5933 5934
all 5935
spec 23 5817 1229
spec 5936 5833 5937
spec 5930 5 5938
subst 5865 5867 5824 5927 5939
refl 5860
law 5941
subst 5864 5859 5824 5940 5942
+ 5848 1
+ 5839 5928
= 5944 5945
* 17 959
+ 5947 5
+ 5948 1
+ 5947 8
= 5949 5950
all 5951
spec 23 5815 1229
spec 5952 5834 5953
spec 5946 5 5954
subst 5858 5860 5825 5943 5955
refl 5853
law 5957
subst 5857 5852 5825 5956 5958
+ 5849 1
+ 5838 5944
= 5960 5961
+ 5887 1
+ 5816 8
= 5963 5964
all 5965
spec 23 64 1229
spec 5966 5835 5967
spec 5962 5 5968
subst 5851 5853 5826 5959 5969
= 5830 42
= 5829 1
+ 5817 17
+ 64 5973
* 5974 1651
+ 5841 112
+ 5838 5976
* 5977 1709
= 5978 1
+ 64 5815
+ 5980 5834
+ 5838 5839
+ 5982 1
+ 5838 5863
= 5983 5984
spec 5966 5815 5967
spec 5985 5834 5986
* 64 1651
* 5973 1651
+ 5988 5989
* 5838 1709
* 5976 1709
+ 5991 5992
= 5993 1
+ 5980 5989
+ 5982 5992
= 5996 5983
= 5992 1
+ 5817 5820
+ 5999 5821
+ 5841 5844
+ 6001 1
+ 5841 5877
= 6002 6003
spec 5936 5820 5937
spec 6004 5821 6005
* 5817 1651
* 17 1651
+ 6007 6008
* 5841 1709
* 112 1709
+ 6010 6011
= 6012 1
+ 5999 6008
+ 6001 6011
= 6015 6002
= 6011 1
+ 5196 5816
* 112 51
+ 6019 5840
= 6020 5893
spec 53 17 1229
refl 6018
law 6023
subst 6021 5196 17 6022 6024
* 112 415
+ 6019 576
= 6026 6027
* 127 8
+ 1556 1561
= 6029 6030
all 6031
spec 74 17 1229
spec 6032 51 6033
spec 6028 112 6034
subst 6017 6018 5821 6025 6035
refl 6014
law 6037
subst 6016 6008 5821 6036 6038
+ 1 6011
= 6012 6040
= 6010 1
* 5817 51
* 5817 112
+ 6043 6044
* 5841 51
* 5841 127
+ 6046 6047
= 6048 1
+ 5817 6044
+ 5841 6047
= 6051 5870
= 6047 1
* 5816 112
* 1 6054
* 5840 127
* 5 6056
= 6057 59
* 5840 1
* 112 1561
= 6059 6060
all 1592
spec 86 17 1229
spec 6062 112 6063
spec 6061 112 6064
refl 6055
law 6066
subst 6058 6054 5819 6065 6067
* 5841 1
* 5 6059
= 6069 6070
spec 85 5816 1578
spec 6071 112 6072
subst 6053 6055 5820 6068 6073
refl 6050
law 6075
subst 6052 6044 5820 6074 6076
+ 1 6047
= 6048 6078
spec 53 5817 1229
refl 6045
law 6081
subst 6079 6043 5817 6080 6082
subst 6049 6050 5999 6077 6083
* 5841 415
+ 6046 6069
= 6085 6086
* 5931 8
* 5931 5
* 5931 1
+ 6089 6090
= 6088 6091
all 6092
spec 74 5817 1229
spec 6093 51 6094
spec 6087 112 6095
subst 6042 6045 5999 6084 6096
refl 6009
law 6098
subst 6041 6007 5999 6097 6099
subst 6013 6014 6000 6039 6100
* 5976 1
+ 6069 576
= 6102 6103
* 5932 1
+ 6090 59
= 6105 6106
all 6107
spec 80 5817 1229
spec 6108 17 6109
spec 6104 1651 6110
subst 5998 6009 6000 6101 6111
subst 5998 6000 5834 6006 6112
refl 5995
law 6114
subst 5997 5989 5834 6113 6115
+ 1 5992
= 5993 6117
= 5991 1
* 64 51
* 64 112
+ 6120 6121
* 5838 51
* 5838 127
+ 6123 6124
= 6125 1
+ 64 6121
+ 5838 6124
= 6128 5856
* 5838 1
* 5 70
= 6130 6131
spec 85 5 1578
spec 6132 112 6133
refl 6127
law 6135
subst 6129 6121 5815 6134 6136
+ 1 6124
= 6125 6138
spec 53 64 1229
refl 6122
law 6141
subst 6139 6120 64 6140 6142
subst 6126 6127 5980 6137 6143
* 5838 415
+ 6123 6130
= 6145 6146
* 5816 8
* 5816 5
* 5816 1
+ 6149 6150
= 6148 6151
all 6152
spec 74 64 1229
spec 6153 51 6154
spec 6147 112 6155
subst 6119 6122 5980 6144 6156
refl 5990
law 6158
subst 6118 5988 5980 6157 6159
subst 5994 5995 5981 6116 6160
* 5977 1
+ 6130 6102
= 6162 6163
* 5887 1
+ 6150 59
= 6165 6166
all 6167
spec 80 64 1229
spec 6168 5973 6169
spec 6164 1651 6170
subst 5979 5990 5981 6161 6171
subst 5979 5981 5836 5987 6172
* 5974 246
* 5977 223
= 6175 6162
= 223 1
spec 5589 51 5590
= 1 1721
= 1721 1
= 5373 193
add0 112
law 6182
refl 1688
law 6184
subst 6181 1273 112 6183 6185
addS 112 0
law 6187
subst 6180 1688 246 6186 6188
refl 1684
law 6190
subst 6179 1684 246 6189 6191
subst 6177 1684 1651 6178 6192
refl 6174
law 6194
subst 6176 246 1651 6193 6195
* 1 223
= 5829 6197
= 5828 1
+ 64 5817
+ 6200 17
+ 5838 5841
+ 6202 1
+ 5838 5870
= 6203 6204
spec 5966 5817 5967
spec 6205 17 6206
= 5828 1680
= 5827 1
* 1 5880
* 5 25
+ 5838 59
= 6211 6212
spec 73 5 5246
spec 6213 5816 6214
= 5827 59
= 5810 1
= 5810 42
spec 1583 17 1584
refl 722
law 6220
subst 6218 632 5816 6219 6221
subst 6217 5887 5880 5896 6222
refl 725
law 6224
subst 6216 722 5880 6223 6225
subst 6209 6210 6200 6215 6226
refl 726
law 6228
subst 6208 725 6200 6227 6229
subst 6199 6201 5974 6207 6230
refl 727
law 6232
subst 6198 726 5974 6231 6233
subst 5972 6174 5975 6196 6234
subst 5972 5975 5836 6173 6235
refl 728
law 6237
subst 5971 727 5836 6236 6238
subst 5832 5837 5826 5970 6239
subst 5831 728 5826 6240 6238
+ 5820 5880
+ 5817 6242
+ 5815 6243
+ 64 6244
+ 17 6245
+ 17 5840
+ 5844 6247
+ 5841 6248
+ 5839 6249
+ 5838 6250
+ 112 6251
= 6252 1
+ 17 6244
+ 64 6254
+ 112 6250
+ 5838 6256
= 6257 5856
= 6256 1
+ 17 6243
+ 5815 6260
+ 112 6249
+ 5839 6262
= 6263 5863
= 6262 1
+ 17 6242
+ 5817 6266
+ 112 6248
+ 5841 6268
= 6269 5870
= 6268 1
+ 5820 5881
+ 112 6247
+ 5844 6273
= 6274 5877
refl 6272
law 6276
subst 6275 5881 5822 5886 6277
+ 112 5877
+ 5844 113
= 6279 6280
spec 1717 5820 1718
spec 6281 5880 6282
subst 6271 6272 5823 6278 6283
refl 6267
law 6285
subst 6270 6266 5823 6284 6286
+ 112 5870
+ 5841 113
= 6288 6289
spec 1717 5817 1718
spec 6290 6242 6291
subst 6265 6267 5824 6287 6292
refl 6261
law 6294
subst 6264 6260 5824 6293 6295
+ 112 5863
+ 5839 113
= 6297 6298
spec 1717 5815 1718
spec 6299 6243 6300
subst 6259 6261 5825 6296 6301
refl 6255
law 6303
subst 6258 6254 5825 6302 6304
+ 112 5856
+ 5838 113
= 6306 6307
spec 1717 64 1718
spec 6308 6244 6309
subst 6253 6255 5826 6305 6310
= 5812 113
= 5811 1
+ 1 548
+ 51 6314
* 6315 5880
+ 5 1574
+ 51 6317
* 6318 6247
= 6319 1
+ 5815 5999
+ 64 6321
+ 5880 6322
+ 5839 6001
+ 5838 6324
+ 6247 6325
= 6326 1
+ 5820 5816
+ 5817 6328
+ 5815 6329
+ 64 6330
+ 5 6331
+ 5844 5840
+ 5841 6333
+ 5839 6334
+ 5838 6335
+ 17 6336
= 6337 1
+ 5 6330
+ 64 6339
+ 17 6335
+ 5838 6341
= 6342 5856
= 6341 1
+ 5 6329
+ 5815 6345
+ 17 6334
+ 5839 6347
= 6348 5863
= 6347 1
+ 5 6328
+ 5817 6351
+ 17 6333
+ 5841 6353
= 6354 5870
+ 17 5877
+ 5844 25
= 6356 6357
spec 5442 5820 5443
spec 6358 5816 6359
refl 6352
law 6361
subst 6355 6351 6242 6360 6362
+ 17 5870
+ 5841 25
= 6364 6365
spec 5442 5817 5443
spec 6366 6328 6367
subst 6350 6352 6243 6363 6368
refl 6346
law 6370
subst 6349 6345 6243 6369 6371
+ 17 5863
+ 5839 25
= 6373 6374
spec 5442 5815 5443
spec 6375 6329 6376
subst 6344 6346 6244 6372 6377
refl 6340
law 6379
subst 6343 6339 6244 6378 6380
+ 17 5856
+ 5838 25
= 6382 6383
spec 5442 64 5443
spec 6384 6330 6385
subst 6338 6340 6245 6381 6386
+ 5816 6322
+ 5 6388
+ 5840 6325
+ 17 6390
= 6391 25
= 6390 1
+ 5816 6321
+ 64 6394
+ 5840 6324
+ 5838 6396
= 6397 5856
= 6396 1
+ 5816 5999
+ 5815 6400
+ 5840 6001
+ 5839 6402
= 6403 5863
= 6402 1
+ 5816 5820
+ 5817 6406
+ 5840 5844
+ 5841 6408
= 6409 5870
spec 5894 5820 5895
refl 6407
law 6412
subst 6410 6406 6328 6411 6413
+ 5840 5870
+ 5841 5892
= 6415 6416
+ 5022 8
+ 5022 1
+ 5 6419
= 6418 6420
all 6421
spec 34 5816 1229
spec 6422 5817 6423
spec 6417 5820 6424
subst 6405 6407 6329 6414 6425
refl 6401
law 6427
subst 6404 6400 6329 6426 6428
+ 5840 5863
+ 5839 5892
= 6430 6431
spec 6422 5815 6423
spec 6432 5999 6433
subst 6399 6401 6330 6429 6434
refl 6395
law 6436
subst 6398 6394 6330 6435 6437
+ 5840 5856
+ 5838 5892
= 6439 6440
spec 6422 64 6423
spec 6441 6321 6442
subst 6393 6395 6331 6438 6443
refl 6389
law 6445
subst 6392 6388 6331 6444 6446
+ 6247 1
+ 17 5892
= 6448 6449
spec 5098 5816 5099
spec 6450 6322 6451
subst 6327 6389 6332 6447 6452
subst 6327 6332 6245 6387 6453
* 51 5880
* 6314 5880
+ 6455 6456
* 51 6247
* 6317 6247
+ 6458 6459
= 6460 1
+ 5880 6456
+ 6247 6459
= 6463 6448
= 6459 1
+ 5815 5820
+ 6200 6466
+ 5839 5844
+ 6202 6468
= 6469 1
+ 5817 6466
+ 64 6471
+ 5841 6468
+ 5838 6473
= 6474 5856
+ 5841 5863
+ 5839 5870
= 6476 6477
+ 5931 1
+ 5 6479
= 5934 6480
all 6481
spec 34 5817 1229
spec 6482 5815 6483
spec 6478 5820 6484
refl 6472
law 6486
subst 6475 6471 6321 6485 6487
spec 6205 6466 6206
subst 6470 6472 6322 6488 6489
* 548 5880
+ 6210 6491
* 5 6247
* 1574 6247
+ 6493 6494
= 6495 1
+ 6200 6491
+ 6202 6494
= 6498 6203
= 6494 1
* 548 5
* 548 5816
+ 6501 6502
* 1574 17
* 1574 5840
+ 6504 6505
= 6506 1
+ 5815 6502
+ 5839 6505
= 6509 5863
= 6505 1
* 112 5816
* 1 6512
* 127 5840
* 5 6514
= 6515 59
= 6514 1
* 632 112
* 1139 127
= 6519 1582
refl 6518
law 6521
subst 6520 632 5816 6219 6522
= 1 6519
* 1139 1
* 127 576
= 6525 6526
spec 1597 17 1598
spec 6527 112 6528
subst 6524 6518 6512 6529 6522
subst 6517 6518 6054 6523 6530
subst 6517 6054 5819 6065 6531
refl 6513
law 6533
subst 6516 6512 5819 6532 6534
spec 1577 5816 1579
subst 6511 6513 5820 6535 6536
refl 6508
law 6538
subst 6510 6502 5820 6537 6539
+ 1 6505
= 6506 6541
= 6504 1
* 1 148
* 5 146
= 6545 59
spec 1583 5 1584
refl 6544
law 6548
subst 6546 148 5814 6547 6549
spec 1577 5 1579
subst 6543 6544 5815 6550 6551
refl 6503
law 6553
subst 6542 6501 5815 6552 6554
subst 6507 6508 6466 6540 6555
* 1574 25
+ 6504 1575
= 6557 6558
* 17 225
* 6560 8
* 6560 5
* 6560 1
+ 6562 6563
= 6561 6564
all 6565
spec 74 548 1229
spec 6566 5 6567
spec 6559 5816 6568
subst 6500 6503 6466 6556 6569
refl 6497
law 6571
subst 6499 6491 6466 6570 6572
+ 1 6494
= 6495 6574
refl 6492
law 6576
subst 6575 6210 6200 6215 6577
subst 6496 6497 6467 6573 6578
* 6317 1
+ 59 1575
= 6580 6581
spec 79 548 5272
spec 6582 5880 6583
subst 6465 6492 6467 6579 6584
subst 6465 6467 6322 6490 6585
refl 6462
law 6587
subst 6464 6456 6322 6586 6588
+ 1 6459
= 6460 6590
= 6458 1
* 51 5816
+ 343 6593
* 51 5840
+ 2303 6595
= 6596 1
+ 5 6593
+ 17 6595
= 6599 25
spec 56 5816 1229
refl 6598
law 6602
subst 6600 6593 5816 6601 6603
+ 1 6595
= 6596 6605
spec 56 5 1229
refl 6594
law 6608
subst 6606 343 5 6607 6609
subst 6597 6598 5880 6604 6610
* 51 25
+ 2303 55
= 6612 6613
* 51 8
+ 343 55
= 6615 6616
all 6617
spec 74 51 1229
spec 6618 5 6619
spec 6614 5816 6620
subst 6592 6594 5880 6611 6621
refl 6457
law 6623
subst 6591 6455 5880 6622 6624
subst 6461 6462 6323 6589 6625
* 6318 1
+ 55 6580
= 6627 6628
spec 5362 6314 5363
spec 6629 5880 6630
subst 6320 6457 6323 6626 6631
subst 6320 6323 6245 6454 6632
* 6315 722
* 6318 5810
= 6635 6627
refl 6634
law 6637
subst 6636 722 5880 6223 6638
* 1 5810
= 5811 6640
= 853 1
+ 6314 51
+ 6317 51
= 6644 1
+ 51 548
+ 1 6646
+ 5 415
+ 51 8
= 6648 6649
spec 34 1 1229
spec 33 51 6651
spec 6650 548 6652
+ 548 51
+ 1 6654
+ 1574 51
+ 5 6656
= 6657 8
+ 1574 1
+ 1 1574
= 6659 6660
spec 15 548 1229
spec 6661 51 6662
refl 6655
law 6664
subst 6658 6654 6646 6663 6665
+ 6317 1
+ 5 6659
= 6667 6668
spec 22 548 5141
spec 6669 51 6670
subst 6645 6655 6647 6666 6671
subst 6645 6647 6315 6653 6672
s 6314
= 1 6644
+ 6314 0
s 6676
+ 6317 0
s 6678
= 6679 193
add0 6314
law 6681
refl 6677
law 6683
subst 6680 6676 6314 6682 6684
addS 6314 0
law 6686
subst 6645 6677 6674 6685 6687
refl 6643
law 6689
subst 6675 6643 6674 6688 6690
= 853 193
= 231 1
* 1651 1
* 1709 5
= 6695 1
+ 55 576
+ 343 1556
= 6698 1
+ 1 576
+ 5 1556
= 6701 8
refl 6700
law 6703
subst 6702 576 548 1585 6704
+ 1 1556
= 6698 6706
refl 6697
law 6708
subst 6707 55 1 5745 6709
subst 6699 6700 6314 6705 6710
* 1709 1
+ 55 1561
= 6712 6713
spec 5362 112 5363
spec 6714 1 6715
subst 6696 6697 6314 6711 6716
= 231 64
refl 251
law 6719
subst 6718 246 1651 6193 6720
subst 6693 6694 6314 6717 6721
refl 721
law 6723
subst 6692 251 6314 6722 6724
subst 6642 6674 6643 6691 6725
subst 6642 6643 6315 6673 6726
refl 723
law 6728
subst 6641 721 6315 6727 6729
subst 6313 6634 6316 6639 6730
subst 6313 6316 6245 6633 6731
refl 724
law 6733
subst 6312 723 6245 6732 6734
subst 5813 6246 5826 6311 6735
subst 5813 5826 728 6241 6736
gen 6737
gen 6738
gen 6739
gen 6740
mp 733 5809 6741
intro 6742
imp 702 4531
all 6744
imp 6745 89
all 6746
imp 6747 89
imp 204 6748
all 6749
spec 6749 1 1229
spec 92 1 1229
mp 92 6751 6752
intro 6753
imp 263 4531
all 6755
imp 6756 89
all 6757
imp 6758 89
imp 219 6759
imp 6749 6760
all 6761
= 7 0
imp 6763 89
all 6764
imp 6765 89
imp 6766 711
all 6767
imp 6768 89
all 6769
imp 6770 89
imp 97 6771
ind 6749
* 6 112
s 6774
* 6775 1
* 279 0
s 6777
= 6776 6778
imp 6779 89
all 6780
imp 6781 89
imp 6766 6782
all 6783
spec 6769 0 1229
spec 181 1 1229
imp 97 186
imp 361 6787
= 386 17
imp 6789 89
all 6790
imp 6791 89
imp 108 2395
imp 6792 6793
all 6794
spec 125 193 1229
spec 6795 0 6796
spec 6788 1 6797
mp 6766 6798 1229
spec 97 1 1229
mp 97 6799 6800
mp 180 6786 6801
intro 6802
dne 6803
intro 6804
gen 6805
mp 6784 6785 6806
intro 6807
intro 6808
mp 6772 6773 6809
spec 4463 5 4464
mp 102 6811 4466
mp 219 6812 1229
mp 204 1229 6813
= 7 223
imp 6815 89
all 6816
imp 6817 89
* 3939 17
s 6819
= 4541 6820
imp 6821 89
all 6822
imp 6823 89
imp 6818 6824
all 6825
imp 6826 89
all 6827
imp 6828 89
* 663 5
= 6830 4759
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
all 6835
= 113 112
imp 6837 89
all 6838
imp 6839 89
* 777 5
= 6841 4771
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 4522 6848
imp 4697 6849
imp 3937 6850
imp 3930 6851
imp 3460 3987
imp 567 6853
all 6854
* 872 5
s 4797
= 6856 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 219 6864
imp 4068 6865
imp 6855 6866
imp 3983 6867
all 6868
= 415 449
imp 6870 89
all 6871
imp 6872 89
= 59 501
imp 6874 89
all 6875
imp 6876 89
imp 647 6877
imp 567 6878
all 6879
* 904 5
* 3135 1
s 6882
= 6881 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 219 6890
imp 658 6891
imp 6880 6892
imp 6873 6893
all 6894
all 6895
spec 679 112 1229
spec 6896 17 6897
spec 6869 17 6898
spec 6852 5 6899
mp 643 6900 1229
mp 654 6901 1229
spec 92 17 1229
mp 6840 6902 6903
mp 926 6904 1229
= 7 226
imp 6906 89
all 6907
imp 6908 89
* 4902 17
s 6910
= 4934 6911
imp 6912 89
all 6913
imp 6914 89
imp 6909 6915
all 6916
imp 6917 89
all 6918
imp 6919 89
= 7 444
imp 6921 89
all 6922
imp 6923 89
* 4212 1
* 4243 17
s 6926
= 6925 6927
imp 6928 89
all 6929
imp 6930 89
imp 6924 6931
all 6932
imp 6933 89
all 6934
imp 6935 89
* 127 6911
+ 6937 17
* 4902 6938
s 6939
= 4934 6940
imp 6941 89
all 6942
imp 6943 89
imp 6909 6944
all 6945
* 17 4759
+ 6947 1
spec 6934 6948 1229
* 904 1
= 6950 5
imp 6951 89
all 6952
imp 6953 89
s 5012
* 4595 6955
* 112 6955
+ 6957 5
* 3939 6958
s 6959
= 1 6940
* 4902 1
s 6962
* 127 6963
+ 6964 1
* 4902 6965
s 6966
* 4904 6963
= 6967 6968
* 4243 1
s 6970
* 5 6971
+ 6972 1
* 4243 6973
s 6974
* 4243 5
s 6976
* 6977 6971
= 6975 6978
all 6979
spec 690 3939 1229
spec 6980 112 6981
spec 6969 5 6982
refl 6960
law 6984
subst 6961 6960 6956 6983 6985
= 1 127
imp 6987 89
* 4904 6911
= 4934 6989
imp 6990 89
all 6991
imp 6992 89
* 4243 225
s 6994
= 6950 6995
imp 6996 89
all 6997
imp 6998 89
* 6995 5
= 6950 7000
imp 7001 89
all 7002
imp 7003 89
imp 6999 7004
= 4854 17
imp 7006 89
all 7007
imp 7008 89
= 4854 69
imp 7010 89
all 7011
imp 7012 89
imp 7009 7013
all 7014
* 193 362
s 7016
spec 587 7017 1229
spec 7015 4595 7018
spec 7005 6955 7019
= 7 225
imp 7021 89
all 7022
imp 7023 89
= 6925 6995
imp 7025 89
all 7026
imp 7027 89
imp 4931 7028
spec 7029 1 1229
spec 210 1 1229
spec 209 127 7031
spec 590 1 1229
spec 589 127 7033
mp 6909 7034 1229
mp 3298 7032 7035
mp 6988 7036 1229
mp 7024 7030 7037
mp 4938 7020 7038
mp 6993 1229 7039
intro 7040
* 4243 112
s 7042
* 6995 7043
= 6925 7044
imp 7045 89
all 7046
imp 7047 89
subst 1213 1 127 1229 1234
* 444 501
s 7050
* 7051 1
= 7052 5
imp 7053 89
all 7054
imp 7055 89
* 6955 4595
= 1 6989
* 4904 1
* 1 4904
= 7059 7060
spec 66 4595 1229
spec 7061 6955 7062
refl 6956
law 7064
subst 7058 6956 7057 7063 7065
* 3105 1
= 7067 6911
imp 7068 89
all 7069
imp 7070 89
= 7052 7043
imp 7072 89
all 7073
imp 7074 89
* 7043 5
= 7052 7076
imp 7077 89
all 7078
imp 7079 89
imp 7075 7080
* 1323 909
s 7082
* 7083 1
= 7084 17
imp 7085 89
all 7086
imp 7087 89
= 7084 69
imp 7089 89
all 7090
imp 7091 89
imp 7088 7092
all 7093
spec 587 3076 1229
spec 7094 6955 7095
spec 7081 4595 7096
* 3076 17
= 7098 6955
spec 7069 17 1229
mp 7099 7100 1229
intro 7101
mp 7071 7097 7102
subst 7056 7057 6956 7066 7103
subst 7048 127 1 7049 7104
mp 6993 1229 7105
intro 7106
mp 6988 7041 7107
intro 7108
dne 7109
subst 6954 6956 6960 6986 7110
intro 7111
gen 7112
mp 6946 6949 7113
intro 7114
mp 6936 1229 7115
intro 7116
gen 7117
mp 6833 1229 7118
intro 7119
dne 7120
mp 6920 1229 7121
intro 7122
gen 7123
mp 6836 6905 7124
intro 7125
dne 7126
mp 6829 1229 7127
intro 7128
gen 7129
mp 6747 6814 7130
intro 7131
dne 7132
intro 7133
intro 7134
gen 7135
mp 6762 6810 7136
mp 6750 6754 7137
intro 7138
intro 7139
gen 7140
gen 7141
mp 720 6743 7142
intro 7143
s 148
* 17 7145
+ 7146 5
* 112 7147
s 7148
= 7149 1
* 17 17
* 5 7151
* 1 7152
* 1 17
+ 7154 5838
+ 7153 7155
+ 51 7156
s 632
* 7158 7145
= 1 7159
= 7159 1
+ 51 5838
+ 51 7154
* 7162 7163
+ 51 5816
+ 51 5814
* 7165 7166
= 7167 1
+ 7153 5838
+ 7163 7169
* 5 5819
+ 7171 5816
+ 7166 7172
= 7173 1
+ 7154 7169
+ 51 7175
+ 5814 7172
+ 51 7177
= 7178 415
+ 7171 1
+ 5814 7180
+ 5814 1
+ 7171 7182
= 7181 7183
+ 2126 8
+ 2126 1
+ 5 7186
= 7185 7187
all 7188
spec 34 7154 1229
spec 7189 7153 7190
spec 7184 5838 7191
refl 7176
law 7193
subst 7179 7175 7156 7192 7194
+ 7166 1
+ 51 7182
= 7196 7197
+ 5358 1
= 7199 6649
all 7200
spec 23 51 1229
spec 7201 7154 7202
spec 7198 7169 7203
subst 7174 7176 7157 7195 7204
* 51 7163
* 5838 7163
+ 7206 7207
* 51 7166
* 5816 7166
+ 7209 7210
= 7211 1
+ 7163 7207
+ 7166 7210
= 7214 7196
= 7210 1
+ 5838 7153
+ 5816 1
+ 1 5816
= 7218 7219
spec 15 5838 1229
spec 7220 7153 7221
* 5838 7154
+ 6123 7223
* 5816 51
* 5816 5814
+ 7225 7226
= 7227 1
+ 5838 7223
+ 5816 7226
= 7230 7218
= 7226 1
* 1 7151
* 5 7233
* 5 5818
* 17 7235
= 7236 1
* 64 7151
spec 6132 7151 6133
* 59 7151
* 69 5818
* 1 5818
= 7241 7242
= 70 7154
spec 66 5 1229
spec 7244 1 7245
refl 7240
law 7247
subst 7243 59 64 7246 7248
= 1 7241
* 148 1
* 112 59
= 7251 7252
all 7253
spec 86 5 1229
spec 7254 1 7255
spec 84 7151 7256
subst 7250 7240 7234 7257 7248
subst 7237 7240 7238 7249 7258
subst 7237 7238 7153 7239 7259
* 17 7154
* 5 7261
* 112 5814
* 17 7263
= 7264 70
= 7263 1
* 7154 17
* 5814 1
* 5 576
= 7268 7269
spec 85 17 1578
spec 7270 17 7271
* 70 17
* 148 112
= 7274 548
= 576 548
spec 66 17 1229
spec 7276 1 7277
refl 7273
law 7279
subst 7275 70 7154 7278 7280
= 1 7274
spec 6062 1 6063
spec 7253 17 7283
subst 7282 7273 7261 7284 7280
subst 7266 7273 7267 7281 7285
subst 7266 7267 7233 7272 7286
refl 7262
law 7288
subst 7265 7261 7233 7287 7289
* 17 576
= 6150 7291
spec 7254 17 7255
spec 7292 7154 7293
subst 7232 7262 7234 7290 7294
subst 7232 7234 7153 7260 7295
refl 7229
law 7297
subst 7231 7223 7153 7296 7298
+ 1 7226
= 7227 7300
spec 53 5838 1229
refl 7224
law 7303
subst 7301 6123 5838 7302 7304
subst 7228 7229 7217 7299 7305
* 5816 415
+ 7225 6150
= 7307 7308
* 5840 8
* 5840 5
+ 7311 6059
= 7310 7312
all 7313
spec 74 5838 1229
spec 7314 51 7315
spec 7309 7154 7316
subst 7216 7224 7217 7306 7317
subst 7216 7217 7169 7222 7318
refl 7213
law 7320
subst 7215 7207 7169 7319 7321
+ 1 7210
= 7211 7323
= 7209 1
* 51 51
* 51 7154
+ 7326 7327
* 51 5814
+ 7326 7329
= 7330 1
+ 51 7327
+ 51 7329
= 7333 415
spec 56 7154 1229
refl 7332
law 7336
subst 7334 7327 7154 7335 7337
+ 1 7329
= 7330 7339
spec 56 51 1229
refl 7328
law 7342
subst 7340 7326 51 7341 7343
subst 7331 7332 7163 7338 7344
* 51 415
+ 7326 55
= 7346 7347
spec 6618 51 6619
spec 7348 7154 7349
subst 7325 7328 7163 7345 7350
refl 7208
law 7352
subst 7324 7206 7163 7351 7353
subst 7212 7213 7170 7322 7354
* 7165 1
+ 55 6150
= 7356 7357
spec 5362 5838 5363
spec 7358 7163 7359
subst 7168 7208 7170 7355 7360
subst 7168 7170 7157 7205 7361
* 7162 681
* 7165 7145
= 7364 7356
= 7145 1
+ 7154 51
+ 1 5814
= 7182 7368
spec 15 7154 1229
spec 7369 51 7370
s 7154
+ 5814 51
= 1 7373
= 7373 1
+ 7154 0
s 7376
+ 5814 0
s 7378
= 7379 193
add0 7154
law 7381
refl 7377
law 7383
subst 7380 7376 7154 7382 7384
addS 7154 0
law 7386
subst 7375 7377 7372 7385 7387
refl 7367
law 7389
subst 7374 7367 7372 7388 7390
= 7145 193
refl 681
law 7393
subst 7392 70 7154 7278 7394
subst 7366 7372 7367 7391 7395
subst 7366 7367 7163 7371 7396
refl 7363
law 7398
subst 7365 681 7163 7397 7399
* 1 7145
= 7159 7401
= 7158 1
+ 5838 51
spec 7220 51 7221
s 5838
+ 5816 51
= 1 7407
= 7407 1
+ 5838 0
s 7410
+ 5816 0
s 7412
= 7413 193
add0 5838
law 7415
refl 7411
law 7417
subst 7414 7410 5838 7416 7418
addS 5838 0
law 7420
subst 7409 7411 7406 7419 7421
refl 7404
law 7423
subst 7408 7404 7406 7422 7424
= 7158 193
spec 7276 5 7277
refl 686
law 7428
subst 7426 69 5838 7427 7429
subst 7403 7406 7404 7425 7430
subst 7403 7404 7162 7405 7431
refl 687
law 7433
subst 7402 686 7162 7432 7434
subst 7161 7363 7164 7400 7435
subst 7161 7164 7157 7362 7436
subst 7160 687 7157 7437 7434
+ 7156 51
+ 5814 5816
+ 7171 7440
+ 7441 51
= 7442 1
+ 51 7155
+ 7153 7444
+ 7171 415
+ 51 7180
= 7446 7447
* 17 5843
+ 7449 8
+ 7449 1
+ 5 7451
= 7450 7452
all 7453
spec 34 7153 1229
spec 7454 51 7455
spec 7448 7155 7456
+ 7155 51
+ 7153 7458
+ 7440 51
+ 7171 7460
= 7461 7180
= 7460 1
+ 7154 7162
+ 5814 415
= 7465 7197
spec 7189 51 7190
spec 7466 5838 7467
+ 7154 7404
+ 5814 7407
= 7470 7182
refl 7469
law 7472
subst 7471 7404 7162 7405 7473
+ 7440 1
+ 5814 7218
= 7475 7476
+ 2126 5
+ 7478 1
= 7479 7185
all 7480
spec 23 7154 1229
spec 7481 5838 7482
spec 7477 51 7483
subst 7463 7469 7464 7474 7484
subst 7463 7464 7444 7468 7485
refl 7459
law 7487
subst 7462 7458 7444 7486 7488
+ 7441 1
+ 7171 7475
= 7490 7491
+ 7449 5
+ 7493 1
= 7494 7450
all 7495
spec 23 7153 1229
spec 7496 7155 7497
spec 7492 51 7498
subst 7443 7459 7445 7489 7499
subst 7443 7445 7157 7457 7500
s 7156
= 1 7442
+ 7156 0
s 7504
+ 7441 0
s 7506
= 7507 193
add0 7156
law 7509
refl 7505
law 7511
subst 7508 7504 7156 7510 7512
addS 7156 0
law 7514
subst 7443 7505 7502 7513 7515
refl 7439
law 7517
subst 7503 7439 7502 7516 7518
= 7149 193
= 7148 1
* 1 5838
+ 7522 5
+ 1 7523
* 17 7524
* 5 5816
+ 7526 17
+ 5 7527
* 112 7528
= 7529 1
* 17 7523
+ 70 7531
* 112 7527
+ 148 7533
= 7534 1
+ 7154 7531
+ 5814 7533
= 7537 7182
= 7533 1
* 17 7522
+ 7540 69
* 112 7526
+ 7542 632
= 7543 1
+ 7153 69
+ 7171 632
= 7546 7180
refl 7545
law 7548
subst 7547 69 5838 7427 7549
+ 1 632
= 7543 7551
= 7542 1
* 17 5838
* 1 7554
* 5 6512
= 7556 59
= 6512 1
* 5838 17
spec 7292 17 7293
* 69 17
= 6518 548
refl 7561
law 7563
subst 7562 69 5838 7427 7564
= 1 6518
* 632 1
* 112 70
= 7567 7568
spec 6062 5 6063
spec 7569 17 7570
subst 7566 7561 7554 7571 7564
subst 7558 7561 7559 7565 7572
subst 7558 7559 7152 7560 7573
refl 7555
law 7575
subst 7557 7554 7152 7574 7576
* 7154 5838
spec 7270 5838 7271
* 70 5838
* 148 5816
= 7581 5817
refl 7580
law 7583
subst 7582 70 7154 7278 7584
= 1 7581
spec 7253 5838 7283
subst 7586 7580 7540 7587 7584
subst 7553 7580 7578 7585 7588
subst 7553 7578 7555 7579 7589
subst 7553 7555 7153 7577 7590
refl 7541
law 7592
subst 7552 7540 7153 7591 7593
subst 7544 7545 7169 7550 7594
+ 7526 1
* 112 7596
+ 7542 576
= 7597 7598
spec 6032 7522 6033
spec 7599 5 7600
subst 7539 7541 7169 7595 7601
refl 7536
law 7603
subst 7538 7531 7169 7602 7604
+ 1 7533
= 7534 7606
refl 7532
law 7608
subst 7607 70 7154 7278 7609
subst 7535 7536 7175 7605 7610
spec 6032 1 6033
spec 5209 7523 7612
subst 7530 7532 7175 7611 7613
subst 7530 7175 7156 7192 7614
= 7148 576
= 7147 1
+ 7523 1
+ 7527 5
= 7619 1
+ 7522 13
+ 7526 8
+ 5 7596
= 7622 7623
* 17 5840
+ 7625 8
+ 7625 1
+ 5 7627
= 7626 7628
all 7629
spec 34 7522 1229
spec 7630 1 7631
spec 7624 5 7632
+ 7522 8
+ 7526 18
= 7635 7596
refl 7634
law 7637
subst 7636 8 13 5400 7638
+ 7527 1
+ 7526 25
= 7640 7641
+ 7625 5
+ 7643 1
= 7644 7626
all 7645
spec 23 7522 1229
spec 7646 5 7647
spec 7642 1 7648
subst 7620 7634 7621 7639 7649
subst 7620 7621 7524 7633 7650
= 7147 13
= 7146 1
* 5 7163
* 17 7166
= 7655 1
+ 5 7522
spec 4500 7522 4501
* 5 7154
+ 5193 7659
* 17 5814
+ 5196 7661
= 7662 1
+ 5 7659
+ 17 7661
= 7665 25
= 7661 1
* 64 17
spec 6132 17 6133
* 59 17
* 69 112
= 7671 548
refl 7670
law 7673
subst 7672 59 64 7246 7674
= 1 7671
spec 84 17 7256
subst 7676 7670 7659 7677 7674
subst 7667 7670 7668 7675 7678
subst 7667 7668 7522 7669 7679
refl 7664
law 7681
subst 7666 7659 7522 7680 7682
+ 1 7661
= 7662 7684
refl 7660
law 7686
subst 7685 5193 5 1236 7687
subst 7663 7664 7657 7683 7688
spec 5225 7154 5226
subst 7656 7660 7657 7689 7690
subst 7656 7657 7523 7658 7691
= 7146 70
refl 682
law 7694
subst 7693 681 7163 7397 7695
subst 7653 7654 7523 7692 7696
refl 683
law 7698
subst 7652 682 7523 7697 7699
subst 7617 7618 7524 7651 7700
refl 684
law 7702
subst 7616 683 7524 7701 7703
subst 7521 7525 7156 7615 7704
refl 685
law 7706
subst 7520 684 7156 7705 7707
subst 7150 7502 7439 7519 7708
subst 7150 7439 7157 7501 7709
subst 7150 7157 687 7438 7710
gen 7711
gen 7712
gen 7713
mp 691 7144 7714
intro 7715
* 2410 5
* 3076 1
s 7718
= 7717 7719
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
= 58 225
imp 7727 89
all 7728
spec 3936 193 1229
spec 419 1 1229
mp 419 7730 7731
= 113 127
imp 7733 89
all 7734
imp 7735 89
imp 823 186
imp 3771 7737
spec 6795 17 6796
spec 7738 112 7739
+ 193 5
= 7741 17
spec 700 5 1229
+ 6 17
= 7744 1
+ 51 13
+ 168 5
= 1 7747
= 7747 1
+ 1649 5
= 7750 1
+ 51 18
= 7752 415
refl 6649
law 7754
subst 7753 8 13 5400 7755
+ 1649 1
+ 51 25
= 7757 7758
spec 7201 5 7202
spec 7759 1 7760
subst 7751 6649 7746 7756 7761
= 7747 13
= 168 1
+ 5 51
spec 4500 51 4501
= 1 1679
= 1679 1
+ 5 0
s 7769
= 1687 193
add0 5
law 7772
refl 7770
law 7774
subst 7771 7769 5 7773 7775
addS 5 0
law 7777
subst 7768 7770 6 7776 7778
refl 7765
law 7780
subst 7767 7765 6 7779 7781
subst 7764 7765 5358 7766 7782
refl 7
law 7784
subst 7763 6 5358 7783 7785
subst 7749 7199 7746 7762 7786
subst 7748 7 7746 7787 7785
+ 415 5
spec 7201 1 7202
spec 7200 5 7790
= 7744 42
= 6 1
+ 1 51
spec 15 1 1229
spec 14 51 7795
= 1 7765
= 7765 1
+ 1 0
s 7799
= 7770 193
add0 1
law 7802
refl 7800
law 7804
subst 7801 7799 1 7803 7805
addS 1 0
law 7807
subst 7798 7800 193 7806 7808
refl 7794
law 7810
subst 7797 7794 193 7809 7811
subst 7793 7794 415 7796 7812
refl 7741
law 7814
subst 7792 193 415 7813 7815
subst 7745 7789 7746 7791 7816
subst 7745 7746 7 7788 7817
subst 7745 7 17 1229 7818
mp 7742 7743 7819
intro 7820
mp 702 7740 7821
mp 7736 7822 1229
mp 4522 7732 7823
* 4090 5
s 7067
= 7825 7826
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
* 2410 1
* 2409 2409
* 2409 7835
s 7836
= 7834 7837
imp 7838 89
all 7839
= 415 2409
imp 7841 89
all 7842
imp 7843 89
spec 630 659 1229
= 415 231
imp 7846 89
all 7847
imp 7848 89
imp 567 7849
imp 4705 7850
spec 574 168 1229
spec 7851 225 7852
mp 4701 7853 4736
mp 3983 7854 1229
mp 7844 7845 7855
* 226 501
s 7857
* 7858 5
s 7052
= 7859 7860
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
* 223 17
* 223 4089
* 7868 7869
+ 7870 5
* 4090 7871
= 7872 7826
imp 7873 89
all 7874
imp 7875 89
* 246 2409
* 1245 7877
+ 7878 1
spec 7865 7879 1229
* 2410 7879
* 3076 7878
s 7882
= 7881 7883
spec 7874 7878 1229
= 7872 1
* 2410 7878
+ 7887 7834
* 4090 7870
+ 7889 7825
= 7890 1
+ 7887 7837
* 4089 4089
* 4089 7893
s 7894
+ 7889 7895
= 7896 1
* 776 7878
s 7898
+ 7887 7899
* 2989 7870
s 7901
+ 7889 7902
= 7903 1
+ 2410 776
* 7905 7878
s 7906
+ 4090 2989
* 7908 7870
s 7909
* 1 7870
s 7911
= 7910 7912
= 1 3105
= 3105 1
+ 246 168
* 7916 362
s 7917
+ 223 246
* 7919 449
s 7920
= 7921 1
+ 2409 776
s 7923
= 1 7908
+ 4090 1
+ 4089 1
s 7927
= 7926 7928
spec 11 2409 1229
spec 7929 776 7930
refl 7905
law 7932
subst 7925 7905 7924 7931 7933
= 7921 193
* 7919 1
+ 234 251
= 7936 7937
+ 226 5
* 7939 1
* 226 1
+ 7941 59
= 7940 7942
all 7943
spec 80 246 1229
spec 7944 168 7945
spec 7938 362 7946
refl 7918
law 7948
subst 7935 7917 7923 7947 7949
subst 7922 7924 7905 7934 7950
s 1464
= 3105 7952
+ 246 17
s 7954
= 1 7919
addS 246 17
law 7957
refl 7916
law 7959
subst 7956 7916 7955 7958 7960
= 226 193
+ 223 112
= 1 7963
refl 7954
law 7965
subst 7964 7954 127 1229 7966
refl 223
law 7968
subst 7962 127 7954 7967 7969
subst 5369 7955 7916 7961 7970
refl 3076
law 7972
subst 7953 223 7916 7971 7973
subst 7915 7918 7905 7951 7974
subst 7914 3076 7905 7975 7973
refl 7907
law 7977
subst 7913 7905 3076 7976 7978
+ 7887 7898
s 7980
+ 7889 7901
s 7982
= 7983 193
= 1 7909
* 7908 1
* 4090 1
* 2989 1
+ 7987 7988
= 7986 7989
+ 7858 5
* 7991 1
* 7858 1
+ 7993 59
= 7992 7994
all 7995
spec 80 2410 1229
spec 7996 776 7997
spec 7990 7878 7998
refl 7906
law 8000
subst 7985 7906 7980 7999 8001
refl 7981
law 8003
subst 7984 7980 7906 8002 8004
addS 7887 7898
law 8006
subst 7904 7981 7907 8005 8007
subst 7904 7907 7883 7979 8008
+ 7889 193
= 7896 8010
= 1 7901
= 7901 1
* 168 1245
* 362 7877
* 8014 8015
* 449 7869
* 1 8017
= 8018 7894
* 246 7868
= 1 8020
= 8020 1
* 168 5
* 246 8023
* 246 17
* 223 8025
= 8026 234
refl 8024
law 8028
subst 8027 8023 362 1229 8029
+ 7526 5814
+ 5838 8031
+ 5 8032
= 1 8026
= 8026 1
+ 5 5838
* 1651 8036
* 1709 5821
= 8038 1
+ 8036 8031
+ 5821 1
+ 17 7218
= 8041 8042
spec 5098 5838 5099
spec 8043 8031 8044
* 51 8036
* 112 8036
+ 8046 8047
* 51 5821
* 127 5821
+ 8049 8050
= 8051 1
+ 8036 8047
+ 5821 8050
= 8054 8041
= 8050 1
+ 5814 7526
+ 1 2126
= 7186 8058
spec 15 5814 1229
spec 8059 7526 8060
* 112 5838
+ 148 8062
* 127 5816
+ 146 8064
= 8065 1
+ 5814 8062
+ 2126 8064
= 8068 7186
= 8064 1
* 5 632
* 17 1139
= 8072 70
refl 8071
law 8074
subst 8073 632 5816 6219 8075
* 5814 17
* 2126 1
* 17 1561
= 8078 8079
spec 7254 112 7255
spec 8080 17 8081
* 148 17
* 146 112
= 8084 548
refl 8083
law 8086
subst 8085 148 5814 6547 8087
= 1 8084
* 146 1
* 127 70
= 8090 8091
spec 1597 5 1598
spec 8092 17 8093
subst 8089 8083 8062 8094 8087
subst 8070 8083 8077 8088 8095
subst 8070 8077 8071 8082 8096
subst 8070 8071 7526 8076 8097
refl 8067
law 8099
subst 8069 8062 7526 8098 8100
+ 1 8064
= 8065 8102
refl 8063
law 8104
subst 8103 148 5814 6547 8105
subst 8066 8067 8057 8101 8106
* 127 25
+ 146 1561
= 8108 8109
* 225 8
+ 1593 5355
= 8111 8112
all 8113
spec 74 112 1229
spec 8114 5 8115
spec 8110 5838 8116
subst 8056 8063 8057 8107 8117
subst 8056 8057 8031 8061 8118
refl 8053
law 8120
subst 8055 8047 8031 8119 8121
+ 1 8050
= 8051 8123
= 8049 1
* 51 5838
+ 343 8126
+ 2303 6593
= 8128 1
+ 5 8126
+ 17 6593
= 8131 25
spec 56 5838 1229
refl 8130
law 8134
subst 8132 8126 5838 8133 8135
+ 1 6593
= 8128 8137
refl 8127
law 8139
subst 8138 343 5 6607 8140
subst 8129 8130 8036 8136 8141
spec 6614 5838 6620
subst 8125 8127 8036 8142 8143
refl 8048
law 8145
subst 8124 8046 8036 8144 8146
subst 8052 8053 8040 8122 8147
spec 6714 8036 6715
subst 8039 8048 8040 8148 8149
subst 8039 8040 8033 8045 8150
* 1651 8023
* 1709 8025
= 8153 6712
= 8025 1
* 1649 5
* 1651 17
= 8157 1
+ 343 69
+ 2303 632
= 8160 1
+ 5 69
+ 17 632
= 8163 25
refl 8162
law 8165
subst 8164 69 5838 7427 8166
= 8160 7551
refl 8159
law 8169
subst 8168 343 5 6607 8170
subst 8161 8162 8036 8167 8171
= 6694 6697
spec 5362 17 5363
spec 8173 5 8174
subst 8158 8159 8036 8172 8175
= 8025 7154
refl 8023
law 8178
subst 8177 168 1649 1699 8179
subst 8155 8156 8036 8176 8180
refl 8152
law 8182
subst 8154 8023 8036 8181 8183
* 1 8025
= 8026 8185
subst 8186 246 1651 6193 8029
subst 8035 8152 8037 8184 8187
subst 8035 8037 8033 8151 8188
subst 8034 8024 8033 8189 8029
+ 5 5814
* 1649 8191
+ 17 2126
* 1651 8193
= 8194 1
+ 5838 7526
+ 8191 8196
+ 5816 7625
+ 8193 8198
= 8199 1
+ 5814 8196
+ 5 8201
+ 2126 8198
+ 17 8203
= 8204 25
= 8203 1
+ 5838 8057
+ 2126 7625
+ 5816 8208
= 8209 7218
refl 8207
law 8211
subst 8210 8057 8031 8061 8212
+ 2126 7218
+ 5816 7186
= 8214 8215
+ 959 8
+ 959 1
+ 5 8218
= 8217 8219
all 8220
spec 34 5814 1229
spec 8221 5838 8222
spec 8216 7526 8223
subst 8206 8207 8032 8213 8224
refl 8202
law 8226
subst 8205 8201 8032 8225 8227
+ 8193 1
+ 17 7186
= 8229 8230
spec 5098 5814 5099
spec 8231 8196 8232
subst 8200 8202 8033 8228 8233
* 51 8191
* 17 8191
+ 8235 8236
* 51 8193
* 112 8193
+ 8238 8239
= 8240 1
+ 8191 8236
+ 8193 8239
= 8243 8229
= 8239 1
+ 69 7661
* 112 2126
+ 632 8247
= 8248 1
+ 5838 7661
+ 5816 8247
= 8251 7218
= 8247 1
* 5838 112
spec 7292 112 7293
* 632 127
= 8256 1582
refl 7671
law 8258
subst 8257 69 5838 7427 8259
= 1 8256
spec 7569 112 7570
subst 8261 7671 7661 8262 8259
subst 8253 7671 8254 8260 8263
subst 8253 8254 7526 8255 8264
refl 8250
law 8266
subst 8252 7661 7526 8265 8267
+ 1 8247
= 8248 8269
refl 8246
law 8271
subst 8270 69 5838 7427 8272
subst 8249 8250 8196 8268 8273
* 112 25
+ 632 576
= 8275 8276
spec 6032 5 6033
spec 8277 5814 8278
subst 8245 8246 8196 8274 8279
refl 8242
law 8281
subst 8244 8236 8196 8280 8282
+ 1 8239
= 8240 8284
= 8238 1
+ 343 7329
* 51 2126
+ 2303 8288
= 8289 1
+ 5 7329
+ 17 8288
= 8292 25
spec 56 5814 1229
refl 8291
law 8295
subst 8293 7329 5814 8294 8296
+ 1 8288
= 8289 8298
refl 8287
law 8300
subst 8299 343 5 6607 8301
subst 8290 8291 8191 8297 8302
spec 6614 5814 6620
subst 8286 8287 8191 8303 8304
refl 8237
law 8306
subst 8285 8235 8191 8305 8307
subst 8241 8242 8197 8283 8308
spec 8173 8191 8174
subst 8195 8237 8197 8309 8310
subst 8195 8197 8033 8234 8311
* 1649 1245
* 1651 7868
= 8314 6694
= 7868 1
* 1651 5
* 1709 17
= 8318 1
+ 343 148
+ 2303 146
= 8321 1
+ 5 148
+ 17 146
= 8324 25
refl 8323
law 8326
subst 8325 148 5814 6547 8327
+ 1 146
= 8321 8329
refl 8320
law 8331
subst 8330 343 5 6607 8332
subst 8322 8323 8191 8328 8333
spec 6714 5 6715
subst 8319 8320 8191 8334 8335
= 7868 7154
refl 1245
law 8338
subst 8337 246 1651 6193 8339
subst 8316 8317 8191 8336 8340
refl 8313
law 8342
subst 8315 1245 8191 8341 8343
* 1 7868
= 8020 8345
refl 8014
law 8347
subst 8346 168 1649 1699 8348
subst 8022 8313 8192 8344 8349
subst 8022 8192 8033 8312 8350
subst 8022 8033 8024 8190 8351
subst 8022 8024 2409 8030 8352
subst 8021 8014 2409 8353 8348
* 4089 1
= 8355 7894
= 1 8017
= 8017 1
* 362 246
* 8359 2409
* 449 223
* 8361 4089
* 1 4089
= 8362 8363
* 449 1
= 8365 1464
spec 66 362 1229
spec 8366 246 8367
refl 8360
law 8369
subst 8364 8359 2409 8368 8370
= 1 8362
* 8361 1
* 449 234
= 8373 8374
* 501 5
* 8376 1
* 501 59
= 8377 8378
all 8379
spec 86 362 1229
spec 8380 246 8381
spec 8375 2409 8382
subst 8372 8360 8015 8383 8370
subst 8358 8360 7835 8371 8384
refl 8015
law 8386
subst 8357 8015 7835 8385 8387
refl 7836
law 8389
subst 8356 7835 8015 8388 8390
subst 8019 2409 8014 8354 8391
* 7868 1
* 2989 8393
* 8020 8365
= 8394 8395
* 3035 59
* 501 1
* 231 8398
= 8397 8399
all 8400
* 226 17
* 8402 59
* 521 70
= 8403 8404
all 8405
all 8406
spec 638 168 1229
spec 8407 362 8408
spec 8401 1245 8409
spec 8396 7877 8410
subst 8013 8016 7836 8392 8411
refl 7898
law 8413
subst 8012 7898 7836 8412 8414
refl 7892
law 8416
subst 8011 7836 7898 8415 8417
subst 7897 7900 7883 8009 8418
+ 7889 1
= 7890 8420
refl 7888
law 8422
subst 8421 7834 7837 1229 8423
subst 7891 7892 7883 8419 8424
+ 7870 1
* 4090 8426
+ 7889 7987
= 8427 8428
* 7858 8
+ 7859 7993
= 8430 8431
all 8432
spec 74 2410 1229
spec 8433 7878 8434
spec 8429 1 8435
subst 7886 7888 7883 8425 8436
mp 7884 7885 8437
intro 8438
mp 7876 7880 8439
intro 8440
mp 7867 1229 8441
intro 8442
gen 8443
mp 7840 7856 8444
intro 8445
dne 8446
mp 7833 1229 8447
intro 8448
gen 8449
mp 7729 7824 8450
intro 8451
dne 8452
mp 7726 1229 8453
intro 8454
gen 8455
mp 218 1229 8456
intro 8457
dne 8458
intro 8459
intro 8460
intro 8461
intro 8462
gen 8463
gen 8464
gen 8465
gen 8466
mp 680 7716 8467
intro 8468
* 1139 69
= 8470 1
* 112 83
* 112 69
* 127 8473
= 8474 1
* 112 6131
* 146 148
= 1 8477
spec 8092 70 8093
refl 634
law 8480
subst 8478 634 8476 8479 8481
= 8474 1561
= 8473 1
* 17 148
= 1 8485
= 8485 1
= 8485 70
refl 6131
law 8489
subst 8488 70 7154 7278 8490
subst 8487 7659 7522 7680 8491
subst 8486 6131 7522 8492 8490
* 17 64
= 8062 1
* 1 69
= 8071 59
refl 8496
law 8498
subst 8497 69 5838 7427 8499
* 7154 5
spec 7270 5 7271
* 70 5
= 8083 7154
refl 8503
law 8505
subst 8504 70 7154 7278 8506
= 1 8083
spec 7253 5 7283
subst 8508 8503 8494 8509 8506
subst 8495 8503 8501 8507 8510
subst 8495 8501 8496 8502 8511
subst 8495 8496 7522 8500 8512
= 8473 576
refl 83
law 8515
subst 8514 59 64 7246 8516
subst 8484 8494 7522 8513 8517
subst 8484 7522 6131 8493 8518
refl 8472
law 8520
subst 8483 83 6131 8519 8521
subst 8475 8476 634 8482 8522
spec 6527 59 6528
subst 8471 8472 634 8523 8524
gen 8525
gen 8526
gen 8527
gen 8528
mp 639 8469 8529
intro 8530
spec 621 1 1229
mp 567 8532 1229
* 168 1
* 17 7151
s 8535
= 8534 8536
imp 8537 89
all 8538
imp 8539 89
s 59
* 6 8541
= 8542 625
spec 8538 8541 1229
s 64
* 193 8545
* 1 1
* 1 8547
s 8548
= 8546 8549
subst 1563 5 193 1229 1565
* 6 5
s 8552
* 2663 8553
= 8554 1
+ 8547 8548
+ 8547 8556
+ 8547 8557
+ 1 8558
+ 1 8559
+ 1 8560
+ 51 8561
+ 51 8562
* 193 193
* 193 8564
s 8565
* 6 6
* 6 8567
s 8568
= 1 8569
= 8569 1
+ 8562 51
+ 623 624
+ 623 8573
+ 623 8574
+ 5 8575
+ 5 8576
+ 5 8577
+ 51 8578
+ 8579 51
= 8580 1
+ 8561 51
+ 51 8582
+ 8578 51
+ 51 8584
= 8585 415
= 8584 1
+ 51 8560
+ 1 8588
spec 6650 8560 6652
+ 8560 51
+ 1 8591
+ 8577 51
+ 5 8593
= 8594 8
= 8593 1
+ 51 8559
+ 1 8597
spec 6650 8559 6652
+ 8559 51
+ 1 8600
+ 8576 51
+ 5 8602
= 8603 8
= 8602 1
+ 51 8558
+ 1 8606
spec 6650 8558 6652
+ 8558 51
+ 1 8609
+ 8575 51
+ 5 8611
= 8612 8
= 8611 1
+ 51 8557
+ 8547 8615
+ 623 415
+ 623 1
+ 51 8618
= 8617 8619
+ 7151 8
+ 7151 1
+ 5 8622
= 8621 8623
all 8624
spec 34 8547 1229
spec 8625 51 8626
spec 8620 8557 8627
+ 8557 51
+ 8547 8629
+ 8574 51
+ 623 8631
= 8632 8618
= 8631 1
+ 51 8556
+ 8547 8635
spec 8620 8556 8627
+ 8556 51
+ 8547 8638
+ 8573 51
+ 623 8640
= 8641 8618
= 8640 1
+ 51 8548
+ 8547 8644
spec 8620 8548 8627
+ 8548 51
+ 8547 8647
+ 624 51
+ 623 8649
= 8650 8618
+ 624 1
+ 1 624
= 8652 8653
spec 15 8548 1229
spec 8654 51 8655
refl 8648
law 8657
subst 8651 8647 8644 8656 8658
+ 8573 1
+ 623 8652
= 8660 8661
+ 7151 5
+ 8663 1
= 8664 8621
all 8665
spec 23 8547 1229
spec 8666 8548 8667
spec 8662 51 8668
subst 8643 8648 8645 8659 8669
subst 8643 8645 8635 8646 8670
refl 8639
law 8672
subst 8642 8638 8635 8671 8673
+ 8574 1
+ 623 8660
= 8675 8676
spec 8666 8556 8667
spec 8677 51 8678
subst 8634 8639 8636 8674 8679
subst 8634 8636 8615 8637 8680
refl 8630
law 8682
subst 8633 8629 8615 8681 8683
+ 8575 1
+ 623 8675
= 8685 8686
spec 8666 8557 8667
spec 8687 51 8688
subst 8614 8630 8616 8684 8689
subst 8614 8616 8606 8628 8690
refl 8610
law 8692
subst 8613 8609 8606 8691 8693
+ 8576 1
+ 5 8685
= 8695 8696
spec 22 8558 5141
spec 8697 51 8698
subst 8605 8610 8607 8694 8699
subst 8605 8607 8597 8608 8700
refl 8601
law 8702
subst 8604 8600 8597 8701 8703
+ 8577 1
+ 5 8695
= 8705 8706
spec 22 8559 5141
spec 8707 51 8708
subst 8596 8601 8598 8704 8709
subst 8596 8598 8588 8599 8710
refl 8592
law 8712
subst 8595 8591 8588 8711 8713
+ 8578 1
+ 5 8705
= 8715 8716
spec 22 8560 5141
spec 8717 51 8718
subst 8587 8592 8589 8714 8719
subst 8587 8589 8562 8590 8720
refl 8583
law 8722
subst 8586 8582 8562 8721 8723
+ 8579 1
+ 51 8715
= 8725 8726
spec 7201 8561 7202
spec 8727 51 8728
subst 8581 8583 8563 8724 8729
s 8562
= 1 8580
+ 8562 0
s 8733
+ 8579 0
s 8735
= 8736 193
add0 8562
law 8738
refl 8734
law 8740
subst 8737 8733 8562 8739 8741
addS 8562 0
law 8743
subst 8581 8734 8731 8742 8744
refl 8572
law 8746
subst 8732 8572 8731 8745 8747
= 8569 193
= 8568 1
+ 1 8547
+ 1 8751
+ 51 8752
* 415 8753
+ 5 623
+ 5 8755
+ 51 8756
* 5358 8757
= 8758 1
+ 1 8557
+ 8753 8760
+ 5 8574
+ 8757 8762
= 8763 1
+ 8752 8760
+ 51 8765
+ 8756 8762
+ 51 8767
= 8768 415
= 8767 1
+ 8751 8760
+ 1 8771
+ 8755 8762
+ 5 8773
= 8774 8
= 8773 1
+ 8547 8760
+ 1 8777
+ 623 8762
+ 5 8779
= 8780 8
+ 623 8
+ 5 8618
= 8782 8783
spec 8625 1 8626
spec 8784 8557 8785
refl 8778
law 8787
subst 8781 8777 8559 8786 8788
+ 8755 1
= 8790 8783
spec 22 8547 5141
spec 8791 8760 8792
subst 8776 8778 8560 8789 8793
refl 8772
law 8795
subst 8775 8771 8560 8794 8796
+ 8756 1
+ 5 8790
= 8798 8799
spec 22 8751 5141
spec 8800 8760 8801
subst 8770 8772 8561 8797 8802
refl 8766
law 8804
subst 8769 8765 8561 8803 8805
+ 8757 1
+ 51 8798
= 8807 8808
spec 7201 8752 7202
spec 8809 8760 8810
subst 8764 8766 8562 8806 8811
* 51 8753
* 1 8753
+ 8813 8814
* 51 8757
* 5 8757
+ 8816 8817
= 8818 1
+ 8753 8814
+ 8757 8817
= 8821 8807
= 8817 1
* 1 8752
+ 52 8824
* 5 8756
+ 5193 8826
= 8827 1
+ 1 8824
+ 5 8826
= 8830 8
= 8826 1
* 1 8751
+ 8547 8833
* 5 8755
+ 623 8835
= 8836 8618
* 5 8
+ 623 59
= 8838 8839
spec 73 1 5246
spec 8840 8547 8841
refl 8834
law 8843
subst 8837 8833 8556 8842 8844
spec 8840 8751 8841
subst 8832 8834 8557 8845 8846
refl 8829
law 8848
subst 8831 8824 8557 8847 8849
+ 1 8826
= 8827 8851
refl 8825
law 8853
subst 8852 52 1 5254 8854
subst 8828 8829 8760 8850 8855
spec 5261 8752 5262
subst 8823 8825 8760 8856 8857
refl 8820
law 8859
subst 8822 8814 8760 8858 8860
+ 1 8817
= 8818 8862
= 8816 1
* 51 8752
+ 7326 8865
* 51 8756
+ 7326 8867
= 8868 1
+ 51 8865
+ 51 8867
= 8871 415
= 8867 1
* 51 8751
+ 55 8874
* 51 8755
+ 343 8876
= 8877 1
+ 1 8874
+ 5 8876
= 8880 8
= 8876 1
* 51 8547
+ 55 8883
* 51 623
+ 343 8885
= 8886 1
+ 1 8883
+ 5 8885
= 8889 8
spec 56 8547 1229
refl 8888
law 8892
subst 8890 8883 8547 8891 8893
+ 1 8885
= 8886 8895
refl 8884
law 8897
subst 8896 55 1 5745 8898
subst 8887 8888 8751 8894 8899
spec 6618 1 6619
spec 6617 8547 8901
subst 8882 8884 8751 8900 8902
refl 8879
law 8904
subst 8881 8874 8751 8903 8905
+ 1 8876
= 8877 8907
refl 8875
law 8909
subst 8908 55 1 5745 8910
subst 8878 8879 8752 8906 8911
spec 6617 8751 8901
subst 8873 8875 8752 8912 8913
refl 8870
law 8915
subst 8872 8865 8752 8914 8916
+ 1 8867
= 8868 8918
refl 8866
law 8920
subst 8919 7326 51 7341 8921
subst 8869 8870 8753 8917 8922
spec 7348 8752 7349
subst 8864 8866 8753 8923 8924
refl 8815
law 8926
subst 8863 8813 8753 8925 8927
subst 8819 8820 8761 8861 8928
spec 5362 1 5363
spec 5361 8753 8930
subst 8759 8815 8761 8929 8931
subst 8759 8761 8562 8812 8932
* 415 8564
* 5358 8567
= 8935 5359
= 8567 1
* 415 415
* 5358 5358
= 8939 1
+ 415 8751
spec 7200 8751 7790
* 1 415
+ 7346 8943
* 51 5358
* 5 5358
+ 8945 8946
= 8947 1
+ 415 8943
+ 5358 8946
= 8950 7199
= 8946 1
+ 52 8547
+ 5193 623
+ 1 623
= 8954 8955
refl 8953
law 8957
subst 8956 52 1 5254 8958
spec 5261 1 5262
subst 8952 8953 8751 8959 8960
refl 8949
law 8962
subst 8951 8943 8751 8961 8963
+ 1 8946
= 8947 8965
= 8945 1
+ 7326 343
= 8968 1
+ 51 55
+ 51 343
= 8971 415
refl 8970
law 8973
subst 8972 55 1 5745 8974
+ 1 343
= 8968 8976
refl 7347
law 8978
subst 8977 7326 51 7341 8979
subst 8969 8970 415 8975 8980
spec 7348 1 7349
subst 8967 7347 415 8981 8982
refl 8944
law 8984
subst 8966 7346 415 8983 8985
subst 8948 8949 8941 8964 8986
spec 5361 415 8930
subst 8940 8944 8941 8987 8988
subst 8940 8941 8753 8942 8989
* 415 193
* 5358 6
= 8992 5359
refl 8991
law 8994
subst 8993 193 415 7813 8995
* 1 6
= 8567 8997
refl 8564
law 8999
subst 8998 193 415 7813 9000
subst 8937 8991 8938 8996 9001
subst 8937 8938 8753 8990 9002
refl 8934
law 9004
subst 8936 8564 8753 9003 9005
* 1 8567
= 8568 9007
refl 8565
law 9009
subst 9008 193 415 7813 9010
subst 8750 8934 8754 9006 9011
subst 8750 8754 8562 8933 9012
refl 8566
law 9014
subst 8749 8565 8562 9013 9015
subst 8571 8731 8572 8748 9016
subst 8571 8572 8563 8730 9017
subst 8570 8566 8563 9018 9015
+ 51 415
+ 51 8751
* 9020 9021
+ 51 5358
+ 51 8755
* 9023 9024
= 9025 1
+ 1 8760
+ 51 9027
+ 9021 9028
+ 5 8762
+ 51 9030
+ 9024 9031
= 9032 1
+ 8751 9028
+ 51 9034
+ 8755 9031
+ 51 9036
= 9037 415
= 9036 1
+ 8547 9028
+ 1 9040
+ 623 9031
+ 5 9042
= 9043 8
= 9042 1
+ 8547 9027
+ 51 9046
+ 623 9030
+ 51 9048
= 9049 415
= 9048 1
spec 8784 8760 8785
subst 9051 8778 8560 8789 9052
refl 9047
law 9054
subst 9050 9046 8560 9053 9055
spec 8620 9027 8627
subst 9045 9047 8588 9056 9057
refl 9041
law 9059
subst 9044 9040 8588 9058 9060
spec 8791 9028 8792
subst 9039 9041 8589 9061 9062
subst 9039 8589 8562 8590 9063
refl 9035
law 9065
subst 9038 9034 8562 9064 9066
+ 9024 1
+ 51 8790
= 9068 9069
spec 7201 8751 7202
spec 9070 9028 9071
subst 9033 9035 8563 9067 9072
* 51 9021
* 415 9021
+ 9074 9075
* 51 9024
* 5358 9024
+ 9077 9078
= 9079 1
+ 9021 9075
+ 9024 9078
= 9082 9068
= 9078 1
+ 1 8556
+ 9021 9085
+ 5 8573
+ 9024 9087
= 9088 1
+ 8751 9085
+ 51 9090
+ 8755 9087
+ 51 9092
= 9093 415
= 9092 1
+ 8547 9085
+ 1 9096
+ 623 9087
+ 5 9098
= 9099 8
spec 8784 8556 8785
refl 9097
law 9102
subst 9100 9096 8760 9101 9103
spec 8791 9085 8792
subst 9095 9097 9027 9104 9105
refl 9091
law 9107
subst 9094 9090 9027 9106 9108
spec 9070 9085 9071
subst 9089 9091 9028 9109 9110
* 1 9021
+ 9074 9112
* 5 9024
+ 9077 9114
= 9115 1
+ 9021 9112
+ 9024 9114
= 9118 9068
= 9114 1
+ 52 8833
+ 5193 8835
= 9122 1
+ 1 8833
+ 5 8835
= 9125 8
refl 9124
law 9127
subst 9126 8833 8556 8842 9128
+ 1 8835
= 9122 9130
refl 9121
law 9132
subst 9131 52 1 5254 9133
subst 9123 9124 9085 9129 9134
spec 5261 8751 5262
subst 9120 9121 9085 9135 9136
refl 9117
law 9138
subst 9119 9112 9085 9137 9139
+ 1 9114
= 9115 9141
= 9077 1
+ 7326 8874
+ 7326 8876
= 9145 1
+ 51 8874
+ 51 8876
= 9148 415
refl 9147
law 9150
subst 9149 8874 8751 8903 9151
= 9145 8907
refl 9144
law 9154
subst 9153 7326 51 7341 9155
subst 9146 9147 9021 9152 9156
spec 7348 8751 7349
subst 9143 9144 9021 9157 9158
refl 9113
law 9160
subst 9142 9074 9021 9159 9161
subst 9116 9117 9086 9140 9162
spec 5361 9021 8930
subst 9084 9113 9086 9163 9164
subst 9084 9086 9028 9111 9165
refl 9081
law 9167
subst 9083 9075 9028 9166 9168
+ 1 9078
= 9079 9170
refl 9076
law 9172
subst 9171 9074 9021 9159 9173
subst 9080 9081 9029 9169 9174
* 9023 1
+ 55 5359
= 9176 9177
spec 5362 415 5363
spec 9178 9021 9179
subst 9026 9076 9029 9175 9180
subst 9026 9029 8563 9073 9181
* 193 1
s 9183
* 9020 9184
* 9023 8553
= 9186 9176
= 8553 1
+ 8751 51
+ 8755 51
= 9190 1
+ 51 8547
+ 1 9192
spec 6650 8547 6652
+ 8547 51
+ 1 9195
+ 623 51
+ 5 9197
= 9198 8
= 8618 8955
spec 15 8547 1229
spec 9200 51 9201
refl 9196
law 9203
subst 9199 9195 9192 9202 9204
spec 8791 51 8792
subst 9191 9196 9193 9205 9206
subst 9191 9193 9021 9194 9207
s 8751
= 1 9190
+ 8751 0
s 9211
+ 8755 0
s 9213
= 9214 193
add0 8751
law 9216
refl 9212
law 9218
subst 9215 9211 8751 9217 9219
addS 8751 0
law 9221
subst 9191 9212 9209 9220 9222
refl 9189
law 9224
subst 9210 9189 9209 9223 9225
= 8553 193
= 8552 1
* 415 1
* 5358 5
= 9230 1
+ 55 8547
+ 343 623
= 9233 8955
refl 9232
law 9235
subst 9234 55 1 5745 9236
spec 5361 1 8930
subst 9231 9232 8751 9237 9238
= 8552 64
refl 9183
law 9241
subst 9240 193 415 7813 9242
subst 9228 9229 8751 9239 9243
refl 9184
law 9245
subst 9227 9183 8751 9244 9246
subst 9188 9209 9189 9226 9247
subst 9188 9189 9021 9208 9248
refl 9185
law 9250
subst 9187 9184 9021 9249 9251
* 1 8553
= 8554 9253
s 193
= 2663 1
+ 415 51
+ 5358 51
= 9258 1
+ 51 7794
+ 51 7765
= 9261 415
refl 9260
law 9263
subst 9262 7794 415 7796 9264
spec 7200 51 7790
subst 9259 9260 9020 9265 9266
s 415
= 1 9258
+ 415 0
s 9270
+ 5358 0
s 9272
= 9273 193
add0 415
law 9275
refl 9271
law 9277
subst 9274 9270 415 9276 9278
addS 415 0
law 9280
subst 9259 9271 9268 9279 9281
refl 9257
law 9283
subst 9269 9257 9268 9282 9284
= 2663 193
refl 9255
law 9287
subst 9286 193 415 7813 9288
subst 9256 9268 9257 9285 9289
subst 9256 9257 9020 9267 9290
* 9255 9184
refl 9292
law 9293
subst 9254 9255 9020 9291 9294
subst 8555 9185 9022 9252 9295
subst 8555 9022 8563 9182 9296
subst 8555 8563 8566 9019 9297
subst 8550 193 5 8551 9298
mp 8543 8544 9299
intro 9300
mp 8540 1229 9301
intro 9302
gen 9303
mp 196 8533 9304
intro 9305
dne 9306
intro 9307
gen 9308
mp 631 8531 9309
intro 9310
spec 198 1 1229
= 0 1
imp 9313 89
imp 567 9314
spec 189 0 1229
spec 9315 1 9316
mp 567 9317 1229
subst 1213 1 0 1229 1234
mp 9313 9318 9319
intro 9320
mp 192 9312 9321
intro 9322
gen 9323
mp 622 9311 9324
intro 9325
= 8 246
imp 9327 89
all 9328
imp 9329 89
imp 9330 606
imp 567 9331
all 9332
imp 9333 610
imp 9334 89
imp 9335 89
imp 567 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 618 9341
all 9342
= 8 0
imp 9344 89
all 9345
imp 9346 89
imp 9347 606
imp 567 9348
all 9349
imp 9350 200
imp 9351 89
imp 9352 89
imp 567 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
ind 618
= 59 168
imp 9360 89
all 9361
imp 9362 89
imp 9347 9363
imp 567 9364
all 9365
imp 102 89
imp 9366 9367
imp 9368 89
imp 9369 89
imp 419 9370
imp 9371 89
spec 9356 193 1229
mp 419 1229 7731
= 415 0
imp 9375 89
all 9376
imp 9377 89
spec 181 0 1229
imp 108 567
imp 563 9380
all 9381
spec 125 51 1229
spec 9382 1 9383
spec 9381 0 9384
mp 567 9385 1229
mp 9347 9386 1229
mp 9378 9379 9387
intro 9388
dne 9389
intro 9390
intro 9391
gen 9392
mp 9366 1229 9393
mp 102 9394 4466
intro 9395
mp 9369 9374 9396
intro 9397
mp 9372 9373 9398
intro 9399
mp 9358 9359 9400
= 8 223
imp 9402 89
all 9403
imp 9404 89
imp 9405 606
imp 567 9406
all 9407
imp 823 89
imp 9408 9409
imp 9410 89
imp 9411 89
imp 567 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
* 5 168
= 415 9418
imp 9419 89
all 9420
imp 9421 89
* 17 246
= 59 9423
imp 9424 89
all 9425
imp 9426 89
imp 9330 9427
imp 567 9428
all 9429
= 113 9418
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 9430 9435
imp 9436 89
imp 9437 89
imp 9422 9438
imp 9439 89
spec 9415 8997 1229
= 415 168
imp 9442 89
all 9443
imp 9444 89
spec 574 1 1229
spec 573 6 9446
mp 567 9447 1229
spec 419 5 1229
mp 9445 9448 9449
mp 9422 1229 9450
= 1 168
imp 9452 89
= 70 112
imp 9454 89
all 9455
imp 9456 89
= 70 148
imp 9458 89
all 9459
imp 9460 89
imp 9457 9461
spec 587 1 1229
spec 586 5 9463
spec 9462 168 9464
imp 647 695
imp 567 9466
spec 9467 1 1229
mp 567 9468 1229
spec 589 17 7033
spec 209 168 7031
mp 9330 9471 1229
mp 9453 9472 1229
mp 263 9470 9473
mp 602 9469 9474
mp 606 9465 9475
mp 9427 1229 9476
intro 9477
= 64 9418
spec 9425 5 1229
= 7154 9423
subst 1213 1 168 1229 1234
* 1 246
= 251 9483
spec 66 168 1229
spec 9484 5 9485
subst 9481 168 1 9482 9486
mp 9479 9480 9487
intro 9488
mp 9427 1229 9489
intro 9490
mp 9453 9478 9491
intro 9492
dne 9493
intro 9494
intro 9495
gen 9496
mp 9430 1229 9497
= 8 9418
imp 9499 89
all 9500
imp 9501 89
spec 3569 1 3570
spec 4646 8997 9503
mp 121 9504 1229
spec 597 1 1229
spec 596 6 9506
mp 9445 9507 9449
mp 9502 9505 9508
mp 9434 9498 9509
intro 9510
mp 9437 9451 9511
intro 9512
mp 9440 9441 9513
intro 9514
intro 9515
mp 121 1229 1229
intro 9517
intro 9518
mp 611 1229 9519
intro 9520
dne 9521
mp 121 9516 9522
intro 9523
mp 609 1229 1229
intro 9525
intro 9526
mp 611 1229 9527
intro 9528
dne 9529
mp 609 9524 9530
intro 9531
mp 612 1229 1229
intro 9533
intro 9534
mp 614 1229 9535
intro 9536
dne 9537
mp 612 9532 9538
intro 9539
mp 614 1229 3749
intro 9541
dne 9542
mp 567 9540 9543
intro 9544
mp 615 9545 1229
mp 9417 1229 9546
intro 9547
gen 9548
mp 617 1229 9549
intro 9550
dne 9551
intro 9552
gen 9553
mp 9343 9401 9554
gen 9555
mp 620 9326 9556
intro 9557
+ 5196 1
= 9559 69
imp 9560 89
all 9561
imp 9562 89
= 25 5196
imp 9564 89
all 9565
imp 9566 89
= 113 6019
imp 9568 89
all 9569
imp 9570 89
+ 6019 1
= 9572 5
imp 9573 89
all 9574
imp 9575 89
imp 9576 121
imp 9571 9577
spec 4647 5193 4648
spec 9578 59 9579
= 5 5193
imp 2641 121
spec 110 5 1229
spec 9582 5193 9583
= 1 5196
refl 5193
law 9586
subst 9585 5193 5 1236 9587
mp 9581 9584 9588
mp 9567 9580 9589
= 9572 148
imp 9591 89
all 9592
imp 9593 89
imp 567 9594
imp 6840 9595
= 147 1556
imp 9597 89
all 9598
imp 9599 89
imp 108 9600
imp 4697 9601
all 9602
= 1657 112
imp 9604 89
all 9605
imp 9606 89
* 225 17
+ 9608 1
= 9609 148
imp 9610 89
all 9611
imp 9612 89
imp 108 9613
imp 9607 9614
all 9615
all 9616
spec 157 5 1229
spec 9617 5 9618
spec 9603 51 9619
spec 9596 1 9620
mp 3784 9621 3786
mp 567 9622 1229
mp 9563 9590 9623
intro 9624
gen 9625
gen 9626
mp 598 9558 9627
intro 9628
+ 1679 1
= 9630 7765
imp 9631 89
all 9632
imp 9633 89
= 1734 18
imp 9635 89
all 9636
imp 9637 89
imp 9638 4644
all 9639
spec 166 5 1229
spec 9640 1 9641
spec 164 51 9642
= 169 7765
imp 9644 89
all 9645
imp 9646 89
= 9630 168
imp 9648 89
all 9649
imp 9650 89
+ 1684 1
= 9652 246
imp 9653 89
all 9654
imp 9655 89
= 9652 5
imp 9657 89
all 9658
imp 9659 89
imp 2395 9660
imp 9656 9661
+ 1721 1
= 9663 17
imp 9664 89
all 9665
imp 9666 89
= 9663 5
imp 9668 89
all 9669
imp 9670 89
imp 108 9671
imp 9667 9672
all 9673
spec 125 7765 1229
spec 9674 6 9675
spec 9662 7794 9676
= 7765 6
imp 7768 9660
spec 110 7765 1229
spec 9679 6 9680
refl 6
law 9682
subst 9452 6 5358 7783 9683
subst 7768 5358 6 9684 7766
mp 9678 9681 9685
mp 9651 9677 9686
= 7 7765
imp 9688 89
all 9689
imp 9690 89
= 386 168
imp 9692 89
all 9693
imp 9694 89
imp 186 2395
imp 9695 9696
spec 3847 193 3848
spec 9697 7794 9698
mp 173 9699 1229
= 193 7794
imp 7793 186
spec 110 193 1229
spec 9702 7794 9703
subst 7797 7794 415 7796 7811
subst 7793 415 7794 9705 7813
mp 9701 9704 9706
mp 9691 9700 9707
mp 9647 9687 9708
mp 9634 9643 9709
intro 9710
gen 9711
gen 9712
mp 591 9629 9713
intro 9714
= 1561 632
imp 9716 89
all 9717
imp 9718 89
* 112 64
= 9720 69
spec 9717 64 1229
* 127 5838
= 9723 1
* 576 5
* 1556 17
= 9726 7154
refl 9725
law 9728
subst 9727 576 17 1229 9729
= 1 9726
spec 1592 5 1599
subst 9731 9725 9720 9732 9729
subst 9724 9725 69 9730 9733
mp 9721 9722 9734
intro 9735
mp 9719 1229 9736
intro 9737
gen 9738
mp 579 1229 9739
intro 9740
dne 9741
intro 9742
gen 9743
gen 9744
gen 9745
mp 588 9715 9746
intro 9747
+ 7326 1
= 9749 69
imp 9750 89
all 9751
imp 9752 89
= 415 7326
imp 9754 89
all 9755
imp 9756 89
= 9749 5
imp 9758 89
all 9759
imp 9760 89
imp 9761 567
imp 9757 9762
spec 9382 7326 9383
spec 9763 59 9764
= 51 7326
= 51 1
imp 9767 567
spec 110 51 1229
spec 9768 7326 9769
= 1 7326
refl 7326
law 9772
subst 9771 7326 51 7341 9773
mp 9766 9770 9774
mp 9757 9765 9775
= 9749 148
imp 9777 89
all 9778
imp 9779 89
imp 567 9780
imp 757 9781
= 4716 1556
imp 9783 89
all 9784
imp 9785 89
imp 108 9786
imp 643 9787
all 9788
spec 4731 5 4732
spec 9789 51 9790
spec 9782 1 9791
mp 563 9792 1229
mp 567 9793 1229
mp 9753 9776 9794
intro 9795
intro 9796
gen 9797
gen 9798
mp 575 9748 9799
intro 9800
imp 1362 1005
all 9802
all 9803
imp 9804 1398
imp 9805 89
imp 9806 89
imp 357 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
= 17 1582
imp 9816 89
imp 9815 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
imp 3601 1301
all 9823
all 9824
= 386 3584
imp 9826 89
all 9827
imp 9828 89
+ 3589 112
= 17 9830
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
imp 9829 9835
imp 9836 89
imp 9837 89
imp 9825 9838
imp 9839 89
imp 9840 89
imp 357 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
= 112 1316
imp 9850 89
imp 9849 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
s 8402
= 7 9857
imp 9858 89
all 9859
imp 9860 89
* 1 9857
+ 9862 5
= 112 9863
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 9861 9868
imp 9869 89
imp 9870 89
all 9871
imp 2235 89
all 9873
imp 9874 89
all 9875
spec 442 5 1229
spec 9876 1 9877
spec 440 112 9878
imp 2441 1379
all 9880
all 9881
* 1518 5
s 9883
= 386 9884
imp 9885 89
all 9886
imp 9887 89
* 1 9884
+ 9889 112
= 17 9890
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 9888 9895
imp 9896 89
imp 9897 89
imp 9882 9898
imp 9899 89
imp 9900 89
imp 357 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
= 127 1410
imp 9910 89
imp 9909 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
spec 9914 1 1229
= 127 350
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
imp 348 9922
imp 9923 89
= 362 285
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
imp 283 9929
imp 9930 89
= 362 997
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 996 9936
imp 9937 89
imp 9931 9938
imp 1362 9939
all 9940
all 9941
= 169 1384
imp 9943 89
all 9944
imp 9945 89
+ 1389 17
= 127 9947
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 9946 9952
imp 9953 89
imp 9954 89
imp 9942 9955
imp 9956 89
imp 9957 89
imp 9924 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
spec 9847 17 1229
= 342 2304
imp 9965 89
all 9966
imp 9967 89
+ 2309 51
= 112 9969
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
imp 9968 9974
imp 9975 89
* 366 127
s 9977
= 504 9978
imp 9979 89
all 9980
imp 9981 89
* 1 9978
+ 9983 502
= 225 9984
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
imp 9982 9989
imp 9990 89
imp 933 9991
imp 500 9992
all 9993
all 9994
imp 9995 9871
imp 9996 89
imp 9997 89
imp 9976 9998
imp 9999 89
spec 9961 5 1229
mp 9976 1229 1229
= 386 1518
imp 10003 89
all 10004
imp 10005 89
* 2348 225
s 10007
= 992 10008
imp 10009 89
all 10010
imp 10011 89
* 1 10008
+ 10013 990
= 362 10014
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
imp 10012 10019
imp 10020 89
imp 3074 10021
imp 10006 10022
* 366 362
s 10024
= 1288 10025
imp 10026 89
all 10027
imp 10028 89
* 1 10025
+ 10030 1286
= 449 10031
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
imp 10029 10036
imp 10037 89
imp 790 10038
imp 2112 10039
all 10040
spec 10041 5 1229
spec 10023 1 10042
= 3316 1323
imp 10044 89
all 10045
imp 10046 89
imp 3336 2395
imp 3628 10048
spec 3847 362 3848
spec 10049 444 10050
mp 500 10051 1229
spec 102 362 1229
mp 10047 10052 10053
mp 1327 10043 10054
mp 933 10055 1229
intro 10056
intro 10057
gen 10058
gen 10059
mp 9995 1229 10060
mp 9870 10061 1229
intro 10062
mp 9997 10002 10063
intro 10064
mp 10000 10001 10065
intro 10066
mp 9963 9964 10067
intro 10068
mp 9849 1229 10069
* 1331 17
s 10071
= 365 10072
imp 10073 89
all 10074
imp 10075 89
* 1 10072
+ 10077 363
= 112 10078
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
imp 10076 10083
imp 10084 89
= 224 10072
imp 10086 89
all 10087
imp 10088 89
+ 10077 127
= 112 10090
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 10089 10095
imp 10096 89
* 2039 112
s 10098
= 1244 10099
imp 10100 89
all 10101
imp 10102 89
* 1 10099
+ 10104 225
= 127 10105
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
imp 10103 10110
imp 10111 89
= 7 10099
imp 10113 89
all 10114
imp 10115 89
+ 10104 5
= 127 10117
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
imp 10116 10122
imp 10123 89
imp 10124 4296
imp 10112 10125
* 2092 127
s 10127
= 169 10128
imp 10129 89
all 10130
imp 10131 89
* 1 10128
+ 10133 17
= 225 10134
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 10132 10139
imp 10140 89
= 7 10128
imp 10142 89
all 10143
imp 10144 89
+ 10133 5
= 225 10146
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 10145 10151
imp 10152 89
imp 10153 104
imp 10141 10154
all 10155
imp 3074 104
imp 3062 10157
all 10158
all 10159
= 449 314
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
imp 312 10165
imp 10166 89
= 449 326
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
imp 325 10172
imp 10173 89
imp 10174 104
imp 10167 10175
all 10176
all 10177
all 10178
spec 339 17 1229
spec 10179 5 10180
spec 10160 223 10181
spec 10156 112 10182
spec 10126 1316 10183
mp 10097 10184 1229
= 1244 226
imp 10186 89
all 10187
imp 10188 89
= 3582 444
imp 10190 89
all 10191
imp 10192 89
* 444 112
s 10194
= 7 10195
imp 10196 89
all 10197
imp 10198 89
* 1 10195
+ 10200 5
= 127 10201
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
imp 10199 10206
imp 10207 89
= 452 10099
imp 10209 89
all 10210
imp 10211 89
+ 10104 450
= 127 10213
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
imp 10212 10218
imp 10219 89
imp 10208 10220
imp 10193 10221
imp 1327 9992
all 10223
spec 10224 127 1229
spec 10222 1 10225
spec 92 223 1229
mp 10189 10226 10227
mp 9870 10228 1229
mp 10085 10185 10229
mp 9850 10070 10230
intro 10231
mp 9853 9917 10232
intro 10233
mp 9916 1229 10234
intro 10235
gen 10236
mp 9872 9879 10237
intro 10238
dne 10239
intro 10240
mp 484 1229 1229
intro 10242
intro 10243
mp 486 1229 10244
intro 10245
dne 10246
mp 484 10241 10247
intro 10248
mp 468 1229 1229
intro 10250
intro 10251
mp 486 1229 10252
intro 10253
dne 10254
mp 468 10249 10255
intro 10256
mp 487 1229 1229
intro 10258
intro 10259
mp 489 1229 10260
intro 10261
dne 10262
mp 487 10257 10263
intro 10264
mp 489 1229 2964
intro 10266
dne 10267
mp 357 10265 10268
intro 10269
mp 490 10270 1229
mp 9856 1229 10271
intro 10272
gen 10273
mp 492 1229 10274
intro 10275
dne 10276
mp 9822 1229 10277
intro 10278
gen 10279
mp 495 1229 10280
intro 10281
dne 10282
intro 10283
gen 10284
gen 10285
gen 10286
mp 559 9801 10287
intro 10288
imp 301 89
all 10290
+ 734 5
= 10292 17
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
imp 325 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
* 193 5
spec 431 10303 1229
spec 10302 17 10304
imp 333 89
all 10306
imp 10307 89
spec 10306 1 1229
= 10292 225
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 325 10314
imp 10315 89
imp 10316 333
* 660 1
+ 10318 5
= 10319 362
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
imp 2070 10324
imp 10325 89
imp 10326 2079
all 10327
= 294 449
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
imp 283 10333
imp 10334 89
= 449 285
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
imp 283 10340
imp 10341 89
imp 10335 10342
all 10343
all 10344
spec 436 112 1229
spec 10345 17 10346
spec 10328 5 10347
spec 10317 1 10348
mp 301 10349 1229
mp 292 10309 10350
intro 10351
mp 10308 1229 10352
intro 10353
gen 10354
mp 10291 10305 10355
intro 10356
dne 10357
gen 10358
gen 10359
gen 10360
mp 443 10289 10361
intro 10362
mp 283 1229 1229
intro 10364
intro 10365
mp 300 1229 10366
intro 10367
dne 10368
mp 283 1229 10369
mp 298 1229 1229
intro 10371
intro 10372
mp 300 1229 10373
intro 10374
dne 10375
spec 316 1 1229
= 225 1
+ 4581 17
= 10379 42
= 734 313
spec 66 279 1229
spec 10381 1 10382
refl 294
law 10384
subst 10380 293 284 10383 10385
= 1 10379
subst 10387 294 127 1229 10385
subst 10378 294 285 10386 10388
mp 286 10377 10389
intro 10390
mp 318 1229 10391
intro 10392
gen 10393
mp 297 10376 10394
intro 10395
dne 10396
mp 289 10370 10397
intro 10398
intro 10399
gen 10400
gen 10401
gen 10402
gen 10403
mp 437 10363 10404
intro 10405
= 264 168
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
imp 263 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 430 10416
all 10417
= 7 168
imp 10419 89
all 10420
imp 10421 89
+ 8534 5
= 10423 0
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 10422 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
ind 430
+ 58 0
= 10435 0
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
imp 419 10440
imp 10441 89
spec 10431 0 1229
* 193 0
+ 10444 0
= 10445 0
spec 10437 0 1229
* 6 0
+ 10448 0
= 10449 1
mul0 193
law 10451
add0 10444
law 10453
subst 10450 10444 0 10452 10454
mp 10446 10447 10455
intro 10456
mp 10439 9374 10457
intro 10458
mp 10442 10443 10459
intro 10460
mp 10433 10434 10461
+ 234 5
= 10463 246
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
imp 6818 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
mp 424 1229 1229
intro 10474
intro 10475
mp 426 1229 10476
intro 10477
dne 10478
+ 7941 5
= 10480 223
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
imp 6909 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
= 6 246
imp 10491 89
= 2343 223
imp 10493 89
all 10494
imp 10495 89
+ 234 168
= 10497 246
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
imp 10496 10502
imp 10503 89
spec 10488 6 1229
imp 7764 89
= 2349 5
imp 10507 89
all 10508
imp 10509 89
imp 10506 10510
imp 2395 10511
spec 210 6 1229
spec 10512 246 10513
mp 3792 10514 1229
mp 10492 10515 1229
mp 10496 1229 10516
+ 251 6
= 10518 168
spec 10499 1 1229
+ 231 168
= 10521 1
s 264
+ 231 17
s 10524
= 10525 193
refl 10523
law 10527
subst 10526 264 17 1229 10528
addS 251 5
law 10530
subst 10522 10523 168 10529 10531
mp 10519 10520 10532
intro 10533
mp 10501 10517 10534
intro 10535
mp 10504 10505 10536
intro 10537
mp 10490 1229 10538
intro 10539
+ 234 0
= 10541 246
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
imp 4705 10546
imp 10547 89
spec 10488 0 1229
spec 419 112 1229
mp 4705 1229 10550
* 246 193
+ 10552 0
= 10553 168
spec 10543 193 1229
* 223 6
+ 10556 0
= 10557 1
+ 251 246
+ 231 223
= 10560 1
+ 64 1
+ 64 168
= 10562 10563
= 1 223
subst 9452 6 246 1229 9683
refl 246
law 10567
subst 10565 246 6 10566 10568
+ 58 6
refl 10570
law 10571
subst 10564 6 246 10569 10572
subst 10561 10518 168 10532 10573
mulS 246 1
law 10575
add0 10552
law 10577
subst 10558 10552 10559 10576 10578
subst 10558 10559 168 10574 10579
mp 10554 10555 10580
intro 10581
mp 10545 10551 10582
intro 10583
mp 10548 10549 10584
intro 10585
mp 10490 1229 10586
intro 10587
mp 10492 10540 10588
intro 10589
dne 10590
mp 10490 1229 10591
intro 10592
gen 10593
mp 423 10479 10594
intro 10595
dne 10596
intro 10597
mp 263 1229 1229
intro 10599
intro 10600
mp 426 1229 10601
intro 10602
dne 10603
mp 263 10598 10604
mp 10473 1229 10605
intro 10606
gen 10607
mp 429 1229 10608
intro 10609
dne 10610
intro 10611
gen 10612
mp 10418 10462 10613
gen 10614
mp 432 10406 10615
intro 10616
imp 97 419
spec 175 0 1229
spec 10618 1 10619
mp 97 10620 6800
gen 10621
mp 420 10617 10622
intro 10623
= 5 51
= 17 51
= 224 2304
imp 10627 89
all 10628
imp 10629 89
+ 2309 127
= 112 10631
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 10630 10636
imp 10637 89
= 112 1
imp 2317 10639
imp 10638 10640
= 169 2266
imp 10642 89
all 10643
imp 10644 89
+ 2271 17
= 127 10646
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
imp 10645 10651
imp 10652 89
= 7 2266
imp 10654 89
all 10655
imp 10656 89
+ 2271 5
= 127 10658
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
imp 10657 10663
imp 10664 89
imp 10665 104
imp 10653 10666
all 10667
= 362 314
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
imp 312 10673
imp 10674 89
= 362 326
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
imp 325 10680
imp 10681 89
imp 10682 104
imp 10675 10683
all 10684
all 10685
all 10686
spec 339 5 1229
spec 10687 1 10688
spec 337 0 10689
spec 10668 17 10690
spec 10641 51 10691
mp 398 10692 1229
mp 357 10693 1229
intro 10694
mp 398 1229 1229
intro 10696
intro 10697
mp 400 1229 10698
intro 10699
dne 10700
mp 398 10695 10701
intro 10702
mp 385 1229 1229
intro 10704
intro 10705
mp 400 1229 10706
intro 10707
dne 10708
mp 385 10703 10709
intro 10710
mp 401 1229 1229
intro 10712
intro 10713
mp 403 1229 10714
intro 10715
dne 10716
mp 401 10711 10717
intro 10718
mp 403 1229 2964
intro 10720
dne 10721
mp 357 10719 10722
intro 10723
mp 404 10724 1229
mp 10626 1229 10725
intro 10726
gen 10727
mp 406 1229 10728
intro 10729
dne 10730
mp 10625 1229 10731
intro 10732
gen 10733
mp 409 1229 10734
intro 10735
dne 10736
intro 10737
gen 10738
gen 10739
mp 414 10624 10740
intro 10741
+ 734 17
= 10743 225
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
imp 312 10748
imp 10749 89
+ 4758 112
= 10751 362
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
imp 4562 10756
imp 10757 89
= 7 3904
imp 10759 89
all 10760
imp 10761 89
+ 4758 5
= 10763 362
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
imp 10762 10768
imp 10769 89
imp 10770 2641
imp 10758 10771
+ 4770 17
= 10773 449
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
imp 3943 10778
imp 10779 89
= 7 3939
imp 10781 89
all 10782
imp 10783 89
+ 4770 5
= 10785 449
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
imp 10784 10790
imp 10791 89
imp 10792 104
imp 10780 10793
all 10794
= 252 501
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
imp 250 10800
imp 10801 89
= 264 501
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
imp 263 10807
imp 10808 89
imp 10809 104
imp 10802 10810
all 10811
all 10812
spec 276 127 1229
spec 10813 278 10814
spec 10795 5 10815
spec 10772 1 10816
+ 3909 5
= 362 10818
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 10762 10823
imp 10824 89
imp 10825 10770
+ 4792 5
= 10827 449
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
imp 781 10832
imp 10833 89
imp 790 10834
all 10835
= 501 285
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
imp 283 10841
imp 10842 89
= 294 501
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 283 10848
imp 10849 89
imp 10843 10850
all 10851
all 10852
spec 305 127 1229
spec 10853 112 10854
spec 10836 17 10855
spec 10826 5 10856
mp 321 10857 1229
mp 10750 10817 10858
spec 10826 1 10856
mp 333 10860 1229
mp 10316 10859 10861
intro 10862
intro 10863
gen 10864
gen 10865
gen 10866
gen 10867
gen 10868
mp 340 10742 10869
intro 10870
mp 291 1229 10366
intro 10872
dne 10873
mp 283 1229 10874
spec 10745 1 1229
= 10379 1
subst 10877 285 127 4499 10386
mp 295 10876 10878
intro 10879
mp 10747 1229 10880
intro 10881
gen 10882
mp 288 4489 10883
intro 10884
dne 10885
mp 298 10875 10886
intro 10887
intro 10888
gen 10889
gen 10890
gen 10891
gen 10892
mp 306 10871 10893
intro 10894
imp 236 89
all 10896
= 112 17
= 232 10524
= 5145 1680
= 127 112
imp 10900 10901
= 1658 13
= 225 5
imp 10903 10904
all 10905
spec 46 112 1229
spec 10906 17 10907
spec 10902 231 10908
+ 8402 127
= 10910 1
= 362 1
+ 7941 112
+ 8402 112
= 10913 10914
imp 602 2641
imp 121 10916
spec 214 5 1229
spec 10917 1 10918
= 386 226
imp 10920 89
all 10921
imp 10922 89
= 224 444
imp 10924 89
all 10925
imp 10926 89
+ 521 112
= 10928 362
+ 7941 127
= 10930 362
imp 10931 204
imp 10929 10932
imp 10927 10933
= 1244 1323
imp 10935 89
all 10936
imp 10937 89
+ 1383 127
= 10939 449
* 444 1
+ 10941 225
= 10942 449
imp 10943 204
imp 10940 10944
imp 10938 10945
all 10946
= 3582 1518
imp 10948 89
all 10949
imp 10950 89
+ 3583 225
= 10952 501
* 1323 1
+ 10954 17
= 10955 501
imp 10956 204
imp 10953 10957
imp 10951 10958
all 10959
all 10960
= 224 2108
imp 10962 89
all 10963
imp 10964 89
+ 9883 112
= 10966 909
* 1518 1
+ 10968 17
= 10969 909
imp 10970 204
imp 10967 10971
imp 10965 10972
all 10973
all 10974
all 10975
= 232 1285
= 235 1285
imp 10978 204
imp 10977 10979
imp 230 10980
all 10981
all 10982
all 10983
all 10984
spec 244 225 1229
spec 10985 127 10986
spec 10976 17 10987
spec 10961 112 10988
spec 10947 1 10989
spec 10934 5 10990
mp 10923 10991 1229
mp 236 10992 1229
mp 233 10993 1229
mp 108 10919 10994
= 1244 444
imp 10996 89
all 10997
imp 10998 89
= 10910 362
= 10913 362
imp 11001 602
imp 11000 11002
imp 10999 11003
= 3582 1323
imp 11005 89
all 11006
imp 11007 89
+ 1383 225
= 11009 449
+ 10941 127
= 11011 449
imp 11012 204
imp 11010 11013
imp 11008 11014
all 11015
= 2711 1518
imp 11017 89
all 11018
imp 11019 89
+ 3583 362
= 11021 501
imp 11022 10957
imp 11020 11023
all 11024
all 11025
spec 10976 112 10987
spec 11026 17 11027
spec 11016 5 11028
spec 11004 1 11029
mp 230 11030 1229
mp 233 11031 1229
mp 236 11032 1229
mp 204 10995 11033
subst 1563 5 1 11034 1565
subst 1213 1 5 11035 1234
refl 10524
law 11037
subst 10915 5 1 11036 11038
= 1 10928
refl 235
law 11041
subst 11040 235 225 1229 11042
subst 10912 235 10524 11039 11043
subst 10911 225 10524 11044 1229
mp 10899 10909 11045
mp 10898 1229 11046
intro 11047
gen 11048
mp 10897 1229 11049
intro 11050
dne 11051
mp 37 1229 11052
intro 11053
gen 11054
mp 255 1229 11055
intro 11056
dne 11057
intro 11058
mp 268 1229 1229
intro 11060
intro 11061
mp 270 1229 11062
intro 11063
dne 11064
mp 268 11059 11065
intro 11066
mp 270 1229 10601
intro 11068
dne 11069
mp 263 11067 11070
intro 11071
mp 271 11072 1229
intro 11073
mp 256 1229 1229
intro 11075
intro 11076
mp 258 1229 11077
intro 11078
dne 11079
mp 256 11074 11080
intro 11081
mp 250 1229 1229
intro 11083
intro 11084
mp 258 1229 11085
intro 11086
dne 11087
mp 250 11082 11088
intro 11089
mp 259 11090 1229
intro 11091
intro 11092
gen 11093
gen 11094
gen 11095
gen 11096
mp 277 10895 11097
intro 11098
s 10910
+ 11100 1
= 11101 10910
imp 11102 89
all 11103
imp 11104 89
spec 181 232 1229
+ 10928 1
= 11107 10910
imp 11108 89
all 11109
imp 11110 89
= 11101 10928
imp 11112 89
all 11113
imp 11114 89
+ 10194 225
s 11116
+ 11117 1
* 444 17
+ 11119 127
= 11118 11120
imp 11121 89
all 11122
imp 11123 89
+ 11120 1
= 11125 5
imp 11126 89
all 11127
imp 11128 89
= 11118 5
imp 11130 89
all 11131
imp 11132 89
imp 11129 11133
imp 11124 11134
* 1323 127
+ 11136 362
s 11137
+ 11138 1
= 11139 17
imp 11140 89
all 11141
imp 11142 89
= 11139 5
imp 11144 89
all 11145
imp 11146 89
imp 108 11147
imp 11143 11148
all 11149
s 232
spec 125 11151 1229
spec 11150 235 11152
spec 11135 232 11153
+ 8402 226
+ 11155 1
= 11156 10928
imp 11157 89
all 11158
imp 11159 89
= 11101 11155
imp 11161 89
all 11162
imp 11163 89
+ 10194 444
= 11118 11165
imp 11166 89
all 11167
imp 11168 89
+ 11165 1
= 11170 5
imp 11171 89
all 11172
imp 11173 89
imp 11174 11133
imp 11169 11175
spec 11150 10560 11152
spec 11176 235 11177
+ 8402 223
+ 11179 1
= 11180 11155
imp 11181 89
all 11182
imp 11183 89
= 11101 11179
imp 11185 89
all 11186
imp 11187 89
+ 10194 226
= 11118 11189
imp 11190 89
all 11191
imp 11192 89
+ 11189 1
= 11194 5
imp 11195 89
all 11196
imp 11197 89
imp 11198 11133
imp 11193 11199
+ 231 246
spec 11150 11201 11152
spec 11200 10560 11202
= 11151 11201
= 11100 1
imp 11205 11133
spec 110 11151 1229
spec 11206 11201 11207
= 1 11179
addS 231 112
law 11210
refl 11201
law 11212
subst 11209 11201 11151 11211 11213
mp 11204 11208 11214
mp 11188 11203 11215
+ 8402 1
= 11217 8402
imp 11218 89
all 11219
imp 11220 89
+ 10194 1
= 11222 10194
imp 11223 89
all 11224
imp 11225 89
= 1244 5
imp 11227 89
all 11228
imp 11229 89
+ 10194 5
= 11194 11231
imp 11232 89
all 11233
imp 11234 89
imp 11230 11235
imp 11226 11236
+ 11136 1
= 11238 11136
imp 11239 89
all 11240
imp 11241 89
+ 11136 17
+ 11243 1
+ 11136 5
= 11244 11245
imp 11246 89
all 11247
imp 11248 89
imp 108 11249
imp 11242 11250
all 11251
+ 2825 1
= 11253 112
imp 11254 89
all 11255
imp 11256 89
+ 2825 17
+ 11258 1
= 11259 135
imp 11260 89
all 11261
imp 11262 89
imp 108 11263
imp 11257 11264
all 11265
all 11266
spec 144 231 1229
spec 11267 231 11268
spec 11252 246 11269
spec 11237 223 11270
spec 92 231 1229
mp 11221 11271 11272
mp 230 11273 1229
mp 11184 11216 11274
mp 11164 11178 11275
+ 521 1
= 11277 10928
imp 11278 89
all 11279
imp 11280 89
= 11156 521
imp 11282 89
all 11283
imp 11284 89
= 11170 11119
imp 11286 89
all 11287
imp 11288 89
+ 11119 1
= 11290 5
imp 11291 89
all 11292
imp 11293 89
imp 11294 11174
imp 11289 11295
+ 11136 1323
+ 11297 1
= 11298 17
imp 11299 89
all 11300
imp 11301 89
= 11298 5
imp 11303 89
all 11304
imp 11305 89
imp 108 11306
imp 11302 11307
all 11308
spec 125 10560 1229
spec 11309 234 11310
spec 11296 235 11311
* 226 168
+ 11313 1
= 11314 521
imp 11315 89
all 11316
imp 11317 89
= 11156 11313
imp 11319 89
all 11320
imp 11321 89
* 444 246
= 11170 11323
imp 11324 89
all 11325
imp 11326 89
+ 11323 1
= 11328 5
imp 11329 89
all 11330
imp 11331 89
imp 11332 11174
imp 11327 11333
spec 11309 10556 11310
spec 11334 234 11335
= 10560 10556
= 11155 1
imp 11338 11174
spec 110 10560 1229
spec 11339 10556 11340
= 1 11313
mulS 223 5
law 11343
refl 10556
law 11345
subst 11342 10556 10560 11344 11346
mp 11337 11341 11347
mp 11322 11336 11348
= 11328 1383
imp 11350 89
all 11351
imp 11352 89
imp 2395 11353
imp 10193 11354
= 2711 1323
imp 11356 89
all 11357
imp 11358 89
* 1323 17
+ 11360 1
= 11361 3583
imp 11362 89
all 11363
imp 11364 89
imp 108 11365
imp 11359 11366
all 11367
= 2724 112
imp 11369 89
all 11370
imp 11371 89
* 1518 17
+ 11373 1
= 11374 148
imp 11375 89
all 11376
imp 11377 89
imp 108 11378
imp 11372 11379
all 11380
all 11381
spec 157 223 1229
spec 11382 223 11383
spec 11368 6 11384
spec 11355 1 11385
mp 10189 11386 10227
mp 186 11387 1229
mp 11318 11349 11388
mp 11285 11312 11389
= 235 235
spec 11279 17 1229
mp 11391 11392 11042
intro 11393
mp 11281 11390 11394
mp 11160 11276 11395
mp 11115 11154 11396
= 235 232
= 10928 1
imp 11399 11129
spec 110 235 1229
spec 11400 232 11401
= 1 10910
refl 232
law 11404
subst 11403 232 225 1229 11405
subst 11399 225 232 11406 1229
mp 11398 11402 11407
mp 11111 11397 11408
mp 11105 11106 11409
intro 11410
imp 204 89
spec 221 1 1229
spec 220 5 11413
mp 11412 11414 1229
mp 186 11411 11415
intro 11416
dne 11417
intro 11418
intro 11419
intro 11420
gen 11421
gen 11422
gen 11423
gen 11424
gen 11425
gen 11426
mp 245 11099 11427
intro 11428
imp 1213 89
spec 209 5 7031
imp 610 602
spec 206 5 1229
spec 11432 1 11433
mp 200 11434 1229
mp 204 11431 11435
spec 9582 1 9583
subst 1213 1 5 1229 1234
mp 104 11437 11438
mp 108 1229 11439
intro 11440
mp 11430 11436 11441
intro 11442
gen 11443
gen 11444
mp 222 11429 11445
intro 11446
spec 3847 1 3848
spec 6794 5 11448
spec 2644 1 2645
mp 108 11450 1229
mp 187 11451 1229
mp 186 11449 11452
mp 204 11453 1229
mp 3829 3830 11454
intro 11455
dne 11456
intro 11457
intro 11458
gen 11459
gen 11460
mp 215 11447 11461
intro 11462
mp 192 9312 1229
= 224 112
imp 11465 89
all 11466
imp 11467 89
spec 11466 1 1229
+ 223 5
= 11470 1
= 1 133
refl 135
law 11473
subst 11472 135 17 1229 11474
subst 5011 17 135 11475 5018
= 11470 128
+ 51 1680
+ 112 193
+ 127 6
= 1 11480
= 11480 1
+ 127 5358
= 11483 1
+ 51 1733
= 11485 415
spec 5589 1 5590
refl 1712
law 11488
subst 11486 113 1680 11487 11489
+ 127 415
+ 51 128
= 11491 11492
spec 5601 51 5602
spec 11493 1 11494
subst 11484 1712 11478 11490 11495
= 11480 128
refl 11479
law 11498
subst 11497 193 415 7813 11499
subst 11482 1711 11478 11496 11500
subst 11481 11479 11478 11501 11499
+ 1651 1
+ 1709 5
= 11504 1
+ 1709 1
= 11506 11492
spec 7201 112 7202
spec 11507 1 11508
subst 11505 1712 11478 11490 11509
= 11470 13
refl 386
law 11512
subst 11511 246 1651 6193 11513
subst 11471 11503 11478 11510 11514
subst 11471 11478 11479 11502 11515
subst 11477 193 5 8551 11516
subst 11471 135 17 11476 11517
mp 6789 11469 11518
intro 11519
mp 11468 1229 11520
intro 11521
gen 11522
mp 196 11464 11523
intro 11524
dne 11525
mp 6792 1229 11526
intro 11527
= 112 113
subst 11529 0 1 9319 1279
subst 10639 25 5 1229 11530
mp 37 1229 11531
intro 11532
dne 11533
mp 6792 1229 11534
intro 11535
mp 192 11528 11536
intro 11537
dne 11538
mp 6792 1229 11539
intro 11540
gen 11541
mp 107 1229 11542
intro 11543
dne 11544
intro 11545
intro 11546
gen 11547
gen 11548
mp 211 11463 11549
intro 11550
imp 186 89
= 8 168
imp 11553 89
all 11554
imp 11555 89
imp 11552 11556
all 11557
imp 206 11558
all 11559
imp 97 89
imp 11561 9347
all 11562
ind 206
mp 97 1229 6800
intro 11565
dne 11566
intro 11567
gen 11568
mp 11563 11564 11569
= 25 246
imp 11571 89
all 11572
imp 11573 89
spec 175 1 1229
spec 174 17 11575
imp 9409 647
spec 11577 1 1229
= 224 6
imp 11579 89
all 11580
imp 11581 89
imp 823 11582
spec 175 17 1229
spec 11583 1 11584
mp 121 11585 1229
subst 3844 193 5 8551 11586
mp 6792 1229 11587
intro 11588
mp 610 11578 11589
mp 602 11576 11590
subst 9405 193 5 8551 11591
mp 11574 1229 11592
intro 11593
gen 11594
mp 196 11464 11595
intro 11596
dne 11597
mp 11556 1229 11598
intro 11599
spec 97 6 1229
subst 9330 0 1 9319 11601
mp 11556 1229 11602
intro 11603
mp 192 11600 11604
intro 11605
dne 11606
intro 11607
gen 11608
intro 11609
gen 11610
mp 11560 11570 11611
mp 207 11551 11612
intro 11613
= 193 0
imp 11615 89
= 6 193
imp 11617 89
all 11618
imp 11619 89
imp 11616 11620
imp 198 11621
all 11622
= 0 0
imp 11624 89
= 0 193
imp 11626 89
all 11627
imp 11628 89
imp 11625 11629
ind 198
refl 0
law 11632
mp 11624 1229 11633
intro 11634
dne 11635
intro 11636
mp 11630 11631 11637
= 193 193
spec 11618 1 1229
refl 193
law 11641
mp 11639 11640 11642
intro 11643
intro 11644
intro 11645
gen 11646
mp 11623 11638 11647
mp 199 11614 11648
intro 11649
mp 186 11449 1229
spec 110 1 1229
spec 109 5 11652
subst 1563 5 1 1229 1565
mp 1213 11653 11654
mp 204 11651 11655
mp 3829 3830 11656
intro 11657
intro 11658
gen 11659
gen 11660
mp 190 11650 11661
intro 11662
nz 1
law 11664
+ 5 193
= 11666 7769
+ 1 6
= 11668 7799
= 6 0
imp 11669 11670
+ 1 168
= 11672 13
= 168 5
imp 11673 11674
all 11675
spec 46 193 1229
spec 11676 0 11677
spec 11671 5 11678
+ 17 6
= 11680 1
= 1 1272
refl 7769
law 11683
subst 11682 7769 5 7773 11684
subst 7749 5 7769 11685 1229
+ 17 5358
= 11687 1
+ 17 415
= 11689 7758
spec 5442 51 5443
spec 11690 1 11691
subst 11688 6649 7746 7756 11692
= 11680 25
refl 11666
law 11695
subst 11694 193 415 7813 11696
subst 11681 6648 7746 11693 11697
subst 11681 7746 7 7788 11698
subst 11681 7 7769 11686 11699
mp 11667 11679 11700
mp 11615 11665 11701
mp 89 1229 11702
intro 11703
gen 11704
mp 179 1229 11705
intro 11706
dne 11707
intro 11708
gen 11709
mp 182 11663 11710
intro 11711
spec 9693 1 1229
+ 246 5
= 11714 193
= 1 135
refl 25
law 11717
subst 11716 25 5 1229 11718
subst 1563 5 25 11719 1565
= 11714 1
+ 51 42
s 25
s 135
= 1 11724
= 11724 1
+ 42 51
+ 5 112
+ 11728 51
= 11729 1
+ 1 1649
spec 6650 17 6652
+ 1 1679
+ 5 1684
= 11734 8
refl 11733
law 11736
subst 11735 1679 1649 1683 11737
+ 11728 1
= 11739 5440
spec 22 17 5141
spec 11740 51 11741
subst 11730 11733 11731 11738 11742
subst 11730 11731 11722 11732 11743
s 42
= 1 11729
+ 42 0
s 11747
+ 11728 0
s 11749
= 11750 193
add0 42
law 11752
refl 11748
law 11754
subst 11751 11747 42 11753 11755
addS 42 0
law 11757
subst 11730 11748 11745 11756 11758
refl 11727
law 11760
subst 11746 11727 11745 11759 11761
= 11724 193
spec 1681 1 1682
refl 11723
law 11765
subst 11763 25 42 11764 11766
subst 11726 11745 11727 11762 11767
subst 11726 11727 11722 11744 11768
subst 11725 11723 11722 11769 11766
+ 1651 5
= 11771 1
+ 51 135
= 11773 415
refl 7758
law 11775
subst 11774 25 42 11764 11776
= 11503 1712
spec 7201 17 7202
spec 11778 1 11779
subst 11772 7758 11722 11777 11780
= 11714 13
refl 169
law 11783
subst 11782 168 1649 1699 11784
subst 11721 7757 11722 11781 11785
subst 11721 11722 11723 11770 11786
subst 11715 25 5 11720 11787
mp 170 11713 11788
intro 11789
mp 9695 1229 11790
intro 11791
gen 11792
mp 107 1229 11793
intro 11794
dne 11795
intro 11796
gen 11797
gen 11798
mp 176 11712 11799
intro 11800
spec 130 1 1229
+ 113 5
= 11803 18
= 1734 113
= 1733 112
imp 11805 11806
= 3230 8
= 3229 5
imp 11808 11809
all 11810
spec 40 113 1229
spec 11811 17 11812
spec 11807 5 11813
+ 1733 17
= 11815 1
+ 1 11728
+ 133 5
= 1 11818
= 11818 1
+ 1644 5
= 11821 1
+ 5 1680
spec 32 112 5458
+ 17 1733
= 11825 25
refl 5440
law 11827
subst 11826 113 1680 11487 11828
+ 1644 1
+ 17 128
= 11830 11831
spec 5098 112 5099
spec 11832 1 11833
subst 11822 5440 11823 11829 11834
subst 11822 11823 11817 11824 11835
= 11818 13
spec 5589 5 5590
refl 159
law 11839
subst 11837 135 11728 11838 11840
subst 11820 11739 11817 11836 11841
subst 11819 159 11817 11842 11840
+ 1680 5
+ 5 127
+ 11845 17
= 11846 1
+ 1 135
+ 5 133
= 11849 8
refl 11848
law 11851
subst 11850 135 11728 11838 11852
+ 11845 1
= 11854 1715
spec 22 112 5141
spec 11855 5 11856
subst 11847 11848 11817 11853 11857
= 11815 42
refl 11803
law 11860
subst 11859 113 1680 11487 11861
subst 11816 11844 11817 11858 11862
subst 11816 11817 159 11843 11863
subst 11816 159 18 1229 11864
mp 11804 11814 11865
mp 114 11802 11866
intro 11867
mp 132 1229 11868
intro 11869
gen 11870
mp 162 1229 11871
intro 11872
dne 11873
intro 11874
gen 11875
gen 11876
gen 11877
mp 167 11801 11878
intro 11879
+ 1028 1
= 11881 146
imp 11882 89
all 11883
imp 11884 89
+ 1486 1
= 11886 1028
imp 11887 89
all 11888
imp 11889 89
+ 5814 1561
+ 1028 11891
= 11892 146
spec 11888 11891 1229
+ 2126 64
+ 1486 11895
= 11896 548
= 1 4980
refl 739
law 11899
subst 11898 739 127 1229 11900
subst 4496 127 739 11901 4498
* 4980 5
+ 2126 11903
+ 1486 11904
* 4980 1
= 11905 11906
= 1 1733
refl 113
law 11909
subst 11908 113 17 1229 11910
subst 5011 17 113 11911 5018
= 11905 1
+ 5814 959
+ 1316 11914
+ 64 11915
* 739 113
* 4980 1733
= 1 11918
= 11918 1
+ 5 225
* 11921 1680
+ 17 362
* 11923 11845
= 11924 1
+ 64 5814
+ 1316 959
+ 11926 11927
+ 5838 2126
+ 363 2002
+ 11929 11930
= 11931 1
+ 5814 11927
+ 64 11933
+ 2126 11930
+ 5838 11935
= 11936 5856
+ 2126 5068
+ 363 7186
= 11938 11939
spec 8221 1316 8222
spec 11940 959 11941
refl 11934
law 11943
subst 11937 11933 11915 11942 11944
+ 11929 1
+ 5838 7186
= 11946 11947
spec 5966 5814 5967
spec 11948 11927 11949
subst 11932 11934 11916 11945 11950
* 5 1680
* 225 1680
+ 11952 11953
* 17 11845
* 362 11845
+ 11955 11956
= 11957 1
+ 11926 11953
+ 11929 11956
= 11960 11946
= 11956 1
+ 5355 1028
+ 5666 1486
= 11964 1
+ 1316 1028
+ 363 1486
= 11967 5068
spec 5673 112 5674
refl 11966
law 11970
subst 11968 1028 959 11969 11971
+ 1 1486
= 11964 11973
refl 11963
law 11975
subst 11974 5355 1316 5675 11976
subst 11965 11966 11927 11972 11977
* 362 8
+ 5666 5672
= 11979 11980
* 449 8
* 449 5
+ 11983 8365
= 11982 11984
all 11985
spec 74 225 1229
spec 11986 1 11987
spec 11981 112 11988
subst 11962 11963 11927 11978 11989
refl 11959
law 11991
subst 11961 11953 11927 11990 11992
+ 1 11956
= 11957 11994
= 11955 1
+ 59 5814
+ 69 2126
= 11998 8058
refl 11997
law 12000
subst 11999 59 64 7246 12001
spec 5210 1 5211
spec 72 112 12003
subst 11996 11997 11926 12002 12004
refl 11954
law 12006
subst 11995 11952 11926 12005 12007
subst 11958 11959 11928 11993 12008
* 11923 1
+ 70 5672
= 12010 12011
* 135 1
+ 576 59
= 12013 12014
all 12015
spec 80 5 1229
spec 12016 225 12017
spec 12012 1680 12018
subst 11925 11954 11928 12009 12019
subst 11925 11928 11916 11951 12020
* 11921 113
* 11923 1733
= 12023 12010
refl 12022
law 12025
subst 12024 113 1680 11487 12026
* 1 1733
= 11918 12028
spec 5302 5 5303
refl 11917
law 12031
subst 12029 739 11921 12030 12032
subst 11920 12022 11922 12027 12033
subst 11920 11922 11916 12021 12034
subst 11919 11917 11916 12035 12032
+ 1316 5814
+ 64 12037
+ 959 12038
+ 363 2126
+ 5838 12040
+ 2002 12041
= 12042 1
+ 959 12037
+ 64 12044
+ 2002 12040
+ 5838 12046
= 12047 5856
= 12046 1
+ 959 5814
+ 1316 12050
+ 2002 2126
+ 363 12052
= 12053 5068
+ 2002 1
+ 1 2002
= 12055 12056
spec 15 959 1229
spec 12057 5814 12058
refl 12051
law 12060
subst 12054 12050 11914 12059 12061
+ 2002 5068
+ 363 12055
= 12063 12064
+ 2036 8
+ 2036 1
+ 5 12067
= 12066 12068
all 12069
spec 34 959 1229
spec 12070 1316 12071
spec 12065 5814 12072
subst 12049 12051 11915 12062 12073
refl 12045
law 12075
subst 12048 12044 11915 12074 12076
+ 2002 5856
+ 5838 12055
= 12078 12079
spec 12070 64 12071
spec 12080 12037 12081
subst 12043 12045 11916 12077 12082
* 739 1
+ 5814 12084
+ 959 12085
+ 2002 11904
= 12087 12055
= 11904 1
+ 64 1316
+ 5814 12090
+ 5838 363
+ 2126 12092
= 12093 1
+ 5814 1316
+ 64 12095
+ 2126 363
+ 5838 12097
= 12098 5856
spec 8059 1316 8060
refl 12096
law 12101
subst 12099 12095 12037 12100 12102
+ 2126 5856
= 12104 11947
spec 8221 64 8222
spec 12105 1316 12106
subst 12094 12096 12038 12103 12107
= 11904 7186
= 11903 1
* 11921 1
* 11923 5
= 12112 1
+ 59 5355
+ 69 5666
= 12115 1
+ 64 5355
+ 5838 5666
= 12118 5856
refl 12117
law 12120
subst 12119 5355 1316 5675 12121
= 12115 5679
refl 12114
law 12124
subst 12123 59 64 7246 12125
subst 12116 12117 12090 12122 12126
spec 12012 1 12018
subst 12113 12114 12090 12127 12128
= 11903 64
refl 12084
law 12131
subst 12130 739 11921 12030 12132
subst 12110 12111 12090 12129 12133
refl 12085
law 12135
subst 12109 12084 12090 12134 12136
subst 12089 12091 12038 12108 12137
refl 12086
law 12139
subst 12088 12085 12038 12138 12140
+ 1 11904
= 11905 12142
+ 1028 12085
refl 12144
law 12145
subst 12143 1028 959 11969 12146
subst 11913 12086 12039 12141 12147
subst 11913 12039 11916 12083 12148
subst 11913 11916 11917 12036 12149
subst 11907 113 17 11912 12150
subst 11897 739 127 11902 12151
mp 11893 11894 12152
intro 12153
mp 11890 1229 12154
intro 12155
gen 12156
mp 116 1229 12157
intro 12158
dne 12159
mp 11885 1229 12160
intro 12161
gen 12162
mp 131 1229 12163
intro 12164
dne 12165
intro 12166
intro 12167
gen 12168
gen 12169
gen 12170
gen 12171
mp 158 11880 12172
intro 12173
+ 1641 1
= 12175 133
imp 12176 89
all 12177
imp 12178 89
+ 1031 1
= 12180 1641
imp 12181 89
all 12182
imp 12183 89
+ 1641 8
= 12185 133
spec 12182 8 1229
+ 1031 18
= 12188 1680
+ 4980 1
= 12188 12190
= 12188 1
+ 5 1706
+ 1 12193
+ 739 113
+ 4980 1733
= 1 12196
= 12196 1
+ 11921 1680
+ 11923 11845
= 12200 1
+ 1 1706
+ 5 12202
spec 32 1706 5458
+ 225 1680
+ 5 12205
+ 362 11845
+ 17 12207
= 12208 25
= 12207 1
+ 1 1641
+ 5 1031
= 12212 8
spec 5302 112 5303
refl 12211
law 12215
subst 12213 1641 1706 12214 12216
+ 449 8
+ 5 3316
= 12218 12219
all 12220
spec 34 225 1229
spec 12221 1 12222
spec 1671 112 12223
subst 12210 12211 12202 12217 12224
refl 12206
law 12226
subst 12209 12205 12202 12225 12227
+ 11923 1
+ 17 1669
= 12229 12230
spec 5098 225 5099
spec 12231 1680 12232
subst 12201 12206 12203 12228 12233
subst 12201 12203 12194 12204 12234
+ 11921 113
+ 11923 1733
= 12237 12229
refl 12236
law 12239
subst 12238 113 1680 11487 12240
+ 1 1733
= 12196 12242
refl 12195
law 12244
subst 12243 739 11921 12030 12245
subst 12198 12236 12199 12241 12246
subst 12198 12199 12194 12235 12247
subst 12197 12195 12194 12248 12245
+ 1706 13
+ 127 362
+ 12251 5151
= 12252 1
+ 1 11921
+ 112 12254
+ 5 11923
+ 127 12256
= 12257 1
+ 112 11921
+ 1 12259
+ 127 11923
+ 5 12261
= 12262 8
+ 127 25
= 12264 11831
spec 5601 5 5602
spec 12265 225 12266
refl 12260
law 12268
subst 12263 12259 12193 12267 12269
spec 1716 11921 5609
subst 12258 12260 12194 12270 12271
+ 225 13
+ 112 12273
+ 362 5151
+ 127 12275
= 12276 128
= 12275 1
+ 1 739
+ 5 4980
= 12280 8
refl 12279
law 12282
subst 12281 739 11921 12030 12283
spec 1671 5 12223
subst 12278 12279 12254 12284 12285
refl 12274
law 12287
subst 12277 12273 12254 12286 12288
+ 12251 1
+ 127 1669
= 12290 12291
+ 739 1
= 12293 5598
all 12294
spec 23 112 1229
spec 12295 225 12296
spec 12292 13 12297
subst 12253 12274 12255 12289 12298
subst 12253 12255 12194 12272 12299
+ 1706 8
+ 12251 18
= 12302 12290
refl 12301
law 12304
subst 12303 8 13 5400 12305
+ 1 18
= 12188 12307
refl 12185
law 12309
subst 12308 1641 1706 12214 12310
subst 12192 12301 12250 12306 12311
subst 12192 12250 12194 12300 12312
subst 12192 12194 12195 12249 12313
subst 12191 113 17 11912 12314
subst 12189 739 127 11902 12315
mp 12186 12187 12316
intro 12317
mp 12184 1229 12318
intro 12319
gen 12320
mp 116 1229 12321
intro 12322
dne 12323
mp 12179 1229 12324
intro 12325
gen 12326
mp 131 1229 12327
intro 12328
dne 12329
intro 12330
intro 12331
gen 12332
gen 12333
gen 12334
gen 12335
mp 145 12174 12336
intro 12337
= 1714 17
spec 9605 8 1229
+ 225 18
= 12341 1
= 12341 13
= 1 3229
subst 12344 1733 112 1229 3385
refl 112
law 12346
subst 6987 112 1733 12345 12347
+ 1 11845
+ 3229 5
= 1 12350
= 12350 1
+ 3573 5
= 12353 1
+ 5 5145
spec 32 127 5458
+ 17 739
= 12357 25
spec 1659 1 1660
refl 1715
law 12360
subst 12358 128 5145 12359 12361
+ 3573 1
+ 17 1657
= 12363 12364
spec 5098 127 5099
spec 12365 1 12366
subst 12354 1715 12355 12362 12367
subst 12354 12355 12349 12356 12368
= 12350 13
spec 1659 5 1660
refl 1734
law 12372
subst 12370 1733 11845 12371 12373
subst 12352 11854 12349 12369 12374
subst 12351 1734 12349 12375 12373
+ 127 13
+ 225 5151
= 12378 1
+ 5 3229
= 12380 8
refl 12242
law 12382
subst 12381 1733 11845 12371 12383
spec 1672 1 1673
spec 5600 5 12385
subst 12379 12242 12349 12384 12386
= 12341 1657
refl 1714
law 12389
subst 12388 8 13 5400 12390
subst 12342 12377 12349 12387 12391
subst 12342 12349 1734 12376 12392
subst 12343 1733 112 12348 12393
subst 12342 113 17 11912 12394
mp 12339 12340 12395
intro 12396
mp 9607 1229 12397
intro 12398
gen 12399
mp 116 1229 12400
intro 12401
dne 12402
mp 4644 1229 12403
intro 12404
gen 12405
mp 116 1229 12406
intro 12407
dne 12408
intro 12409
intro 12410
gen 12411
gen 12412
gen 12413
mp 126 12338 12414
intro 12415
= 7769 1
spec 106 0 1229
= 1272 1
subst 12419 5 1 1229 7773
mp 12417 12418 12420
intro 12421
intro 12422
gen 12423
gen 12424
mp 111 12416 12425
intro 12426
= 7794 193
spec 100 51 1229
= 1 6
subst 12430 193 415 7813 11642
subst 7798 415 193 12431 7796
mp 12428 12429 12432
intro 12433
gen 12434
mp 103 12427 12435
intro 12436
spec 95 1 1229
spec 3 1 1229
mp 3 12438 12439
intro 12440
gen 12441
mp 98 12437 12442
intro 12443
= 7799 1
spec 90 0 1229
mp 12445 12446 7803
intro 12447
gen 12448
mp 93 12444 12449
intro 12450
* 69 193
* 5 193
* 17 12453
= 12452 12454
imp 84 12455
all 12456
* 59 0
* 1 0
* 5 12459
= 12458 12460
ind 84
* 69 0
= 12463 1
* 5 0
* 17 0
= 12466 70
= 1 12465
mul0 1
law 12469
refl 12459
law 12471
subst 12468 12459 0 12470 12472
refl 12465
law 12474
subst 12467 0 12459 12473 12475
= 1 12466
mul0 5
law 12478
subst 12477 12465 0 12479 12475
subst 9313 12465 12460 12476 12480
mul0 59
law 12482
subst 12464 0 12460 12481 12483
mp 12461 12462 12484
* 632 6
= 12486 1
+ 82 69
* 632 5
+ 12489 632
= 12490 1
+ 83 69
+ 8473 632
= 12493 1
+ 59 5
* 17 12495
+ 69 17
* 112 12497
= 12498 576
* 17 6
= 1 12500
mulS 5 1
law 12502
refl 12453
law 12504
subst 12501 12453 12495 12503 12505
refl 12496
law 12507
subst 12499 12495 12453 12506 12508
= 1 12498
+ 69 1
* 112 12511
+ 8473 576
= 12512 12513
spec 6032 59 6033
spec 12514 5 12515
subst 12510 12496 12492 12516 12508
subst 12494 12496 12454 12509 12517
= 12490 7551
refl 12488
law 12520
subst 12519 82 83 1229 12521
subst 12491 12492 12454 12518 12522
mulS 69 1
law 12524
subst 12487 12488 12454 12523 12525
intro 12526
gen 12527
mp 12457 12485 12528
gen 12529
gen 12530
mp 87 12451 12531
intro 12532
+ 112 17
* 12534 5
= 12535 1
* 1 18
* 5 12534
= 12538 1
+ 7154 64
+ 5814 5838
= 12541 1
+ 70 64
+ 148 5838
+ 148 1
= 12544 12545
spec 66 1 1229
spec 65 5 12547
refl 12543
law 12549
subst 12546 64 59 12548 12550
+ 1 5838
= 12541 12552
spec 65 17 12547
refl 12540
law 12555
subst 12553 7154 70 12554 12556
subst 12542 12543 77 12551 12557
* 5 113
+ 5814 59
= 12559 12560
spec 73 17 5246
spec 12561 5 12562
subst 12539 12540 77 12558 12563
* 12534 1
* 1 12534
= 12565 12566
spec 66 18 1229
spec 12567 1 12568
subst 12536 12537 77 12564 12569
gen 12570
gen 12571
gen 12572
mp 81 12533 12573
intro 12574
* 17 11666
* 17 193
+ 69 12577
= 12576 12578
imp 72 12579
all 12580
* 5 7799
+ 59 12465
= 12582 12583
ind 72
* 17 7769
= 12586 1
= 69 1
+ 59 0
+ 69 0
= 12590 12511
refl 12589
law 12592
subst 12591 0 12465 12480 12593
= 1 12590
add0 59
law 12596
subst 12595 12589 59 12597 12593
subst 12588 12589 12583 12594 12598
= 12586 70
refl 12582
law 12601
subst 12600 7799 1 7803 12602
subst 12587 59 12583 12599 12603
mp 12584 12585 12604
* 112 11680
= 12606 1
* 17 9
s 18
* 112 12609
= 12610 1
+ 68 17
* 112 18
+ 12613 112
= 12614 1
+ 71 17
+ 632 148
+ 12617 112
= 12618 1
+ 70 17
+ 69 12620
+ 148 112
+ 632 12622
+ 632 1
= 12623 12624
* 112 6
= 1 12626
mulS 17 1
law 12628
refl 12577
law 12630
subst 12627 12577 12620 12629 12631
refl 12621
law 12633
subst 12625 12620 12577 12632 12634
+ 12617 1
+ 632 12545
= 12636 12637
+ 1139 5
+ 12639 1
+ 1139 8
= 12640 12641
all 12642
spec 23 69 1229
spec 12643 70 12644
spec 12638 17 12645
subst 12619 12621 12578 12635 12646
= 12614 1680
refl 12612
law 12649
subst 12648 68 71 1229 12650
subst 12615 12616 12578 12647 12651
mulS 17 8
law 12653
subst 12611 12612 12578 12652 12654
= 12606 576
addS 5 1
law 12657
refl 12576
law 12659
subst 12656 11666 9 12658 12660
subst 12607 12608 12578 12655 12661
intro 12662
gen 12663
mp 12581 12605 12664
gen 12665
gen 12666
mp 75 12575 12667
intro 12668
= 12453 10303
imp 65 12670
all 12671
= 12459 48
ind 65
= 12465 1
* 0 5
= 1 12676
spec 49 1 1229
refl 48
law 12679
subst 12677 48 0 12678 12680
subst 12675 0 48 12681 12470
mp 12673 12674 12682
= 12500 1
= 12497 1
+ 64 5
* 6 17
= 1 12687
spec 62 1 1229
spec 61 5 12689
refl 10303
law 12691
subst 12688 10303 12686 12690 12692
= 12497 42
refl 12495
law 12695
subst 12694 59 64 1229 12696
subst 12685 12686 10303 12693 12697
subst 12684 12495 10303 12698 12503
intro 12699
gen 12700
mp 12672 12683 12701
gen 12702
mp 67 12669 12703
intro 12704
* 6 193
+ 12453 193
= 12706 12707
imp 61 12708
all 12709
+ 12459 0
= 10444 12711
ind 61
= 10448 1
+ 12465 0
= 1 12715
add0 12459
law 12717
refl 12711
law 12719
subst 12716 12711 12459 12718 12720
subst 9313 12459 12711 12721 12473
subst 12714 0 12711 12722 10452
mp 12712 12713 12723
* 168 6
= 12725 1
+ 8023 168
= 12727 1
+ 60 6
+ 69 5
+ 12730 168
= 12731 1
+ 60 5
s 12733
+ 12730 17
s 12735
= 12736 1
+ 12495 1
s 12738
+ 12497 5
s 12740
= 12741 1
+ 12495 193
+ 12497 6
= 12744 11668
refl 12743
law 12746
subst 12745 12495 12453 12506 12747
= 1 12744
addS 12495 1
law 12750
subst 12749 12743 12739 12751 12747
subst 12742 12743 12707 12748 12752
= 12736 193
+ 12730 1
+ 12511 5
= 12755 12756
+ 722 1
+ 12624 5
= 12758 12759
all 12760
spec 29 59 1229
spec 12761 1 12762
spec 12757 5 12763
refl 12734
law 12765
subst 12754 12733 12738 12764 12766
subst 12737 12739 12707 12753 12767
addS 60 5
law 12769
subst 12732 12734 12707 12768 12770
= 12727 11672
subst 12772 58 60 1229 10572
subst 12728 12729 12707 12771 12773
mulS 6 1
law 12775
subst 12726 10570 12707 12774 12776
intro 12777
gen 12778
mp 12710 12724 12779
gen 12780
mp 63 12705 12781
intro 12782
* 51 193
= 12784 193
imp 56 12785
all 12786
* 51 0
= 12788 0
ind 56
mul0 51
law 12791
mp 12789 12790 12792
* 51 6
= 12794 1
+ 55 51
+ 343 51
= 12797 1
+ 55 0
s 12799
+ 343 0
s 12801
= 12802 1
s 55
= 344 193
refl 12804
law 12806
subst 12805 55 1 1229 12807
= 12802 193
add0 55
law 12810
refl 12800
law 12812
subst 12809 12799 55 12811 12813
subst 12803 12804 193 12808 12814
addS 55 0
law 12816
subst 12798 12800 193 12815 12817
mulS 51 1
law 12819
subst 12795 12796 193 12818 12820
intro 12821
gen 12822
mp 12787 12793 12823
mp 57 12783 12824
intro 12825
= 5193 1
+ 12459 1
+ 12465 5
= 12829 1
= 12829 13
refl 12828
law 12832
subst 12831 12459 0 12470 12833
subst 12830 2 1 12439 12834
mulS 1 0
law 12836
subst 12827 12828 1 12835 12837
gen 12838
mp 54 12826 12839
intro 12840
* 0 193
= 12842 0
imp 49 12843
all 12844
* 0 0
= 12846 0
ind 49
mul0 0
law 12849
mp 12847 12848 12850
* 0 6
= 12852 1
+ 48 0
+ 12676 0
= 12855 1
add0 48
law 12857
subst 12856 48 0 1229 12858
mulS 0 1
law 12860
subst 12853 12854 0 12859 12861
intro 12862
gen 12863
mp 12845 12851 12864
mp 50 12841 12865
intro 12866
= 113 25
imp 12868 10898
= 128 8
= 127 5
imp 12870 12871
all 12872
spec 40 17 1229
spec 12873 5 12874
spec 12869 1 12875
= 135 1
= 11728 1
spec 14 5 7795
subst 12878 13 8 12879 1229
subst 12877 42 8 12880 11764
mp 36 12876 12881
intro 12882
gen 12883
gen 12884
gen 12885
mp 47 12867 12886
intro 12887
+ 17 193
= 12889 11666
imp 12890 37
imp 38 12891
all 12892
= 7769 7799
imp 12894 104
ind 38
subst 12419 7799 1 7803 1229
subst 2641 7769 1 12897 11685
intro 12898
mp 12895 12896 12899
= 11723 9
inj 25 8
law 12902
+ 112 6
= 12904 1
subst 12905 11666 9 12658 1229
= 1 12904
addS 17 1
law 12908
refl 12889
law 12910
subst 12907 12889 11723 12909 12911
subst 11726 12889 9 12906 12912
mp 12901 12903 12913
mp 36 1229 12914
intro 12915
intro 12916
gen 12917
mp 12893 12900 12918
gen 12919
gen 12920
mp 41 12888 12921
intro 12922
+ 112 18
= 12924 1
+ 12534 5
= 12926 1
+ 5151 1
+ 17 112
+ 12929 1
= 12930 5883
spec 5098 17 5099
spec 12931 1 12932
= 12926 13
spec 1681 5 1682
refl 19
law 12936
subst 12934 18 5151 12935 12937
subst 12927 12928 31 12933 12938
= 1 12926
+ 12534 1
= 12941 5882
spec 1736 5 1737
spec 12942 1 12943
subst 12940 19 20 12944 12937
subst 12925 19 31 12939 12945
gen 12946
gen 12947
gen 12948
mp 35 12923 12949
intro 12950
+ 17 13
+ 135 17
= 1 12953
spec 1736 1 1737
spec 5097 5 12955
refl 26
law 12957
subst 12954 26 12952 12956 12958
= 12924 113
refl 20
law 12961
subst 12960 8 13 5400 12962
subst 12925 12952 26 12959 12963
subst 12927 20 26 12964 12944
gen 12965
gen 12966
gen 12967
mp 30 12951 12968
intro 12969
+ 18 193
+ 17 11666
= 12971 12972
imp 21 12973
all 12974
+ 8 0
+ 5 7799
= 12976 12977
ind 21
+ 18 0
= 12980 1
= 18 25
= 1 7769
refl 7799
law 12984
subst 12983 7799 1 7803 12985
refl 8
law 12987
subst 12982 1 7799 12986 12988
add0 8
law 12990
subst 12981 8 12977 12989 12991
mp 12978 12979 12992
+ 12534 6
= 12994 1
s 19
s 12926
= 12997 1
s 20
s 12924
= 13000 1
+ 17 9
+ 112 12609
= 13003 113
= 1 11680
subst 13005 11666 9 12658 11696
refl 13002
law 13007
subst 13004 9 11666 13006 13008
= 1 13003
addS 17 8
law 13011
subst 13010 13002 12999 13012 13008
subst 13001 13002 12972 13009 13013
= 12997 193
refl 12996
law 13016
subst 13015 19 20 1229 13017
subst 12998 12999 12972 13014 13018
addS 18 1
law 13020
subst 12995 12996 12972 13019 13021
intro 13022
gen 13023
mp 12975 12993 13024
gen 13025
gen 13026
mp 24 12970 13027
intro 13028
= 11666 7741
imp 14 13030
all 13031
= 7799 2
ind 14
+ 0 5
= 1 13035
refl 2
law 13037
subst 13036 2 1 12439 13038
subst 12417 1 2 13039 7803
mp 13033 13034 13040
= 12609 1
s 13
= 1 7744
spec 11 1 1229
spec 10 5 13045
subst 13044 7741 13043 13046 7815
= 12609 193
refl 9
law 13049
subst 13048 8 13 1229 13050
subst 13042 13043 7741 13047 13051
subst 11681 9 7741 13052 12658
intro 13053
gen 13054
mp 13032 13041 13055
gen 13056
mp 16 13029 13057
intro 13058
+ 6 193
s 11666
= 13060 13061
imp 10 13062
all 13063
+ 193 0
= 13065 7800
ind 10
+ 6 0
= 13068 1
subst 11617 1 7799 12986 11642
add0 193
law 13071
subst 13069 193 7800 13070 13072
mp 13066 13067 13073
+ 168 6
= 13075 1
s 7
s 7747
= 13078 1
s 9
s 12609
= 13081 193
refl 13080
law 13083
subst 13082 9 11666 13006 13084
= 13078 193
refl 13077
law 13087
subst 13086 7 9 1229 13088
subst 13079 13080 13061 13085 13089
addS 6 1
law 13091
subst 13076 13077 13061 13090 13092
intro 13093
gen 13094
mp 13064 13074 13095
gen 13096
mp 12 13059 13097
intro 13098
+ 0 193
= 13100 193
imp 3 13101
all 13102
+ 0 0
= 13104 0
ind 3
add0 0
law 13107
mp 13105 13106 13108
+ 0 6
= 13110 1
s 2
s 13035
= 13113 193
refl 13112
law 13115
subst 13114 2 1 1229 13116
addS 0 1
law 13118
subst 13111 13112 193 13117 13119
intro 13120
gen 13121
mp 13103 13109 13122
mp 4 13099 13123"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n1 + n3)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ (n2 * n4)) + n7) = (Nat.succ ((Nat.succ (n1 + n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n1 + n3)) * n6))) + (n2 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n1 + n3))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ (n2 * n4)) + n7) = (Nat.succ ((Nat.succ (n1 + n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n1 + n3)) * n6))) + (n2 * n4)))))))))))))))) :=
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
