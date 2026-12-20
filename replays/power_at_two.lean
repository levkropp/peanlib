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
= 24 2
imp 25 9
all 26
imp 27 9
s 5
+ 29 3
v n3
* 23 31
s 32
= 30 33
imp 34 9
all 35
imp 36 9
v n4
* 3 33
+ 39 5
= 38 40
imp 41 9
all 42
imp 43 9
imp 44 9
imp 37 45
imp 46 9
v n5
* 5 48
s 49
+ 50 3
s 23
* 52 31
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 38 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 47 67
imp 28 68
all 69
all 70
* 31 31
s 72
+ 73 3
s 2
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 72
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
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
all 102"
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
s 51
+ 758 1
* 51 5
s 760
= 759 761
imp 762 89
all 763
imp 764 89
* 1 761
+ 766 51
= 17 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 765 772
imp 773 89
* 5 519
s 775
+ 776 1
s 168
* 778 112
s 779
= 777 780
imp 781 89
all 782
imp 783 89
* 1 780
+ 785 775
= 127 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 784 791
imp 792 89
imp 325 793
imp 683 794
all 795
all 796
imp 679 89
imp 797 798
imp 799 89
imp 800 89
imp 774 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
imp 808 89
s 512
= 169 810
imp 811 89
all 812
imp 813 89
imp 814 794
all 815
all 816
* 112 364
s 818
+ 819 1
s 561
* 821 5
s 822
= 820 823
imp 824 89
all 825
imp 826 89
* 1 823
+ 828 818
= 17 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 827 834
imp 835 89
imp 836 89
imp 817 837
imp 838 89
imp 839 89
imp 774 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 845 89
all 846
imp 847 89
imp 809 848
all 849
all 850
all 851
= 169 0
imp 853 89
all 854
imp 855 89
* 5 364
s 857
+ 858 1
= 859 780
imp 860 89
all 861
imp 862 89
+ 785 857
= 127 864
imp 865 89
all 866
imp 867 89
imp 868 89
imp 863 869
imp 870 89
imp 325 871
imp 856 872
all 873
all 874
imp 774 89
imp 875 876
imp 877 89
imp 878 89
imp 774 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
all 887
= 169 51
imp 889 89
all 890
imp 891 89
imp 892 872
all 893
all 894
* 758 5
s 896
= 665 897
imp 898 89
all 899
imp 900 89
* 1 897
+ 902 112
= 17 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 901 908
imp 909 89
imp 910 89
imp 895 911
imp 912 89
imp 913 89
imp 774 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
all 922
* 5 512
s 924
+ 925 1
= 926 780
imp 927 89
all 928
imp 929 89
+ 785 924
= 127 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 930 936
imp 937 89
imp 325 938
imp 892 939
all 940
all 941
imp 942 911
imp 943 89
imp 944 89
imp 774 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
= 169 758
imp 954 89
all 955
imp 956 89
imp 957 939
all 958
all 959
* 112 127
s 961
+ 962 1
s 758
* 964 5
s 965
= 963 966
imp 967 89
all 968
imp 969 89
* 1 966
+ 971 961
= 17 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 970 977
imp 978 89
imp 979 89
imp 960 980
imp 981 89
imp 982 89
imp 774 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 953 991
hyp
spec 851 1 993
spec 850 51 994
spec 992 1 995
spec 922 1 993
mp 922 996 997
gen 998
intro 999
spec 56 1 993
imp 856 939
all 1002
all 1003
= 665 761
imp 1005 89
all 1006
imp 1007 89
+ 766 112
= 17 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1008 1014
imp 1015 89
imp 1016 89
imp 1004 1017
imp 1018 89
imp 1019 89
imp 774 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
= 963 897
imp 1029 89
all 1030
imp 1031 89
+ 902 961
= 17 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1032 1038
imp 1039 89
imp 1040 89
imp 942 1041
imp 1042 89
imp 1043 89
imp 774 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1028 1052
spec 850 0 994
spec 1053 51 1054
spec 887 1 993
mp 887 1055 1056
subst 953 55 1 1001 1057
gen 1058
mp 923 1000 1059
intro 1060
= 51 767
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 765 1066
imp 1067 89
= 51 318
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 307 1073
imp 1074 89
* 5 127
s 1076
+ 1077 1
= 1078 780
imp 1079 89
all 1080
imp 1081 89
+ 785 1076
= 51 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1082 1088
imp 1089 89
imp 1075 1090
imp 856 1091
all 1092
all 1093
imp 1068 89
imp 1094 1095
imp 1096 89
imp 1097 89
imp 1068 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
spec 885 51 993
* 51 51
s 1105
= 759 1106
imp 1107 89
all 1108
imp 1109 89
* 1 1106
+ 1111 51
= 51 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 1110 1117
imp 1118 89
* 168 51
s 1120
= 7 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 5
= 51 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
* 5 112
s 1135
+ 1136 1
* 778 51
s 1138
= 1137 1139
imp 1140 89
all 1141
imp 1142 89
* 1 1139
+ 1144 1135
= 51 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1143 1150
imp 1151 89
imp 1134 1152
imp 856 1153
all 1154
all 1155
imp 1119 89
imp 1156 1157
imp 1158 89
imp 1159 89
imp 1119 1160
imp 1161 89
spec 1101 51 993
+ 758 0
= 1164 1106
spec 1108 0 993
= 1164 1
+ 51 51
= 1 1106
= 1106 1
= 1 1168
= 1168 1
+ 51 0
s 1173
= 1174 193
add0 51
law 1176
refl 1174
law 1178
subst 1175 1173 51 1177 1179
addS 51 0
law 1181
subst 1172 1174 758 1180 1182
refl 1168
law 1184
subst 1171 1168 758 1183 1185
= 1106 193
spec 56 51 993
refl 1106
law 1189
subst 1187 1105 51 1188 1190
subst 1170 758 1168 1186 1191
subst 1169 1106 1168 1192 1190
+ 1168 0
add0 1168
law 1195
+ 1 0
= 1164 1197
refl 1164
law 1199
subst 1198 758 1168 1186 1200
subst 1167 1194 1168 1196 1201
subst 1167 1168 1106 1193 1202
mp 1165 1166 1203
intro 1204
mp 1110 993 1205
* 0 1106
+ 1207 51
= 51 1208
spec 1114 0 993
= 1 1208
= 1208 1
+ 0 51
spec 3 51 993
+ 1 51
= 1208 1215
= 1207 1
* 0 1168
spec 49 1168 993
= 1207 48
refl 1207
law 1221
subst 1220 1106 1168 1192 1222
subst 1217 1218 0 1219 1223
refl 1208
law 1225
subst 1216 1207 0 1224 1226
subst 1212 1213 51 1214 1227
subst 1211 1208 51 1228 1226
mp 1209 1210 1229
intro 1230
mp 1116 1206 1231
intro 1232
mp 1119 993 1233
= 169 17
imp 1235 89
all 1236
imp 1237 89
spec 181 5 993
= 2 17
imp 1240 89
all 1241
imp 1242 89
= 665 0
imp 1244 89
all 1245
imp 1246 89
= 665 5
imp 1248 89
all 1249
imp 1250 89
imp 97 1251
imp 1247 1252
= 562 17
imp 1254 89
all 1255
imp 1256 89
= 562 5
imp 1258 89
all 1259
imp 1260 89
imp 108 1261
imp 1257 1262
all 1263
spec 125 6 993
spec 1264 0 1265
spec 1253 5 1266
mp 856 1267 993
spec 97 5 993
mp 1243 1268 1269
mp 1238 1239 1270
intro 1271
dne 1272
intro 1273
intro 1274
gen 1275
gen 1276
mp 1156 993 1277
mp 1119 1278 1233
intro 1279
mp 1159 1234 1280
intro 1281
mp 1162 1163 1282
intro 1283
mp 1103 1104 1284
intro 1285
gen 1286
mp 888 1061 1287
intro 1288
s 519
= 169 1290
imp 1291 89
all 1292
imp 1293 89
* 5 690
s 1295
+ 1296 1
= 1297 780
imp 1298 89
all 1299
imp 1300 89
+ 785 1295
= 127 1302
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 1301 1307
imp 1308 89
imp 325 1309
imp 1294 1310
all 1311
all 1312
* 127 512
s 1314
+ 1315 1
s 563
* 1317 5
s 1318
= 1316 1319
imp 1320 89
all 1321
imp 1322 89
* 1 1319
+ 1324 1314
= 17 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1323 1330
imp 1331 89
imp 1332 89
imp 1313 1333
imp 1334 89
imp 1335 89
imp 774 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
s 690
= 169 1345
imp 1346 89
all 1347
imp 1348 89
* 5 723
s 1350
+ 1351 1
= 1352 780
imp 1353 89
all 1354
imp 1355 89
+ 785 1350
= 127 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1356 1362
imp 1363 89
imp 325 1364
imp 1349 1365
all 1366
all 1367
* 364 519
s 1369
+ 1370 1
s 810
* 1372 5
s 1373
= 1371 1374
imp 1375 89
all 1376
imp 1377 89
* 1 1374
+ 1379 1369
= 17 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1378 1385
imp 1386 89
imp 1387 89
imp 1368 1388
imp 1389 89
imp 1390 89
imp 774 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
= 7 381
imp 1400 89
all 1401
imp 1402 89
* 1 381
+ 1404 5
= 512 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1403 1410
imp 1411 89
imp 1412 325
imp 1349 1413
all 1414
all 1415
imp 1416 89
imp 1387 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
s 1290
* 1425 5
s 1426
= 665 1427
imp 1428 89
all 1429
imp 1430 89
* 1 1427
+ 1432 112
= 17 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1431 1438
imp 1439 89
s 723
= 169 1441
imp 1442 89
all 1443
imp 1444 89
imp 528 325
imp 1445 1446
all 1447
all 1448
imp 1449 89
imp 1440 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
* 17 127
= 723 692
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 689 1464
imp 1465 89
imp 1466 325
imp 683 1467
all 1468
all 1469
imp 1470 89
imp 679 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
all 1479
all 1480
spec 715 5 993
spec 1481 1 1482
spec 713 283 1483
spec 1458 1459 1484
v n10
* 5 1486
s 1487
+ 1488 1
= 1489 780
imp 1490 89
all 1491
imp 1492 89
+ 785 1487
= 127 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1493 1499
imp 1500 89
imp 325 1501
imp 1445 1502
all 1503
all 1504
* 512 690
s 1506
+ 1507 1
= 1508 1427
imp 1509 89
all 1510
imp 1511 89
+ 1432 1506
= 17 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1512 1518
imp 1519 89
imp 1520 89
imp 1505 1521
imp 1522 89
imp 1523 89
imp 774 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
s 1486
= 169 1533
imp 1534 89
all 1535
imp 1536 89
v n11
* 5 1538
s 1539
+ 1540 1
= 1541 780
imp 1542 89
all 1543
imp 1544 89
+ 785 1539
= 127 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
imp 325 1553
imp 1537 1554
all 1555
all 1556
* 519 723
s 1558
+ 1559 1
s 1345
* 1561 5
s 1562
= 1560 1563
imp 1564 89
all 1565
imp 1566 89
* 1 1563
+ 1568 1558
= 17 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
imp 1576 89
imp 1557 1577
imp 1578 89
imp 1579 89
imp 774 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
= 112 767
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
imp 765 1593
imp 1594 89
= 364 318
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 307 1600
imp 1601 89
= 364 1494
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1493 1607
imp 1608 89
imp 1602 1609
imp 1445 1610
all 1611
all 1612
= 112 1513
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1512 1618
imp 1619 89
imp 1620 89
imp 1613 1621
imp 1622 89
imp 1623 89
imp 1595 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
spec 1586 5 993
spec 1627 1 993
* 51 112
s 1632
= 759 1633
imp 1634 89
all 1635
imp 1636 89
* 1 1633
+ 1638 51
= 127 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1637 1644
imp 1645 89
= 216 810
imp 1647 89
all 1648
imp 1649 89
= 216 1290
imp 1651 89
all 1652
imp 1653 89
* 51 127
s 1655
= 7 1656
imp 1657 89
all 1658
imp 1659 89
* 1 1656
+ 1661 5
= 364 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1660 1667
imp 1668 89
* 51 17
s 1670
= 7 1671
imp 1672 89
all 1673
imp 1674 89
* 1 1671
+ 1676 5
= 112 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1675 1682
imp 1683 89
imp 1669 1684
imp 1654 1685
spec 1415 0 993
spec 1686 51 1687
spec 220 364 993
mp 1650 1688 1689
mp 1646 1690 993
mp 774 993 1691
= 5 519
imp 1693 89
= 169 690
imp 1695 89
all 1696
imp 1697 89
* 778 364
s 1699
= 1352 1700
imp 1701 89
all 1702
imp 1703 89
* 1 1700
+ 1705 1350
= 512 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1704 1711
imp 1712 89
+ 778 1
= 1714 1345
imp 1715 89
all 1716
imp 1717 89
s 283
+ 1719 1
= 1720 1441
imp 1721 89
all 1722
imp 1723 89
* 1719 512
s 1725
= 7 1726
imp 1727 89
all 1728
imp 1729 89
* 1 1726
+ 1731 5
= 519 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1730 1737
imp 1738 89
* 1719 127
s 1740
= 7 1741
imp 1742 89
all 1743
imp 1744 89
* 1 1741
+ 1746 5
= 364 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1745 1752
imp 1753 89
imp 1739 1754
imp 1724 1755
* 1 690
imp 699 1412
imp 1537 1758
all 1759
spec 1760 6 993
spec 1756 1757 1761
= 1720 6
imp 1763 89
all 1764
imp 1765 89
imp 1251 1766
spec 175 6 993
spec 1767 519 1768
mp 1698 1769 993
mp 1718 1762 1770
= 665 723
imp 1772 89
all 1773
imp 1774 89
* 283 512
s 1776
= 7 1777
imp 1778 89
all 1779
imp 1780 89
* 1 1777
+ 1782 5
= 519 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1781 1788
imp 1789 89
= 1489 1726
imp 1791 89
all 1792
imp 1793 89
+ 1731 1487
= 519 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1794 1800
imp 1801 89
imp 1790 1802
imp 1775 1803
= 169 1486
imp 1805 89
all 1806
imp 1807 89
* 778 519
s 1809
= 1541 1810
imp 1811 89
all 1812
imp 1813 89
* 1 1810
+ 1815 1539
= 690 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1814 1821
imp 1822 89
imp 699 1823
imp 1808 1824
all 1825
spec 1826 5 993
spec 1804 1 1827
mp 1698 1828 993
all 1760
s 1538
= 169 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 733
all 1836
all 1837
= 665 1441
imp 1839 89
all 1840
imp 1841 89
imp 624 1790
imp 1842 1843
imp 1838 1844
v n12
s 1846
= 169 1847
imp 1848 89
all 1849
imp 1850 89
* 168 723
s 1852
= 7 1853
imp 1854 89
all 1855
imp 1856 89
* 1 1853
+ 1858 5
= 1486 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1857 1864
imp 1865 89
imp 1866 699
imp 1851 1867
all 1868
all 1869
imp 1412 699
imp 1537 1871
imp 1870 1872
all 1873
* 168 1486
s 1875
= 7 1876
imp 1877 89
all 1878
imp 1879 89
* 1 1876
+ 1881 5
= 1538 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1880 1887
imp 1888 89
imp 1889 732
imp 511 1890
all 1891
all 1892
imp 528 732
imp 740 1894
imp 1893 1895
all 1896
all 1897
* 168 1538
s 1899
= 7 1900
imp 1901 89
all 1902
imp 1903 89
* 1 1900
+ 1905 5
= 1846 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1904 1911
imp 1912 89
= 1486 521
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 518 1918
imp 1919 89
imp 1913 1920
imp 511 1921
all 1922
all 1923
= 690 643
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 641 1929
imp 1930 89
imp 1931 1866
imp 740 1932
imp 1924 1933
all 1934
all 1935
all 1936
* 168 1846
s 1938
= 7 1939
imp 1940 89
all 1941
imp 1942 89
v n13
* 1 1939
+ 1945 5
= 1944 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1943 1951
imp 1952 89
imp 1953 528
imp 511 1954
all 1955
all 1956
imp 747 1889
imp 740 1958
imp 1957 1959
all 1960
all 1961
all 1962
all 1963
v n14
= 1965 725
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 722 1970
imp 1971 89
imp 1972 528
imp 511 1973
all 1974
all 1975
= 1846 521
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 518 1981
imp 1982 89
imp 747 1983
imp 740 1984
imp 1976 1985
all 1986
all 1987
all 1988
all 1989
all 1990
spec 756 364 993
spec 1991 127 1992
spec 1964 112 1993
spec 1937 17 1994
spec 1898 1290 1995
spec 1874 5 1996
spec 1845 1 1997
mp 1830 1998 993
mp 1349 1999 993
mp 325 2000 993
mp 1412 1829 2001
mp 1713 1771 2002
intro 2003
= 25 690
imp 2005 89
all 2006
imp 2007 89
= 17 1
imp 2009 89
imp 2010 1251
imp 121 2011
spec 210 5 993
spec 2012 519 2013
= 665 6
imp 2015 89
all 2016
imp 2017 89
imp 2018 121
spec 252 5 993
spec 2019 519 2020
mp 1349 2021 993
mp 2008 2014 2022
mp 1694 2023 993
mp 1698 2004 2024
mp 1364 993 2025
intro 2026
* 17 1486
s 2028
+ 2029 1
s 6
* 2031 127
s 2032
= 2030 2033
imp 2034 89
all 2035
imp 2036 89
* 1 2033
+ 2038 2028
= 364 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2037 2044
imp 2045 89
= 1 17
refl 5
law 2048
subst 2047 5 519 993 2049
s 1441
* 2051 127
s 2052
= 1489 2053
imp 2054 89
all 2055
imp 2056 89
* 1 2053
+ 2058 1487
= 364 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2057 2064
imp 2065 89
* 1345 112
s 2067
= 7 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 5
= 127 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
+ 1290 1
= 2082 2068
imp 2083 89
all 2084
imp 2085 89
+ 2073 519
= 127 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2086 2092
imp 2093 89
+ 1345 1
* 1441 127
s 2096
= 2095 2097
imp 2098 89
all 2099
imp 2100 89
* 1 2097
+ 2102 690
= 364 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2101 2108
imp 2109 89
= 7 2097
imp 2111 89
all 2112
imp 2113 89
+ 2102 5
= 364 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2114 2120
imp 2121 89
= 519 1
imp 2122 2123
imp 2110 2124
* 1533 364
s 2126
= 169 2127
imp 2128 89
all 2129
imp 2130 89
* 1 2127
+ 2132 17
= 512 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2131 2138
imp 2139 89
= 7 2127
imp 2141 89
all 2142
imp 2143 89
+ 2132 5
= 512 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2144 2150
imp 2151 89
imp 2152 104
imp 2140 2153
all 2154
= 169 1777
imp 2156 89
all 2157
imp 2158 89
+ 1782 17
= 519 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 2159 2165
imp 2166 89
imp 1790 104
imp 2167 2168
all 2169
all 2170
= 690 462
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 460 2176
imp 2177 89
= 690 617
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 616 2183
imp 2184 89
imp 2185 104
imp 2178 2186
all 2187
all 2188
all 2189
spec 630 112 993
spec 2190 17 2191
spec 2171 519 2192
spec 2155 512 2193
spec 2125 1 2194
* 1345 364
s 2196
= 2082 2197
imp 2198 89
all 2199
imp 2200 89
* 1 2197
+ 2202 519
= 512 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 2201 2208
imp 2209 89
= 2095 1345
imp 2211 89
all 2212
imp 2213 89
+ 1441 1
= 2215 1441
imp 2216 89
all 2217
imp 2218 89
* 1441 512
s 2220
= 7 2221
imp 2222 89
all 2223
imp 2224 89
* 1 2221
+ 2226 5
= 519 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2225 2232
imp 2233 89
imp 2234 2122
imp 2219 2235
spec 1760 519 993
spec 2236 512 2237
spec 92 1290 993
mp 2214 2238 2239
mp 2210 2240 993
mp 2094 2195 2241
= 169 425
imp 2243 89
all 2244
imp 2245 89
* 1 425
+ 2247 17
= 364 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2246 2253
imp 2254 89
subst 2255 5 519 993 993
mp 2081 2242 2256
subst 2066 512 1 2257 993
subst 2046 519 5 2050 2258
mp 1364 993 2259
intro 2260
mp 1694 2027 2261
intro 2262
dne 2263
intro 2264
intro 2265
gen 2266
gen 2267
mp 1368 993 2268
mp 1387 2269 993
intro 2270
mp 1390 1692 2271
intro 2272
mp 1393 1631 2273
intro 2274
mp 1629 1630 2275
intro 2276
intro 2277
mp 1416 993 993
intro 2279
intro 2280
mp 1418 993 2281
intro 2282
dne 2283
mp 1416 2278 2284
intro 2285
mp 1387 993 993
intro 2287
intro 2288
mp 1418 993 2289
intro 2290
dne 2291
mp 1387 2286 2292
intro 2293
mp 1419 2294 993
mp 1588 993 2295
intro 2296
gen 2297
mp 1421 993 2298
intro 2299
dne 2300
mp 1532 993 2301
intro 2302
gen 2303
mp 1424 1485 2304
intro 2305
dne 2306
intro 2307
mp 679 993 993
intro 2309
intro 2310
mp 799 993 2311
intro 2312
dne 2313
mp 679 2308 2314
intro 2315
mp 797 993 993
intro 2317
intro 2318
mp 799 993 2319
intro 2320
dne 2321
mp 797 2316 2322
intro 2323
mp 800 993 993
intro 2325
intro 2326
mp 802 993 2327
intro 2328
dne 2329
mp 800 2324 2330
intro 2331
mp 774 993 993
intro 2333
intro 2334
mp 802 993 2335
intro 2336
dne 2337
mp 774 2332 2338
intro 2339
mp 803 2340 993
mp 1399 993 2341
intro 2342
gen 2343
mp 805 993 2344
intro 2345
dne 2346
mp 1344 993 2347
intro 2348
gen 2349
mp 808 993 2350
intro 2351
dne 2352
intro 2353
gen 2354
gen 2355
gen 2356
mp 852 1289 2357
intro 2358
* 283 519
s 2360
= 7 2361
imp 2362 89
all 2363
imp 2364 89
* 1 2361
+ 2366 5
= 690 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2365 2372
imp 2373 89
imp 2374 89
all 2375
imp 732 89
all 2377
imp 2378 89
= 1486 318
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 307 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
all 2389
spec 335 512 993
spec 2390 364 2391
spec 2379 5 2392
= 169 2361
imp 2394 89
all 2395
imp 2396 89
+ 2366 17
= 690 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2397 2403
imp 2404 89
* 561 690
s 2406
= 7 2407
imp 2408 89
all 2409
imp 2410 89
* 1 2407
+ 2412 5
= 723 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2411 2418
imp 2419 89
= 169 384
imp 2421 89
all 2422
imp 2423 89
* 1 384
+ 2425 17
= 512 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2424 2431
imp 2432 89
= 7 384
imp 2434 89
all 2435
imp 2436 89
+ 2425 5
= 512 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2437 2443
imp 2444 89
* 561 512
s 2446
= 169 2447
imp 2448 89
all 2449
imp 2450 89
* 1 2447
+ 2452 17
= 519 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2451 2458
imp 2459 89
= 7 2447
imp 2461 89
all 2462
imp 2463 89
+ 2452 5
= 519 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2464 2470
imp 2471 89
imp 2472 104
imp 2460 2473
* 563 519
s 2475
= 169 2476
imp 2477 89
all 2478
imp 2479 89
* 1 2476
+ 2481 17
= 690 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2480 2487
imp 2488 89
= 7 2476
imp 2490 89
all 2491
imp 2492 89
+ 2481 5
= 690 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2493 2499
imp 2500 89
imp 2501 104
imp 2489 2502
all 2503
* 283 690
s 2505
= 169 2506
imp 2507 89
all 2508
imp 2509 89
* 1 2506
+ 2511 17
= 723 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2510 2517
imp 2518 89
= 7 2506
imp 2520 89
all 2521
imp 2522 89
+ 2511 5
= 723 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2523 2529
imp 2530 89
imp 2531 104
imp 2519 2532
all 2533
all 2534
= 1486 462
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 460 2540
imp 2541 89
= 1486 617
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 616 2547
imp 2548 89
imp 2549 104
imp 2542 2550
all 2551
all 2552
all 2553
spec 630 364 993
spec 2554 127 2555
spec 2535 17 2556
spec 2504 1 2557
spec 2474 5 2558
= 665 127
imp 2560 89
all 2561
imp 2562 89
= 562 364
imp 2564 89
all 2565
imp 2566 89
imp 2420 2472
imp 2567 2568
imp 683 1867
all 2570
spec 2571 17 993
spec 2569 1 2572
mp 2563 2573 993
mp 2374 2574 993
mp 2445 2559 2575
mp 2433 2576 993
subst 2420 1 5 2577 993
mp 2405 993 2578
intro 2579
gen 2580
mp 2376 2393 2581
intro 2582
dne 2583
intro 2584
intro 2585
intro 2586
gen 2587
gen 2588
gen 2589
gen 2590
gen 2591
gen 2592
gen 2593
mp 757 2359 2594
intro 2595
imp 363 268
imp 229 2597
all 2598
+ 364 17
+ 2600 1
= 2601 5
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2599 2606
imp 2607 89
imp 2608 89
imp 229 2609
imp 2610 89
imp 2611 89
all 2612
+ 512 112
+ 2614 1
= 2615 5
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 271 2620
imp 2621 89
imp 2622 89
imp 229 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
spec 281 113 993
spec 2628 5 2629
* 563 5
s 2631
= 562 2632
imp 2633 89
all 2634
imp 2635 89
* 1 2632
+ 2637 127
= 17 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2636 2643
imp 2644 89
= 169 519
imp 2646 89
all 2647
imp 2648 89
imp 732 325
imp 2649 2650
all 2651
all 2652
imp 2653 89
imp 2645 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 699 650
imp 683 2663
all 2664
all 2665
imp 2666 89
all 2667
+ 364 1
= 2669 5
imp 2670 89
all 2671
imp 2672 89
= 8 364
imp 2674 89
all 2675
imp 2676 89
imp 2677 268
imp 229 2678
all 2679
+ 512 1
= 2681 5
imp 2682 89
all 2683
imp 2684 89
imp 732 650
imp 2649 2686
all 2687
all 2688
imp 2689 89
all 2690
imp 2691 89
imp 2685 2692
imp 2680 2693
imp 229 2694
+ 519 1
= 2696 5
imp 2697 89
all 2698
imp 2699 89
imp 1866 650
imp 511 2701
all 2702
all 2703
imp 2704 89
all 2705
imp 2706 89
imp 2700 2707
imp 271 2708
imp 229 2709
all 2710
+ 690 1
= 2712 5
imp 2713 89
all 2714
imp 2715 89
= 1538 521
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 518 2721
imp 2722 89
imp 2723 650
imp 511 2724
all 2725
all 2726
imp 2727 89
all 2728
imp 2729 89
imp 2716 2730
imp 271 2731
imp 229 2732
all 2733
all 2734
spec 663 127 993
spec 2735 112 2736
spec 2711 17 2737
spec 2695 1 2738
mp 229 2739 993
mp 2599 2740 993
= 2669 2600
imp 2742 89
all 2743
imp 2744 89
= 2681 2614
imp 2746 89
all 2747
imp 2748 89
imp 2619 2685
imp 2749 2750
= 2696 17
imp 2752 89
all 2753
imp 2754 89
imp 108 2700
imp 2755 2756
all 2757
+ 127 5
spec 125 127 993
spec 2758 2759 2760
spec 2751 1 2761
= 2759 2759
spec 2743 5 993
refl 2759
law 2765
mp 2763 2764 2766
intro 2767
mp 2745 2762 2768
mp 2605 2769 993
mp 2673 2741 2770
+ 563 1
* 810 5
s 2773
= 2772 2774
imp 2775 89
all 2776
imp 2777 89
* 1 2774
+ 2779 364
= 17 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2778 2785
imp 2786 89
imp 1866 325
imp 1698 2788
all 2789
all 2790
imp 2791 89
imp 2787 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
* 563 112
s 2801
= 562 2802
imp 2803 89
all 2804
imp 2805 89
* 1 2802
+ 2807 127
= 5 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2806 2813
imp 2814 89
= 127 1405
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 1403 2820
imp 2821 89
= 112 1405
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 1403 2827
imp 2828 89
imp 2822 2829
imp 2649 2830
all 2831
all 2832
imp 2833 89
imp 2815 2834
imp 2835 89
imp 2836 89
all 2837
imp 2677 416
imp 229 2839
all 2840
= 8 512
imp 2842 89
all 2843
imp 2844 89
imp 2845 497
imp 229 2846
all 2847
* 810 127
s 2849
= 169 2850
imp 2851 89
all 2852
imp 2853 89
* 1 2850
+ 2855 17
= 5 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2854 2861
imp 2862 89
= 364 521
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 518 2868
imp 2869 89
imp 2870 535
imp 1698 2871
all 2872
all 2873
imp 2874 89
imp 2863 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 264 2880
imp 2848 2881
imp 493 2882
imp 264 368
imp 229 2884
all 2885
= 5 2426
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 2424 2891
imp 2892 89
= 512 692
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 689 2898
imp 2899 89
= 112 692
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 689 2905
imp 2906 89
imp 2900 2907
imp 511 2908
all 2909
all 2910
imp 2911 89
imp 2893 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 363 2917
imp 2886 2918
imp 359 2919
all 2920
spec 551 1 993
spec 550 5 2922
spec 2921 112 2923
spec 2883 17 2924
mp 225 2925 993
mp 2841 2926 993
= 2615 17
imp 2928 89
all 2929
imp 2930 89
= 113 2614
imp 2932 89
all 2933
imp 2934 89
+ 519 127
= 128 2936
imp 2937 89
all 2938
imp 2939 89
+ 2936 1
= 2941 5
imp 2942 89
all 2943
imp 2944 89
imp 2945 635
imp 2940 2946
= 2669 17
imp 2948 89
all 2949
imp 2950 89
imp 108 2673
imp 2951 2952
all 2953
spec 125 17 993
spec 2954 2600 2955
spec 2947 5 2956
+ 17 364
= 2958 2600
spec 2933 364 993
+ 1 112
= 113 2961
spec 15 17 993
spec 2962 364 2963
mp 2959 2960 2964
intro 2965
mp 2935 2957 2966
mp 2931 2967 993
mp 117 2927 2968
+ 810 1
* 1290 5
s 2971
= 2970 2972
imp 2973 89
all 2974
imp 2975 89
* 1 2972
+ 2977 512
= 17 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2976 2983
imp 2984 89
= 169 723
imp 2986 89
all 2987
imp 2988 89
imp 1889 325
imp 2989 2990
all 2991
all 2992
imp 2993 89
imp 2985 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
spec 3000 1 993
imp 732 2829
imp 2649 3004
all 3005
all 3006
imp 3007 89
imp 2815 3008
imp 3009 89
spec 2795 17 993
mp 2815 993 993
= 665 690
imp 3013 89
all 3014
imp 3015 89
= 364 1783
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 1781 3021
imp 3022 89
= 127 1783
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 1781 3028
imp 3029 89
imp 3023 3030
imp 3016 3031
= 364 692
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 689 3037
imp 3038 89
imp 2900 3039
imp 2989 3040
all 3041
spec 3042 5 993
spec 3032 1 3043
mp 2649 3044 993
* 283 723
s 3046
= 7 3047
imp 3048 89
all 3049
imp 3050 89
* 1 3047
+ 3052 5
= 1486 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3051 3058
imp 3059 89
imp 3060 3023
imp 3016 3061
imp 1889 2900
imp 2989 3063
all 3064
spec 3065 5 993
spec 3062 1 3066
mp 2649 3067 993
mp 732 3068 993
mp 2822 3045 3069
intro 3070
intro 3071
gen 3072
gen 3073
mp 3007 3012 3074
intro 3075
mp 3010 3011 3076
intro 3077
mp 2797 3003 3078
intro 3079
intro 3080
mp 2833 993 993
intro 3082
intro 3083
mp 2835 993 3084
intro 3085
dne 3086
mp 2833 3081 3087
intro 3088
intro 3012
intro 3090
mp 2835 993 3091
intro 3092
dne 3093
mp 2815 3089 3094
intro 3095
mp 2836 3096 993
mp 3002 993 3097
intro 3098
gen 3099
mp 2838 2969 3100
intro 3101
dne 3102
mp 2800 993 3103
intro 3104
gen 3105
mp 2668 2771 3106
intro 3107
dne 3108
intro 3109
mp 2605 993 993
intro 3111
intro 3112
mp 2607 993 3113
intro 3114
dne 3115
mp 2605 3110 3116
intro 3117
mp 2599 993 993
intro 3119
intro 3120
mp 2607 993 3121
intro 3122
dne 3123
mp 2599 3118 3124
intro 3125
mp 2608 993 993
intro 3127
intro 3128
mp 2610 993 3129
intro 3130
dne 3131
mp 2608 3126 3132
intro 3133
mp 229 993 993
intro 3135
intro 3136
mp 2610 993 3137
intro 3138
dne 3139
mp 229 3134 3140
intro 3141
mp 2611 3142 993
mp 2662 993 3143
intro 3144
gen 3145
mp 2613 2630 3146
intro 3147
dne 3148
gen 3149
gen 3150
gen 3151
gen 3152
mp 716 2596 3153
intro 3154
= 169 127
imp 3156 89
all 3157
imp 3158 89
imp 699 2829
imp 3159 3160
all 3161
all 3162
imp 3163 89
all 3164
imp 3165 89
imp 264 3166
all 3167
= 25 17
imp 3169 89
all 3170
imp 3171 89
spec 3167 5 993
spec 92 5 993
mp 3172 3173 3174
intro 3175
= 169 561
imp 3177 89
all 3178
imp 3179 89
imp 3180 3160
all 3181
all 3182
imp 3183 89
all 3184
imp 3185 89
imp 423 3186
imp 3167 3187
all 3188
imp 856 651
all 3190
all 3191
imp 3192 89
all 3193
imp 3194 89
imp 1243 3195
ind 3167
= 0 318
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 307 3202
imp 3203 89
imp 1412 3204
imp 856 3205
all 3206
all 3207
spec 3193 0 993
mp 3208 3209 1277
intro 3210
intro 3211
mp 3196 3197 3212
mp 264 993 993
= 169 563
imp 3215 89
all 3216
imp 3217 89
imp 732 535
imp 3218 3219
all 3220
all 3221
imp 3222 89
all 3223
imp 3224 89
imp 1790 89
all 3226
imp 699 89
all 3228
imp 3229 89
= 723 318
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 307 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
all 3240
spec 335 364 993
spec 3241 127 3242
spec 3230 5 3243
imp 1866 2907
imp 814 3245
all 3246
all 3247
imp 3248 89
all 3249
imp 3250 89
* 561 364
s 3252
= 169 3253
imp 3254 89
all 3255
imp 3256 89
* 1 3253
+ 3258 17
= 5 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 3257 3264
imp 3265 89
imp 3039 2907
imp 683 3267
all 3268
all 3269
imp 3270 89
imp 3266 3271
imp 3272 89
imp 3273 89
all 3274
= 216 364
imp 3276 89
all 3277
imp 3278 89
= 59 512
imp 3280 89
all 3281
imp 3282 89
imp 2677 3283
imp 229 3284
all 3285
* 563 512
s 3287
= 169 3288
imp 3289 89
all 3290
imp 3291 89
* 1 3288
+ 3293 17
= 5 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3292 3299
imp 3300 89
= 512 725
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 722 3306
imp 3307 89
= 112 725
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 722 3313
imp 3314 89
imp 3308 3315
imp 2649 3316
all 3317
all 3318
imp 3319 89
imp 3301 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 2677 3325
imp 3286 3326
imp 3279 3327
= 216 512
imp 3329 89
all 3330
imp 3331 89
= 59 519
imp 3333 89
all 3334
imp 3335 89
imp 264 3336
imp 229 3337
all 3338
= 5 2398
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 2397 3344
imp 3345 89
= 519 1859
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 1857 3351
imp 3352 89
= 112 1859
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 1857 3358
imp 3359 89
imp 3353 3360
imp 511 3361
all 3362
all 3363
imp 3364 89
imp 3346 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 2845 3370
imp 3339 3371
imp 3332 3372
all 3373
= 690 521
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
imp 518 3379
imp 3380 89
imp 3381 535
imp 511 3382
all 3383
all 3384
imp 3385 89
imp 507 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 264 3391
imp 500 3392
imp 493 3393
all 3394
all 3395
spec 551 5 993
spec 3396 112 3397
spec 3374 17 3398
spec 3328 1 3399
mp 359 3400 993
= 8 519
imp 3402 89
all 3403
imp 3404 89
imp 3405 3283
imp 229 3406
spec 3407 1 993
mp 229 3408 993
= 128 512
imp 3410 89
all 3411
imp 3412 89
= 25 364
imp 3414 89
all 3415
imp 3416 89
imp 2673 108
imp 3417 3418
spec 125 1 993
spec 124 112 3420
spec 3419 364 3421
mp 363 3422 993
mp 3413 3423 993
mp 2845 3409 3424
intro 3425
intro 3426
gen 3427
mp 371 3401 3428
= 2696 127
imp 3430 89
all 3431
imp 3432 89
imp 2716 108
imp 2008 3434
spec 124 512 3420
spec 3435 112 3436
* 561 519
s 3438
= 7 3439
imp 3440 89
all 3441
imp 3442 89
* 1 3439
+ 3444 5
= 690 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3443 3450
imp 3451 89
= 8 690
imp 3453 89
all 3454
imp 3455 89
imp 3452 3456
= 8 723
imp 3458 89
all 3459
imp 3460 89
imp 732 3461
all 3462
= 8 1486
imp 3464 89
all 3465
imp 3466 89
imp 2386 3467
all 3468
all 3469
spec 556 512 993
spec 3470 364 3471
spec 3463 17 3472
spec 3457 1 3473
mp 1790 3474 993
mp 3405 3437 3475
mp 3433 3476 993
mp 363 3429 3477
imp 1889 3315
imp 1294 3479
all 3480
all 3481
imp 3482 89
all 3483
imp 3484 89
spec 3483 1 993
= 5 364
imp 3487 89
= 665 519
imp 3489 89
all 3490
imp 3491 89
= 512 2524
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 2523 3497
imp 3498 89
= 127 2524
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 2523 3504
imp 3505 89
imp 3499 3506
imp 3492 3507
= 364 1859
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 1857 3513
imp 3514 89
imp 3353 3515
imp 1698 3516
all 3517
spec 3518 5 993
spec 3508 1 3519
mp 683 3520 993
* 283 1486
s 3522
= 7 3523
imp 3524 89
all 3525
imp 3526 89
* 1 3523
+ 3528 5
= 1538 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3527 3534
imp 3535 89
imp 3536 3499
imp 3492 3537
imp 1913 3353
imp 1698 3539
all 3540
spec 3541 5 993
spec 3538 1 3542
mp 683 3543 993
mp 1866 3544 993
mp 3039 3521 3545
intro 3546
= 25 512
imp 3548 89
all 3549
imp 3550 89
spec 2012 364 2013
spec 2019 364 2020
mp 814 3553 993
mp 3551 3552 3554
mp 3488 3555 993
mp 683 3547 3556
mp 2907 993 3557
intro 3558
* 6 690
s 3560
= 169 3561
imp 3562 89
all 3563
imp 3564 89
* 1 3561
+ 3566 17
= 127 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3565 3572
imp 3573 89
subst 2047 5 364 993 2049
* 810 723
s 3576
= 7 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 5
= 1486 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
* 1290 690
s 3591
= 7 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 5
= 127 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
= 562 3577
imp 3606 89
all 3607
imp 3608 89
+ 3582 127
= 1486 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3609 3615
imp 3616 89
* 1290 1486
s 3618
= 2772 3619
imp 3620 89
all 3621
imp 3622 89
* 1 3619
+ 3624 364
= 1538 3625
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 3623 3630
imp 3631 89
= 7 3619
imp 3633 89
all 3634
imp 3635 89
+ 3624 5
= 1538 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3636 3642
imp 3643 89
= 127 1
imp 3644 3645
imp 3632 3646
* 1345 1538
s 3648
= 169 3649
imp 3650 89
all 3651
imp 3652 89
* 1 3649
+ 3654 17
= 1846 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3653 3660
imp 3661 89
= 7 3649
imp 3663 89
all 3664
imp 3665 89
+ 3654 5
= 1846 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 3666 3672
imp 3673 89
imp 3674 104
imp 3662 3675
all 3676
* 283 1846
s 3678
= 169 3679
imp 3680 89
all 3681
imp 3682 89
* 1 3679
+ 3684 17
= 1944 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3683 3690
imp 3691 89
= 7 3679
imp 3693 89
all 3694
imp 3695 89
+ 3684 5
= 1944 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3696 3702
imp 3703 89
imp 3704 104
imp 3692 3705
all 3706
all 3707
= 1965 462
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 460 3713
imp 3714 89
= 1965 617
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 616 3720
imp 3721 89
imp 3722 104
imp 3715 3723
all 3724
all 3725
all 3726
spec 630 723 993
spec 3727 690 3728
spec 3708 364 3729
spec 3677 112 3730
spec 3647 1 3731
mp 3617 3732 993
mp 3590 3733 993
subst 3605 112 1 3734 993
intro 3735
* 6 1486
s 3737
= 169 3738
imp 3739 89
all 3740
imp 3741 89
* 1 3738
+ 3743 17
= 1538 3744
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
imp 3742 3749
imp 3750 89
= 1 512
refl 364
law 3753
subst 3752 364 5 3575 3754
subst 3751 5 364 3755 993
mp 3590 3736 3756
subst 3574 364 5 3575 3757
mp 2907 993 3758
intro 3759
mp 3488 3559 3760
intro 3761
dne 3762
intro 3763
intro 3764
gen 3765
gen 3766
mp 3248 3486 3767
intro 3768
intro 3769
mp 3270 993 993
intro 3771
intro 3772
mp 3272 993 3773
intro 3774
dne 3775
mp 3270 3770 3776
intro 3777
mp 3266 993 993
intro 3779
intro 3780
mp 3272 993 3781
intro 3782
dne 3783
mp 3266 3778 3784
intro 3785
mp 3273 3786 993
mp 3485 993 3787
intro 3788
gen 3789
mp 3275 3478 3790
intro 3791
dne 3792
mp 3251 993 3793
intro 3794
gen 3795
mp 3227 3244 3796
intro 3797
dne 3798
mp 3225 993 3799
intro 3800
gen 3801
mp 3165 3214 3802
intro 3803
dne 3804
intro 3805
= 25 168
imp 3807 89
all 3808
imp 3809 89
imp 186 108
imp 3810 3811
spec 124 193 3420
spec 3812 17 3813
spec 102 1 993
mp 102 3814 3815
mp 423 3816 993
mp 264 3806 3817
intro 3818
intro 3819
gen 3820
mp 3189 3213 3821
mp 3168 3176 3822
intro 3823
intro 3824
intro 3825
gen 3826
gen 3827
gen 3828
gen 3829
mp 664 3155 3830
intro 3831
+ 470 5
= 3833 364
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 616 3838
imp 3839 89
+ 470 17
= 3841 364
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 460 3846
imp 3847 89
= 665 3253
imp 3849 89
all 3850
imp 3851 89
* 3253 1
+ 3853 112
= 3854 512
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3852 3859
imp 3860 89
= 7 3253
imp 3862 89
all 3863
imp 3864 89
+ 3853 5
= 3866 512
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3865 3871
imp 3872 89
imp 3873 2009
imp 3861 3874
* 3288 1
+ 3876 17
= 3877 519
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3292 3882
imp 3883 89
= 7 3288
imp 3885 89
all 3886
imp 3887 89
+ 3876 5
= 3889 519
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3888 3894
imp 3895 89
imp 3896 104
imp 3884 3897
all 3898
= 587 690
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 586 3904
imp 3905 89
= 289 690
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 287 3911
imp 3912 89
imp 3913 104
imp 3906 3914
all 3915
all 3916
spec 606 127 993
spec 3917 302 3918
spec 3899 5 3919
spec 3875 1 3920
+ 3258 5
= 512 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 3865 3927
imp 3928 89
imp 3929 3873
* 514 1
+ 3931 5
= 3932 519
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 518 3937
imp 3938 89
imp 528 3939
all 3940
= 690 318
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 307 3946
imp 3947 89
= 309 690
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 307 3953
imp 3954 89
imp 3948 3955
all 3956
all 3957
spec 611 127 993
spec 3958 112 3959
spec 3941 17 3960
spec 3930 5 3961
mp 469 3962 993
mp 3848 3921 3963
spec 3930 1 3961
mp 624 3965 993
mp 3840 3964 3966
intro 3967
intro 3968
gen 3969
gen 3970
gen 3971
gen 3972
gen 3973
mp 631 3832 3974
intro 3975
mp 307 993 993
intro 3977
intro 3978
mp 324 993 3979
intro 3980
dne 3981
mp 307 993 3982
mp 322 993 993
intro 3984
intro 3985
mp 324 993 3986
intro 3987
dne 3988
spec 3843 1 993
* 428 5
+ 3991 17
= 3992 1
= 1 364
refl 127
law 3995
subst 3994 127 318 993 3996
= 3992 42
= 470 461
spec 66 303 993
spec 3999 1 4000
refl 309
law 4002
subst 3998 308 317 4001 4003
subst 3993 318 127 3997 4004
mp 310 3990 4005
intro 4006
mp 3845 993 4007
intro 4008
gen 4009
mp 321 3989 4010
intro 4011
dne 4012
mp 313 3983 4013
intro 4014
intro 4015
gen 4016
gen 4017
gen 4018
gen 4019
mp 612 3976 4020
intro 4021
imp 573 89
all 4023
= 112 17
+ 568 17
= 569 4026
+ 1 127
= 4028 2961
= 127 112
imp 4029 4030
+ 1 364
= 4032 13
= 364 5
imp 4033 4034
all 4035
spec 46 112 993
spec 4036 17 4037
spec 4031 568 4038
* 563 17
+ 4040 127
= 4041 1
= 512 1
* 563 1
+ 4044 112
+ 4040 112
= 4045 4046
= 1 5
imp 264 2009
imp 121 4049
spec 214 5 993
spec 4050 1 4051
= 665 563
imp 4053 89
all 4054
imp 4055 89
= 562 810
imp 4057 89
all 4058
imp 4059 89
+ 2631 112
= 4061 512
+ 4044 127
= 4063 512
imp 4064 204
imp 4062 4065
imp 4060 4066
= 2772 1290
imp 4068 89
all 4069
imp 4070 89
+ 2773 127
= 4072 519
* 810 1
+ 4074 364
= 4075 519
imp 4076 204
imp 4073 4077
imp 4071 4078
all 4079
= 2970 1345
imp 4081 89
all 4082
imp 4083 89
+ 2971 364
= 4085 690
* 1290 1
+ 4087 17
= 4088 690
imp 4089 204
imp 4086 4090
imp 4084 4091
all 4092
all 4093
= 562 1441
imp 4095 89
all 4096
imp 4097 89
* 1345 5
+ 4099 112
= 4100 723
* 1345 1
+ 4102 17
= 4103 723
imp 4104 204
imp 4101 4105
imp 4098 4106
all 4107
all 4108
all 4109
= 569 1486
= 572 1486
imp 4112 204
imp 4111 4113
imp 567 4114
all 4115
all 4116
all 4117
all 4118
spec 581 364 993
spec 4119 127 4120
spec 4110 17 4121
spec 4094 112 4122
spec 4080 1 4123
spec 4067 5 4124
mp 4056 4125 993
mp 573 4126 993
mp 570 4127 993
mp 108 4052 4128
= 2772 810
imp 4130 89
all 4131
imp 4132 89
= 4041 512
= 4045 512
imp 4135 264
imp 4134 4136
imp 4133 4137
= 2970 1290
imp 4139 89
all 4140
imp 4141 89
+ 2773 364
= 4143 519
+ 4074 127
= 4145 519
imp 4146 204
imp 4144 4147
imp 4142 4148
all 4149
= 2082 1345
imp 4151 89
all 4152
imp 4153 89
+ 2971 512
= 4155 690
imp 4156 4090
imp 4154 4157
all 4158
all 4159
spec 4110 112 4121
spec 4160 17 4161
spec 4150 5 4162
spec 4138 1 4163
mp 567 4164 993
mp 570 4165 993
mp 573 4166 993
mp 204 4129 4167
subst 2047 5 1 4168 2049
refl 1
law 4170
subst 4048 1 5 4169 4171
refl 4026
law 4173
subst 4047 5 1 4172 4174
= 1 4061
refl 572
law 4177
subst 4176 572 364 993 4178
subst 4043 572 4026 4175 4179
subst 4042 364 4026 4180 993
mp 4027 4039 4181
mp 4025 993 4182
intro 4183
gen 4184
mp 4024 993 4185
intro 4186
dne 4187
mp 37 993 4188
intro 4189
gen 4190
mp 590 993 4191
intro 4192
dne 4193
intro 4194
mp 598 993 993
intro 4196
intro 4197
mp 600 993 4198
intro 4199
dne 4200
mp 598 4195 4201
intro 4202
mp 287 993 993
intro 4204
intro 4205
mp 600 993 4206
intro 4207
dne 4208
mp 287 4203 4209
intro 4210
mp 601 4211 993
intro 4212
mp 591 993 993
intro 4214
intro 4215
mp 593 993 4216
intro 4217
dne 4218
mp 591 4213 4219
intro 4220
mp 586 993 993
intro 4222
intro 4223
mp 593 993 4224
intro 4225
dne 4226
mp 586 4221 4227
intro 4228
mp 594 4229 993
intro 4230
intro 4231
gen 4232
gen 4233
gen 4234
gen 4235
mp 607 4022 4236
intro 4237
s 4041
+ 4239 1
= 4240 4041
imp 4241 89
all 4242
imp 4243 89
spec 181 569 993
+ 4061 1
= 4246 4041
imp 4247 89
all 4248
imp 4249 89
= 4240 4061
imp 4251 89
all 4252
imp 4253 89
* 810 112
+ 4255 364
s 4256
+ 4257 1
* 810 17
+ 4259 127
= 4258 4260
imp 4261 89
all 4262
imp 4263 89
+ 4260 1
= 4265 5
imp 4266 89
all 4267
imp 4268 89
= 4258 5
imp 4270 89
all 4271
imp 4272 89
imp 4269 4273
imp 4264 4274
* 1290 127
+ 4276 512
s 4277
+ 4278 1
= 4279 17
imp 4280 89
all 4281
imp 4282 89
= 4279 5
imp 4284 89
all 4285
imp 4286 89
imp 108 4287
imp 4283 4288
all 4289
s 569
spec 125 4291 993
spec 4290 572 4292
spec 4275 569 4293
+ 4040 563
+ 4295 1
= 4296 4061
imp 4297 89
all 4298
imp 4299 89
= 4240 4295
imp 4301 89
all 4302
imp 4303 89
+ 4255 810
= 4258 4305
imp 4306 89
all 4307
imp 4308 89
+ 4305 1
= 4310 5
imp 4311 89
all 4312
imp 4313 89
imp 4314 4273
imp 4309 4315
+ 568 561
spec 4290 4317 4292
spec 4316 572 4318
+ 4040 561
+ 4320 1
= 4321 4295
imp 4322 89
all 4323
imp 4324 89
= 4240 4320
imp 4326 89
all 4327
imp 4328 89
+ 4255 563
= 4258 4330
imp 4331 89
all 4332
imp 4333 89
+ 4330 1
= 4335 5
imp 4336 89
all 4337
imp 4338 89
imp 4339 4273
imp 4334 4340
+ 568 283
spec 4290 4342 4292
spec 4341 4317 4343
= 4291 4342
= 4239 1
imp 4346 4273
spec 110 4291 993
spec 4347 4342 4348
= 1 4320
addS 568 112
law 4351
refl 4342
law 4353
subst 4350 4342 4291 4352 4354
mp 4345 4349 4355
mp 4329 4344 4356
+ 4040 1
= 4358 4040
imp 4359 89
all 4360
imp 4361 89
+ 4255 1
= 4363 4255
imp 4364 89
all 4365
imp 4366 89
= 2772 5
imp 4368 89
all 4369
imp 4370 89
+ 4255 5
= 4335 4372
imp 4373 89
all 4374
imp 4375 89
imp 4371 4376
imp 4367 4377
+ 4276 1
= 4379 4276
imp 4380 89
all 4381
imp 4382 89
+ 4276 17
+ 4384 1
+ 4276 5
= 4385 4386
imp 4387 89
all 4388
imp 4389 89
imp 108 4390
imp 4383 4391
all 4392
+ 2196 1
= 4394 112
imp 4395 89
all 4396
imp 4397 89
+ 2196 17
+ 4399 1
= 4400 135
imp 4401 89
all 4402
imp 4403 89
imp 108 4404
imp 4398 4405
all 4406
all 4407
spec 144 568 993
spec 4408 568 4409
spec 4393 283 4410
spec 4378 561 4411
spec 92 568 993
mp 4362 4412 4413
mp 567 4414 993
mp 4325 4357 4415
mp 4304 4319 4416
+ 2631 1
= 4418 4061
imp 4419 89
all 4420
imp 4421 89
= 4296 2631
imp 4423 89
all 4424
imp 4425 89
= 4310 4259
imp 4427 89
all 4428
imp 4429 89
+ 4259 1
= 4431 5
imp 4432 89
all 4433
imp 4434 89
imp 4435 4314
imp 4430 4436
+ 4276 1290
+ 4438 1
= 4439 17
imp 4440 89
all 4441
imp 4442 89
= 4439 5
imp 4444 89
all 4445
imp 4446 89
imp 108 4447
imp 4443 4448
all 4449
spec 125 4317 993
spec 4450 571 4451
spec 4437 572 4452
* 563 168
+ 4454 1
= 4455 2631
imp 4456 89
all 4457
imp 4458 89
= 4296 4454
imp 4460 89
all 4461
imp 4462 89
* 810 283
= 4310 4464
imp 4465 89
all 4466
imp 4467 89
+ 4464 1
= 4469 5
imp 4470 89
all 4471
imp 4472 89
imp 4473 4314
imp 4468 4474
* 561 6
spec 4450 4476 4451
spec 4475 571 4477
= 4317 4476
= 4295 1
imp 4480 4314
spec 110 4317 993
spec 4481 4476 4482
= 1 4454
mulS 561 5
law 4485
refl 4476
law 4487
subst 4484 4476 4317 4486 4488
mp 4479 4483 4489
mp 4463 4478 4490
= 2772 563
imp 4492 89
all 4493
imp 4494 89
= 2970 810
imp 4496 89
all 4497
imp 4498 89
= 4469 2773
imp 4500 89
all 4501
imp 4502 89
imp 1251 4503
imp 4499 4504
= 2082 1290
imp 4506 89
all 4507
imp 4508 89
* 1290 17
+ 4510 1
= 4511 2971
imp 4512 89
all 4513
imp 4514 89
imp 108 4515
imp 4509 4516
all 4517
= 2095 112
imp 4519 89
all 4520
imp 4521 89
* 1345 17
+ 4523 1
= 4524 148
imp 4525 89
all 4526
imp 4527 89
imp 108 4528
imp 4522 4529
all 4530
all 4531
spec 157 561 993
spec 4532 561 4533
spec 4518 6 4534
spec 4505 1 4535
spec 92 561 993
mp 4495 4536 4537
mp 186 4538 993
mp 4459 4491 4539
mp 4426 4453 4540
= 572 572
spec 4420 17 993
mp 4542 4543 4178
intro 4544
mp 4422 4541 4545
mp 4300 4417 4546
mp 4254 4294 4547
= 572 569
= 4061 1
imp 4550 4269
spec 110 572 993
spec 4551 569 4552
= 1 4041
refl 569
law 4555
subst 4554 569 364 993 4556
subst 4550 364 569 4557 993
mp 4549 4553 4558
mp 4250 4548 4559
mp 4244 4245 4560
intro 4561
imp 204 89
spec 559 1 993
spec 558 5 4564
mp 4563 4565 993
mp 186 4562 4566
intro 4567
dne 4568
intro 4569
intro 4570
intro 4571
gen 4572
gen 4573
gen 4574
gen 4575
gen 4576
gen 4577
mp 582 4238 4578
intro 4579
imp 4048 89
spec 210 1 993
spec 209 5 4582
imp 272 264
spec 206 5 993
spec 4584 1 4585
mp 200 4586 993
mp 204 4583 4587
imp 2009 121
spec 110 5 993
spec 4589 1 4590
subst 4048 1 5 993 4171
mp 104 4591 4592
mp 108 993 4593
intro 4594
mp 4581 4588 4595
intro 4596
gen 4597
gen 4598
mp 560 4580 4599
intro 4600
+ 5 317
= 4602 127
spec 3415 317 993
* 5 428
+ 17 4605
= 4606 1
= 25 42
spec 15 5 993
spec 4608 317 4609
subst 4607 318 127 3997 4610
mp 4603 4604 4611
intro 4612
mp 3417 993 4613
intro 4614
gen 4615
mp 321 3989 4616
intro 4617
dne 4618
intro 4619
gen 4620
gen 4621
gen 4622
gen 4623
mp 557 4601 4624
intro 4625
= 7 127
imp 4627 89
all 4628
imp 4629 89
* 6 364
s 4631
* 4632 1
* 3253 17
s 4634
= 4633 4635
imp 4636 89
all 4637
imp 4638 89
imp 4630 4639
all 4640
imp 4641 89
all 4642
imp 204 368
imp 229 4644
all 4645
* 6 512
s 4647
* 4648 1
* 1777 17
s 4650
= 4649 4651
imp 4652 89
all 4653
imp 4654 89
imp 423 4655
all 4656
imp 4657 89
all 4658
imp 4659 89
imp 4646 4660
imp 359 4661
spec 442 17 993
spec 4662 5 4663
mp 493 4664 993
mp 500 4665 993
+ 3258 112
= 5 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 3852 4672
imp 4673 89
imp 699 2907
imp 683 4675
all 4676
all 4677
imp 4678 89
imp 4674 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
s 3991
* 427 364
+ 4686 17
* 4685 4687
+ 364 4688
= 4689 462
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 460 4694
imp 4695 89
* 3288 112
s 4697
* 3287 519
+ 4699 127
* 4698 4700
+ 519 4701
= 4702 521
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
imp 518 4707
imp 4708 89
imp 528 4709
imp 511 4710
all 4711
all 4712
imp 4713 89
imp 4696 4714
imp 4715 89
s 308
* 302 127
+ 4718 5
* 4717 4719
+ 127 4720
spec 4682 4721 993
= 25 427
imp 4723 89
all 4724
imp 4725 89
imp 121 2018
spec 175 5 993
spec 4727 302 4728
= 128 427
imp 4730 89
all 4731
imp 4732 89
= 25 127
imp 4734 89
all 4735
imp 4736 89
= 113 364
imp 4738 89
all 4739
imp 4740 89
imp 2673 121
imp 4741 4742
= 128 17
imp 4744 89
all 4745
imp 4746 89
imp 108 635
imp 4747 4748
all 4749
spec 125 5 993
spec 4750 112 4751
spec 4743 302 4752
mp 4737 4753 993
+ 1655 1
= 4755 427
imp 4756 89
all 4757
imp 4758 89
= 128 1655
imp 4760 89
all 4761
imp 4762 89
* 51 364
= 2669 4764
imp 4765 89
all 4766
imp 4767 89
+ 4764 1
= 4769 5
imp 4770 89
all 4771
imp 4772 89
imp 4773 2673
imp 4768 4774
= 2681 17
imp 4776 89
all 4777
imp 4778 89
imp 108 2685
imp 4779 4780
all 4781
spec 125 112 993
spec 4782 1632 4783
spec 4775 302 4784
= 112 1632
imp 3645 2673
spec 110 112 993
spec 4787 1632 4788
= 1 1655
spec 56 112 993
refl 1632
law 4792
subst 4790 1632 112 4791 4793
mp 4786 4789 4794
mp 4763 4785 4795
= 128 127
imp 4797 89
all 4798
imp 4799 89
= 216 283
imp 4801 89
all 4802
imp 4803 89
= 216 561
imp 4805 89
all 4806
imp 4807 89
= 4769 568
imp 4809 89
all 4810
imp 4811 89
imp 2673 4812
imp 4808 4813
= 216 563
imp 4815 89
all 4816
imp 4817 89
+ 1670 1
= 4819 2631
imp 4820 89
all 4821
imp 4822 89
imp 108 4823
imp 4818 4824
all 4825
= 4819 148
imp 4827 89
all 4828
imp 4829 89
imp 108 4830
imp 493 4831
all 4832
all 4833
spec 157 51 993
spec 4834 168 4835
spec 4826 112 4836
spec 4814 112 4837
spec 220 17 993
mp 4804 4838 4839
spec 92 112 993
mp 4800 4840 4841
mp 4759 4796 4842
mp 4733 4754 4843
mp 4726 4729 4844
mp 460 993 4845
* 1 4719
+ 4847 127
* 4848 303
+ 4849 5
= 4721 4850
spec 4691 4848 993
s 470
* 4853 4687
+ 364 4854
* 1 4687
+ 4856 364
* 4857 428
+ 4858 17
= 4855 4859
s 3853
* 3252 512
+ 4862 5
* 4861 4863
+ 512 4864
* 1 4863
+ 4866 512
* 4867 3253
+ 4868 5
= 4865 4869
all 4870
s 3876
* 3287 17
+ 4873 5
* 4872 4874
+ 17 4875
* 1 4874
+ 4877 17
* 4878 3288
+ 4879 5
= 4876 4880
all 4881
all 4882
spec 455 302 993
spec 4883 127 4884
spec 4871 5 4885
spec 4860 1 4886
mp 4851 4852 4887
intro 4888
mp 4693 4846 4889
intro 4890
mp 4696 993 4891
= 3931 4701
imp 4893 89
all 4894
imp 4895 89
* 2361 1
= 4897 5
imp 4898 89
all 4899
imp 4900 89
+ 690 5
= 4902 2398
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 2397 4907
imp 4908 89
imp 4901 4909
imp 2405 4910
+ 4862 112
* 4635 4912
= 169 2407
imp 4914 89
all 4915
imp 4916 89
+ 2412 17
= 723 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4917 4923
imp 4924 89
* 2407 1
= 4926 5
imp 4927 89
all 4928
imp 4929 89
+ 723 5
= 4931 4918
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 4917 4936
imp 4937 89
imp 4930 4938
imp 4925 4939
all 4940
= 169 3047
imp 4942 89
all 4943
imp 4944 89
+ 3052 17
= 1486 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 4945 4951
imp 4952 89
* 3047 1
= 4954 5
imp 4955 89
all 4956
imp 4957 89
+ 1486 5
= 4959 4946
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4945 4964
imp 4965 89
imp 4958 4966
imp 4953 4967
all 4968
all 4969
= 1538 462
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 460 4975
imp 4976 89
+ 1538 5
= 4978 462
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 460 4983
imp 4984 89
imp 474 4985
imp 4977 4986
all 4987
all 4988
all 4989
spec 488 512 993
spec 4990 364 4991
spec 4970 5 4992
spec 4941 1 4993
spec 4911 4913 4994
mp 528 4995 993
= 3931 4698
imp 4997 89
all 4998
imp 4999 89
* 810 519
s 5001
* 5002 127
s 5003
= 4897 5004
imp 5005 89
all 5006
imp 5007 89
* 5004 5
= 4897 5009
imp 5010 89
all 5011
imp 5012 89
imp 5008 5013
= 4926 17
imp 5015 89
all 5016
imp 5017 89
= 4926 69
imp 5019 89
all 5020
imp 5021 89
imp 5018 5022
all 5023
spec 249 4632 993
spec 5024 4635 5025
spec 5014 4912 5026
= 7 512
imp 5028 89
all 5029
imp 5030 89
* 6 519
s 5032
* 5033 1
= 5034 5004
imp 5035 89
all 5036
imp 5037 89
imp 5031 5038
spec 5039 5 993
mp 511 5040 993
mp 5000 5027 5041
mp 4896 4996 5042
intro 5043
intro 5044
gen 5045
gen 5046
mp 4713 4892 5047
intro 5048
mp 4716 4722 5049
intro 5050
mp 4684 993 5051
intro 5052
gen 5053
mp 4643 4666 5054
intro 5055
dne 5056
intro 5057
intro 5058
intro 5059
gen 5060
gen 5061
gen 5062
gen 5063
mp 552 4626 5064
intro 5065
mp 460 993 993
intro 5067
intro 5068
mp 468 993 5069
intro 5070
dne 5071
mp 460 993 5072
mp 466 993 993
intro 5074
intro 5075
mp 468 993 5076
intro 5077
dne 5078
+ 512 17
= 5080 4667
imp 5081 89
all 5082
imp 5083 89
= 3853 17
imp 5085 89
all 5086
+ 519 112
+ 3293 127
= 5088 5089
imp 5090 89
all 5091
imp 5092 89
* 8 3253
+ 5094 112
= 5080 5095
spec 5091 8 993
* 18 3288
+ 5098 127
= 2961 5099
* 5 3253
+ 5101 112
= 1 519
refl 512
law 5104
subst 5103 512 5102 993 5105
* 17 3288
+ 5107 127
+ 5108 1
= 5109 5099
= 1 112
* 3288 5
= 1 5112
refl 3853
law 5114
subst 5113 3853 17 993 5115
refl 17
law 5117
subst 5111 17 3853 5116 5118
+ 5108 5112
= 5120 1
* 127 364
* 1 5122
* 1 364
* 5 5122
+ 857 112
+ 5125 5126
+ 5 5127
+ 5124 5128
+ 5123 5129
+ 1 5130
= 1 5099
= 5099 1
+ 5125 857
+ 5 5134
+ 5124 5135
+ 5123 5136
+ 1 5137
+ 5138 112
* 364 512
* 5 5140
* 17 5140
* 17 512
+ 5142 5143
+ 17 5144
+ 924 5145
+ 5141 5146
+ 5 5147
+ 5148 127
= 5149 1
+ 5137 112
+ 1 5151
+ 5147 127
+ 5 5153
= 5154 8
= 5153 1
+ 5136 112
+ 5123 5157
+ 5146 127
+ 5141 5159
+ 5141 1
= 5160 5161
= 5159 1
+ 5135 112
+ 5124 5164
+ 5145 127
+ 924 5166
+ 924 1
= 5167 5168
= 5166 1
+ 5134 112
+ 5 5171
+ 5144 127
+ 17 5173
= 5174 25
+ 5144 1
+ 5143 1
+ 5142 5177
= 5176 5178
* 512 519
* 112 5180
+ 5181 5
+ 5182 1
+ 5181 8
= 5183 5184
all 5185
spec 23 5125 993
spec 5186 857 5187
spec 5179 112 5188
refl 5172
law 5190
subst 5175 5171 5127 5189 5191
+ 5145 1
+ 17 5176
= 5193 5194
+ 112 8
= 159 5196
all 5197
spec 23 5 993
spec 5198 5134 5199
spec 5195 112 5200
subst 5170 5172 5128 5192 5201
refl 5165
law 5203
subst 5169 5164 5128 5202 5204
+ 5146 1
+ 924 5193
= 5206 5207
* 17 519
+ 5209 5
+ 5210 1
+ 5209 8
= 5211 5212
all 5213
spec 23 5124 993
spec 5214 5135 5215
spec 5208 112 5216
subst 5163 5165 5129 5205 5217
refl 5158
law 5219
subst 5162 5157 5129 5218 5220
+ 5147 1
+ 5141 5206
= 5222 5223
* 17 5180
+ 5225 5
+ 5226 1
+ 5225 8
= 5227 5228
all 5229
spec 23 5123 993
spec 5230 5136 5231
spec 5224 112 5232
subst 5156 5158 5130 5221 5233
refl 5152
law 5235
subst 5155 5151 5130 5234 5236
+ 5148 1
+ 5 5222
= 5238 5239
spec 23 1 993
spec 22 5137 5241
spec 5240 112 5242
subst 5150 5152 5131 5237 5243
= 5099 4028
= 5098 1
+ 5122 364
+ 51 5247
* 13 5248
+ 5 17
+ 5140 512
+ 51 5251
* 5250 5252
= 5253 1
+ 5123 5124
+ 1 5255
+ 5256 5135
+ 5141 924
+ 5 5258
+ 5259 5145
= 5260 1
+ 5255 5135
+ 1 5262
+ 5258 5145
+ 5 5264
= 5265 8
+ 5258 1
+ 5141 5168
= 5267 5268
spec 5230 5124 5231
spec 5269 5135 5270
refl 5263
law 5272
subst 5266 5262 5137 5271 5273
+ 5259 1
+ 5 5267
= 5275 5276
spec 22 5255 5241
spec 5277 5135 5278
subst 5261 5263 5138 5274 5279
* 1 5248
* 5 5248
+ 5281 5282
* 5 5252
* 17 5252
+ 5284 5285
= 5286 1
+ 5256 5282
+ 5259 5285
= 5289 5275
= 5285 1
* 5 51
* 5 5247
+ 5292 5293
* 17 51
* 17 5251
+ 5295 5296
= 5297 1
+ 5 5293
+ 17 5296
= 5300 25
+ 5140 1
* 17 5302
+ 5142 70
= 5303 5304
* 112 8
+ 148 238
= 5306 5307
all 5308
spec 74 5 993
spec 5309 5122 5310
spec 5305 364 5311
refl 5299
law 5313
subst 5301 5293 5134 5312 5314
+ 1 5296
= 5297 5316
spec 53 5 993
refl 5294
law 5319
subst 5317 5292 5 5318 5320
subst 5298 5299 5135 5315 5321
* 17 216
+ 5295 70
= 5323 5324
spec 5309 51 5310
spec 5325 5247 5326
subst 5291 5294 5135 5322 5327
refl 5288
law 5329
subst 5290 5282 5135 5328 5330
+ 1 5285
= 5286 5332
= 5284 1
* 1 5247
+ 52 5335
* 5 5251
+ 5292 5337
= 5338 1
+ 1 5335
+ 5 5337
= 5341 8
* 5 5302
+ 5141 59
= 5343 5344
spec 74 1 993
spec 73 5122 5346
spec 5345 364 5347
refl 5340
law 5349
subst 5342 5335 5255 5348 5350
+ 1 5337
= 5338 5352
spec 53 1 993
refl 5336
law 5355
subst 5353 52 1 5354 5356
subst 5339 5340 5256 5351 5357
* 5 216
+ 5292 59
= 5359 5360
spec 73 51 5346
spec 5361 5247 5362
subst 5334 5336 5256 5358 5363
refl 5283
law 5365
subst 5333 5281 5256 5364 5366
subst 5287 5288 5257 5331 5367
* 5250 1
+ 59 70
= 5369 5370
spec 80 1 993
spec 79 5 5372
spec 5371 5248 5373
subst 5254 5283 5257 5368 5374
subst 5254 5257 5138 5280 5375
* 13 3253
* 5250 3288
= 5378 5369
= 3288 1
+ 5247 51
+ 5251 51
= 5382 1
+ 51 364
+ 5122 5384
+ 5140 216
+ 51 5302
= 5386 5387
+ 5180 8
+ 5180 1
+ 5 5390
= 5389 5391
all 5392
spec 34 5122 993
spec 5393 51 5394
spec 5388 364 5395
+ 364 51
+ 5122 5397
+ 512 51
+ 5140 5399
= 5400 5302
+ 1 512
= 2681 5402
spec 15 364 993
spec 5403 51 5404
refl 5398
law 5406
subst 5401 5397 5384 5405 5407
+ 5251 1
+ 5140 2681
= 5409 5410
+ 5180 5
+ 5412 1
= 5413 5389
all 5414
spec 23 5122 993
spec 5415 364 5416
spec 5411 51 5417
subst 5383 5398 5385 5408 5418
subst 5383 5385 5248 5396 5419
s 5247
= 1 5382
+ 5247 0
s 5423
+ 5251 0
s 5425
= 5426 193
add0 5247
law 5428
refl 5424
law 5430
subst 5427 5423 5247 5429 5431
addS 5247 0
law 5433
subst 5383 5424 5421 5432 5434
refl 5381
law 5436
subst 5422 5381 5421 5435 5437
= 3288 193
= 3287 1
+ 51 127
* 5441 364
* 5384 512
= 5443 1
+ 364 5122
spec 5403 5122 5404
+ 4764 5122
* 51 512
+ 5448 5140
+ 1 5140
= 5449 5450
spec 56 364 993
refl 5447
law 5453
subst 5451 4764 364 5452 5454
* 5384 1
* 364 1
+ 55 5457
= 5456 5458
+ 51 5
* 5460 1
+ 55 59
= 5461 5462
all 5463
spec 80 51 993
spec 5464 127 5465
spec 5459 364 5466
subst 5444 5447 5445 5455 5467
subst 5444 5445 5247 5446 5468
* 1 512
= 3287 5470
= 563 1
+ 127 51
= 2669 4032
spec 15 127 993
spec 5474 51 5475
= 1 5397
= 5397 1
+ 127 0
s 5479
+ 364 0
s 5481
= 5482 193
add0 127
law 5484
refl 5480
law 5486
subst 5483 5479 127 5485 5487
addS 127 0
law 5489
subst 5478 5480 561 5488 5490
refl 5473
law 5492
subst 5477 5473 561 5491 5493
subst 5472 5473 5441 5476 5494
refl 3252
law 5496
subst 5471 561 5441 5495 5497
subst 5440 5442 5247 5469 5498
refl 3253
law 5500
subst 5439 3252 5247 5499 5501
subst 5380 5421 5381 5438 5502
subst 5380 5381 5248 5420 5503
refl 5377
law 5505
subst 5379 3253 5248 5504 5506
= 5098 3293
spec 4608 1 4609
refl 5094
law 5510
subst 5508 8 13 5509 5511
subst 5246 5377 5249 5507 5512
subst 5246 5249 5138 5376 5513
refl 5095
law 5515
subst 5245 5094 5138 5514 5516
subst 5133 5139 5131 5244 5517
subst 5132 5095 5131 5518 5516
+ 5128 5256
+ 5143 127
+ 5142 5521
+ 17 5522
+ 5523 5259
= 5524 1
+ 5124 5127
+ 5123 5526
+ 1 5527
+ 5 5528
+ 924 5522
+ 5141 5530
+ 5 5531
+ 17 5532
= 5533 1
+ 5 5527
+ 1 5535
+ 17 5531
+ 5 5537
= 5538 8
= 5537 1
+ 5 5526
+ 5123 5541
+ 17 5530
+ 5141 5543
= 5544 5161
+ 17 5168
+ 924 25
= 5546 5547
+ 5 113
= 5196 5549
all 5550
spec 34 5 993
spec 5551 5124 5552
spec 5548 5127 5553
refl 5542
law 5555
subst 5545 5541 5129 5554 5556
+ 17 5161
+ 5141 25
= 5558 5559
spec 5551 5123 5552
spec 5560 5526 5561
subst 5540 5542 5130 5557 5562
refl 5536
law 5564
subst 5539 5535 5130 5563 5565
spec 5551 1 5552
spec 32 5527 5567
subst 5534 5536 5131 5566 5568
+ 5127 5256
+ 5 5570
+ 5522 5259
+ 17 5572
= 5573 25
= 5572 1
+ 5124 5126
+ 5123 5576
+ 1 5577
+ 5125 5578
+ 924 5521
+ 5141 5580
+ 5 5581
+ 5142 5582
= 5583 1
+ 5125 5577
+ 1 5585
+ 5142 5581
+ 5 5587
= 5588 8
= 5587 1
+ 5125 5576
+ 5123 5591
+ 5142 5580
+ 5141 5593
= 5594 5161
+ 5142 5168
+ 5142 1
+ 924 5597
= 5596 5598
+ 5181 1
+ 5 5600
= 5184 5601
all 5602
spec 34 5125 993
spec 5603 5124 5604
spec 5599 5126 5605
refl 5592
law 5607
subst 5595 5591 5526 5606 5608
+ 5142 5161
+ 5141 5597
= 5610 5611
spec 5603 5123 5604
spec 5612 5576 5613
subst 5590 5592 5527 5609 5614
refl 5586
law 5616
subst 5589 5585 5527 5615 5617
+ 5142 8
+ 5 5597
= 5619 5620
spec 5603 1 5604
spec 5621 5577 5622
subst 5584 5586 5528 5618 5623
+ 5126 5256
+ 5125 5625
+ 5521 5259
+ 5142 5627
= 5628 5597
= 5627 1
+ 5124 112
+ 5123 5631
+ 1 5632
+ 857 5633
+ 924 127
+ 5141 5635
+ 5 5636
+ 5143 5637
= 5638 1
+ 857 5632
+ 1 5640
+ 5143 5636
+ 5 5642
= 5643 8
= 5642 1
+ 857 5631
+ 5123 5646
+ 5143 5635
+ 5141 5648
= 5649 5161
+ 5143 5168
+ 924 5177
= 5651 5652
* 112 519
+ 5654 8
+ 5654 1
+ 5 5656
= 5655 5657
all 5658
spec 34 857 993
spec 5659 5124 5660
spec 5653 112 5661
refl 5647
law 5663
subst 5650 5646 5576 5662 5664
+ 5143 5161
+ 5141 5177
= 5666 5667
spec 5659 5123 5660
spec 5668 5631 5669
subst 5645 5647 5577 5665 5670
refl 5641
law 5672
subst 5644 5640 5577 5671 5673
+ 5143 8
+ 5 5177
= 5675 5676
spec 5659 1 5660
spec 5677 5632 5678
subst 5639 5641 5578 5674 5679
+ 112 5256
+ 857 5681
+ 127 5259
+ 5143 5683
= 5684 5177
= 5683 1
+ 112 5255
+ 1 5687
+ 127 5258
+ 5 5689
= 5690 8
= 5689 1
+ 112 5124
+ 5123 5693
+ 127 924
+ 5141 5695
= 5696 5161
= 128 4028
spec 15 112 993
spec 5698 5124 5699
refl 5694
law 5701
subst 5697 5693 5631 5700 5702
+ 127 5161
+ 5141 128
= 5704 5705
+ 364 8
+ 5 2669
= 5707 5708
all 5709
spec 34 112 993
spec 5710 5123 5711
spec 5706 5124 5712
subst 5692 5694 5632 5703 5713
refl 5688
law 5715
subst 5691 5687 5632 5714 5716
+ 127 8
+ 5 128
= 5718 5719
spec 5710 1 5711
spec 5720 5255 5721
subst 5686 5688 5633 5717 5722
refl 5682
law 5724
subst 5685 5681 5633 5723 5725
+ 5521 1
+ 5143 128
= 5727 5728
+ 5654 5
+ 5730 1
= 5731 5655
all 5732
spec 23 857 993
spec 5733 112 5734
spec 5729 5256 5735
subst 5630 5682 5634 5726 5736
subst 5630 5634 5578 5680 5737
refl 5626
law 5739
subst 5629 5625 5578 5738 5740
+ 5522 1
+ 5142 5727
= 5742 5743
spec 5186 5126 5187
spec 5744 5256 5745
subst 5575 5626 5579 5741 5746
subst 5575 5579 5528 5624 5747
refl 5571
law 5749
subst 5574 5570 5528 5748 5750
+ 5523 1
+ 17 5742
= 5752 5753
spec 5198 5127 5199
spec 5754 5256 5755
subst 5525 5571 5529 5751 5756
subst 5525 5529 5131 5569 5757
+ 5128 3853
+ 5523 5112
= 5760 5752
= 5112 1
* 5248 1
* 5252 5
= 5764 1
* 5247 1
+ 55 5766
* 5251 5
+ 760 5768
= 5769 1
+ 1 5766
+ 5 5768
= 5772 8
= 5768 1
* 5122 1
+ 5775 5457
* 5140 5
* 512 5
+ 5777 5778
= 5779 1
+ 5123 5457
+ 5141 5778
= 5782 5161
* 512 1
= 5784 5470
spec 66 364 993
spec 5785 1 5786
refl 5781
law 5788
subst 5783 5457 5124 5787 5789
+ 1 5778
= 5779 5791
= 5777 1
* 127 5124
* 364 924
= 5795 1
* 1 127
* 5797 364
* 857 1
* 5 5457
= 5799 5800
spec 86 1 993
spec 85 127 5802
spec 5801 364 5803
* 127 1
* 5805 364
* 364 5
* 5807 512
= 5808 5470
= 5457 5124
spec 66 127 993
spec 5810 1 5811
refl 5806
law 5813
subst 5809 5805 5797 5812 5814
= 1 5808
* 5807 1
* 364 59
= 5817 5818
* 5778 1
* 512 59
= 5820 5821
all 5822
spec 86 127 993
spec 5823 1 5824
spec 5819 364 5825
subst 5816 5806 5794 5826 5814
subst 5796 5806 5798 5815 5827
subst 5796 5798 5123 5804 5828
* 127 5457
* 364 5778
= 5831 5457
refl 5830
law 5833
subst 5832 5457 5124 5787 5834
* 5140 1
* 364 5784
= 5836 5837
spec 5823 364 5824
spec 5838 1 5839
subst 5793 5830 5794 5835 5840
subst 5793 5794 5123 5829 5841
refl 5776
law 5843
subst 5792 5775 5123 5842 5844
subst 5780 5781 5255 5790 5845
* 5251 1
+ 5836 5784
= 5847 5848
* 5412 1
* 5180 1
+ 5851 59
= 5850 5852
all 5853
spec 80 5122 993
spec 5854 364 5855
spec 5849 1 5856
subst 5774 5776 5255 5846 5857
refl 5771
law 5859
subst 5773 5766 5255 5858 5860
+ 1 5768
= 5769 5862
refl 5767
law 5864
subst 5863 55 1 1001 5865
subst 5770 5771 5256 5861 5866
* 5252 1
+ 55 5847
= 5868 5869
spec 5464 5247 5465
spec 5870 1 5871
subst 5765 5767 5256 5867 5872
= 5112 64
subst 5874 3253 5248 5504 5115
subst 5762 5763 5256 5873 5875
refl 5759
law 5877
subst 5761 3853 5256 5876 5878
+ 1 5112
= 5120 5880
= 5108 1
= 5108 4028
= 5107 1
= 5107 70
refl 5101
law 5886
subst 5885 3253 5248 5504 5887
subst 5884 5282 5135 5328 5888
refl 5102
law 5890
subst 5883 5101 5135 5889 5891
subst 5882 5164 5128 5202 5892
+ 5102 3853
refl 5894
law 5895
subst 5881 5102 5128 5893 5896
subst 5121 5759 5520 5879 5897
subst 5121 5520 5131 5758 5898
subst 5121 5131 5095 5519 5899
subst 5110 3853 17 5119 5900
subst 5100 5102 512 5106 5901
mp 5096 5097 5902
intro 5903
mp 5093 993 5904
intro 5905
gen 5906
mp 5087 993 5907
intro 5908
dne 5909
mp 5084 993 5910
intro 5911
gen 5912
mp 465 5079 5913
intro 5914
dne 5915
mp 479 5073 5916
intro 5917
intro 5918
intro 5919
gen 5920
gen 5921
gen 5922
gen 5923
gen 5924
mp 489 5066 5925
intro 5926
* 127 112
+ 5928 17
* 666 5929
+ 112 5930
= 5931 1
* 1 1135
* 17 112
* 1 5934
* 112 112
* 17 5936
* 1 5937
+ 17 5934
+ 5 5939
+ 5938 5940
+ 5935 5941
+ 5933 5942
+ 64 5943
* 5 5929
+ 5945 112
* 5946 561
+ 5947 17
= 1 5948
= 5948 1
+ 5938 5939
+ 5935 5951
+ 5933 5952
+ 64 5953
+ 5954 5
* 5 17
* 5 1459
* 5 961
* 127 127
* 112 5959
* 5 5960
+ 112 961
+ 5961 5962
+ 5958 5963
+ 5957 5964
+ 5956 5965
+ 5966 17
= 5967 1
+ 5953 5
+ 64 5969
+ 5965 17
+ 5956 5971
+ 5956 1
= 5972 5973
= 5971 1
+ 5952 5
+ 5933 5976
+ 5964 17
+ 5957 5978
+ 5957 1
= 5979 5980
= 5978 1
+ 5951 5
+ 5935 5983
+ 5963 17
+ 5958 5985
+ 5958 1
= 5986 5987
= 5985 1
+ 5939 5
+ 5938 5990
+ 5962 17
+ 5961 5992
+ 5961 1
= 5993 5994
= 5992 1
+ 5 5934
+ 17 5997
+ 112 25
+ 17 113
= 5999 6000
all 5720
spec 34 17 993
spec 6002 5 6003
spec 6001 5934 6004
+ 5934 5
+ 17 6006
+ 961 17
+ 112 6008
= 6009 113
+ 961 1
+ 1 961
= 6011 6012
spec 15 5934 993
spec 6013 5 6014
refl 6007
law 6016
subst 6010 6006 5997 6015 6017
+ 5962 1
+ 112 6011
= 6019 6020
+ 2759 1
= 6022 5718
all 6023
spec 23 17 993
spec 6024 5934 6025
spec 6021 5 6026
subst 5996 6007 5998 6018 6027
subst 5996 5998 5940 6005 6028
refl 5991
law 6030
subst 5995 5990 5940 6029 6031
+ 5963 1
+ 5961 6019
= 6033 6034
* 364 364
* 127 6036
* 17 6037
+ 6038 5
+ 6039 1
+ 6038 8
= 6040 6041
all 6042
spec 23 5938 993
spec 6043 5939 6044
spec 6035 5 6045
subst 5989 5991 5941 6032 6046
refl 5984
law 6048
subst 5988 5983 5941 6047 6049
+ 5964 1
+ 5958 6033
= 6051 6052
* 17 5122
+ 6054 5
+ 6055 1
+ 6054 8
= 6056 6057
all 6058
spec 23 5935 993
spec 6059 5951 6060
spec 6053 5 6061
subst 5982 5984 5942 6050 6062
refl 5977
law 6064
subst 5981 5976 5942 6063 6065
+ 5965 1
+ 5957 6051
= 6067 6068
* 17 818
+ 6070 5
+ 6071 1
+ 6070 8
= 6072 6073
all 6074
spec 23 5933 993
spec 6075 5952 6076
spec 6069 5 6077
subst 5975 5977 5943 6066 6078
refl 5970
law 6080
subst 5974 5969 5943 6079 6081
+ 5966 1
+ 5956 6067
= 6083 6084
+ 6006 1
+ 5934 8
= 6086 6087
all 6088
spec 23 64 993
spec 6089 5953 6090
spec 6085 5 6091
subst 5968 5970 5944 6082 6092
= 5948 42
= 5947 1
+ 5935 17
+ 64 6096
+ 51 112
* 6097 6098
+ 5958 112
+ 5956 6100
* 6101 5441
= 6102 1
+ 64 5933
+ 6104 5952
+ 5956 5957
+ 6106 1
+ 5956 5980
= 6107 6108
spec 6089 5933 6090
spec 6109 5952 6110
* 64 6098
* 6096 6098
+ 6112 6113
* 5956 5441
* 6100 5441
+ 6115 6116
= 6117 1
+ 6104 6113
+ 6106 6116
= 6120 6107
= 6116 1
+ 5935 5938
+ 6123 5939
+ 5958 5961
+ 6125 1
+ 5958 5994
= 6126 6127
spec 6059 5938 6060
spec 6128 5939 6129
* 5935 6098
* 17 6098
+ 6131 6132
* 5958 5441
* 112 5441
+ 6134 6135
= 6136 1
+ 6123 6132
+ 6125 6135
= 6139 6126
= 6135 1
+ 5295 5934
* 112 51
+ 6143 961
= 6144 6012
spec 53 17 993
refl 6142
law 6147
subst 6145 5295 17 6146 6148
* 112 216
+ 6143 238
= 6150 6151
* 127 8
* 127 5
+ 6154 5805
= 6153 6155
all 6156
spec 74 17 993
spec 6157 51 6158
spec 6152 112 6159
subst 6141 6142 5939 6149 6160
refl 6138
law 6162
subst 6140 6132 5939 6161 6163
+ 1 6135
= 6136 6165
= 6134 1
* 5935 51
* 5935 112
+ 6168 6169
* 5958 51
* 5958 127
+ 6171 6172
= 6173 1
+ 5935 6169
+ 5958 6172
= 6176 5987
= 6172 1
* 5934 112
* 1 6179
* 961 127
* 5 6181
= 6182 59
* 961 1
* 112 5805
= 6184 6185
* 6154 1
* 127 59
= 6187 6188
all 6189
spec 86 17 993
spec 6190 112 6191
spec 6186 112 6192
refl 6180
law 6194
subst 6183 6179 5937 6193 6195
* 5958 1
* 5 6184
= 6197 6198
spec 85 5934 5802
spec 6199 112 6200
subst 6178 6180 5938 6196 6201
refl 6175
law 6203
subst 6177 6169 5938 6202 6204
+ 1 6172
= 6173 6206
spec 53 5935 993
refl 6170
law 6209
subst 6207 6168 5935 6208 6210
subst 6174 6175 6123 6205 6211
* 5958 216
+ 6171 6197
= 6213 6214
* 6054 8
* 6054 5
* 6054 1
+ 6217 6218
= 6216 6219
all 6220
spec 74 5935 993
spec 6221 51 6222
spec 6215 112 6223
subst 6167 6170 6123 6212 6224
refl 6133
law 6226
subst 6166 6131 6123 6225 6227
subst 6137 6138 6124 6164 6228
* 6100 1
+ 6197 238
= 6230 6231
* 6055 1
+ 6218 59
= 6233 6234
all 6235
spec 80 5935 993
spec 6236 17 6237
spec 6232 6098 6238
subst 6122 6133 6124 6229 6239
subst 6122 6124 5952 6130 6240
refl 6119
law 6242
subst 6121 6113 5952 6241 6243
+ 1 6116
= 6117 6245
= 6115 1
* 64 51
* 64 112
+ 6248 6249
* 5956 51
* 5956 127
+ 6251 6252
= 6253 1
+ 64 6249
+ 5956 6252
= 6256 5973
* 5956 1
* 5 70
= 6258 6259
spec 85 5 5802
spec 6260 112 6261
refl 6255
law 6263
subst 6257 6249 5933 6262 6264
+ 1 6252
= 6253 6266
spec 53 64 993
refl 6250
law 6269
subst 6267 6248 64 6268 6270
subst 6254 6255 6104 6265 6271
* 5956 216
+ 6251 6258
= 6273 6274
* 5934 8
* 5934 5
* 5934 1
+ 6277 6278
= 6276 6279
all 6280
spec 74 64 993
spec 6281 51 6282
spec 6275 112 6283
subst 6247 6250 6104 6272 6284
refl 6114
law 6286
subst 6246 6112 6104 6285 6287
subst 6118 6119 6105 6244 6288
* 6101 1
+ 6258 6230
= 6290 6291
* 6006 1
+ 6278 59
= 6293 6294
all 6295
spec 80 64 993
spec 6296 6096 6297
spec 6292 6098 6298
subst 6103 6114 6105 6289 6299
subst 6103 6105 5954 6111 6300
* 6097 283
* 6101 561
= 6303 6290
= 561 1
+ 112 51
spec 5698 51 5699
= 1 5473
= 5473 1
+ 112 0
s 6310
= 5480 193
add0 112
law 6313
refl 6311
law 6315
subst 6312 6310 112 6314 6316
addS 112 0
law 6318
subst 6309 6311 283 6317 6319
refl 6306
law 6321
subst 6308 6306 283 6320 6322
subst 6305 6306 6098 6307 6323
refl 6302
law 6325
subst 6304 283 6098 6324 6326
* 1 561
= 5947 6328
= 5946 1
+ 64 5935
+ 6331 17
+ 5956 5958
+ 6333 1
+ 5956 5987
= 6334 6335
spec 6089 5935 6090
spec 6336 17 6337
= 5946 2961
= 5945 1
* 1 5997
* 5 25
+ 5956 59
= 6342 6343
spec 73 5 5346
spec 6344 5934 6345
= 5945 59
= 5929 1
= 5929 42
= 5805 5797
spec 66 112 993
spec 6350 17 6351
refl 445
law 6353
subst 6349 348 5934 6352 6354
subst 6348 6006 5997 6015 6355
refl 448
law 6357
subst 6347 445 5997 6356 6358
subst 6340 6341 6331 6346 6359
refl 449
law 6361
subst 6339 448 6331 6360 6362
subst 6330 6332 6097 6338 6363
refl 450
law 6365
subst 6329 449 6097 6364 6366
subst 6095 6302 6099 6327 6367
subst 6095 6099 5954 6301 6368
refl 451
law 6370
subst 6094 450 5954 6369 6371
subst 5950 5955 5944 6093 6372
subst 5949 451 5944 6373 6371
+ 5938 5997
+ 5935 6375
+ 5933 6376
+ 64 6377
+ 17 6378
+ 17 961
+ 5961 6380
+ 5958 6381
+ 5957 6382
+ 5956 6383
+ 112 6384
= 6385 1
+ 17 6377
+ 64 6387
+ 112 6383
+ 5956 6389
= 6390 5973
= 6389 1
+ 17 6376
+ 5933 6393
+ 112 6382
+ 5957 6395
= 6396 5980
= 6395 1
+ 17 6375
+ 5935 6399
+ 112 6381
+ 5958 6401
= 6402 5987
= 6401 1
+ 5938 5998
+ 112 6380
+ 5961 6406
= 6407 5994
refl 6405
law 6409
subst 6408 5998 5940 6005 6410
+ 112 5994
+ 5961 113
= 6412 6413
spec 6002 5938 6003
spec 6414 5997 6415
subst 6404 6405 5941 6411 6416
refl 6400
law 6418
subst 6403 6399 5941 6417 6419
+ 112 5987
+ 5958 113
= 6421 6422
spec 6002 5935 6003
spec 6423 6375 6424
subst 6398 6400 5942 6420 6425
refl 6394
law 6427
subst 6397 6393 5942 6426 6428
+ 112 5980
+ 5957 113
= 6430 6431
spec 6002 5933 6003
spec 6432 6376 6433
subst 6392 6394 5943 6429 6434
refl 6388
law 6436
subst 6391 6387 5943 6435 6437
+ 112 5973
+ 5956 113
= 6439 6440
spec 6002 64 6003
spec 6441 6377 6442
subst 6386 6388 5944 6438 6443
= 5931 113
= 5930 1
* 1 112
+ 1 6447
+ 51 6448
* 6449 5997
+ 5 1076
+ 51 6451
* 6452 6380
= 6453 1
+ 5933 6123
+ 64 6455
+ 5997 6456
+ 5957 6125
+ 5956 6458
+ 6380 6459
= 6460 1
+ 5938 5934
+ 5935 6462
+ 5933 6463
+ 64 6464
+ 5 6465
+ 5961 961
+ 5958 6467
+ 5957 6468
+ 5956 6469
+ 17 6470
= 6471 1
+ 5 6464
+ 64 6473
+ 17 6469
+ 5956 6475
= 6476 5973
= 6475 1
+ 5 6463
+ 5933 6479
+ 17 6468
+ 5957 6481
= 6482 5980
= 6481 1
+ 5 6462
+ 5935 6485
+ 17 6467
+ 5958 6487
= 6488 5987
+ 17 5994
+ 5961 25
= 6490 6491
spec 5551 5938 5552
spec 6492 5934 6493
refl 6486
law 6495
subst 6489 6485 6375 6494 6496
+ 17 5987
+ 5958 25
= 6498 6499
spec 5551 5935 5552
spec 6500 6462 6501
subst 6484 6486 6376 6497 6502
refl 6480
law 6504
subst 6483 6479 6376 6503 6505
+ 17 5980
+ 5957 25
= 6507 6508
spec 5551 5933 5552
spec 6509 6463 6510
subst 6478 6480 6377 6506 6511
refl 6474
law 6513
subst 6477 6473 6377 6512 6514
+ 17 5973
+ 5956 25
= 6516 6517
spec 5551 64 5552
spec 6518 6464 6519
subst 6472 6474 6378 6515 6520
+ 5934 6456
+ 5 6522
+ 961 6459
+ 17 6524
= 6525 25
= 6524 1
+ 5934 6455
+ 64 6528
+ 961 6458
+ 5956 6530
= 6531 5973
= 6530 1
+ 5934 6123
+ 5933 6534
+ 961 6125
+ 5957 6536
= 6537 5980
= 6536 1
+ 5934 5938
+ 5935 6540
+ 961 5961
+ 5958 6542
= 6543 5987
spec 6013 5938 6014
refl 6541
law 6546
subst 6544 6540 6462 6545 6547
+ 961 5987
+ 5958 6011
= 6549 6550
+ 5122 8
+ 5122 1
+ 5 6553
= 6552 6554
all 6555
spec 34 5934 993
spec 6556 5935 6557
spec 6551 5938 6558
subst 6539 6541 6463 6548 6559
refl 6535
law 6561
subst 6538 6534 6463 6560 6562
+ 961 5980
+ 5957 6011
= 6564 6565
spec 6556 5933 6557
spec 6566 6123 6567
subst 6533 6535 6464 6563 6568
refl 6529
law 6570
subst 6532 6528 6464 6569 6571
+ 961 5973
+ 5956 6011
= 6573 6574
spec 6556 64 6557
spec 6575 6455 6576
subst 6527 6529 6465 6572 6577
refl 6523
law 6579
subst 6526 6522 6465 6578 6580
+ 6380 1
+ 17 6011
= 6582 6583
spec 5198 5934 5199
spec 6584 6456 6585
subst 6461 6523 6466 6581 6586
subst 6461 6466 6378 6521 6587
* 51 5997
* 6448 5997
+ 6589 6590
* 51 6380
* 6451 6380
+ 6592 6593
= 6594 1
+ 5997 6590
+ 6380 6593
= 6597 6582
= 6593 1
+ 5933 5938
+ 6331 6600
+ 5957 5961
+ 6333 6602
= 6603 1
+ 5935 6600
+ 64 6605
+ 5958 6602
+ 5956 6607
= 6608 5973
+ 5958 5980
+ 5957 5987
= 6610 6611
+ 6054 1
+ 5 6613
= 6057 6614
all 6615
spec 34 5935 993
spec 6616 5933 6617
spec 6612 5938 6618
refl 6606
law 6620
subst 6609 6605 6455 6619 6621
spec 6336 6600 6337
subst 6604 6606 6456 6622 6623
* 6447 5997
+ 6341 6625
* 5 6380
* 1076 6380
+ 6627 6628
= 6629 1
+ 6331 6625
+ 6333 6628
= 6632 6334
= 6628 1
* 6447 5
* 6447 5934
+ 6635 6636
* 1076 17
* 1076 961
+ 6638 6639
= 6640 1
+ 5933 6636
+ 5957 6639
= 6643 5980
= 6639 1
* 112 5934
* 1 6646
* 127 961
* 5 6648
= 6649 59
= 6648 1
* 348 112
* 5928 127
= 6653 5797
refl 6652
law 6655
subst 6654 348 5934 6352 6656
= 1 6653
* 5928 1
* 127 238
= 6659 6660
all 5819
spec 86 112 993
spec 6662 17 6663
spec 6661 112 6664
subst 6658 6652 6646 6665 6656
subst 6651 6652 6179 6657 6666
subst 6651 6179 5937 6193 6667
refl 6647
law 6669
subst 6650 6646 5937 6668 6670
* 1076 1
* 5 5805
= 6672 6673
spec 85 112 5802
spec 6674 5934 6675
subst 6645 6647 5938 6671 6676
refl 6642
law 6678
subst 6644 6636 5938 6677 6679
+ 1 6639
= 6640 6681
= 6638 1
* 1 148
* 5 146
= 6685 59
spec 6350 5 6351
refl 6684
law 6688
subst 6686 148 1135 6687 6689
spec 6674 5 6675
subst 6683 6684 5933 6690 6691
refl 6637
law 6693
subst 6682 6635 5933 6692 6694
subst 6641 6642 6600 6680 6695
* 1076 25
+ 6638 6672
= 6697 6698
* 17 364
* 6700 8
* 6700 5
* 6700 1
+ 6702 6703
= 6701 6704
all 6705
spec 74 6447 993
spec 6706 5 6707
spec 6699 5934 6708
subst 6634 6637 6600 6696 6709
refl 6631
law 6711
subst 6633 6625 6600 6710 6712
+ 1 6628
= 6629 6714
refl 6626
law 6716
subst 6715 6341 6331 6346 6717
subst 6630 6631 6601 6713 6718
* 6451 1
+ 59 6672
= 6720 6721
spec 79 6447 5372
spec 6722 5997 6723
subst 6599 6626 6601 6719 6724
subst 6599 6601 6456 6624 6725
refl 6596
law 6727
subst 6598 6590 6456 6726 6728
+ 1 6593
= 6594 6730
= 6592 1
* 51 5934
+ 760 6733
* 51 961
+ 1670 6735
= 6736 1
+ 5 6733
+ 17 6735
= 6739 25
spec 56 5934 993
refl 6738
law 6742
subst 6740 6733 5934 6741 6743
+ 1 6735
= 6736 6745
spec 56 5 993
refl 6734
law 6748
subst 6746 760 5 6747 6749
subst 6737 6738 5997 6744 6750
* 51 25
+ 1670 55
= 6752 6753
* 51 8
+ 760 55
= 6755 6756
all 6757
spec 74 51 993
spec 6758 5 6759
spec 6754 5934 6760
subst 6732 6734 5997 6751 6761
refl 6591
law 6763
subst 6731 6589 5997 6762 6764
subst 6595 6596 6457 6729 6765
* 6452 1
+ 55 6720
= 6767 6768
spec 5464 6448 5465
spec 6769 5997 6770
subst 6454 6591 6457 6766 6771
subst 6454 6457 6378 6588 6772
* 6449 445
* 6452 5929
= 6775 6767
refl 6774
law 6777
subst 6776 445 5997 6356 6778
* 1 5929
= 5930 6780
= 666 1
+ 6448 51
+ 6451 51
= 6784 1
+ 51 6447
+ 1 6786
+ 5 216
+ 51 8
= 6788 6789
spec 34 1 993
spec 33 51 6791
spec 6790 6447 6792
+ 6447 51
+ 1 6794
+ 1076 51
+ 5 6796
= 6797 8
+ 1076 1
+ 1 1076
= 6799 6800
spec 15 6447 993
spec 6801 51 6802
refl 6795
law 6804
subst 6798 6794 6786 6803 6805
+ 6451 1
+ 5 6799
= 6807 6808
spec 22 6447 5241
spec 6809 51 6810
subst 6785 6795 6787 6806 6811
subst 6785 6787 6449 6793 6812
s 6448
= 1 6784
+ 6448 0
s 6816
+ 6451 0
s 6818
= 6819 193
add0 6448
law 6821
refl 6817
law 6823
subst 6820 6816 6448 6822 6824
addS 6448 0
law 6826
subst 6785 6817 6814 6825 6827
refl 6783
law 6829
subst 6815 6783 6814 6828 6830
= 666 193
= 568 1
* 6098 1
* 5441 5
= 6835 1
+ 55 238
+ 760 6154
= 6838 1
+ 1 238
+ 5 6154
= 6841 8
spec 6350 1 6351
refl 6840
law 6844
subst 6842 238 6447 6843 6845
+ 1 6154
= 6838 6847
refl 6837
law 6849
subst 6848 55 1 1001 6850
subst 6839 6840 6448 6846 6851
* 5441 1
+ 55 5805
= 6853 6854
spec 5464 112 5465
spec 6855 1 6856
subst 6836 6837 6448 6852 6857
= 568 64
refl 288
law 6860
subst 6859 283 6098 6324 6861
subst 6833 6834 6448 6858 6862
refl 444
law 6864
subst 6832 288 6448 6863 6865
subst 6782 6814 6783 6831 6866
subst 6782 6783 6449 6813 6867
refl 446
law 6869
subst 6781 444 6449 6868 6870
subst 6446 6774 6450 6779 6871
subst 6446 6450 6378 6773 6872
refl 447
law 6874
subst 6445 446 6378 6873 6875
subst 5932 6379 5944 6444 6876
subst 5932 5944 451 6374 6877
gen 6878
gen 6879
gen 6880
gen 6881
mp 456 5927 6882
intro 6883
imp 423 4639
all 6885
imp 6886 89
all 6887
imp 6888 89
imp 204 6889
all 6890
spec 6890 1 993
spec 92 1 993
mp 92 6892 6893
intro 6894
imp 287 4639
all 6896
imp 6897 89
all 6898
imp 6899 89
imp 379 6900
imp 6890 6901
all 6902
= 7 0
imp 6904 89
all 6905
imp 6906 89
imp 6907 434
all 6908
imp 6909 89
all 6910
imp 6911 89
imp 97 6912
ind 6890
* 6 112
s 6915
* 6916 1
* 303 0
s 6918
= 6917 6919
imp 6920 89
all 6921
imp 6922 89
imp 6907 6923
all 6924
spec 6910 0 993
spec 181 1 993
imp 97 186
imp 856 6928
= 665 17
imp 6930 89
all 6931
imp 6932 89
imp 108 1251
imp 6933 6934
all 6935
spec 125 193 993
spec 6936 0 6937
spec 6929 1 6938
mp 6907 6939 993
spec 97 1 993
mp 97 6940 6941
mp 180 6927 6942
intro 6943
dne 6944
intro 6945
gen 6946
mp 6925 6926 6947
intro 6948
intro 6949
mp 6913 6914 6950
spec 3812 5 3813
mp 102 6952 3815
mp 379 6953 993
mp 204 993 6954
= 7 561
imp 6956 89
all 6957
imp 6958 89
* 3288 17
s 6960
= 4649 6961
imp 6962 89
all 6963
imp 6964 89
imp 6959 6965
all 6966
imp 6967 89
all 6968
imp 6969 89
* 384 5
= 6971 4861
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
= 113 112
imp 6978 89
all 6979
imp 6980 89
* 514 5
= 6982 4872
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 4630 6989
imp 4800 6990
imp 3286 6991
imp 3279 6992
imp 2845 3336
imp 229 6994
all 6995
* 685 5
s 4897
= 6997 6998
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 379 7005
imp 3417 7006
imp 6996 7007
imp 3332 7008
all 7009
= 216 519
imp 7011 89
all 7012
imp 7013 89
= 59 690
imp 7015 89
all 7016
imp 7017 89
imp 363 7018
imp 229 7019
all 7020
* 718 5
* 2506 1
s 7023
= 7022 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 379 7031
imp 375 7032
imp 7021 7033
imp 7014 7034
all 7035
all 7036
spec 400 112 993
spec 7037 17 7038
spec 7010 17 7039
spec 6993 5 7040
mp 359 7041 993
mp 371 7042 993
spec 92 17 993
mp 6981 7043 7044
mp 740 7045 993
= 7 563
imp 7047 89
all 7048
imp 7049 89
* 5002 17
s 7051
= 5034 7052
imp 7053 89
all 7054
imp 7055 89
imp 7050 7056
all 7057
imp 7058 89
all 7059
imp 7060 89
= 7 810
imp 7062 89
all 7063
imp 7064 89
* 3561 1
* 3592 17
s 7067
= 7066 7068
imp 7069 89
all 7070
imp 7071 89
imp 7065 7072
all 7073
imp 7074 89
all 7075
imp 7076 89
* 127 7052
+ 7078 17
* 5002 7079
s 7080
= 5034 7081
imp 7082 89
all 7083
imp 7084 89
imp 7050 7085
all 7086
* 17 4861
+ 7088 1
spec 7075 7089 993
* 718 1
= 7091 5
imp 7092 89
all 7093
imp 7094 89
s 5112
* 4698 7096
* 112 7096
+ 7098 5
* 3288 7099
s 7100
= 1 7081
* 5002 1
s 7103
* 127 7104
+ 7105 1
* 5002 7106
s 7107
* 5004 7104
= 7108 7109
* 3592 1
s 7111
* 5 7112
+ 7113 1
* 3592 7114
s 7115
* 3592 5
s 7117
* 7118 7112
= 7116 7119
all 7120
spec 411 3288 993
spec 7121 112 7122
spec 7110 5 7123
refl 7101
law 7125
subst 7102 7101 7097 7124 7126
= 1 127
imp 7128 89
* 5004 7052
= 5034 7130
imp 7131 89
all 7132
imp 7133 89
* 3592 364
s 7135
= 7091 7136
imp 7137 89
all 7138
imp 7139 89
* 7136 5
= 7091 7141
imp 7142 89
all 7143
imp 7144 89
imp 7140 7145
= 4954 17
imp 7147 89
all 7148
imp 7149 89
= 4954 69
imp 7151 89
all 7152
imp 7153 89
imp 7150 7154
all 7155
* 193 512
s 7157
spec 249 7158 993
spec 7156 4698 7159
spec 7146 7096 7160
= 7 364
imp 7162 89
all 7163
imp 7164 89
= 7066 7136
imp 7166 89
all 7167
imp 7168 89
imp 5031 7169
spec 7170 1 993
spec 209 127 4582
spec 252 1 993
spec 251 127 7173
mp 7050 7174 993
mp 2677 7172 7175
mp 7129 7176 993
mp 7165 7171 7177
mp 5038 7161 7178
mp 7134 993 7179
intro 7180
* 3592 112
s 7182
* 7136 7183
= 7066 7184
imp 7185 89
all 7186
imp 7187 89
subst 4048 1 127 993 4171
* 810 690
s 7190
* 7191 1
= 7192 5
imp 7193 89
all 7194
imp 7195 89
* 7096 4698
= 1 7130
* 5004 1
* 1 5004
= 7199 7200
spec 66 4698 993
spec 7201 7096 7202
refl 7097
law 7204
subst 7198 7097 7197 7203 7205
* 2476 1
= 7207 7052
imp 7208 89
all 7209
imp 7210 89
= 7192 7183
imp 7212 89
all 7213
imp 7214 89
* 7183 5
= 7192 7216
imp 7217 89
all 7218
imp 7219 89
imp 7215 7220
* 1290 723
s 7222
* 7223 1
= 7224 17
imp 7225 89
all 7226
imp 7227 89
= 7224 69
imp 7229 89
all 7230
imp 7231 89
imp 7228 7232
all 7233
spec 249 2447 993
spec 7234 7096 7235
spec 7221 4698 7236
* 2447 17
= 7238 7096
spec 7209 17 993
mp 7239 7240 993
intro 7241
mp 7211 7237 7242
subst 7196 7197 7097 7206 7243
subst 7188 127 1 7189 7244
mp 7134 993 7245
intro 7246
mp 7129 7181 7247
intro 7248
dne 7249
subst 7095 7097 7101 7127 7250
intro 7251
gen 7252
mp 7087 7090 7253
intro 7254
mp 7077 993 7255
intro 7256
gen 7257
mp 6974 993 7258
intro 7259
dne 7260
mp 7061 993 7261
intro 7262
gen 7263
mp 6977 7046 7264
intro 7265
dne 7266
mp 6970 993 7267
intro 7268
gen 7269
mp 6888 6955 7270
intro 7271
dne 7272
intro 7273
intro 7274
gen 7275
mp 6903 6951 7276
mp 6891 6895 7277
intro 7278
intro 7279
gen 7280
gen 7281
mp 443 6884 7282
intro 7283
s 148
* 17 7285
+ 7286 5
* 112 7287
s 7288
= 7289 1
* 17 17
* 5 7291
* 1 7292
* 1 17
+ 7294 5956
+ 7293 7295
+ 51 7296
s 348
* 7298 7285
= 1 7299
= 7299 1
+ 51 5956
+ 51 7294
* 7302 7303
+ 51 5934
+ 51 1135
* 7305 7306
= 7307 1
+ 7293 5956
+ 7303 7309
* 5 5937
+ 7311 5934
+ 7306 7312
= 7313 1
+ 7294 7309
+ 51 7315
+ 1135 7312
+ 51 7317
= 7318 216
+ 7311 1
+ 1135 7320
+ 1135 1
+ 7311 7322
= 7321 7323
+ 1459 8
+ 1459 1
+ 5 7326
= 7325 7327
all 7328
spec 34 7294 993
spec 7329 7293 7330
spec 7324 5956 7331
refl 7316
law 7333
subst 7319 7315 7296 7332 7334
+ 7306 1
+ 51 7322
= 7336 7337
+ 5460 1
= 7339 6789
all 7340
spec 23 51 993
spec 7341 7294 7342
spec 7338 7309 7343
subst 7314 7316 7297 7335 7344
* 51 7303
* 5956 7303
+ 7346 7347
* 51 7306
* 5934 7306
+ 7349 7350
= 7351 1
+ 7303 7347
+ 7306 7350
= 7354 7336
= 7350 1
+ 5956 7293
+ 5934 1
+ 1 5934
= 7358 7359
spec 15 5956 993
spec 7360 7293 7361
* 5956 7294
+ 6251 7363
* 5934 51
* 5934 1135
+ 7365 7366
= 7367 1
+ 5956 7363
+ 5934 7366
= 7370 7358
= 7366 1
* 1 7291
* 5 7373
* 5 5936
* 17 7375
= 7376 1
* 64 7291
spec 6260 7291 6261
* 59 7291
* 69 5936
* 1 5936
= 7381 7382
= 70 7294
spec 66 5 993
spec 7384 1 7385
refl 7380
law 7387
subst 7383 59 64 7386 7388
= 1 7381
* 148 1
* 112 59
= 7391 7392
all 7393
spec 86 5 993
spec 7394 1 7395
spec 84 7291 7396
subst 7390 7380 7374 7397 7388
subst 7377 7380 7378 7389 7398
subst 7377 7378 7293 7379 7399
* 17 7294
* 5 7401
* 112 1135
* 17 7403
= 7404 70
= 7403 1
* 7294 17
* 1135 1
* 5 238
= 7408 7409
spec 85 17 5802
spec 7410 17 7411
* 70 17
* 148 112
= 7414 6447
= 238 6447
spec 66 17 993
spec 7416 1 7417
refl 7413
law 7419
subst 7415 70 7294 7418 7420
= 1 7414
spec 6190 1 6191
spec 7393 17 7423
subst 7422 7413 7401 7424 7420
subst 7406 7413 7407 7421 7425
subst 7406 7407 7373 7412 7426
refl 7402
law 7428
subst 7405 7401 7373 7427 7429
* 17 238
= 6278 7431
spec 7394 17 7395
spec 7432 7294 7433
subst 7372 7402 7374 7430 7434
subst 7372 7374 7293 7400 7435
refl 7369
law 7437
subst 7371 7363 7293 7436 7438
+ 1 7366
= 7367 7440
spec 53 5956 993
refl 7364
law 7443
subst 7441 6251 5956 7442 7444
subst 7368 7369 7357 7439 7445
* 5934 216
+ 7365 6278
= 7447 7448
* 961 8
* 961 5
+ 7451 6184
= 7450 7452
all 7453
spec 74 5956 993
spec 7454 51 7455
spec 7449 7294 7456
subst 7356 7364 7357 7446 7457
subst 7356 7357 7309 7362 7458
refl 7353
law 7460
subst 7355 7347 7309 7459 7461
+ 1 7350
= 7351 7463
= 7349 1
* 51 7294
+ 1105 7466
* 51 1135
+ 1105 7468
= 7469 1
+ 51 7466
+ 51 7468
= 7472 216
spec 56 7294 993
refl 7471
law 7475
subst 7473 7466 7294 7474 7476
+ 1 7468
= 7469 7478
refl 7467
law 7480
subst 7479 1105 51 1188 7481
subst 7470 7471 7303 7477 7482
* 51 216
+ 1105 55
= 7484 7485
spec 6758 51 6759
spec 7486 7294 7487
subst 7465 7467 7303 7483 7488
refl 7348
law 7490
subst 7464 7346 7303 7489 7491
subst 7352 7353 7310 7462 7492
* 7305 1
+ 55 6278
= 7494 7495
spec 5464 5956 5465
spec 7496 7303 7497
subst 7308 7348 7310 7493 7498
subst 7308 7310 7297 7345 7499
* 7302 402
* 7305 7285
= 7502 7494
= 7285 1
+ 7294 51
+ 1 1135
= 7322 7506
spec 15 7294 993
spec 7507 51 7508
s 7294
+ 1135 51
= 1 7511
= 7511 1
+ 7294 0
s 7514
+ 1135 0
s 7516
= 7517 193
add0 7294
law 7519
refl 7515
law 7521
subst 7518 7514 7294 7520 7522
addS 7294 0
law 7524
subst 7513 7515 7510 7523 7525
refl 7505
law 7527
subst 7512 7505 7510 7526 7528
= 7285 193
refl 402
law 7531
subst 7530 70 7294 7418 7532
subst 7504 7510 7505 7529 7533
subst 7504 7505 7303 7509 7534
refl 7501
law 7536
subst 7503 402 7303 7535 7537
* 1 7285
= 7299 7539
= 7298 1
+ 5956 51
spec 7360 51 7361
s 5956
+ 5934 51
= 1 7545
= 7545 1
+ 5956 0
s 7548
+ 5934 0
s 7550
= 7551 193
add0 5956
law 7553
refl 7549
law 7555
subst 7552 7548 5956 7554 7556
addS 5956 0
law 7558
subst 7547 7549 7544 7557 7559
refl 7542
law 7561
subst 7546 7542 7544 7560 7562
= 7298 193
spec 7416 5 7417
refl 407
law 7566
subst 7564 69 5956 7565 7567
subst 7541 7544 7542 7563 7568
subst 7541 7542 7302 7543 7569
refl 408
law 7571
subst 7540 407 7302 7570 7572
subst 7301 7501 7304 7538 7573
subst 7301 7304 7297 7500 7574
subst 7300 408 7297 7575 7572
+ 7296 51
+ 1135 5934
+ 7311 7578
+ 7579 51
= 7580 1
+ 51 7295
+ 7293 7582
+ 7311 216
+ 51 7320
= 7584 7585
* 17 5960
+ 7587 8
+ 7587 1
+ 5 7589
= 7588 7590
all 7591
spec 34 7293 993
spec 7592 51 7593
spec 7586 7295 7594
+ 7295 51
+ 7293 7596
+ 7578 51
+ 7311 7598
= 7599 7320
= 7598 1
+ 7294 7302
+ 1135 216
= 7603 7337
spec 7329 51 7330
spec 7604 5956 7605
+ 7294 7542
+ 1135 7545
= 7608 7322
refl 7607
law 7610
subst 7609 7542 7302 7543 7611
+ 7578 1
+ 1135 7358
= 7613 7614
+ 1459 5
+ 7616 1
= 7617 7325
all 7618
spec 23 7294 993
spec 7619 5956 7620
spec 7615 51 7621
subst 7601 7607 7602 7612 7622
subst 7601 7602 7582 7606 7623
refl 7597
law 7625
subst 7600 7596 7582 7624 7626
+ 7579 1
+ 7311 7613
= 7628 7629
+ 7587 5
+ 7631 1
= 7632 7588
all 7633
spec 23 7293 993
spec 7634 7295 7635
spec 7630 51 7636
subst 7581 7597 7583 7627 7637
subst 7581 7583 7297 7595 7638
s 7296
= 1 7580
+ 7296 0
s 7642
+ 7579 0
s 7644
= 7645 193
add0 7296
law 7647
refl 7643
law 7649
subst 7646 7642 7296 7648 7650
addS 7296 0
law 7652
subst 7581 7643 7640 7651 7653
refl 7577
law 7655
subst 7641 7577 7640 7654 7656
= 7289 193
= 7288 1
* 1 5956
+ 7660 5
+ 1 7661
* 17 7662
* 5 5934
+ 7664 17
+ 5 7665
* 112 7666
= 7667 1
* 17 7661
+ 70 7669
* 112 7665
+ 148 7671
= 7672 1
+ 7294 7669
+ 1135 7671
= 7675 7322
= 7671 1
* 17 7660
+ 7678 69
* 112 7664
+ 7680 348
= 7681 1
+ 7293 69
+ 7311 348
= 7684 7320
refl 7683
law 7686
subst 7685 69 5956 7565 7687
+ 1 348
= 7681 7689
= 7680 1
* 17 5956
* 1 7692
* 5 6646
= 7694 59
= 6646 1
* 5956 17
spec 7432 17 7433
* 69 17
= 6652 6447
refl 7699
law 7701
subst 7700 69 5956 7565 7702
= 1 6652
* 348 1
* 112 70
= 7705 7706
spec 6190 5 6191
spec 7707 17 7708
subst 7704 7699 7692 7709 7702
subst 7696 7699 7697 7703 7710
subst 7696 7697 7292 7698 7711
refl 7693
law 7713
subst 7695 7692 7292 7712 7714
* 7294 5956
spec 7410 5956 7411
* 70 5956
* 148 5934
= 7719 5935
refl 7718
law 7721
subst 7720 70 7294 7418 7722
= 1 7719
spec 7393 5956 7423
subst 7724 7718 7678 7725 7722
subst 7691 7718 7716 7723 7726
subst 7691 7716 7693 7717 7727
subst 7691 7693 7293 7715 7728
refl 7679
law 7730
subst 7690 7678 7293 7729 7731
subst 7682 7683 7309 7688 7732
+ 7664 1
* 112 7734
+ 7680 238
= 7735 7736
spec 6157 7660 6158
spec 7737 5 7738
subst 7677 7679 7309 7733 7739
refl 7674
law 7741
subst 7676 7669 7309 7740 7742
+ 1 7671
= 7672 7744
refl 7670
law 7746
subst 7745 70 7294 7418 7747
subst 7673 7674 7315 7743 7748
spec 6157 1 6158
spec 5308 7661 7750
subst 7668 7670 7315 7749 7751
subst 7668 7315 7296 7332 7752
= 7288 238
= 7287 1
+ 7661 1
+ 7665 5
= 7757 1
+ 7660 13
+ 7664 8
+ 5 7734
= 7760 7761
* 17 961
+ 7763 8
+ 7763 1
+ 5 7765
= 7764 7766
all 7767
spec 34 7660 993
spec 7768 1 7769
spec 7762 5 7770
+ 7660 8
+ 7664 18
= 7773 7734
refl 7772
law 7775
subst 7774 8 13 5509 7776
+ 7665 1
+ 7664 25
= 7778 7779
+ 7763 5
+ 7781 1
= 7782 7764
all 7783
spec 23 7660 993
spec 7784 5 7785
spec 7780 1 7786
subst 7758 7772 7759 7777 7787
subst 7758 7759 7662 7771 7788
= 7287 13
= 7286 1
* 5 7303
* 17 7306
= 7793 1
+ 5 7660
spec 4608 7660 4609
* 5 7294
+ 5292 7797
* 17 1135
+ 5295 7799
= 7800 1
+ 5 7797
+ 17 7799
= 7803 25
= 7799 1
* 64 17
spec 6260 17 6261
* 59 17
* 69 112
= 7809 6447
refl 7808
law 7811
subst 7810 59 64 7386 7812
= 1 7809
spec 84 17 7396
subst 7814 7808 7797 7815 7812
subst 7805 7808 7806 7813 7816
subst 7805 7806 7660 7807 7817
refl 7802
law 7819
subst 7804 7797 7660 7818 7820
+ 1 7799
= 7800 7822
refl 7798
law 7824
subst 7823 5292 5 5318 7825
subst 7801 7802 7795 7821 7826
spec 5325 7294 5326
subst 7794 7798 7795 7827 7828
subst 7794 7795 7661 7796 7829
= 7286 70
refl 403
law 7832
subst 7831 402 7303 7535 7833
subst 7791 7792 7661 7830 7834
refl 404
law 7836
subst 7790 403 7661 7835 7837
subst 7755 7756 7662 7789 7838
refl 405
law 7840
subst 7754 404 7662 7839 7841
subst 7659 7663 7296 7753 7842
refl 406
law 7844
subst 7658 405 7296 7843 7845
subst 7290 7640 7577 7657 7846
subst 7290 7577 7297 7639 7847
subst 7290 7297 408 7576 7848
gen 7849
gen 7850
gen 7851
mp 412 7284 7852
intro 7853
* 1777 5
* 2447 1
s 7856
= 7855 7857
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
= 58 364
imp 7865 89
all 7866
spec 3285 193 993
spec 220 1 993
mp 220 7868 7869
= 113 127
imp 7871 89
all 7872
imp 7873 89
imp 635 186
imp 3159 7875
spec 6936 17 6937
spec 7876 112 7877
+ 193 5
= 7879 17
spec 421 5 993
+ 6 17
= 7882 1
+ 51 13
+ 168 5
= 1 7885
= 7885 1
+ 51 17
+ 7888 5
= 7889 1
+ 51 18
= 7891 216
refl 6789
law 7893
subst 7892 8 13 5509 7894
+ 7888 1
+ 51 25
= 7896 7897
spec 7341 5 7342
spec 7898 1 7899
subst 7890 6789 7884 7895 7900
= 7885 13
= 168 1
+ 5 51
spec 4608 51 4609
+ 17 51
= 1 7906
= 7906 1
+ 5 0
s 7909
+ 17 0
s 7911
= 7912 193
add0 5
law 7914
refl 7910
law 7916
subst 7913 7909 5 7915 7917
addS 5 0
law 7919
subst 7908 7910 6 7918 7920
refl 7904
law 7922
subst 7907 7904 6 7921 7923
subst 7903 7904 5460 7905 7924
refl 7
law 7926
subst 7902 6 5460 7925 7927
subst 7887 7339 7884 7901 7928
subst 7886 7 7884 7929 7927
+ 216 5
spec 7341 1 7342
spec 7340 5 7932
= 7882 42
= 6 1
spec 15 1 993
spec 14 51 7936
= 1 7904
= 7904 1
s 1197
= 7910 193
add0 1
law 7942
refl 7940
law 7944
subst 7941 1197 1 7943 7945
addS 1 0
law 7947
subst 7939 7940 193 7946 7948
refl 1215
law 7950
subst 7938 1215 193 7949 7951
subst 7935 1215 216 7937 7952
refl 7879
law 7954
subst 7934 193 216 7953 7955
subst 7883 7931 7884 7933 7956
subst 7883 7884 7 7930 7957
subst 7883 7 17 993 7958
mp 7880 7881 7959
intro 7960
mp 423 7878 7961
mp 7874 7962 993
mp 4630 7870 7963
* 3439 5
s 7207
= 7965 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
* 1777 1
* 1776 1776
* 1776 7975
s 7976
= 7974 7977
imp 7978 89
all 7979
= 216 1776
imp 7981 89
all 7982
imp 7983 89
spec 346 380 993
= 216 568
imp 7986 89
all 7987
imp 7988 89
imp 229 7989
imp 4808 7990
spec 236 168 993
spec 7991 364 7992
mp 4804 7993 4839
mp 3332 7994 993
mp 7984 7985 7995
* 563 690
s 7997
* 7998 5
s 7192
= 7999 8000
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
* 561 17
* 561 3438
* 8008 8009
+ 8010 5
* 3439 8011
= 8012 7966
imp 8013 89
all 8014
imp 8015 89
* 283 5
* 283 1776
* 8017 8018
+ 8019 1
spec 8005 8020 993
* 1777 8020
* 2447 8019
s 8023
= 8022 8024
spec 8014 8019 993
= 8012 1
* 1777 8019
+ 8028 7974
* 3439 8010
+ 8030 7965
= 8031 1
+ 8028 7977
* 3438 3438
* 3438 8034
s 8035
+ 8030 8036
= 8037 1
* 513 8019
s 8039
+ 8028 8040
* 2360 8010
s 8042
+ 8030 8043
= 8044 1
+ 1777 513
* 8046 8019
s 8047
+ 3439 2360
* 8049 8010
s 8050
* 1 8010
s 8052
= 8051 8053
= 1 2476
= 2476 1
+ 283 168
* 8057 512
s 8058
+ 561 283
* 8060 519
s 8061
= 8062 1
+ 1776 513
s 8064
= 1 8049
+ 3439 1
+ 3438 1
s 8068
= 8067 8069
spec 11 1776 993
spec 8070 513 8071
refl 8046
law 8073
subst 8066 8046 8065 8072 8074
= 8062 193
* 8060 1
+ 571 288
= 8077 8078
+ 563 5
* 8080 1
+ 4044 59
= 8081 8082
all 8083
spec 80 283 993
spec 8084 168 8085
spec 8079 512 8086
refl 8059
law 8088
subst 8076 8058 8064 8087 8089
subst 8063 8065 8046 8075 8090
* 1 519
s 8092
= 2476 8093
+ 283 17
s 8095
= 1 8060
addS 283 17
law 8098
refl 8057
law 8100
subst 8097 8057 8096 8099 8101
= 563 193
+ 561 112
= 1 8104
refl 8095
law 8106
subst 8105 8095 127 993 8107
refl 561
law 8109
subst 8103 127 8095 8108 8110
subst 5472 8096 8057 8102 8111
refl 2447
law 8113
subst 8094 561 8057 8112 8114
subst 8056 8059 8046 8091 8115
subst 8055 2447 8046 8116 8114
refl 8048
law 8118
subst 8054 8046 2447 8117 8119
+ 8028 8039
s 8121
+ 8030 8042
s 8123
= 8124 193
= 1 8050
* 8049 1
* 3439 1
* 2360 1
+ 8128 8129
= 8127 8130
+ 7998 5
* 8132 1
* 7998 1
+ 8134 59
= 8133 8135
all 8136
spec 80 1777 993
spec 8137 513 8138
spec 8131 8019 8139
refl 8047
law 8141
subst 8126 8047 8121 8140 8142
refl 8122
law 8144
subst 8125 8121 8047 8143 8145
addS 8028 8039
law 8147
subst 8045 8122 8048 8146 8148
subst 8045 8048 8024 8120 8149
+ 8030 193
= 8037 8151
= 1 8042
= 8042 1
* 168 8017
* 512 8018
* 8155 8156
* 519 8009
* 1 8158
= 8159 8035
* 283 8008
= 1 8161
= 8161 1
* 168 5
* 283 8164
* 283 17
* 561 8166
= 8167 571
refl 8165
law 8169
subst 8168 8164 512 993 8170
+ 7664 1135
+ 5956 8172
+ 5 8173
= 1 8167
= 8167 1
+ 5 5956
* 6098 8177
* 5441 5939
= 8179 1
+ 8177 8172
+ 5939 1
+ 17 7358
= 8182 8183
spec 5198 5956 5199
spec 8184 8172 8185
* 51 8177
* 112 8177
+ 8187 8188
* 51 5939
* 127 5939
+ 8190 8191
= 8192 1
+ 8177 8188
+ 5939 8191
= 8195 8182
= 8191 1
+ 1135 7664
+ 1 1459
= 7326 8199
spec 15 1135 993
spec 8200 7664 8201
* 112 5956
+ 148 8203
* 127 5934
+ 146 8205
= 8206 1
+ 1135 8203
+ 1459 8205
= 8209 7326
= 8205 1
* 5 348
* 17 5928
= 8213 70
refl 8212
law 8215
subst 8214 348 5934 6352 8216
* 1135 17
* 1459 1
* 17 5805
= 8219 8220
spec 7394 112 7395
spec 8221 17 8222
* 148 17
* 146 112
= 8225 6447
refl 8224
law 8227
subst 8226 148 1135 6687 8228
= 1 8225
* 146 1
* 127 70
= 8231 8232
spec 6662 5 6663
spec 8233 17 8234
subst 8230 8224 8203 8235 8228
subst 8211 8224 8218 8229 8236
subst 8211 8218 8212 8223 8237
subst 8211 8212 7664 8217 8238
refl 8208
law 8240
subst 8210 8203 7664 8239 8241
+ 1 8205
= 8206 8243
refl 8204
law 8245
subst 8244 148 1135 6687 8246
subst 8207 8208 8198 8242 8247
* 127 25
+ 146 5805
= 8249 8250
* 364 8
+ 5807 5457
= 8252 8253
all 8254
spec 74 112 993
spec 8255 5 8256
spec 8251 5956 8257
subst 8197 8204 8198 8248 8258
subst 8197 8198 8172 8202 8259
refl 8194
law 8261
subst 8196 8188 8172 8260 8262
+ 1 8191
= 8192 8264
= 8190 1
* 51 5956
+ 760 8267
+ 1670 6733
= 8269 1
+ 5 8267
+ 17 6733
= 8272 25
spec 56 5956 993
refl 8271
law 8275
subst 8273 8267 5956 8274 8276
+ 1 6733
= 8269 8278
refl 8268
law 8280
subst 8279 760 5 6747 8281
subst 8270 8271 8177 8277 8282
spec 6754 5956 6760
subst 8266 8268 8177 8283 8284
refl 8189
law 8286
subst 8265 8187 8177 8285 8287
subst 8193 8194 8181 8263 8288
spec 6855 8177 6856
subst 8180 8189 8181 8289 8290
subst 8180 8181 8174 8186 8291
* 6098 8164
* 5441 8166
= 8294 6853
= 8166 1
* 7888 5
* 6098 17
= 8298 1
+ 760 69
+ 1670 348
= 8301 1
+ 5 69
+ 17 348
= 8304 25
refl 8303
law 8306
subst 8305 69 5956 7565 8307
= 8301 7689
refl 8300
law 8310
subst 8309 760 5 6747 8311
subst 8302 8303 8177 8308 8312
= 6834 6837
spec 5464 17 5465
spec 8314 5 8315
subst 8299 8300 8177 8313 8316
= 8166 7294
= 283 1
spec 2962 51 2963
= 1 6306
= 6306 1
= 6311 193
add0 17
law 8324
refl 7912
law 8326
subst 8323 7911 17 8325 8327
addS 17 0
law 8329
subst 8322 7912 168 8328 8330
refl 7906
law 8332
subst 8321 7906 168 8331 8333
subst 8319 7906 7888 8320 8334
refl 8164
law 8336
subst 8318 168 7888 8335 8337
subst 8296 8297 8177 8317 8338
refl 8293
law 8340
subst 8295 8164 8177 8339 8341
* 1 8166
= 8167 8343
subst 8344 283 6098 6324 8170
subst 8176 8293 8178 8342 8345
subst 8176 8178 8174 8292 8346
subst 8175 8165 8174 8347 8170
+ 5 1135
* 7888 8349
+ 17 1459
* 6098 8351
= 8352 1
+ 5956 7664
+ 8349 8354
+ 5934 7763
+ 8351 8356
= 8357 1
+ 1135 8354
+ 5 8359
+ 1459 8356
+ 17 8361
= 8362 25
= 8361 1
+ 5956 8198
+ 1459 7763
+ 5934 8366
= 8367 7358
refl 8365
law 8369
subst 8368 8198 8172 8202 8370
+ 1459 7358
+ 5934 7326
= 8372 8373
+ 818 8
+ 818 1
+ 5 8376
= 8375 8377
all 8378
spec 34 1135 993
spec 8379 5956 8380
spec 8374 7664 8381
subst 8364 8365 8173 8371 8382
refl 8360
law 8384
subst 8363 8359 8173 8383 8385
+ 8351 1
+ 17 7326
= 8387 8388
spec 5198 1135 5199
spec 8389 8354 8390
subst 8358 8360 8174 8386 8391
* 51 8349
* 17 8349
+ 8393 8394
* 51 8351
* 112 8351
+ 8396 8397
= 8398 1
+ 8349 8394
+ 8351 8397
= 8401 8387
= 8397 1
+ 69 7799
* 112 1459
+ 348 8405
= 8406 1
+ 5956 7799
+ 5934 8405
= 8409 7358
= 8405 1
* 5956 112
spec 7432 112 7433
* 348 127
= 8414 5797
refl 7809
law 8416
subst 8415 69 5956 7565 8417
= 1 8414
spec 7707 112 7708
subst 8419 7809 7799 8420 8417
subst 8411 7809 8412 8418 8421
subst 8411 8412 7664 8413 8422
refl 8408
law 8424
subst 8410 7799 7664 8423 8425
+ 1 8405
= 8406 8427
refl 8404
law 8429
subst 8428 69 5956 7565 8430
subst 8407 8408 8354 8426 8431
* 112 25
+ 348 238
= 8433 8434
spec 6157 5 6158
spec 8435 1135 8436
subst 8403 8404 8354 8432 8437
refl 8400
law 8439
subst 8402 8394 8354 8438 8440
+ 1 8397
= 8398 8442
= 8396 1
+ 760 7468
* 51 1459
+ 1670 8446
= 8447 1
+ 5 7468
+ 17 8446
= 8450 25
spec 56 1135 993
refl 8449
law 8453
subst 8451 7468 1135 8452 8454
+ 1 8446
= 8447 8456
refl 8445
law 8458
subst 8457 760 5 6747 8459
subst 8448 8449 8349 8455 8460
spec 6754 1135 6760
subst 8444 8445 8349 8461 8462
refl 8395
law 8464
subst 8443 8393 8349 8463 8465
subst 8399 8400 8355 8441 8466
spec 8314 8349 8315
subst 8353 8395 8355 8467 8468
subst 8353 8355 8174 8392 8469
* 7888 8017
* 6098 8008
= 8472 6834
= 8008 1
* 6098 5
* 5441 17
= 8476 1
+ 760 148
+ 1670 146
= 8479 1
+ 5 148
+ 17 146
= 8482 25
refl 8481
law 8484
subst 8483 148 1135 6687 8485
+ 1 146
= 8479 8487
refl 8478
law 8489
subst 8488 760 5 6747 8490
subst 8480 8481 8349 8486 8491
spec 6855 5 6856
subst 8477 8478 8349 8492 8493
= 8008 7294
refl 8017
law 8496
subst 8495 283 6098 6324 8497
subst 8474 8475 8349 8494 8498
refl 8471
law 8500
subst 8473 8017 8349 8499 8501
* 1 8008
= 8161 8503
refl 8155
law 8505
subst 8504 168 7888 8335 8506
subst 8163 8471 8350 8502 8507
subst 8163 8350 8174 8470 8508
subst 8163 8174 8165 8348 8509
subst 8163 8165 1776 8171 8510
subst 8162 8155 1776 8511 8506
* 3438 1
= 8513 8035
= 1 8158
= 8158 1
* 512 283
* 8517 1776
* 519 561
* 8519 3438
* 1 3438
= 8520 8521
* 519 1
= 8523 8092
spec 66 512 993
spec 8524 283 8525
refl 8518
law 8527
subst 8522 8517 1776 8526 8528
= 1 8520
* 8519 1
* 519 571
= 8531 8532
* 690 5
* 8534 1
* 690 59
= 8535 8536
all 8537
spec 86 512 993
spec 8538 283 8539
spec 8533 1776 8540
subst 8530 8518 8156 8541 8528
subst 8516 8518 7975 8529 8542
refl 8156
law 8544
subst 8515 8156 7975 8543 8545
refl 7976
law 8547
subst 8514 7975 8156 8546 8548
subst 8160 1776 8155 8512 8549
* 8008 1
* 2360 8551
* 8161 8523
= 8552 8553
* 2406 59
* 690 1
* 568 8556
= 8555 8557
all 8558
* 4040 59
* 2631 70
= 8560 8561
all 8562
all 8563
spec 354 168 993
spec 8564 512 8565
spec 8559 8017 8566
spec 8554 8018 8567
subst 8154 8157 7976 8550 8568
refl 8039
law 8570
subst 8153 8039 7976 8569 8571
refl 8033
law 8573
subst 8152 7976 8039 8572 8574
subst 8038 8041 8024 8150 8575
+ 8030 1
= 8031 8577
refl 8029
law 8579
subst 8578 7974 7977 993 8580
subst 8032 8033 8024 8576 8581
+ 8010 1
* 3439 8583
+ 8030 8128
= 8584 8585
* 7998 8
+ 7999 8134
= 8587 8588
all 8589
spec 74 1777 993
spec 8590 8019 8591
spec 8586 1 8592
subst 8027 8029 8024 8582 8593
mp 8025 8026 8594
intro 8595
mp 8016 8021 8596
intro 8597
mp 8007 993 8598
intro 8599
gen 8600
mp 7980 7996 8601
intro 8602
dne 8603
mp 7973 993 8604
intro 8605
gen 8606
mp 7867 7964 8607
intro 8608
dne 8609
mp 7864 993 8610
intro 8611
gen 8612
mp 378 993 8613
intro 8614
dne 8615
intro 8616
intro 8617
intro 8618
intro 8619
gen 8620
gen 8621
gen 8622
gen 8623
mp 401 7854 8624
intro 8625
* 5928 69
= 8627 1
* 112 83
* 112 69
* 127 8630
= 8631 1
* 112 6259
* 146 148
= 1 8634
spec 8233 70 8234
refl 350
law 8637
subst 8635 350 8633 8636 8638
= 8631 5805
= 8630 1
* 17 148
= 1 8642
= 8642 1
= 8642 70
refl 6259
law 8646
subst 8645 70 7294 7418 8647
subst 8644 7797 7660 7818 8648
subst 8643 6259 7660 8649 8647
* 17 64
= 8203 1
* 1 69
= 8212 59
refl 8653
law 8655
subst 8654 69 5956 7565 8656
* 7294 5
spec 7410 5 7411
* 70 5
= 8224 7294
refl 8660
law 8662
subst 8661 70 7294 7418 8663
= 1 8224
spec 7393 5 7423
subst 8665 8660 8651 8666 8663
subst 8652 8660 8658 8664 8667
subst 8652 8658 8653 8659 8668
subst 8652 8653 7660 8657 8669
= 8630 238
refl 83
law 8672
subst 8671 59 64 7386 8673
subst 8641 8651 7660 8670 8674
subst 8641 7660 6259 8650 8675
refl 8629
law 8677
subst 8640 83 6259 8676 8678
subst 8632 8633 350 8639 8679
spec 6661 59 6664
subst 8628 8629 350 8680 8681
gen 8682
gen 8683
gen 8684
gen 8685
mp 355 8626 8686
intro 8687
spec 337 1 993
mp 229 8689 993
* 168 1
* 17 7291
s 8692
= 8691 8693
imp 8694 89
all 8695
imp 8696 89
s 59
* 6 8698
= 8699 341
spec 8695 8698 993
s 64
* 193 8702
* 1 1
* 1 8704
s 8705
= 8703 8706
subst 2047 5 193 993 2049
* 6 5
s 8709
* 2031 8710
= 8711 1
+ 8704 8705
+ 8704 8713
+ 8704 8714
+ 1 8715
+ 1 8716
+ 1 8717
+ 51 8718
+ 51 8719
* 193 193
* 193 8721
s 8722
* 6 6
* 6 8724
s 8725
= 1 8726
= 8726 1
+ 8719 51
+ 339 340
+ 339 8730
+ 339 8731
+ 5 8732
+ 5 8733
+ 5 8734
+ 51 8735
+ 8736 51
= 8737 1
+ 8718 51
+ 51 8739
+ 8735 51
+ 51 8741
= 8742 216
= 8741 1
+ 51 8717
+ 1 8745
spec 6790 8717 6792
+ 8717 51
+ 1 8748
+ 8734 51
+ 5 8750
= 8751 8
= 8750 1
+ 51 8716
+ 1 8754
spec 6790 8716 6792
+ 8716 51
+ 1 8757
+ 8733 51
+ 5 8759
= 8760 8
= 8759 1
+ 51 8715
+ 1 8763
spec 6790 8715 6792
+ 8715 51
+ 1 8766
+ 8732 51
+ 5 8768
= 8769 8
= 8768 1
+ 51 8714
+ 8704 8772
+ 339 216
+ 339 1
+ 51 8775
= 8774 8776
+ 7291 8
+ 7291 1
+ 5 8779
= 8778 8780
all 8781
spec 34 8704 993
spec 8782 51 8783
spec 8777 8714 8784
+ 8714 51
+ 8704 8786
+ 8731 51
+ 339 8788
= 8789 8775
= 8788 1
+ 51 8713
+ 8704 8792
spec 8777 8713 8784
+ 8713 51
+ 8704 8795
+ 8730 51
+ 339 8797
= 8798 8775
= 8797 1
+ 51 8705
+ 8704 8801
spec 8777 8705 8784
+ 8705 51
+ 8704 8804
+ 340 51
+ 339 8806
= 8807 8775
+ 340 1
+ 1 340
= 8809 8810
spec 15 8705 993
spec 8811 51 8812
refl 8805
law 8814
subst 8808 8804 8801 8813 8815
+ 8730 1
+ 339 8809
= 8817 8818
+ 7291 5
+ 8820 1
= 8821 8778
all 8822
spec 23 8704 993
spec 8823 8705 8824
spec 8819 51 8825
subst 8800 8805 8802 8816 8826
subst 8800 8802 8792 8803 8827
refl 8796
law 8829
subst 8799 8795 8792 8828 8830
+ 8731 1
+ 339 8817
= 8832 8833
spec 8823 8713 8824
spec 8834 51 8835
subst 8791 8796 8793 8831 8836
subst 8791 8793 8772 8794 8837
refl 8787
law 8839
subst 8790 8786 8772 8838 8840
+ 8732 1
+ 339 8832
= 8842 8843
spec 8823 8714 8824
spec 8844 51 8845
subst 8771 8787 8773 8841 8846
subst 8771 8773 8763 8785 8847
refl 8767
law 8849
subst 8770 8766 8763 8848 8850
+ 8733 1
+ 5 8842
= 8852 8853
spec 22 8715 5241
spec 8854 51 8855
subst 8762 8767 8764 8851 8856
subst 8762 8764 8754 8765 8857
refl 8758
law 8859
subst 8761 8757 8754 8858 8860
+ 8734 1
+ 5 8852
= 8862 8863
spec 22 8716 5241
spec 8864 51 8865
subst 8753 8758 8755 8861 8866
subst 8753 8755 8745 8756 8867
refl 8749
law 8869
subst 8752 8748 8745 8868 8870
+ 8735 1
+ 5 8862
= 8872 8873
spec 22 8717 5241
spec 8874 51 8875
subst 8744 8749 8746 8871 8876
subst 8744 8746 8719 8747 8877
refl 8740
law 8879
subst 8743 8739 8719 8878 8880
+ 8736 1
+ 51 8872
= 8882 8883
spec 7341 8718 7342
spec 8884 51 8885
subst 8738 8740 8720 8881 8886
s 8719
= 1 8737
+ 8719 0
s 8890
+ 8736 0
s 8892
= 8893 193
add0 8719
law 8895
refl 8891
law 8897
subst 8894 8890 8719 8896 8898
addS 8719 0
law 8900
subst 8738 8891 8888 8899 8901
refl 8729
law 8903
subst 8889 8729 8888 8902 8904
= 8726 193
= 8725 1
+ 1 8704
+ 1 8908
+ 51 8909
* 216 8910
+ 5 339
+ 5 8912
+ 51 8913
* 5460 8914
= 8915 1
+ 1 8714
+ 8910 8917
+ 5 8731
+ 8914 8919
= 8920 1
+ 8909 8917
+ 51 8922
+ 8913 8919
+ 51 8924
= 8925 216
= 8924 1
+ 8908 8917
+ 1 8928
+ 8912 8919
+ 5 8930
= 8931 8
= 8930 1
+ 8704 8917
+ 1 8934
+ 339 8919
+ 5 8936
= 8937 8
+ 339 8
+ 5 8775
= 8939 8940
spec 8782 1 8783
spec 8941 8714 8942
refl 8935
law 8944
subst 8938 8934 8716 8943 8945
+ 8912 1
= 8947 8940
spec 22 8704 5241
spec 8948 8917 8949
subst 8933 8935 8717 8946 8950
refl 8929
law 8952
subst 8932 8928 8717 8951 8953
+ 8913 1
+ 5 8947
= 8955 8956
spec 22 8908 5241
spec 8957 8917 8958
subst 8927 8929 8718 8954 8959
refl 8923
law 8961
subst 8926 8922 8718 8960 8962
+ 8914 1
+ 51 8955
= 8964 8965
spec 7341 8909 7342
spec 8966 8917 8967
subst 8921 8923 8719 8963 8968
* 51 8910
* 1 8910
+ 8970 8971
* 51 8914
* 5 8914
+ 8973 8974
= 8975 1
+ 8910 8971
+ 8914 8974
= 8978 8964
= 8974 1
* 1 8909
+ 52 8981
* 5 8913
+ 5292 8983
= 8984 1
+ 1 8981
+ 5 8983
= 8987 8
= 8983 1
* 1 8908
+ 8704 8990
* 5 8912
+ 339 8992
= 8993 8775
* 5 8
+ 339 59
= 8995 8996
spec 73 1 5346
spec 8997 8704 8998
refl 8991
law 9000
subst 8994 8990 8713 8999 9001
spec 8997 8908 8998
subst 8989 8991 8714 9002 9003
refl 8986
law 9005
subst 8988 8981 8714 9004 9006
+ 1 8983
= 8984 9008
refl 8982
law 9010
subst 9009 52 1 5354 9011
subst 8985 8986 8917 9007 9012
spec 5361 8909 5362
subst 8980 8982 8917 9013 9014
refl 8977
law 9016
subst 8979 8971 8917 9015 9017
+ 1 8974
= 8975 9019
= 8973 1
* 51 8909
+ 1105 9022
* 51 8913
+ 1105 9024
= 9025 1
+ 51 9022
+ 51 9024
= 9028 216
= 9024 1
* 51 8908
+ 55 9031
* 51 8912
+ 760 9033
= 9034 1
+ 1 9031
+ 5 9033
= 9037 8
= 9033 1
* 51 8704
+ 55 9040
* 51 339
+ 760 9042
= 9043 1
+ 1 9040
+ 5 9042
= 9046 8
spec 56 8704 993
refl 9045
law 9049
subst 9047 9040 8704 9048 9050
+ 1 9042
= 9043 9052
refl 9041
law 9054
subst 9053 55 1 1001 9055
subst 9044 9045 8908 9051 9056
spec 6758 1 6759
spec 6757 8704 9058
subst 9039 9041 8908 9057 9059
refl 9036
law 9061
subst 9038 9031 8908 9060 9062
+ 1 9033
= 9034 9064
refl 9032
law 9066
subst 9065 55 1 1001 9067
subst 9035 9036 8909 9063 9068
spec 6757 8908 9058
subst 9030 9032 8909 9069 9070
refl 9027
law 9072
subst 9029 9022 8909 9071 9073
+ 1 9024
= 9025 9075
refl 9023
law 9077
subst 9076 1105 51 1188 9078
subst 9026 9027 8910 9074 9079
spec 7486 8909 7487
subst 9021 9023 8910 9080 9081
refl 8972
law 9083
subst 9020 8970 8910 9082 9084
subst 8976 8977 8918 9018 9085
spec 5464 1 5465
spec 5463 8910 9087
subst 8916 8972 8918 9086 9088
subst 8916 8918 8719 8969 9089
* 216 8721
* 5460 8724
= 9092 5461
= 8724 1
* 216 216
* 5460 5460
= 9096 1
+ 216 8908
spec 7340 8908 7932
* 1 216
+ 7484 9100
* 51 5460
* 5 5460
+ 9102 9103
= 9104 1
+ 216 9100
+ 5460 9103
= 9107 7339
= 9103 1
+ 52 8704
+ 5292 339
+ 1 339
= 9111 9112
refl 9110
law 9114
subst 9113 52 1 5354 9115
spec 5361 1 5362
subst 9109 9110 8908 9116 9117
refl 9106
law 9119
subst 9108 9100 8908 9118 9120
+ 1 9103
= 9104 9122
= 9102 1
+ 1105 760
= 9125 1
+ 51 55
+ 51 760
= 9128 216
refl 9127
law 9130
subst 9129 55 1 1001 9131
+ 1 760
= 9125 9133
refl 7485
law 9135
subst 9134 1105 51 1188 9136
subst 9126 9127 216 9132 9137
spec 7486 1 7487
subst 9124 7485 216 9138 9139
refl 9101
law 9141
subst 9123 7484 216 9140 9142
subst 9105 9106 9098 9121 9143
spec 5463 216 9087
subst 9097 9101 9098 9144 9145
subst 9097 9098 8910 9099 9146
* 216 193
* 5460 6
= 9149 5461
refl 9148
law 9151
subst 9150 193 216 7953 9152
* 1 6
= 8724 9154
refl 8721
law 9156
subst 9155 193 216 7953 9157
subst 9094 9148 9095 9153 9158
subst 9094 9095 8910 9147 9159
refl 9091
law 9161
subst 9093 8721 8910 9160 9162
* 1 8724
= 8725 9164
refl 8722
law 9166
subst 9165 193 216 7953 9167
subst 8907 9091 8911 9163 9168
subst 8907 8911 8719 9090 9169
refl 8723
law 9171
subst 8906 8722 8719 9170 9172
subst 8728 8888 8729 8905 9173
subst 8728 8729 8720 8887 9174
subst 8727 8723 8720 9175 9172
+ 51 216
+ 51 8908
* 9177 9178
+ 51 5460
+ 51 8912
* 9180 9181
= 9182 1
+ 1 8917
+ 51 9184
+ 9178 9185
+ 5 8919
+ 51 9187
+ 9181 9188
= 9189 1
+ 8908 9185
+ 51 9191
+ 8912 9188
+ 51 9193
= 9194 216
= 9193 1
+ 8704 9185
+ 1 9197
+ 339 9188
+ 5 9199
= 9200 8
= 9199 1
+ 8704 9184
+ 51 9203
+ 339 9187
+ 51 9205
= 9206 216
= 9205 1
spec 8941 8917 8942
subst 9208 8935 8717 8946 9209
refl 9204
law 9211
subst 9207 9203 8717 9210 9212
spec 8777 9184 8784
subst 9202 9204 8745 9213 9214
refl 9198
law 9216
subst 9201 9197 8745 9215 9217
spec 8948 9185 8949
subst 9196 9198 8746 9218 9219
subst 9196 8746 8719 8747 9220
refl 9192
law 9222
subst 9195 9191 8719 9221 9223
+ 9181 1
+ 51 8947
= 9225 9226
spec 7341 8908 7342
spec 9227 9185 9228
subst 9190 9192 8720 9224 9229
* 51 9178
* 216 9178
+ 9231 9232
* 51 9181
* 5460 9181
+ 9234 9235
= 9236 1
+ 9178 9232
+ 9181 9235
= 9239 9225
= 9235 1
+ 1 8713
+ 9178 9242
+ 5 8730
+ 9181 9244
= 9245 1
+ 8908 9242
+ 51 9247
+ 8912 9244
+ 51 9249
= 9250 216
= 9249 1
+ 8704 9242
+ 1 9253
+ 339 9244
+ 5 9255
= 9256 8
spec 8941 8713 8942
refl 9254
law 9259
subst 9257 9253 8917 9258 9260
spec 8948 9242 8949
subst 9252 9254 9184 9261 9262
refl 9248
law 9264
subst 9251 9247 9184 9263 9265
spec 9227 9242 9228
subst 9246 9248 9185 9266 9267
* 1 9178
+ 9231 9269
* 5 9181
+ 9234 9271
= 9272 1
+ 9178 9269
+ 9181 9271
= 9275 9225
= 9271 1
+ 52 8990
+ 5292 8992
= 9279 1
+ 1 8990
+ 5 8992
= 9282 8
refl 9281
law 9284
subst 9283 8990 8713 8999 9285
+ 1 8992
= 9279 9287
refl 9278
law 9289
subst 9288 52 1 5354 9290
subst 9280 9281 9242 9286 9291
spec 5361 8908 5362
subst 9277 9278 9242 9292 9293
refl 9274
law 9295
subst 9276 9269 9242 9294 9296
+ 1 9271
= 9272 9298
= 9234 1
+ 1105 9031
+ 1105 9033
= 9302 1
+ 51 9031
+ 51 9033
= 9305 216
refl 9304
law 9307
subst 9306 9031 8908 9060 9308
= 9302 9064
refl 9301
law 9311
subst 9310 1105 51 1188 9312
subst 9303 9304 9178 9309 9313
spec 7486 8908 7487
subst 9300 9301 9178 9314 9315
refl 9270
law 9317
subst 9299 9231 9178 9316 9318
subst 9273 9274 9243 9297 9319
spec 5463 9178 9087
subst 9241 9270 9243 9320 9321
subst 9241 9243 9185 9268 9322
refl 9238
law 9324
subst 9240 9232 9185 9323 9325
+ 1 9235
= 9236 9327
refl 9233
law 9329
subst 9328 9231 9178 9316 9330
subst 9237 9238 9186 9326 9331
* 9180 1
+ 55 5461
= 9333 9334
spec 5464 216 5465
spec 9335 9178 9336
subst 9183 9233 9186 9332 9337
subst 9183 9186 8720 9230 9338
* 193 1
s 9340
* 9177 9341
* 9180 8710
= 9343 9333
= 8710 1
+ 8908 51
+ 8912 51
= 9347 1
+ 51 8704
+ 1 9349
spec 6790 8704 6792
+ 8704 51
+ 1 9352
+ 339 51
+ 5 9354
= 9355 8
= 8775 9112
spec 15 8704 993
spec 9357 51 9358
refl 9353
law 9360
subst 9356 9352 9349 9359 9361
spec 8948 51 8949
subst 9348 9353 9350 9362 9363
subst 9348 9350 9178 9351 9364
s 8908
= 1 9347
+ 8908 0
s 9368
+ 8912 0
s 9370
= 9371 193
add0 8908
law 9373
refl 9369
law 9375
subst 9372 9368 8908 9374 9376
addS 8908 0
law 9378
subst 9348 9369 9366 9377 9379
refl 9346
law 9381
subst 9367 9346 9366 9380 9382
= 8710 193
= 8709 1
* 216 1
* 5460 5
= 9387 1
+ 55 8704
+ 760 339
= 9390 9112
refl 9389
law 9392
subst 9391 55 1 1001 9393
spec 5463 1 9087
subst 9388 9389 8908 9394 9395
= 8709 64
refl 9340
law 9398
subst 9397 193 216 7953 9399
subst 9385 9386 8908 9396 9400
refl 9341
law 9402
subst 9384 9340 8908 9401 9403
subst 9345 9366 9346 9383 9404
subst 9345 9346 9178 9365 9405
refl 9342
law 9407
subst 9344 9341 9178 9406 9408
* 1 8710
= 8711 9410
s 193
= 2031 1
+ 216 51
+ 5460 51
= 9415 1
+ 51 1215
+ 51 7904
= 9418 216
refl 9417
law 9420
subst 9419 1215 216 7937 9421
spec 7340 51 7932
subst 9416 9417 9177 9422 9423
s 216
= 1 9415
+ 216 0
s 9427
+ 5460 0
s 9429
= 9430 193
add0 216
law 9432
refl 9428
law 9434
subst 9431 9427 216 9433 9435
addS 216 0
law 9437
subst 9416 9428 9425 9436 9438
refl 9414
law 9440
subst 9426 9414 9425 9439 9441
= 2031 193
refl 9412
law 9444
subst 9443 193 216 7953 9445
subst 9413 9425 9414 9442 9446
subst 9413 9414 9177 9424 9447
* 9412 9341
refl 9449
law 9450
subst 9411 9412 9177 9448 9451
subst 8712 9342 9179 9409 9452
subst 8712 9179 8720 9339 9453
subst 8712 8720 8723 9176 9454
subst 8707 193 5 8708 9455
mp 8700 8701 9456
intro 9457
mp 8697 993 9458
intro 9459
gen 9460
mp 196 8690 9461
intro 9462
dne 9463
intro 9464
gen 9465
mp 347 8688 9466
intro 9467
spec 198 1 993
= 0 1
imp 9470 89
imp 229 9471
spec 189 0 993
spec 9472 1 9473
mp 229 9474 993
subst 4048 1 0 993 4171
mp 9470 9475 9476
intro 9477
mp 192 9469 9478
intro 9479
gen 9480
mp 338 9468 9481
intro 9482
imp 316 89
all 9484
= 3833 17
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
imp 616 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
* 193 5
spec 300 9496 993
spec 9495 17 9497
imp 624 89
all 9499
imp 9500 89
spec 9499 1 993
imp 3840 624
* 381 1
+ 9504 5
= 9505 512
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
imp 1403 9510
imp 9511 89
imp 9512 1412
all 9513
= 309 519
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 307 9519
imp 9520 89
= 519 318
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
imp 307 9526
imp 9527 89
imp 9521 9528
all 9529
all 9530
spec 329 112 993
spec 9531 17 9532
spec 9514 5 9533
spec 9503 1 9534
mp 316 9535 993
mp 325 9502 9536
intro 9537
mp 9501 993 9538
intro 9539
gen 9540
mp 9485 9498 9541
intro 9542
dne 9543
gen 9544
gen 9545
gen 9546
mp 336 9483 9547
intro 9548
mp 315 993 3979
intro 9550
dne 9551
mp 307 993 9552
mp 313 993 993
intro 9554
intro 9555
mp 315 993 9556
intro 9557
dne 9558
spec 464 1 993
= 364 1
= 1 3992
subst 9562 309 127 993 4003
subst 9561 309 318 4004 9563
mp 319 9560 9564
intro 9565
mp 466 993 9566
intro 9567
gen 9568
mp 312 9559 9569
intro 9570
dne 9571
mp 322 9553 9572
intro 9573
intro 9574
gen 9575
gen 9576
gen 9577
gen 9578
mp 330 9549 9579
intro 9580
= 289 168
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 287 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 299 9591
all 9592
= 7 168
imp 9594 89
all 9595
imp 9596 89
+ 8691 5
= 9598 0
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 9597 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
ind 299
+ 58 0
= 9610 0
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
imp 220 9615
imp 9616 89
spec 9606 0 993
mp 220 993 7869
* 193 0
+ 9620 0
= 9621 0
spec 9612 0 993
* 6 0
+ 9624 0
= 9625 1
mul0 193
law 9627
add0 9620
law 9629
subst 9626 9620 0 9628 9630
mp 9622 9623 9631
intro 9632
mp 9614 9619 9633
intro 9634
mp 9617 9618 9635
intro 9636
mp 9608 9609 9637
+ 571 5
= 9639 283
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
imp 6959 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
mp 293 993 993
intro 9650
intro 9651
mp 295 993 9652
intro 9653
dne 9654
+ 4044 5
= 9656 561
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
imp 7050 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
= 6 283
imp 9667 89
= 1714 561
imp 9669 89
all 9670
imp 9671 89
+ 571 168
= 9673 283
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 9672 9678
imp 9679 89
spec 9664 6 993
imp 7903 89
= 1720 5
imp 9683 89
all 9684
imp 9685 89
imp 9682 9686
imp 1251 9687
spec 210 6 993
spec 9688 283 9689
mp 3180 9690 993
mp 9668 9691 993
mp 9672 993 9692
+ 288 6
= 9694 168
spec 9675 1 993
+ 568 168
= 9697 1
s 289
s 4026
= 9700 193
refl 9699
law 9702
subst 9701 289 17 993 9703
addS 288 5
law 9705
subst 9698 9699 168 9704 9706
mp 9695 9696 9707
intro 9708
mp 9677 9693 9709
intro 9710
mp 9680 9681 9711
intro 9712
mp 9666 993 9713
intro 9714
+ 571 0
= 9716 283
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 4808 9721
imp 9722 89
spec 9664 0 993
spec 220 112 993
mp 4808 993 9725
* 283 193
+ 9727 0
= 9728 168
spec 9718 193 993
+ 4476 0
= 9731 1
+ 288 283
= 4317 1
+ 64 1
+ 64 168
= 9735 9736
= 1 561
= 1 168
refl 6
law 9740
subst 9739 6 283 993 9741
refl 283
law 9743
subst 9738 283 6 9742 9744
+ 58 6
refl 9746
law 9747
subst 9737 6 283 9745 9748
subst 9734 9694 168 9707 9749
mulS 283 1
law 9751
add0 9727
law 9753
subst 9732 9727 9733 9752 9754
subst 9732 9733 168 9750 9755
mp 9729 9730 9756
intro 9757
mp 9720 9726 9758
intro 9759
mp 9723 9724 9760
intro 9761
mp 9666 993 9762
intro 9763
mp 9668 9715 9764
intro 9765
dne 9766
mp 9666 993 9767
intro 9768
gen 9769
mp 292 9655 9770
intro 9771
dne 9772
intro 9773
mp 295 993 4206
intro 9775
dne 9776
mp 287 9774 9777
mp 9649 993 9778
intro 9779
gen 9780
mp 298 993 9781
intro 9782
dne 9783
intro 9784
gen 9785
mp 9593 9638 9786
gen 9787
mp 301 9581 9788
intro 9789
= 8 283
imp 9791 89
all 9792
imp 9793 89
imp 9794 268
imp 229 9795
all 9796
imp 9797 272
imp 9798 89
imp 9799 89
imp 229 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 280 9805
all 9806
= 8 0
imp 9808 89
all 9809
imp 9810 89
imp 9811 268
imp 229 9812
all 9813
imp 9814 200
imp 9815 89
imp 9816 89
imp 229 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
ind 280
= 59 168
imp 9824 89
all 9825
imp 9826 89
imp 9811 9827
imp 229 9828
all 9829
imp 102 89
imp 9830 9831
imp 9832 89
imp 9833 89
imp 220 9834
imp 9835 89
spec 9820 193 993
= 216 0
imp 9838 89
all 9839
imp 9840 89
spec 181 0 993
imp 108 229
imp 225 9843
all 9844
spec 125 51 993
spec 9845 1 9846
spec 9844 0 9847
mp 229 9848 993
mp 9811 9849 993
mp 9841 9842 9850
intro 9851
dne 9852
intro 9853
intro 9854
gen 9855
mp 9830 993 9856
mp 102 9857 3815
intro 9858
mp 9833 9619 9859
intro 9860
mp 9836 9837 9861
intro 9862
mp 9822 9823 9863
= 8 561
imp 9865 89
all 9866
imp 9867 89
imp 9868 268
imp 229 9869
all 9870
imp 635 89
imp 9871 9872
imp 9873 89
imp 9874 89
imp 229 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
* 5 168
= 216 9881
imp 9882 89
all 9883
imp 9884 89
* 17 283
= 59 9886
imp 9887 89
all 9888
imp 9889 89
imp 9794 9890
imp 229 9891
all 9892
= 113 9881
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
imp 9893 9898
imp 9899 89
imp 9900 89
imp 9885 9901
imp 9902 89
spec 9878 9154 993
= 216 168
imp 9905 89
all 9906
imp 9907 89
spec 236 1 993
spec 235 6 9909
mp 229 9910 993
spec 220 5 993
mp 9908 9911 9912
mp 9885 993 9913
imp 9739 89
= 70 112
imp 9916 89
all 9917
imp 9918 89
= 70 148
imp 9920 89
all 9921
imp 9922 89
imp 9919 9923
spec 249 1 993
spec 248 5 9925
spec 9924 168 9926
imp 363 416
imp 229 9928
spec 9929 1 993
mp 229 9930 993
spec 251 17 7173
spec 209 168 4582
mp 9794 9933 993
mp 9915 9934 993
mp 287 9932 9935
mp 264 9931 9936
mp 268 9927 9937
mp 9890 993 9938
intro 9939
= 64 9881
spec 9888 5 993
= 7294 9886
subst 4048 1 168 993 4171
* 1 283
= 288 9945
spec 66 168 993
spec 9946 5 9947
subst 9943 168 1 9944 9948
mp 9941 9942 9949
intro 9950
mp 9890 993 9951
intro 9952
mp 9915 9940 9953
intro 9954
dne 9955
intro 9956
intro 9957
gen 9958
mp 9893 993 9959
= 8 9881
imp 9961 89
all 9962
imp 9963 89
spec 2954 1 2955
spec 4749 9154 9965
mp 121 9966 993
spec 259 1 993
spec 258 6 9968
mp 9908 9969 9912
mp 9964 9967 9970
mp 9897 9960 9971
intro 9972
mp 9900 9914 9973
intro 9974
mp 9903 9904 9975
intro 9976
intro 9977
mp 121 993 993
intro 9979
intro 9980
mp 273 993 9981
intro 9982
dne 9983
mp 121 9978 9984
intro 9985
mp 271 993 993
intro 9987
intro 9988
mp 273 993 9989
intro 9990
dne 9991
mp 271 9986 9992
intro 9993
mp 274 993 993
intro 9995
intro 9996
mp 276 993 9997
intro 9998
dne 9999
mp 274 9994 10000
intro 10001
mp 276 993 3137
intro 10003
dne 10004
mp 229 10002 10005
intro 10006
mp 277 10007 993
mp 9880 993 10008
intro 10009
gen 10010
mp 279 993 10011
intro 10012
dne 10013
intro 10014
gen 10015
mp 9807 9864 10016
gen 10017
mp 282 9790 10018
intro 10019
+ 5295 1
= 10021 69
imp 10022 89
all 10023
imp 10024 89
= 25 5295
imp 10026 89
all 10027
imp 10028 89
= 113 6143
imp 10030 89
all 10031
imp 10032 89
+ 6143 1
= 10034 5
imp 10035 89
all 10036
imp 10037 89
imp 10038 121
imp 10033 10039
spec 4750 5292 4751
spec 10040 59 10041
= 5 5292
spec 4589 5292 4590
= 1 5295
refl 5292
law 10046
subst 10045 5292 5 5318 10047
mp 10043 10044 10048
mp 10029 10042 10049
= 10034 148
imp 10051 89
all 10052
imp 10053 89
imp 229 10054
imp 6981 10055
= 147 6154
imp 10057 89
all 10058
imp 10059 89
imp 108 10060
imp 4800 10061
all 10062
= 2669 112
imp 10064 89
all 10065
imp 10066 89
* 364 17
+ 10068 1
= 10069 148
imp 10070 89
all 10071
imp 10072 89
imp 108 10073
imp 10067 10074
all 10075
all 10076
spec 157 5 993
spec 10077 5 10078
spec 10063 51 10079
spec 10056 1 10080
mp 3172 10081 3174
mp 229 10082 993
mp 10025 10050 10083
intro 10084
gen 10085
gen 10086
mp 260 10020 10087
intro 10088
+ 7906 1
= 10090 7904
imp 10091 89
all 10092
imp 10093 89
= 6022 18
imp 10095 89
all 10096
imp 10097 89
imp 10098 4747
all 10099
spec 166 5 993
spec 10100 1 10101
spec 164 51 10102
= 169 7904
imp 10104 89
all 10105
imp 10106 89
= 10090 168
imp 10108 89
all 10109
imp 10110 89
+ 6306 1
= 10112 283
imp 10113 89
all 10114
imp 10115 89
= 10112 5
imp 10117 89
all 10118
imp 10119 89
imp 1251 10120
imp 10116 10121
+ 5473 1
= 10123 17
imp 10124 89
all 10125
imp 10126 89
= 10123 5
imp 10128 89
all 10129
imp 10130 89
imp 108 10131
imp 10127 10132
all 10133
spec 125 7904 993
spec 10134 6 10135
spec 10122 1215 10136
= 7904 6
imp 7908 10120
spec 110 7904 993
spec 10139 6 10140
subst 9739 6 5460 7925 9741
subst 7908 5460 6 10142 7905
mp 10138 10141 10143
mp 10111 10137 10144
= 7 7904
imp 10146 89
all 10147
imp 10148 89
= 665 168
imp 10150 89
all 10151
imp 10152 89
imp 186 1251
imp 10153 10154
spec 1264 193 1265
spec 10155 1215 10156
mp 173 10157 993
= 193 1215
imp 7935 186
spec 110 193 993
spec 10160 1215 10161
subst 7938 1215 216 7937 7951
subst 7935 216 1215 10163 7953
mp 10159 10162 10164
mp 10149 10158 10165
mp 10107 10145 10166
mp 10094 10103 10167
intro 10168
gen 10169
gen 10170
mp 253 10089 10171
intro 10172
= 5805 348
imp 10174 89
all 10175
imp 10176 89
* 112 64
= 10178 69
spec 10175 64 993
* 127 5956
= 10181 1
* 238 5
* 6154 17
= 10184 7294
refl 10183
law 10186
subst 10185 238 17 993 10187
= 1 10184
spec 6662 1 6663
spec 6189 5 10190
subst 10189 10183 10178 10191 10187
subst 10182 10183 69 10188 10192
mp 10179 10180 10193
intro 10194
mp 10177 993 10195
intro 10196
gen 10197
mp 241 993 10198
intro 10199
dne 10200
intro 10201
gen 10202
gen 10203
gen 10204
mp 250 10173 10205
intro 10206
+ 1105 1
= 10208 69
imp 10209 89
all 10210
imp 10211 89
= 216 1105
imp 10213 89
all 10214
imp 10215 89
= 10208 5
imp 10217 89
all 10218
imp 10219 89
imp 10220 229
imp 10216 10221
spec 9845 1105 9846
spec 10222 59 10223
= 51 1105
= 51 1
imp 10226 229
spec 110 51 993
spec 10227 1105 10228
= 1 1105
refl 1105
law 10231
subst 10230 1105 51 1188 10232
mp 10225 10229 10233
mp 10216 10224 10234
= 10208 148
imp 10236 89
all 10237
imp 10238 89
imp 229 10239
imp 493 10240
= 4819 6154
imp 10242 89
all 10243
imp 10244 89
imp 108 10245
imp 359 10246
all 10247
spec 4834 5 4835
spec 10248 51 10249
spec 10241 1 10250
mp 225 10251 993
mp 229 10252 993
mp 10212 10235 10253
intro 10254
intro 10255
gen 10256
gen 10257
mp 237 10207 10258
intro 10259
imp 97 220
spec 175 0 993
spec 10261 1 10262
mp 97 10263 6941
gen 10264
mp 221 10260 10265
intro 10266
spec 1264 1 1265
spec 6935 5 10268
spec 2012 1 2013
mp 108 10270 993
mp 187 10271 993
mp 186 10269 10272
mp 204 10273 993
mp 1238 1239 10274
intro 10275
dne 10276
intro 10277
intro 10278
gen 10279
gen 10280
mp 215 10267 10281
intro 10282
mp 192 9469 993
= 562 112
imp 10285 89
all 10286
imp 10287 89
spec 10286 1 993
+ 561 5
= 10290 1
= 1 133
refl 135
law 10293
subst 10292 135 17 993 10294
subst 5111 17 135 10295 5118
= 10290 128
+ 51 2961
+ 112 193
+ 127 6
= 1 10300
= 10300 1
+ 112 216
+ 127 5460
= 10304 1
+ 51 113
+ 51 2759
= 10307 216
spec 5698 1 5699
refl 10306
law 10310
subst 10308 113 2961 10309 10311
+ 127 216
+ 51 128
= 10313 10314
spec 5710 51 5711
spec 10315 1 10316
subst 10305 10306 10298 10312 10317
= 10300 128
refl 10299
law 10320
subst 10319 193 216 7953 10321
subst 10302 10303 10298 10318 10322
subst 10301 10299 10298 10323 10321
+ 6098 1
+ 5441 5
= 10326 1
+ 5441 1
= 10328 10314
spec 7341 112 7342
spec 10329 1 10330
subst 10327 10306 10298 10312 10331
= 10290 13
refl 665
law 10334
subst 10333 283 6098 6324 10335
subst 10291 10325 10298 10332 10336
subst 10291 10298 10299 10324 10337
subst 10297 193 5 8708 10338
subst 10291 135 17 10296 10339
mp 6930 10289 10340
intro 10341
mp 10288 993 10342
intro 10343
gen 10344
mp 196 10284 10345
intro 10346
dne 10347
mp 6933 993 10348
intro 10349
= 112 1
= 112 113
= 1 6310
refl 7911
law 10354
subst 10353 7911 17 8325 10355
subst 10352 0 1 9476 10356
subst 10351 25 5 993 10357
mp 37 993 10358
intro 10359
dne 10360
mp 6933 993 10361
intro 10362
mp 192 10350 10363
intro 10364
dne 10365
mp 6933 993 10366
intro 10367
gen 10368
mp 107 993 10369
intro 10370
dne 10371
intro 10372
intro 10373
gen 10374
gen 10375
mp 211 10283 10376
intro 10377
imp 186 89
= 8 168
imp 10380 89
all 10381
imp 10382 89
imp 10379 10383
all 10384
imp 206 10385
all 10386
imp 97 89
imp 10388 9811
all 10389
ind 206
mp 97 993 6941
intro 10392
dne 10393
intro 10394
gen 10395
mp 10390 10391 10396
= 25 283
imp 10398 89
all 10399
imp 10400 89
spec 175 1 993
spec 174 17 10402
imp 9872 363
spec 10404 1 993
= 562 6
imp 10406 89
all 10407
imp 10408 89
imp 635 10409
spec 175 17 993
spec 10410 1 10411
mp 121 10412 993
subst 1261 193 5 8708 10413
mp 6933 993 10414
intro 10415
mp 272 10405 10416
mp 264 10403 10417
subst 9868 193 5 8708 10418
mp 10401 993 10419
intro 10420
gen 10421
mp 196 10284 10422
intro 10423
dne 10424
mp 10383 993 10425
intro 10426
spec 97 6 993
subst 9794 0 1 9476 10428
mp 10383 993 10429
intro 10430
mp 192 10427 10431
intro 10432
dne 10433
intro 10434
gen 10435
intro 10436
gen 10437
mp 10387 10397 10438
mp 207 10378 10439
intro 10440
= 193 0
imp 10442 89
= 6 193
imp 10444 89
all 10445
imp 10446 89
imp 10443 10447
imp 198 10448
all 10449
= 0 0
imp 10451 89
= 0 193
imp 10453 89
all 10454
imp 10455 89
imp 10452 10456
ind 198
refl 0
law 10459
mp 10451 993 10460
intro 10461
dne 10462
intro 10463
mp 10457 10458 10464
= 193 193
spec 10445 1 993
refl 193
law 10468
mp 10466 10467 10469
intro 10470
intro 10471
intro 10472
gen 10473
mp 10450 10465 10474
mp 199 10441 10475
intro 10476
mp 186 10269 993
spec 110 1 993
spec 109 5 10479
subst 2047 5 1 993 2049
mp 4048 10480 10481
mp 204 10478 10482
mp 1238 1239 10483
intro 10484
intro 10485
gen 10486
gen 10487
mp 190 10477 10488
intro 10489
nz 1
law 10491
+ 5 193
= 10493 7909
+ 1 6
= 10495 1197
= 6 0
imp 10496 10497
+ 1 168
= 10499 13
= 168 5
imp 10500 10501
all 10502
spec 46 193 993
spec 10503 0 10504
spec 10498 5 10505
+ 17 6
= 10507 1
= 1 7911
refl 7909
law 10510
subst 10509 7909 5 7915 10511
subst 7887 5 7909 10512 993
+ 17 5460
= 10514 1
+ 17 216
= 10516 7897
spec 5551 51 5552
spec 10517 1 10518
subst 10515 6789 7884 7895 10519
= 10507 25
refl 10493
law 10522
subst 10521 193 216 7953 10523
subst 10508 6788 7884 10520 10524
subst 10508 7884 7 7930 10525
subst 10508 7 7909 10513 10526
mp 10494 10506 10527
mp 10442 10492 10528
mp 89 993 10529
intro 10530
gen 10531
mp 179 993 10532
intro 10533
dne 10534
intro 10535
gen 10536
mp 182 10490 10537
intro 10538
spec 10151 1 993
+ 283 5
= 10541 193
= 1 135
refl 25
law 10544
subst 10543 25 5 993 10545
subst 2047 5 25 10546 2049
= 10541 1
+ 51 42
s 25
s 135
= 1 10551
= 10551 1
+ 42 51
+ 5 112
+ 10555 51
= 10556 1
+ 1 7888
spec 6790 17 6792
+ 1 7906
+ 5 6306
= 10561 8
refl 10560
law 10563
subst 10562 7906 7888 8320 10564
+ 10555 1
= 10566 5549
spec 22 17 5241
spec 10567 51 10568
subst 10557 10560 10558 10565 10569
subst 10557 10558 10549 10559 10570
s 42
= 1 10556
+ 42 0
s 10574
+ 10555 0
s 10576
= 10577 193
add0 42
law 10579
refl 10575
law 10581
subst 10578 10574 42 10580 10582
addS 42 0
law 10584
subst 10557 10575 10572 10583 10585
refl 10554
law 10587
subst 10573 10554 10572 10586 10588
= 10551 193
spec 2962 1 2963
refl 10550
law 10592
subst 10590 25 42 10591 10593
subst 10553 10572 10554 10589 10594
subst 10553 10554 10549 10571 10595
subst 10552 10550 10549 10596 10593
+ 6098 5
= 10598 1
+ 51 135
= 10600 216
refl 7897
law 10602
subst 10601 25 42 10591 10603
= 10325 10306
spec 7341 17 7342
spec 10605 1 10606
subst 10599 7897 10549 10604 10607
= 10541 13
refl 169
law 10610
subst 10609 168 7888 8335 10611
subst 10548 7896 10549 10608 10612
subst 10548 10549 10550 10597 10613
subst 10542 25 5 10547 10614
mp 170 10540 10615
intro 10616
mp 10153 993 10617
intro 10618
gen 10619
mp 107 993 10620
intro 10621
dne 10622
intro 10623
gen 10624
gen 10625
mp 176 10539 10626
intro 10627
spec 130 1 993
+ 113 5
= 10630 18
= 6022 113
= 2759 112
imp 10632 10633
= 2601 8
= 2600 5
imp 10635 10636
all 10637
spec 40 113 993
spec 10638 17 10639
spec 10634 5 10640
+ 2759 17
= 10642 1
+ 1 10555
+ 133 5
= 1 10645
= 10645 1
+ 17 127
+ 10648 5
= 10649 1
+ 5 2961
spec 32 112 5567
+ 17 2759
= 10653 25
refl 5549
law 10655
subst 10654 113 2961 10309 10656
+ 10648 1
+ 17 128
= 10658 10659
spec 5198 112 5199
spec 10660 1 10661
subst 10650 5549 10651 10657 10662
subst 10650 10651 10644 10652 10663
= 10645 13
spec 5698 5 5699
refl 159
law 10667
subst 10665 135 10555 10666 10668
subst 10647 10566 10644 10664 10669
subst 10646 159 10644 10670 10668
+ 2961 5
+ 5 127
+ 10673 17
= 10674 1
+ 1 135
+ 5 133
= 10677 8
refl 10676
law 10679
subst 10678 135 10555 10666 10680
+ 10673 1
= 10682 5719
spec 22 112 5241
spec 10683 5 10684
subst 10675 10676 10644 10681 10685
= 10642 42
refl 10630
law 10688
subst 10687 113 2961 10309 10689
subst 10643 10672 10644 10686 10690
subst 10643 10644 159 10671 10691
subst 10643 159 18 993 10692
mp 10631 10641 10693
mp 114 10629 10694
intro 10695
mp 132 993 10696
intro 10697
gen 10698
mp 162 993 10699
intro 10700
dne 10701
intro 10702
gen 10703
gen 10704
gen 10705
mp 167 10628 10706
intro 10707
* 364 112
+ 10709 1
= 10710 146
imp 10711 89
all 10712
imp 10713 89
* 512 127
+ 10715 1
= 10716 10709
imp 10717 89
all 10718
imp 10719 89
+ 1135 5805
+ 10709 10721
= 10722 146
spec 10718 10721 993
+ 1459 64
+ 10715 10725
= 10726 6447
= 1 5080
refl 475
law 10729
subst 10728 475 127 993 10730
subst 3994 127 475 10731 3996
* 5080 5
+ 1459 10733
+ 10715 10734
* 5080 1
= 10735 10736
= 1 2759
refl 113
law 10739
subst 10738 113 17 993 10740
subst 5111 17 113 10741 5118
= 10735 1
+ 1135 818
+ 5124 10744
+ 64 10745
* 475 113
* 5080 2759
= 1 10748
= 10748 1
+ 5 364
* 10751 2961
+ 17 512
* 10753 10673
= 10754 1
+ 64 1135
+ 5124 818
+ 10756 10757
+ 5956 1459
+ 924 1314
+ 10759 10760
= 10761 1
+ 1135 10757
+ 64 10763
+ 1459 10760
+ 5956 10765
= 10766 5973
+ 1459 5168
+ 924 7326
= 10768 10769
spec 8379 5124 8380
spec 10770 818 10771
refl 10764
law 10773
subst 10767 10763 10745 10772 10774
+ 10759 1
+ 5956 7326
= 10776 10777
spec 6089 1135 6090
spec 10778 10757 10779
subst 10762 10764 10746 10775 10780
* 5 2961
* 364 2961
+ 10782 10783
* 17 10673
* 512 10673
+ 10785 10786
= 10787 1
+ 10756 10783
+ 10759 10786
= 10790 10776
= 10786 1
+ 5457 10709
+ 5778 10715
= 10794 1
+ 5124 10709
+ 924 10715
= 10797 5168
spec 5785 112 5786
refl 10796
law 10800
subst 10798 10709 818 10799 10801
+ 1 10715
= 10794 10803
refl 10793
law 10805
subst 10804 5457 5124 5787 10806
subst 10795 10796 10757 10802 10807
* 512 8
+ 5778 5784
= 10809 10810
* 519 8
* 519 5
+ 10813 8523
= 10812 10814
all 10815
spec 74 364 993
spec 10816 1 10817
spec 10811 112 10818
subst 10792 10793 10757 10808 10819
refl 10789
law 10821
subst 10791 10783 10757 10820 10822
+ 1 10786
= 10787 10824
= 10785 1
+ 59 1135
+ 69 1459
= 10828 8199
refl 10827
law 10830
subst 10829 59 64 7386 10831
spec 5309 1 5310
spec 72 112 10833
subst 10826 10827 10756 10832 10834
refl 10784
law 10836
subst 10825 10782 10756 10835 10837
subst 10788 10789 10758 10823 10838
* 10753 1
+ 70 5784
= 10840 10841
* 135 1
+ 238 59
= 10843 10844
all 10845
spec 80 5 993
spec 10846 364 10847
spec 10842 2961 10848
subst 10755 10784 10758 10839 10849
subst 10755 10758 10746 10781 10850
* 10751 113
* 10753 2759
= 10853 10840
refl 10852
law 10855
subst 10854 113 2961 10309 10856
* 1 2759
= 10748 10858
spec 5403 5 5404
refl 10747
law 10861
subst 10859 475 10751 10860 10862
subst 10750 10852 10752 10857 10863
subst 10750 10752 10746 10851 10864
subst 10749 10747 10746 10865 10862
+ 5124 1135
+ 64 10867
+ 818 10868
+ 924 1459
+ 5956 10870
+ 1314 10871
= 10872 1
+ 818 10867
+ 64 10874
+ 1314 10870
+ 5956 10876
= 10877 5973
= 10876 1
+ 818 1135
+ 5124 10880
+ 1314 1459
+ 924 10882
= 10883 5168
+ 1314 1
+ 1 1314
= 10885 10886
spec 15 818 993
spec 10887 1135 10888
refl 10881
law 10890
subst 10884 10880 10744 10889 10891
+ 1314 5168
+ 924 10885
= 10893 10894
+ 1369 8
+ 1369 1
+ 5 10897
= 10896 10898
all 10899
spec 34 818 993
spec 10900 5124 10901
spec 10895 1135 10902
subst 10879 10881 10745 10892 10903
refl 10875
law 10905
subst 10878 10874 10745 10904 10906
+ 1314 5973
+ 5956 10885
= 10908 10909
spec 10900 64 10901
spec 10910 10867 10911
subst 10873 10875 10746 10907 10912
* 475 1
+ 1135 10914
+ 818 10915
+ 1314 10734
= 10917 10885
= 10734 1
+ 64 5124
+ 1135 10920
+ 5956 924
+ 1459 10922
= 10923 1
+ 1135 5124
+ 64 10925
+ 1459 924
+ 5956 10927
= 10928 5973
spec 8200 5124 8201
refl 10926
law 10931
subst 10929 10925 10867 10930 10932
+ 1459 5973
= 10934 10777
spec 8379 64 8380
spec 10935 5124 10936
subst 10924 10926 10868 10933 10937
= 10734 7326
= 10733 1
* 10751 1
* 10753 5
= 10942 1
+ 59 5457
+ 69 5778
= 10945 1
+ 64 5457
+ 5956 5778
= 10948 5973
refl 10947
law 10950
subst 10949 5457 5124 5787 10951
= 10945 5791
refl 10944
law 10954
subst 10953 59 64 7386 10955
subst 10946 10947 10920 10952 10956
spec 10842 1 10848
subst 10943 10944 10920 10957 10958
= 10733 64
refl 10914
law 10961
subst 10960 475 10751 10860 10962
subst 10940 10941 10920 10959 10963
refl 10915
law 10965
subst 10939 10914 10920 10964 10966
subst 10919 10921 10868 10938 10967
refl 10916
law 10969
subst 10918 10915 10868 10968 10970
+ 1 10734
= 10735 10972
+ 10709 10915
refl 10974
law 10975
subst 10973 10709 818 10799 10976
subst 10743 10916 10869 10971 10977
subst 10743 10869 10746 10913 10978
subst 10743 10746 10747 10866 10979
subst 10737 113 17 10742 10980
subst 10727 475 127 10732 10981
mp 10723 10724 10982
intro 10983
mp 10720 993 10984
intro 10985
gen 10986
mp 116 993 10987
intro 10988
dne 10989
mp 10714 993 10990
intro 10991
gen 10992
mp 131 993 10993
intro 10994
dne 10995
intro 10996
intro 10997
gen 10998
gen 10999
gen 11000
gen 11001
mp 158 10708 11002
intro 11003
+ 364 112
+ 11005 1
= 11006 133
imp 11007 89
all 11008
imp 11009 89
+ 512 127
+ 11011 1
= 11012 11005
imp 11013 89
all 11014
imp 11015 89
+ 11005 8
= 11017 133
spec 11014 8 993
+ 11011 18
= 11020 2961
+ 5080 1
= 11020 11022
= 11020 1
+ 112 364
+ 5 11025
+ 1 11026
+ 475 113
+ 5080 2759
= 1 11029
= 11029 1
+ 10751 2961
+ 10753 10673
= 11033 1
+ 1 11025
+ 5 11035
spec 32 11025 5567
+ 364 2961
+ 5 11038
+ 512 10673
+ 17 11040
= 11041 25
= 11040 1
+ 1 11005
+ 5 11011
= 11045 8
spec 5403 112 5404
refl 11044
law 11048
subst 11046 11005 11025 11047 11049
+ 512 8
+ 5 2681
= 11051 11052
+ 519 8
+ 5 2696
= 11054 11055
all 11056
spec 34 364 993
spec 11057 1 11058
spec 11053 112 11059
subst 11043 11044 11035 11050 11060
refl 11039
law 11062
subst 11042 11038 11035 11061 11063
+ 10753 1
+ 17 2681
= 11065 11066
spec 5198 364 5199
spec 11067 2961 11068
subst 11034 11039 11036 11064 11069
subst 11034 11036 11027 11037 11070
+ 10751 113
+ 10753 2759
= 11073 11065
refl 11072
law 11075
subst 11074 113 2961 10309 11076
+ 1 2759
= 11029 11078
refl 11028
law 11080
subst 11079 475 10751 10860 11081
subst 11031 11072 11032 11077 11082
subst 11031 11032 11027 11071 11083
subst 11030 11028 11027 11084 11081
+ 11025 13
+ 127 512
+ 11087 5250
= 11088 1
+ 1 10751
+ 112 11090
+ 5 10753
+ 127 11092
= 11093 1
+ 112 10751
+ 1 11095
+ 127 10753
+ 5 11097
= 11098 8
+ 127 25
= 11100 10659
spec 5710 5 5711
spec 11101 364 11102
refl 11096
law 11104
subst 11099 11095 11026 11103 11105
spec 5720 10751 5721
subst 11094 11096 11027 11106 11107
+ 364 13
+ 112 11109
+ 512 5250
+ 127 11111
= 11112 128
= 11111 1
+ 1 475
+ 5 5080
= 11116 8
refl 11115
law 11118
subst 11117 475 10751 10860 11119
spec 11053 5 11059
subst 11114 11115 11090 11120 11121
refl 11110
law 11123
subst 11113 11109 11090 11122 11124
+ 11087 1
+ 127 2681
= 11126 11127
+ 475 1
= 11129 5707
all 11130
spec 23 112 993
spec 11131 364 11132
spec 11128 13 11133
subst 11089 11110 11091 11125 11134
subst 11089 11091 11027 11108 11135
+ 11025 8
+ 11087 18
= 11138 11126
refl 11137
law 11140
subst 11139 8 13 5509 11141
+ 1 18
= 11020 11143
refl 11017
law 11145
subst 11144 11005 11025 11047 11146
subst 11024 11137 11086 11142 11147
subst 11024 11086 11027 11136 11148
subst 11024 11027 11028 11085 11149
subst 11023 113 17 10742 11150
subst 11021 475 127 10732 11151
mp 11018 11019 11152
intro 11153
mp 11016 993 11154
intro 11155
gen 11156
mp 116 993 11157
intro 11158
dne 11159
mp 11010 993 11160
intro 11161
gen 11162
mp 131 993 11163
intro 11164
dne 11165
intro 11166
intro 11167
gen 11168
gen 11169
gen 11170
gen 11171
mp 145 11004 11172
intro 11173
= 5718 17
spec 10065 8 993
+ 364 18
= 11177 1
= 11177 13
= 1 2600
subst 11180 2759 112 993 2766
refl 112
law 11182
subst 7128 112 2759 11181 11183
+ 1 10673
+ 2600 5
= 1 11186
= 11186 1
+ 2958 5
= 11189 1
+ 5 4028
spec 32 127 5567
+ 17 475
= 11193 25
spec 5474 1 5475
refl 5719
law 11196
subst 11194 128 4028 11195 11197
+ 2958 1
+ 17 2669
= 11199 11200
spec 5198 127 5199
spec 11201 1 11202
subst 11190 5719 11191 11198 11203
subst 11190 11191 11185 11192 11204
= 11186 13
spec 5474 5 5475
refl 6022
law 11208
subst 11206 2759 10673 11207 11209
subst 11188 10682 11185 11205 11210
subst 11187 6022 11185 11211 11209
+ 127 13
+ 364 5250
= 11214 1
+ 5 2600
= 11216 8
refl 11078
law 11218
subst 11217 2759 10673 11207 11219
all 11053
spec 34 127 993
spec 11221 1 11222
spec 5709 5 11223
subst 11215 11078 11185 11220 11224
= 11177 2669
refl 5718
law 11227
subst 11226 8 13 5509 11228
subst 11178 11213 11185 11225 11229
subst 11178 11185 6022 11212 11230
subst 11179 2759 112 11184 11231
subst 11178 113 17 10742 11232
mp 11175 11176 11233
intro 11234
mp 10067 993 11235
intro 11236
gen 11237
mp 116 993 11238
intro 11239
dne 11240
mp 4747 993 11241
intro 11242
gen 11243
mp 116 993 11244
intro 11245
dne 11246
intro 11247
intro 11248
gen 11249
gen 11250
gen 11251
mp 126 11174 11252
intro 11253
= 7909 1
spec 106 0 993
= 7911 1
subst 11257 5 1 993 7915
mp 11255 11256 11258
intro 11259
intro 11260
gen 11261
gen 11262
mp 111 11254 11263
intro 11264
= 1215 193
spec 100 51 993
= 1 6
subst 11268 193 216 7953 10469
subst 7939 216 193 11269 7937
mp 11266 11267 11270
intro 11271
gen 11272
mp 103 11265 11273
intro 11274
spec 95 1 993
spec 3 1 993
mp 3 11276 11277
intro 11278
gen 11279
mp 98 11275 11280
intro 11281
= 1197 1
spec 90 0 993
mp 11283 11284 7943
intro 11285
gen 11286
mp 93 11282 11287
intro 11288
* 69 193
* 5 193
* 17 11291
= 11290 11292
imp 84 11293
all 11294
* 59 0
* 1 0
* 5 11297
= 11296 11298
ind 84
* 69 0
= 11301 1
* 5 0
* 17 0
= 11304 70
= 1 11303
mul0 1
law 11307
refl 11297
law 11309
subst 11306 11297 0 11308 11310
refl 11303
law 11312
subst 11305 0 11297 11311 11313
= 1 11304
mul0 5
law 11316
subst 11315 11303 0 11317 11313
subst 9470 11303 11298 11314 11318
mul0 59
law 11320
subst 11302 0 11298 11319 11321
mp 11299 11300 11322
* 348 6
= 11324 1
+ 82 69
* 348 5
+ 11327 348
= 11328 1
+ 83 69
+ 8630 348
= 11331 1
+ 59 5
* 17 11333
+ 69 17
* 112 11335
= 11336 238
* 17 6
= 1 11338
mulS 5 1
law 11340
refl 11291
law 11342
subst 11339 11291 11333 11341 11343
refl 11334
law 11345
subst 11337 11333 11291 11344 11346
= 1 11336
+ 69 1
* 112 11349
+ 8630 238
= 11350 11351
spec 6157 59 6158
spec 11352 5 11353
subst 11348 11334 11330 11354 11346
subst 11332 11334 11292 11347 11355
= 11328 7689
refl 11326
law 11358
subst 11357 82 83 993 11359
subst 11329 11330 11292 11356 11360
mulS 69 1
law 11362
subst 11325 11326 11292 11361 11363
intro 11364
gen 11365
mp 11295 11323 11366
gen 11367
gen 11368
mp 87 11289 11369
intro 11370
+ 112 17
* 11372 5
= 11373 1
* 1 18
* 5 11372
= 11376 1
+ 7294 64
+ 1135 5956
= 11379 1
+ 70 64
+ 148 5956
+ 148 1
= 11382 11383
spec 66 1 993
spec 65 5 11385
refl 11381
law 11387
subst 11384 64 59 11386 11388
+ 1 5956
= 11379 11390
spec 65 17 11385
refl 11378
law 11393
subst 11391 7294 70 11392 11394
subst 11380 11381 77 11389 11395
* 5 113
+ 1135 59
= 11397 11398
spec 73 17 5346
spec 11399 5 11400
subst 11377 11378 77 11396 11401
* 11372 1
* 1 11372
= 11403 11404
spec 66 18 993
spec 11405 1 11406
subst 11374 11375 77 11402 11407
gen 11408
gen 11409
gen 11410
mp 81 11371 11411
intro 11412
* 17 10493
* 17 193
+ 69 11415
= 11414 11416
imp 72 11417
all 11418
* 5 1197
+ 59 11303
= 11420 11421
ind 72
* 17 7909
= 11424 1
= 69 1
+ 59 0
+ 69 0
= 11428 11349
refl 11427
law 11430
subst 11429 0 11303 11318 11431
= 1 11428
add0 59
law 11434
subst 11433 11427 59 11435 11431
subst 11426 11427 11421 11432 11436
= 11424 70
refl 11420
law 11439
subst 11438 1197 1 7943 11440
subst 11425 59 11421 11437 11441
mp 11422 11423 11442
* 112 10507
= 11444 1
* 17 9
s 18
* 112 11447
= 11448 1
+ 68 17
* 112 18
+ 11451 112
= 11452 1
+ 71 17
+ 348 148
+ 11455 112
= 11456 1
+ 70 17
+ 69 11458
+ 148 112
+ 348 11460
+ 348 1
= 11461 11462
* 112 6
= 1 11464
mulS 17 1
law 11466
refl 11415
law 11468
subst 11465 11415 11458 11467 11469
refl 11459
law 11471
subst 11463 11458 11415 11470 11472
+ 11455 1
+ 348 11383
= 11474 11475
+ 5928 5
+ 11477 1
+ 5928 8
= 11478 11479
all 11480
spec 23 69 993
spec 11481 70 11482
spec 11476 17 11483
subst 11457 11459 11416 11473 11484
= 11452 2961
refl 11450
law 11487
subst 11486 68 71 993 11488
subst 11453 11454 11416 11485 11489
mulS 17 8
law 11491
subst 11449 11450 11416 11490 11492
= 11444 238
addS 5 1
law 11495
refl 11414
law 11497
subst 11494 10493 9 11496 11498
subst 11445 11446 11416 11493 11499
intro 11500
gen 11501
mp 11419 11443 11502
gen 11503
gen 11504
mp 75 11413 11505
intro 11506
= 11291 9496
imp 65 11508
all 11509
= 11297 48
ind 65
= 11303 1
* 0 5
= 1 11514
spec 49 1 993
refl 48
law 11517
subst 11515 48 0 11516 11518
subst 11513 0 48 11519 11308
mp 11511 11512 11520
= 11338 1
= 11335 1
+ 64 5
* 6 17
= 1 11525
spec 62 1 993
spec 61 5 11527
refl 9496
law 11529
subst 11526 9496 11524 11528 11530
= 11335 42
refl 11333
law 11533
subst 11532 59 64 993 11534
subst 11523 11524 9496 11531 11535
subst 11522 11333 9496 11536 11341
intro 11537
gen 11538
mp 11510 11521 11539
gen 11540
mp 67 11507 11541
intro 11542
* 6 193
+ 11291 193
= 11544 11545
imp 61 11546
all 11547
+ 11297 0
= 9620 11549
ind 61
= 9624 1
+ 11303 0
= 1 11553
add0 11297
law 11555
refl 11549
law 11557
subst 11554 11549 11297 11556 11558
subst 9470 11297 11549 11559 11311
subst 11552 0 11549 11560 9628
mp 11550 11551 11561
* 168 6
= 11563 1
+ 8164 168
= 11565 1
+ 60 6
+ 69 5
+ 11568 168
= 11569 1
+ 60 5
s 11571
+ 11568 17
s 11573
= 11574 1
+ 11333 1
s 11576
+ 11335 5
s 11578
= 11579 1
+ 11333 193
+ 11335 6
= 11582 10495
refl 11581
law 11584
subst 11583 11333 11291 11344 11585
= 1 11582
addS 11333 1
law 11588
subst 11587 11581 11577 11589 11585
subst 11580 11581 11545 11586 11590
= 11574 193
+ 11568 1
+ 11349 5
= 11593 11594
+ 445 1
+ 11462 5
= 11596 11597
all 11598
spec 29 59 993
spec 11599 1 11600
spec 11595 5 11601
refl 11572
law 11603
subst 11592 11571 11576 11602 11604
subst 11575 11577 11545 11591 11605
addS 60 5
law 11607
subst 11570 11572 11545 11606 11608
= 11565 10499
subst 11610 58 60 993 9748
subst 11566 11567 11545 11609 11611
mulS 6 1
law 11613
subst 11564 9746 11545 11612 11614
intro 11615
gen 11616
mp 11548 11562 11617
gen 11618
mp 63 11543 11619
intro 11620
* 51 193
= 11622 193
imp 56 11623
all 11624
* 51 0
= 11626 0
ind 56
mul0 51
law 11629
mp 11627 11628 11630
* 51 6
= 11632 1
+ 55 51
+ 760 51
= 11635 1
+ 55 0
s 11637
+ 760 0
s 11639
= 11640 1
s 55
= 761 193
refl 11642
law 11644
subst 11643 55 1 993 11645
= 11640 193
add0 55
law 11648
refl 11638
law 11650
subst 11647 11637 55 11649 11651
subst 11641 11642 193 11646 11652
addS 55 0
law 11654
subst 11636 11638 193 11653 11655
mulS 51 1
law 11657
subst 11633 11634 193 11656 11658
intro 11659
gen 11660
mp 11625 11631 11661
mp 57 11621 11662
intro 11663
= 5292 1
+ 11297 1
+ 11303 5
= 11667 1
= 11667 13
refl 11666
law 11670
subst 11669 11297 0 11308 11671
subst 11668 2 1 11277 11672
mulS 1 0
law 11674
subst 11665 11666 1 11673 11675
gen 11676
mp 54 11664 11677
intro 11678
* 0 193
= 11680 0
imp 49 11681
all 11682
* 0 0
= 11684 0
ind 49
mul0 0
law 11687
mp 11685 11686 11688
* 0 6
= 11690 1
+ 48 0
+ 11514 0
= 11693 1
add0 48
law 11695
subst 11694 48 0 993 11696
mulS 0 1
law 11698
subst 11691 11692 0 11697 11699
intro 11700
gen 11701
mp 11683 11689 11702
mp 50 11679 11703
intro 11704
= 113 25
imp 11706 4025
= 128 8
= 127 5
imp 11708 11709
all 11710
spec 40 17 993
spec 11711 5 11712
spec 11707 1 11713
= 135 1
= 10555 1
spec 14 5 7936
subst 11716 13 8 11717 993
subst 11715 42 8 11718 10591
mp 36 11714 11719
intro 11720
gen 11721
gen 11722
gen 11723
mp 47 11705 11724
intro 11725
+ 17 193
= 11727 10493
imp 11728 37
imp 38 11729
all 11730
= 7909 1197
imp 11732 104
ind 38
subst 11257 1197 1 7943 993
subst 2009 7909 1 11735 10512
intro 11736
mp 11733 11734 11737
= 10550 9
inj 25 8
law 11740
+ 112 6
= 11742 1
subst 11743 10493 9 11496 993
= 1 11742
addS 17 1
law 11746
refl 11727
law 11748
subst 11745 11727 10550 11747 11749
subst 10553 11727 9 11744 11750
mp 11739 11741 11751
mp 36 993 11752
intro 11753
intro 11754
gen 11755
mp 11731 11738 11756
gen 11757
gen 11758
mp 41 11726 11759
intro 11760
+ 112 18
= 11762 1
+ 11372 5
= 11764 1
+ 5250 1
+ 17 112
+ 11767 1
= 11768 6000
spec 5198 17 5199
spec 11769 1 11770
= 11764 13
spec 2962 5 2963
refl 19
law 11774
subst 11772 18 5250 11773 11775
subst 11765 11766 31 11771 11776
= 1 11764
+ 11372 1
= 11779 5999
spec 6024 5 6025
spec 11780 1 11781
subst 11778 19 20 11782 11775
subst 11763 19 31 11777 11783
gen 11784
gen 11785
gen 11786
mp 35 11761 11787
intro 11788
+ 17 13
+ 135 17
= 1 11791
spec 6024 1 6025
spec 5197 5 11793
refl 26
law 11795
subst 11792 26 11790 11794 11796
= 11762 113
refl 20
law 11799
subst 11798 8 13 5509 11800
subst 11763 11790 26 11797 11801
subst 11765 20 26 11802 11782
gen 11803
gen 11804
gen 11805
mp 30 11789 11806
intro 11807
+ 18 193
+ 17 10493
= 11809 11810
imp 21 11811
all 11812
+ 8 0
+ 5 1197
= 11814 11815
ind 21
+ 18 0
= 11818 1
= 18 25
= 1 7909
refl 1197
law 11822
subst 11821 1197 1 7943 11823
refl 8
law 11825
subst 11820 1 1197 11824 11826
add0 8
law 11828
subst 11819 8 11815 11827 11829
mp 11816 11817 11830
+ 11372 6
= 11832 1
s 19
s 11764
= 11835 1
s 20
s 11762
= 11838 1
+ 17 9
+ 112 11447
= 11841 113
= 1 10507
subst 11843 10493 9 11496 10523
refl 11840
law 11845
subst 11842 9 10493 11844 11846
= 1 11841
addS 17 8
law 11849
subst 11848 11840 11837 11850 11846
subst 11839 11840 11810 11847 11851
= 11835 193
refl 11834
law 11854
subst 11853 19 20 993 11855
subst 11836 11837 11810 11852 11856
addS 18 1
law 11858
subst 11833 11834 11810 11857 11859
intro 11860
gen 11861
mp 11813 11831 11862
gen 11863
gen 11864
mp 24 11808 11865
intro 11866
= 10493 7879
imp 14 11868
all 11869
= 1197 2
ind 14
+ 0 5
= 1 11873
refl 2
law 11875
subst 11874 2 1 11277 11876
subst 11255 1 2 11877 7943
mp 11871 11872 11878
= 11447 1
s 13
= 1 7882
spec 11 1 993
spec 10 5 11883
subst 11882 7879 11881 11884 7955
= 11447 193
refl 9
law 11887
subst 11886 8 13 993 11888
subst 11880 11881 7879 11885 11889
subst 10508 9 7879 11890 11496
intro 11891
gen 11892
mp 11870 11879 11893
gen 11894
mp 16 11867 11895
intro 11896
+ 6 193
s 10493
= 11898 11899
imp 10 11900
all 11901
+ 193 0
= 11903 7940
ind 10
+ 6 0
= 11906 1
subst 10444 1 1197 11824 10469
add0 193
law 11909
subst 11907 193 7940 11908 11910
mp 11904 11905 11911
+ 168 6
= 11913 1
s 7
s 7885
= 11916 1
s 9
s 11447
= 11919 193
refl 11918
law 11921
subst 11920 9 10493 11844 11922
= 11916 193
refl 11915
law 11925
subst 11924 7 9 993 11926
subst 11917 11918 11899 11923 11927
addS 6 1
law 11929
subst 11914 11915 11899 11928 11930
intro 11931
gen 11932
mp 11902 11912 11933
gen 11934
mp 12 11897 11935
intro 11936
+ 0 193
= 11938 193
imp 3 11939
all 11940
+ 0 0
= 11942 0
ind 3
add0 0
law 11945
mp 11943 11944 11946
+ 0 6
= 11948 1
s 2
s 11873
= 11951 193
refl 11950
law 11953
subst 11952 2 1 993 11954
addS 0 1
law 11956
subst 11949 11950 193 11955 11957
intro 11958
gen 11959
mp 11941 11947 11960
mp 4 11937 11961"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n4 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ (n0 * n0)) + n3) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) + (n0 * n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n4 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * n0))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ (n0 * n0)) + n3) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) + (n0 * n0)))))))))) :=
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
