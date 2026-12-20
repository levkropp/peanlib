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
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
s 10
+ 11 1
* 10 3
s 13
= 12 14
imp 15 5
all 16
imp 17 5
* 1 14
+ 19 10
= 0 20
imp 21 5
all 22
imp 23 5
imp 24 5
imp 18 25
imp 26 5
s 0
+ 28 1
v n7
= 29 30
imp 31 5
all 32
imp 33 5
s 3
+ 35 1
v n3
* 28 37
s 38
= 36 39
imp 40 5
all 41
imp 42 5
v n4
* 1 39
+ 45 3
= 44 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 43 51
imp 52 5
v n9
* 3 54
s 55
+ 56 1
s 28
* 58 37
s 59
= 57 60
imp 61 5
all 62
imp 63 5
* 1 60
+ 65 55
= 44 66
imp 67 5
all 68
imp 69 5
imp 70 5
imp 64 71
imp 72 5
imp 53 73
imp 34 74
all 75
all 76
s 44
+ 78 1
v n5
s 80
* 81 3
s 82
= 79 83
imp 84 5
all 85
imp 86 5
* 1 83
+ 88 44
= 0 89
imp 90 5
all 91
imp 92 5
imp 93 5
imp 87 94
imp 95 5
imp 96 5
imp 77 97
imp 98 5
imp 99 5
imp 27 100
imp 101 5
imp 102 5
all 103
imp 104 5
imp 105 5
all 106
imp 107 5
v n8
* 3 109
s 110
+ 111 1
= 112 60
imp 113 5
all 114
imp 115 5
+ 65 110
= 44 117
imp 118 5
all 119
imp 120 5
imp 121 5
imp 116 122
imp 123 5
imp 53 124
imp 34 125
all 126
all 127
s 37
+ 129 1
= 130 83
imp 131 5
all 132
imp 133 5
+ 88 37
= 0 135
imp 136 5
all 137
imp 138 5
imp 139 5
imp 134 140
imp 141 5
imp 142 5
imp 128 143
imp 144 5
imp 145 5
imp 27 146
imp 147 5
imp 148 5
all 149
imp 150 5
imp 151 5
all 152
imp 153 5
imp 154 8
imp 108 155
all 156
all 157
all 158
imp 8 159
all 160
all 161"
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
s 17
+ 146 1
= 147 6
imp 148 76
all 149
imp 150 76
imp 95 151
all 152
all 153
= 7 5
imp 155 76
all 156
imp 157 76
imp 158 76
all 159
= 1 0
imp 161 76
s 1
= 5 163
imp 164 76
all 165
imp 166 76
imp 162 167
all 168
imp 95 76
= 8 17
imp 171 76
all 172
imp 173 76
imp 170 174
all 175
all 176
imp 91 76
= 147 5
imp 179 76
all 180
imp 181 76
imp 178 182
imp 95 183
all 184
all 185
imp 174 91
imp 95 187
all 188
all 189
= 7 17
imp 191 76
all 192
imp 193 76
imp 170 194
all 195
all 196
s 114
+ 198 1
v n5
s 200
= 199 201
imp 202 76
all 203
imp 204 76
* 198 5
+ 206 99
= 207 200
* 198 1
+ 209 17
= 210 200
imp 211 174
imp 208 212
imp 205 213
all 214
all 215
all 216
all 217
all 218
all 219
s 99
= 147 221
imp 222 76
all 223
imp 224 76
* 221 1
+ 226 17
= 227 114
imp 228 76
all 229
imp 230 76
imp 231 76
imp 225 232
imp 233 76
= 7 221
imp 235 76
all 236
imp 237 76
+ 226 5
= 239 114
imp 240 76
all 241
imp 242 76
imp 243 76
imp 238 244
imp 245 76
imp 246 91
imp 234 247
all 248
all 249
all 250
all 251
* 146 99
s 253
= 7 254
imp 255 76
all 256
imp 257 76
* 1 254
+ 259 5
= 114 260
imp 261 76
all 262
imp 263 76
imp 264 76
imp 258 265
imp 266 76
* 254 1
+ 268 5
= 269 114
imp 270 76
all 271
imp 272 76
imp 273 76
imp 258 274
imp 275 76
imp 267 276
all 277
all 278
all 279
all 280
* 221 114
s 282
= 147 283
imp 284 76
all 285
imp 286 76
* 1 283
+ 288 17
= 200 289
imp 290 76
all 291
imp 292 76
imp 293 76
imp 287 294
imp 295 76
= 7 283
imp 297 76
all 298
imp 299 76
+ 288 5
= 200 301
imp 302 76
all 303
imp 304 76
imp 305 76
imp 300 306
imp 307 76
imp 308 91
imp 296 309
all 310
all 311
all 312
all 313
all 314
s 0
s 316
+ 317 1
* 316 5
s 319
= 318 320
imp 321 76
all 322
imp 323 76
* 1 320
+ 325 316
= 17 326
imp 327 76
all 328
imp 329 76
imp 330 76
imp 324 331
imp 332 76
= 147 0
imp 334 76
all 335
imp 336 76
v n6
* 5 338
s 339
+ 340 1
s 146
* 342 99
s 343
= 341 344
imp 345 76
all 346
imp 347 76
* 1 344
+ 349 339
= 114 350
imp 351 76
all 352
imp 353 76
imp 354 76
imp 348 355
imp 356 76
imp 267 357
imp 337 358
all 359
all 360
+ 221 1
= 362 320
imp 363 76
all 364
imp 365 76
+ 325 99
= 17 367
imp 368 76
all 369
imp 370 76
imp 371 76
imp 366 372
imp 373 76
imp 374 76
imp 361 375
imp 376 76
imp 377 76
imp 333 378
imp 379 76
imp 380 76
all 381
imp 382 76
imp 383 76
all 384
imp 385 76
= 1 316
imp 386 387
all 388
all 389
+ 316 1
= 391 6
imp 392 76
all 393
imp 394 76
all 395
= 239 17
imp 397 76
all 398
imp 399 76
imp 400 76
imp 238 401
imp 402 76
imp 403 76
all 404
imp 405 76
all 406
all 407
imp 276 267
all 409
all 410
all 411
all 412
imp 267 76
all 414
imp 415 76
all 416
all 417
all 418
s 338
= 147 420
imp 421 76
all 422
imp 423 76
v n7
* 5 425
s 426
+ 427 1
= 428 344
imp 429 76
all 430
imp 431 76
+ 349 426
= 114 433
imp 434 76
all 435
imp 436 76
imp 437 76
imp 432 438
imp 439 76
imp 267 440
imp 424 441
all 442
all 443
s 198
* 445 5
s 446
= 362 447
imp 448 76
all 449
imp 450 76
* 1 447
+ 452 99
= 17 453
imp 454 76
all 455
imp 456 76
imp 457 76
imp 451 458
imp 459 76
imp 460 76
imp 444 461
imp 462 76
imp 463 76
imp 333 464
imp 465 76
imp 466 76
all 467
imp 468 76
imp 469 76
all 470
imp 471 76
= 147 425
imp 473 76
all 474
imp 475 76
v n8
* 5 477
s 478
+ 479 1
= 480 344
imp 481 76
all 482
imp 483 76
+ 349 478
= 114 485
imp 486 76
all 487
imp 488 76
imp 489 76
imp 484 490
imp 491 76
imp 267 492
imp 476 493
all 494
all 495
* 201 5
s 497
= 362 498
imp 499 76
all 500
imp 501 76
* 1 498
+ 503 99
= 17 504
imp 505 76
all 506
imp 507 76
imp 508 76
imp 502 509
imp 510 76
imp 511 76
imp 496 512
imp 513 76
imp 514 76
imp 333 515
imp 516 76
imp 517 76
all 518
imp 519 76
imp 520 76
all 521
imp 522 76
* 1 99
= 5 524
imp 525 76
imp 523 526
imp 527 76
imp 528 76
all 529
imp 530 76
imp 472 531
all 532
all 533
all 534
v n9
* 5 536
s 537
+ 538 1
= 539 344
imp 540 76
all 541
imp 542 76
+ 349 537
= 114 544
imp 545 76
all 546
imp 547 76
imp 548 76
imp 543 549
imp 550 76
imp 267 551
imp 476 552
all 553
all 554
= 199 498
imp 556 76
all 557
imp 558 76
+ 503 114
= 17 560
imp 561 76
all 562
imp 563 76
imp 564 76
imp 559 565
imp 566 76
imp 567 76
imp 555 568
imp 569 76
imp 570 76
imp 333 571
imp 572 76
imp 573 76
all 574
imp 575 76
imp 576 76
all 577
imp 578 76
imp 523 95
imp 579 580
all 581
all 582
s 425
= 147 584
imp 585 76
all 586
imp 587 76
imp 588 552
all 589
all 590
s 201
* 592 5
s 593
= 199 594
imp 595 76
all 596
imp 597 76
* 1 594
+ 599 114
= 17 600
imp 601 76
all 602
imp 603 76
imp 604 76
imp 598 605
imp 606 76
imp 607 76
imp 591 608
imp 609 76
imp 610 76
imp 333 611
imp 612 76
imp 613 76
all 614
imp 615 76
imp 616 76
all 617
imp 618 76
imp 588 493
all 620
all 621
= 362 594
imp 623 76
all 624
imp 625 76
+ 599 99
= 17 627
imp 628 76
all 629
imp 630 76
imp 631 76
imp 626 632
imp 633 76
imp 634 76
imp 622 635
imp 636 76
imp 637 76
imp 333 638
imp 639 76
imp 640 76
all 641
imp 642 76
imp 643 76
all 644
imp 645 76
imp 646 95
imp 619 647
all 648
all 649
imp 583 650
all 651
imp 337 493
all 653
all 654
= 199 320
imp 656 76
all 657
imp 658 76
+ 325 114
= 17 660
imp 661 76
all 662
imp 663 76
imp 664 76
imp 659 665
imp 666 76
imp 667 76
imp 655 668
imp 669 76
imp 670 76
imp 333 671
imp 672 76
imp 673 76
all 674
imp 675 76
imp 676 76
all 677
imp 678 76
imp 337 441
all 680
all 681
imp 682 375
imp 683 76
imp 684 76
imp 333 685
imp 686 76
imp 687 76
all 688
imp 689 76
imp 690 76
all 691
imp 692 76
imp 693 95
imp 679 694
all 695
all 696
ind 583
= 17 1
imp 699 108
hyp
spec 97 5 701
spec 700 1 702
= 1 5
= 1 17
imp 337 552
all 706
all 707
imp 708 375
imp 709 76
imp 710 76
imp 333 711
imp 712 76
imp 713 76
all 714
imp 715 76
imp 716 76
all 717
imp 718 76
imp 719 387
spec 389 99 701
spec 720 5 721
mp 679 722 701
refl 5
law 724
subst 705 5 316 723 725
= 316 1
imp 655 375
imp 728 76
imp 729 76
imp 333 730
imp 731 76
imp 732 76
all 733
imp 734 76
imp 735 76
all 736
imp 737 76
imp 738 387
spec 389 17 701
spec 739 1 740
mp 693 741 701
refl 1
law 743
subst 704 1 316 742 744
refl 316
law 746
subst 727 316 1 745 747
subst 704 316 5 726 748
mp 91 703 749
intro 750
intro 751
gen 752
gen 753
mp 697 698 754
= 147 477
imp 756 76
all 757
imp 758 76
v n10
* 5 760
s 761
+ 762 1
= 763 344
imp 764 76
all 765
imp 766 76
+ 349 761
= 114 768
imp 769 76
all 770
imp 771 76
imp 772 76
imp 767 773
imp 774 76
imp 267 775
imp 759 776
all 777
all 778
* 420 5
s 780
= 362 781
imp 782 76
all 783
imp 784 76
* 1 781
+ 786 99
= 17 787
imp 788 76
all 789
imp 790 76
imp 791 76
imp 785 792
imp 793 76
imp 794 76
imp 779 795
imp 796 76
imp 797 76
imp 333 798
imp 799 76
imp 800 76
all 801
imp 802 76
imp 803 76
all 804
imp 805 76
* 1 200
= 17 807
imp 808 76
imp 806 809
imp 810 76
imp 811 76
all 812
s 477
= 147 814
imp 815 76
all 816
imp 817 76
imp 818 776
all 819
all 820
s 420
* 822 5
s 823
= 362 824
imp 825 76
all 826
imp 827 76
* 1 824
+ 829 99
= 17 830
imp 831 76
all 832
imp 833 76
imp 834 76
imp 828 835
imp 836 76
imp 837 76
imp 821 838
imp 839 76
imp 840 76
imp 333 841
imp 842 76
imp 843 76
all 844
imp 845 76
imp 846 76
all 847
imp 848 76
= 147 536
imp 850 76
all 851
imp 852 76
v n11
* 5 854
s 855
+ 856 1
= 857 344
imp 858 76
all 859
imp 860 76
+ 349 855
= 114 862
imp 863 76
all 864
imp 865 76
imp 866 76
imp 861 867
imp 868 76
imp 267 869
imp 853 870
all 871
all 872
* 584 5
s 874
= 362 875
imp 876 76
all 877
imp 878 76
* 1 875
+ 880 99
= 17 881
imp 882 76
all 883
imp 884 76
imp 885 76
imp 879 886
imp 887 76
imp 888 76
imp 873 889
imp 890 76
imp 891 76
imp 333 892
imp 893 76
imp 894 76
all 895
imp 896 76
imp 897 76
all 898
imp 899 76
* 1 338
= 5 901
imp 902 76
imp 900 903
imp 904 76
imp 905 76
all 906
imp 907 76
imp 849 908
imp 424 870
all 910
all 911
imp 912 461
imp 913 76
imp 914 76
imp 333 915
imp 916 76
imp 917 76
all 918
imp 919 76
imp 920 76
all 921
imp 922 76
v n12
* 5 924
s 925
+ 926 1
= 927 344
imp 928 76
all 929
imp 930 76
+ 349 925
= 114 932
imp 933 76
all 934
imp 935 76
imp 936 76
imp 931 937
imp 938 76
imp 267 939
imp 476 940
all 941
all 942
imp 943 512
imp 944 76
imp 945 76
imp 333 946
imp 947 76
imp 948 76
all 949
imp 950 76
imp 951 76
all 952
imp 953 76
* 1 425
= 5 955
imp 956 76
imp 954 957
imp 958 76
imp 959 76
all 960
imp 961 76
imp 923 962
all 963
spec 534 114 701
spec 964 17 965
spec 909 5 966
mp 619 967 701
imp 853 776
all 969
all 970
imp 971 889
imp 972 76
imp 973 76
imp 333 974
imp 975 76
imp 976 76
all 977
imp 978 76
imp 979 76
all 980
imp 981 76
imp 982 809
imp 983 76
imp 984 76
all 985
imp 818 552
all 987
all 988
= 199 824
imp 990 76
all 991
imp 992 76
+ 829 114
= 17 994
imp 995 76
all 996
imp 997 76
imp 998 76
imp 993 999
imp 1000 76
imp 1001 76
imp 989 1002
imp 1003 76
imp 1004 76
imp 333 1005
imp 1006 76
imp 1007 76
all 1008
imp 1009 76
imp 1010 76
all 1011
imp 1012 76
s 536
= 147 1014
imp 1015 76
all 1016
imp 1017 76
imp 1018 776
all 1019
all 1020
s 584
* 1022 5
s 1023
= 362 1024
imp 1025 76
all 1026
imp 1027 76
* 1 1024
+ 1029 99
= 17 1030
imp 1031 76
all 1032
imp 1033 76
imp 1034 76
imp 1028 1035
imp 1036 76
imp 1037 76
imp 1021 1038
imp 1039 76
imp 1040 76
imp 333 1041
imp 1042 76
imp 1043 76
all 1044
imp 1045 76
imp 1046 76
all 1047
imp 1048 76
= 147 760
imp 1050 76
all 1051
imp 1052 76
imp 1053 870
all 1054
all 1055
* 814 5
s 1057
= 362 1058
imp 1059 76
all 1060
imp 1061 76
* 1 1058
+ 1063 99
= 17 1064
imp 1065 76
all 1066
imp 1067 76
imp 1068 76
imp 1062 1069
imp 1070 76
imp 1071 76
imp 1056 1072
imp 1073 76
imp 1074 76
imp 333 1075
imp 1076 76
imp 1077 76
all 1078
imp 1079 76
imp 1080 76
all 1081
imp 1082 76
imp 1083 903
imp 1084 76
imp 1085 76
all 1086
imp 1087 76
imp 1049 1088
spec 964 99 965
spec 1089 5 1090
mp 1013 1091 701
* 17 425
+ 1093 1
= 1094 99
imp 1095 76
all 1096
imp 1097 76
= 115 1093
imp 1099 76
all 1100
imp 1101 76
+ 200 1
* 99 477
= 1103 1104
imp 1105 76
all 1106
imp 1107 76
+ 1104 1
= 1109 5
imp 1110 76
all 1111
imp 1112 76
= 1103 5
imp 1114 76
all 1115
imp 1116 76
imp 1113 1117
imp 1108 1118
+ 338 1
= 1120 17
imp 1121 76
all 1122
imp 1123 76
= 1120 5
imp 1125 76
all 1126
imp 1127 76
imp 95 1128
imp 1124 1129
all 1130
spec 112 99 701
spec 1131 339 1132
spec 1119 17 1133
= 99 339
= 114 1
imp 1136 1117
spec 97 99 701
spec 1137 339 1138
mp 1135 1139 701
mp 1102 1134 1140
+ 339 1
= 1142 99
imp 1143 76
all 1144
imp 1145 76
= 1094 339
imp 1147 76
all 1148
imp 1149 76
= 1109 1093
imp 1151 76
all 1152
imp 1153 76
= 1094 5
imp 1155 76
all 1156
imp 1157 76
imp 1158 1113
imp 1154 1159
* 114 536
+ 1161 1
= 1162 17
imp 1163 76
all 1164
imp 1165 76
= 1162 5
imp 1167 76
all 1168
imp 1169 76
imp 95 1170
imp 1166 1171
all 1172
spec 112 339 701
spec 1173 807 1174
spec 1160 17 1175
+ 425 1
= 1177 338
imp 1178 76
all 1179
imp 1180 76
+ 477 1
= 1182 5
imp 1183 76
all 1184
imp 1185 76
= 1109 62
imp 1187 76
all 1188
imp 1189 76
imp 1186 1190
imp 104 1191
= 1103 99
imp 1193 76
all 1194
imp 1195 76
* 200 17
+ 1197 1
= 1198 135
imp 1199 76
all 1200
imp 1201 76
imp 95 1202
imp 1196 1203
all 1204
all 1205
spec 144 5 701
spec 1206 1 1207
spec 142 338 1208
spec 1192 200 1209
= 199 875
imp 1211 76
all 1212
imp 1213 76
+ 880 114
= 17 1215
imp 1216 76
all 1217
imp 1218 76
imp 1219 76
imp 1214 1220
imp 1221 76
imp 1222 76
imp 873 1223
imp 1224 76
imp 1225 76
imp 333 1226
imp 1227 76
imp 1228 76
all 1229
imp 1230 76
imp 1231 76
all 1232
imp 1233 76
imp 1053 940
all 1235
all 1236
+ 201 1
= 1238 1058
imp 1239 76
all 1240
imp 1241 76
+ 1063 200
= 17 1243
imp 1244 76
all 1245
imp 1246 76
imp 1247 76
imp 1242 1248
imp 1249 76
imp 1250 76
imp 1237 1251
imp 1252 76
imp 1253 76
imp 333 1254
imp 1255 76
imp 1256 76
all 1257
imp 1258 76
imp 1259 76
all 1260
imp 1261 76
imp 1083 108
imp 1262 1263
= 147 854
imp 1265 76
all 1266
imp 1267 76
v n13
* 5 1269
s 1270
+ 1271 1
= 1272 344
imp 1273 76
all 1274
imp 1275 76
+ 349 1270
= 114 1277
imp 1278 76
all 1279
imp 1280 76
imp 1281 76
imp 1276 1282
imp 1283 76
imp 267 1284
imp 1268 1285
all 1286
all 1287
* 1014 5
s 1289
= 199 1290
imp 1291 76
all 1292
imp 1293 76
* 1 1290
+ 1295 114
= 17 1296
imp 1297 76
all 1298
imp 1299 76
imp 1300 76
imp 1294 1301
imp 1302 76
imp 1303 76
imp 1288 1304
imp 1305 76
imp 1306 76
imp 333 1307
imp 1308 76
imp 1309 76
all 1310
imp 1311 76
imp 1312 76
all 1313
imp 1314 76
imp 1268 940
all 1316
all 1317
= 362 1290
imp 1319 76
all 1320
imp 1321 76
+ 1295 99
= 17 1323
imp 1324 76
all 1325
imp 1326 76
imp 1327 76
imp 1322 1328
imp 1329 76
imp 1330 76
imp 1318 1331
imp 1332 76
imp 1333 76
imp 333 1334
imp 1335 76
imp 1336 76
all 1337
imp 1338 76
imp 1339 76
all 1340
imp 1341 76
imp 1342 95
imp 1315 1343
all 1344
spec 1345 5 701
spec 1264 1 1346
mp 1234 1347 701
mp 982 1348 701
mp 95 1210 1349
mp 1181 1350 701
mp 1150 1176 1351
= 807 17
= 339 1
imp 1354 1158
spec 97 807 701
spec 1355 17 1356
= 1 99
refl 17
law 1359
subst 1358 17 807 701 1360
mp 1353 1357 1361
mp 1146 1352 1362
mp 1098 1141 1363
intro 1364
mp 808 701 701
intro 1366
intro 1367
mp 983 701 1368
intro 1369
dne 1370
mp 808 1365 1371
intro 1372
mp 982 701 701
intro 1374
intro 1375
mp 983 701 1376
intro 1377
dne 1378
mp 982 1373 1379
intro 1380
mp 984 1381 701
mp 119 701 1382
intro 1383
gen 1384
mp 986 1092 1385
intro 1386
dne 1387
intro 1388
mp 810 701 1368
intro 1390
dne 1391
mp 808 1389 1392
intro 1393
mp 806 701 701
intro 1395
intro 1396
mp 810 701 1397
intro 1398
dne 1399
mp 806 1394 1400
intro 1401
mp 811 1402 701
mp 104 701 1403
intro 1404
gen 1405
mp 813 968 1406
intro 1407
dne 1408
intro 1409
intro 1410
gen 1411
gen 1412
intro 1413
gen 1414
mp 652 755 1415
intro 1416
gen 1417
gen 1418
intro 1419
imp 759 552
all 1421
all 1422
imp 1423 795
imp 1424 76
imp 1425 76
imp 333 1426
imp 1427 76
imp 1428 76
all 1429
imp 1430 76
imp 1431 76
all 1432
imp 1433 76
* 1 114
= 17 1435
imp 1436 76
imp 1434 1437
imp 1438 76
imp 1439 76
all 1440
imp 1441 76
= 99 807
imp 1443 76
imp 982 1444
imp 1445 76
imp 1446 76
all 1447
imp 1448 76
* 201 17
s 1450
= 7 1451
imp 1452 76
all 1453
imp 1454 76
* 1 1451
+ 1456 5
= 99 1457
imp 1458 76
all 1459
imp 1460 76
imp 1461 76
imp 1455 1462
imp 1463 76
imp 1464 76
all 1465
= 200 260
imp 1467 76
all 1468
imp 1469 76
imp 1470 76
imp 258 1471
imp 1472 76
imp 1473 76
all 1474
imp 1475 76
all 1476
spec 418 5 701
spec 1477 1 1478
spec 416 99 1479
= 114 901
imp 1481 76
imp 1083 1482
imp 1483 76
imp 1484 76
all 1485
imp 1486 76
spec 1485 1 701
= 114 326
imp 1489 76
all 1490
imp 1491 76
imp 1492 76
imp 324 1493
imp 1494 76
= 338 260
imp 1496 76
all 1497
imp 1498 76
imp 1499 76
imp 258 1500
imp 1501 76
= 338 544
imp 1503 76
all 1504
imp 1505 76
imp 1506 76
imp 543 1507
imp 1508 76
imp 1502 1509
imp 759 1510
all 1511
all 1512
= 147 781
imp 1514 76
all 1515
imp 1516 76
+ 786 17
= 114 1518
imp 1519 76
all 1520
imp 1521 76
imp 1522 76
imp 1517 1523
imp 1524 76
imp 1525 76
imp 1513 1526
imp 1527 76
imp 1528 76
imp 1495 1529
imp 1530 76
imp 1531 76
all 1532
imp 1533 76
spec 980 17 701
* 316 17
s 1536
= 318 1537
imp 1538 76
all 1539
imp 1540 76
* 1 1537
+ 1542 316
= 99 1543
imp 1544 76
all 1545
imp 1546 76
imp 1547 76
imp 1541 1548
imp 1549 76
* 146 114
s 1551
= 7 1552
imp 1553 76
all 1554
imp 1555 76
* 1 1552
+ 1557 5
= 200 1558
imp 1559 76
all 1560
imp 1561 76
imp 1562 76
imp 1556 1563
imp 1564 76
* 342 114
s 1566
= 480 1567
imp 1568 76
all 1569
imp 1570 76
* 1 1567
+ 1572 478
= 200 1573
imp 1574 76
all 1575
imp 1576 76
imp 1577 76
imp 1571 1578
imp 1579 76
imp 1565 1580
imp 476 1581
all 1582
all 1583
imp 1584 1465
imp 1585 76
imp 1586 76
imp 1550 1587
imp 1588 76
spec 1532 5 701
mp 1550 701 701
= 362 814
imp 1592 76
all 1593
imp 1594 76
* 221 200
s 1596
= 7 1597
imp 1598 76
all 1599
imp 1600 76
* 1 1597
+ 1602 5
= 338 1603
imp 1604 76
all 1605
imp 1606 76
imp 1607 76
imp 1601 1608
imp 1609 76
s 221
* 1611 200
s 1612
= 539 1613
imp 1614 76
all 1615
imp 1616 76
* 1 1613
+ 1618 537
= 338 1619
imp 1620 76
all 1621
imp 1622 76
imp 1623 76
imp 1617 1624
imp 1625 76
imp 1610 1626
imp 1595 1627
* 146 338
s 1629
= 7 1630
imp 1631 76
all 1632
imp 1633 76
* 1 1630
+ 1635 5
= 425 1636
imp 1637 76
all 1638
imp 1639 76
imp 1640 76
imp 1634 1641
imp 1642 76
* 342 338
s 1644
= 763 1645
imp 1646 76
all 1647
imp 1648 76
* 1 1645
+ 1650 761
= 425 1651
imp 1652 76
all 1653
imp 1654 76
imp 1655 76
imp 1649 1656
imp 1657 76
imp 1643 1658
imp 1018 1659
all 1660
spec 1661 5 701
spec 1628 1 1662
= 1177 584
imp 1664 76
all 1665
imp 1666 76
= 362 477
imp 1668 76
all 1669
imp 1670 76
= 362 5
imp 1672 76
all 1673
imp 1674 76
imp 1186 1675
imp 1671 1676
= 199 17
imp 1678 76
all 1679
imp 1680 76
= 199 5
imp 1682 76
all 1683
imp 1684 76
imp 95 1685
imp 1681 1686
all 1687
spec 112 6 701
spec 1688 338 1689
spec 1677 420 1690
mp 476 1691 701
spec 89 338 701
mp 1667 1692 1693
mp 588 1663 1694
mp 1565 1695 701
intro 1696
intro 1697
gen 1698
gen 1699
mp 1584 701 1700
mp 1464 1701 701
intro 1702
mp 1586 1591 1703
intro 1704
mp 1589 1590 1705
intro 1706
mp 1534 1535 1707
intro 1708
mp 982 701 1709
* 592 17
s 1711
= 341 1712
imp 1713 76
all 1714
imp 1715 76
* 1 1712
+ 1717 339
= 99 1718
imp 1719 76
all 1720
imp 1721 76
imp 1722 76
imp 1716 1723
imp 1724 76
= 199 1712
imp 1726 76
all 1727
imp 1728 76
+ 1717 114
= 99 1730
imp 1731 76
all 1732
imp 1733 76
imp 1734 76
imp 1729 1735
imp 1736 76
* 822 99
s 1738
= 1238 1739
imp 1740 76
all 1741
imp 1742 76
* 1 1739
+ 1744 200
= 114 1745
imp 1746 76
all 1747
imp 1748 76
imp 1749 76
imp 1743 1750
imp 1751 76
= 7 1739
imp 1753 76
all 1754
imp 1755 76
+ 1744 5
= 114 1757
imp 1758 76
all 1759
imp 1760 76
imp 1761 76
imp 1756 1762
imp 1763 76
imp 1764 1136
imp 1752 1765
* 1022 114
s 1767
= 147 1768
imp 1769 76
all 1770
imp 1771 76
* 1 1768
+ 1773 17
= 200 1774
imp 1775 76
all 1776
imp 1777 76
imp 1778 76
imp 1772 1779
imp 1780 76
= 7 1768
imp 1782 76
all 1783
imp 1784 76
+ 1773 5
= 200 1786
imp 1787 76
all 1788
imp 1789 76
imp 1790 76
imp 1785 1791
imp 1792 76
imp 1793 91
imp 1781 1794
all 1795
= 147 1597
imp 1797 76
all 1798
imp 1799 76
+ 1602 17
= 338 1801
imp 1802 76
all 1803
imp 1804 76
imp 1805 76
imp 1800 1806
imp 1807 76
imp 1610 91
imp 1808 1809
all 1810
all 1811
= 425 289
imp 1813 76
all 1814
imp 1815 76
imp 1816 76
imp 287 1817
imp 1818 76
= 425 301
imp 1820 76
all 1821
imp 1822 76
imp 1823 76
imp 300 1824
imp 1825 76
imp 1826 91
imp 1819 1827
all 1828
all 1829
all 1830
spec 314 17 701
spec 1831 5 1832
spec 1812 198 1833
spec 1796 99 1834
spec 1766 807 1835
mp 1737 1836 701
= 1238 201
imp 1838 76
all 1839
imp 1840 76
+ 420 1
= 1842 420
imp 1843 76
all 1844
imp 1845 76
* 420 99
s 1847
= 7 1848
imp 1849 76
all 1850
imp 1851 76
* 1 1848
+ 1853 5
= 114 1854
imp 1855 76
all 1856
imp 1857 76
imp 1858 76
imp 1852 1859
imp 1860 76
= 428 1739
imp 1862 76
all 1863
imp 1864 76
+ 1744 426
= 114 1866
imp 1867 76
all 1868
imp 1869 76
imp 1870 76
imp 1865 1871
imp 1872 76
imp 1861 1873
imp 1846 1874
imp 588 1581
all 1876
spec 1877 114 701
spec 1875 1 1878
spec 79 198 701
mp 1841 1879 1880
mp 1464 1881 701
mp 1725 1837 1882
mp 1443 1710 1883
intro 1884
mp 1446 1488 1885
intro 1886
mp 1487 701 1887
intro 1888
gen 1889
mp 1466 1480 1890
intro 1891
dne 1892
intro 1893
mp 460 701 701
intro 1895
intro 1896
mp 462 701 1897
intro 1898
dne 1899
mp 460 1894 1900
intro 1901
mp 444 701 701
intro 1903
intro 1904
mp 462 701 1905
intro 1906
dne 1907
mp 444 1902 1908
intro 1909
mp 463 701 701
intro 1911
intro 1912
mp 465 701 1913
intro 1914
dne 1915
mp 463 1910 1916
intro 1917
mp 333 701 701
intro 1919
intro 1920
mp 465 701 1921
intro 1922
dne 1923
mp 333 1918 1924
intro 1925
mp 466 1926 701
mp 1449 701 1927
intro 1928
gen 1929
mp 468 701 1930
intro 1931
dne 1932
mp 1442 701 1933
intro 1934
gen 1935
mp 471 701 1936
intro 1937
dne 1938
intro 1939
gen 1940
gen 1941
gen 1942
mp 535 1420 1943
intro 1944
imp 276 76
all 1946
* 283 1
+ 1948 5
= 1949 17
imp 1950 76
all 1951
imp 1952 76
imp 1953 76
imp 300 1954
imp 1955 76
imp 1956 76
all 1957
imp 1958 76
* 163 5
spec 407 1960 701
spec 1959 17 1961
imp 308 76
all 1963
imp 1964 76
spec 1963 1 701
= 1949 200
imp 1967 76
all 1968
imp 1969 76
imp 1970 76
imp 300 1971
imp 1972 76
imp 1973 308
* 146 200
s 1975
= 7 1976
imp 1977 76
all 1978
imp 1979 76
* 1976 1
+ 1981 5
= 1982 338
imp 1983 76
all 1984
imp 1985 76
imp 1986 76
imp 1980 1987
imp 1988 76
* 1 1976
+ 1990 5
= 338 1991
imp 1992 76
all 1993
imp 1994 76
imp 1995 76
imp 1980 1996
imp 1997 76
imp 1989 1998
all 1999
= 269 425
imp 2001 76
all 2002
imp 2003 76
imp 2004 76
imp 258 2005
imp 2006 76
= 425 260
imp 2008 76
all 2009
imp 2010 76
imp 2011 76
imp 258 2012
imp 2013 76
imp 2007 2014
all 2015
all 2016
spec 412 99 701
spec 2017 17 2018
spec 2000 5 2019
spec 1974 1 2020
mp 276 2021 701
mp 267 1966 2022
intro 2023
mp 1965 701 2024
intro 2025
gen 2026
mp 1947 1962 2027
intro 2028
dne 2029
gen 2030
gen 2031
gen 2032
mp 419 1945 2033
intro 2034
mp 258 701 701
intro 2036
intro 2037
mp 275 701 2038
intro 2039
dne 2040
mp 258 701 2041
mp 273 701 701
intro 2043
intro 2044
mp 275 701 2045
intro 2046
dne 2047
spec 291 1 701
= 200 1
* 283 5
+ 2051 17
= 2052 42
= 1948 288
spec 59 254 701
spec 2054 1 2055
refl 269
law 2057
subst 2053 268 259 2056 2058
= 1 2052
subst 2060 269 114 701 2058
subst 2050 269 260 2059 2061
mp 261 2049 2062
intro 2063
mp 293 701 2064
intro 2065
gen 2066
mp 272 2048 2067
intro 2068
dne 2069
mp 264 2042 2070
intro 2071
intro 2072
gen 2073
gen 2074
gen 2075
gen 2076
mp 413 2035 2077
intro 2078
= 239 146
imp 2080 76
all 2081
imp 2082 76
imp 2083 76
imp 238 2084
imp 2085 76
imp 2086 76
all 2087
imp 2088 76
imp 406 2089
all 2090
= 7 146
imp 2092 76
all 2093
imp 2094 76
* 146 1
+ 2096 5
= 2097 0
imp 2098 76
all 2099
imp 2100 76
imp 2101 76
imp 2095 2102
imp 2103 76
imp 2104 76
all 2105
imp 2106 76
ind 406
+ 51 0
= 2109 0
imp 2110 76
all 2111
imp 2112 76
imp 2113 76
imp 395 2114
imp 2115 76
spec 2105 0 701
spec 395 1 701
mp 395 701 2118
* 163 0
+ 2120 0
= 2121 0
spec 2111 0 701
* 6 0
+ 2124 0
= 2125 1
mul0 163
law 2127
add0 2120
law 2129
subst 2126 2120 0 2128 2130
mp 2122 2123 2131
intro 2132
mp 2113 2119 2133
intro 2134
mp 2116 2117 2135
intro 2136
mp 2107 2108 2137
= 7 198
imp 2139 76
all 2140
imp 2141 76
+ 209 5
= 2143 221
imp 2144 76
all 2145
imp 2146 76
imp 2147 76
imp 2142 2148
imp 2149 76
imp 2150 76
all 2151
imp 2152 76
mp 400 701 701
intro 2154
intro 2155
mp 402 701 2156
intro 2157
dne 2158
= 7 201
imp 2160 76
all 2161
imp 2162 76
* 201 1
+ 2164 5
= 2165 198
imp 2166 76
all 2167
imp 2168 76
imp 2169 76
imp 2163 2170
imp 2171 76
imp 2172 76
all 2173
imp 2174 76
= 6 221
imp 2176 76
+ 342 1
= 2178 198
imp 2179 76
all 2180
imp 2181 76
+ 209 146
= 2183 221
imp 2184 76
all 2185
imp 2186 76
imp 2187 76
imp 2182 2188
imp 2189 76
spec 2173 6 701
= 147 198
imp 2192 76
all 2193
imp 2194 76
= 146 1
imp 2196 76
+ 1611 1
= 2198 5
imp 2199 76
all 2200
imp 2201 76
imp 2197 2202
imp 1675 2203
spec 185 6 701
spec 2204 221 2205
mp 2195 2206 701
mp 2177 2207 701
mp 2182 701 2208
+ 226 6
= 2210 146
spec 2185 1 701
+ 206 146
= 2213 1
s 239
+ 206 17
s 2216
= 2217 163
refl 2215
law 2219
subst 2218 239 17 701 2220
addS 226 5
law 2222
subst 2214 2215 146 2221 2223
mp 2211 2212 2224
intro 2225
mp 2187 2209 2226
intro 2227
mp 2190 2191 2228
intro 2229
mp 2175 701 2230
intro 2231
= 391 198
imp 2233 76
all 2234
imp 2235 76
+ 209 0
= 2237 221
imp 2238 76
all 2239
imp 2240 76
imp 2241 76
imp 2236 2242
imp 2243 76
spec 2173 0 701
spec 395 99 701
mp 2236 701 2246
* 221 163
+ 2248 0
= 2249 146
spec 2239 163 701
* 198 6
+ 2252 0
= 2253 1
+ 226 221
+ 206 198
= 2256 1
+ 57 1
+ 57 146
= 2258 2259
= 1 198
= 1 146
refl 6
law 2263
subst 2262 6 221 701 2264
refl 221
law 2266
subst 2261 221 6 2265 2267
+ 51 6
refl 2269
law 2270
subst 2260 6 221 2268 2271
subst 2257 2210 146 2224 2272
mulS 221 1
law 2274
add0 2248
law 2276
subst 2254 2248 2255 2275 2277
subst 2254 2255 146 2273 2278
mp 2250 2251 2279
intro 2280
mp 2241 2247 2281
intro 2282
mp 2244 2245 2283
intro 2284
mp 2175 701 2285
intro 2286
mp 2177 2232 2287
intro 2288
dne 2289
mp 2175 701 2290
intro 2291
gen 2292
mp 399 2159 2293
intro 2294
dne 2295
intro 2296
mp 238 701 701
intro 2298
intro 2299
mp 402 701 2300
intro 2301
dne 2302
mp 238 2297 2303
mp 2153 701 2304
intro 2305
gen 2306
mp 405 701 2307
intro 2308
dne 2309
intro 2310
gen 2311
mp 2091 2138 2312
gen 2313
mp 408 2079 2314
intro 2315
imp 84 395
spec 153 0 701
spec 2317 1 2318
spec 84 1 701
mp 84 2319 2320
gen 2321
mp 396 2316 2322
intro 2323
= 5 316
= 17 316
= 199 1537
imp 2327 76
all 2328
imp 2329 76
+ 1542 114
= 99 2331
imp 2332 76
all 2333
imp 2334 76
imp 2335 76
imp 2330 2336
imp 2337 76
= 7 1537
imp 2339 76
all 2340
imp 2341 76
+ 1542 5
= 99 2343
imp 2344 76
all 2345
imp 2346 76
imp 2347 76
imp 2342 2348
imp 2349 76
= 99 1
imp 2350 2351
imp 2338 2352
* 316 99
s 2354
= 147 2355
imp 2356 76
all 2357
imp 2358 76
* 1 2355
+ 2360 17
= 114 2361
imp 2362 76
all 2363
imp 2364 76
imp 2365 76
imp 2359 2366
imp 2367 76
= 7 2355
imp 2369 76
all 2370
imp 2371 76
+ 2360 5
= 114 2373
imp 2374 76
all 2375
imp 2376 76
imp 2377 76
imp 2372 2378
imp 2379 76
imp 2380 91
imp 2368 2381
all 2382
= 338 289
imp 2384 76
all 2385
imp 2386 76
imp 2387 76
imp 287 2388
imp 2389 76
= 338 301
imp 2391 76
all 2392
imp 2393 76
imp 2394 76
imp 300 2395
imp 2396 76
imp 2397 91
imp 2390 2398
all 2399
all 2400
all 2401
spec 314 5 701
spec 2402 1 2403
spec 312 0 2404
spec 2383 17 2405
spec 2353 316 2406
mp 374 2407 701
mp 333 2408 701
intro 2409
mp 374 701 701
intro 2411
intro 2412
mp 376 701 2413
intro 2414
dne 2415
mp 374 2410 2416
intro 2417
mp 361 701 701
intro 2419
intro 2420
mp 376 701 2421
intro 2422
dne 2423
mp 361 2418 2424
intro 2425
mp 377 701 701
intro 2427
intro 2428
mp 379 701 2429
intro 2430
dne 2431
mp 377 2426 2432
intro 2433
mp 379 701 1921
intro 2435
dne 2436
mp 333 2434 2437
intro 2438
mp 380 2439 701
mp 2326 701 2440
intro 2441
gen 2442
mp 382 701 2443
intro 2444
dne 2445
mp 2325 701 2446
intro 2447
gen 2448
mp 385 701 2449
intro 2450
dne 2451
intro 2452
gen 2453
gen 2454
mp 390 2324 2455
intro 2456
+ 1948 17
= 2458 200
imp 2459 76
all 2460
imp 2461 76
imp 2462 76
imp 287 2463
imp 2464 76
* 198 200
s 2466
= 362 2467
imp 2468 76
all 2469
imp 2470 76
* 2467 1
+ 2472 99
= 2473 338
imp 2474 76
all 2475
imp 2476 76
imp 2477 76
imp 2471 2478
imp 2479 76
= 7 2467
imp 2481 76
all 2482
imp 2483 76
+ 2472 5
= 2485 338
imp 2486 76
all 2487
imp 2488 76
imp 2489 76
imp 2484 2490
imp 2491 76
imp 2492 699
imp 2480 2493
* 201 338
s 2495
= 147 2496
imp 2497 76
all 2498
imp 2499 76
* 2496 1
+ 2501 17
= 2502 425
imp 2503 76
all 2504
imp 2505 76
imp 2506 76
imp 2500 2507
imp 2508 76
= 7 2496
imp 2510 76
all 2511
imp 2512 76
+ 2501 5
= 2514 425
imp 2515 76
all 2516
imp 2517 76
imp 2518 76
imp 2513 2519
imp 2520 76
imp 2521 91
imp 2509 2522
all 2523
= 227 477
imp 2525 76
all 2526
imp 2527 76
imp 2528 76
imp 225 2529
imp 2530 76
= 239 477
imp 2532 76
all 2533
imp 2534 76
imp 2535 76
imp 238 2536
imp 2537 76
imp 2538 91
imp 2531 2539
all 2540
all 2541
spec 251 114 701
spec 2542 253 2543
spec 2524 5 2544
spec 2494 1 2545
* 1 2467
+ 2547 5
= 338 2548
imp 2549 76
all 2550
imp 2551 76
imp 2552 76
imp 2484 2553
imp 2554 76
imp 2555 2492
* 1630 1
+ 2557 5
= 2558 425
imp 2559 76
all 2560
imp 2561 76
imp 2562 76
imp 1634 2563
imp 2564 76
imp 1643 2565
all 2566
= 477 260
imp 2568 76
all 2569
imp 2570 76
imp 2571 76
imp 258 2572
imp 2573 76
= 269 477
imp 2575 76
all 2576
imp 2577 76
imp 2578 76
imp 258 2579
imp 2580 76
imp 2574 2581
all 2582
all 2583
spec 280 114 701
spec 2584 99 2585
spec 2567 17 2586
spec 2556 5 2587
mp 296 2588 701
mp 2465 2546 2589
spec 2556 1 2587
mp 308 2591 701
mp 1973 2590 2592
intro 2593
intro 2594
gen 2595
gen 2596
gen 2597
gen 2598
gen 2599
mp 315 2457 2600
intro 2601
mp 266 701 2038
intro 2603
dne 2604
mp 258 701 2605
mp 264 701 701
intro 2607
intro 2608
mp 266 701 2609
intro 2610
dne 2611
spec 2460 1 701
= 2052 1
= 1 200
refl 114
law 2616
subst 2615 114 260 701 2617
subst 2614 260 114 2618 2059
mp 270 2613 2619
intro 2620
mp 2462 701 2621
intro 2622
gen 2623
mp 263 2612 2624
intro 2625
dne 2626
mp 273 2606 2627
intro 2628
intro 2629
gen 2630
gen 2631
gen 2632
gen 2633
mp 281 2602 2634
intro 2635
imp 211 76
all 2637
= 99 17
= 207 2216
+ 1 114
+ 1 99
= 2641 2642
= 114 99
imp 2643 2644
+ 1 200
= 2646 13
= 200 5
imp 2647 2648
all 2649
spec 46 99 701
spec 2650 17 2651
spec 2645 206 2652
+ 1450 114
= 2654 1
= 338 1
+ 2164 99
+ 1450 99
= 2657 2658
= 8 99
imp 2660 76
all 2661
imp 2662 76
imp 2663 699
imp 108 2664
spec 189 5 701
spec 2665 1 2666
= 362 201
imp 2668 76
all 2669
imp 2670 76
= 199 420
imp 2672 76
all 2673
imp 2674 76
+ 497 99
= 2676 338
+ 2164 114
= 2678 338
imp 2679 174
imp 2677 2680
imp 2675 2681
= 1238 584
imp 2683 76
all 2684
imp 2685 76
+ 780 114
= 2687 425
* 420 1
+ 2689 200
= 2690 425
imp 2691 174
imp 2688 2692
imp 2686 2693
all 2694
= 1842 814
imp 2696 76
all 2697
imp 2698 76
+ 874 200
= 2700 477
* 584 1
+ 2702 17
= 2703 477
imp 2704 174
imp 2701 2705
imp 2699 2706
all 2707
all 2708
= 199 1014
imp 2710 76
all 2711
imp 2712 76
+ 1057 99
= 2714 536
* 814 1
+ 2716 17
= 2717 536
imp 2718 174
imp 2715 2719
imp 2713 2720
all 2721
all 2722
all 2723
= 207 760
= 210 760
imp 2726 174
imp 2725 2727
imp 205 2728
all 2729
all 2730
all 2731
all 2732
spec 219 200 701
spec 2733 114 2734
spec 2724 17 2735
spec 2709 99 2736
spec 2695 1 2737
spec 2682 5 2738
mp 2671 2739 701
mp 211 2740 701
mp 208 2741 701
mp 95 2667 2742
= 1238 420
imp 2744 76
all 2745
imp 2746 76
= 2654 338
= 2657 338
imp 2749 2663
imp 2748 2750
imp 2747 2751
= 1842 584
imp 2753 76
all 2754
imp 2755 76
+ 780 200
= 2757 425
+ 2689 114
= 2759 425
imp 2760 174
imp 2758 2761
imp 2756 2762
all 2763
+ 584 1
= 2765 814
imp 2766 76
all 2767
imp 2768 76
+ 874 338
= 2770 477
imp 2771 2705
imp 2769 2772
all 2773
all 2774
spec 2724 99 2735
spec 2775 17 2776
spec 2764 5 2777
spec 2752 1 2778
mp 205 2779 701
mp 208 2780 701
mp 211 2781 701
mp 174 2743 2782
subst 705 5 1 2783 725
subst 704 1 5 2784 744
refl 2216
law 2786
subst 2659 5 1 2785 2787
= 1 2676
refl 210
law 2790
subst 2789 210 200 701 2791
subst 2656 210 2216 2788 2792
subst 2655 200 2216 2793 701
mp 2640 2653 2794
mp 2639 701 2795
intro 2796
gen 2797
mp 2638 701 2798
intro 2799
dne 2800
mp 37 701 2801
intro 2802
gen 2803
mp 230 701 2804
intro 2805
dne 2806
intro 2807
mp 243 701 701
intro 2809
intro 2810
mp 245 701 2811
intro 2812
dne 2813
mp 243 2808 2814
intro 2815
mp 245 701 2300
intro 2817
dne 2818
mp 238 2816 2819
intro 2820
mp 246 2821 701
intro 2822
mp 231 701 701
intro 2824
intro 2825
mp 233 701 2826
intro 2827
dne 2828
mp 231 2823 2829
intro 2830
mp 225 701 701
intro 2832
intro 2833
mp 233 701 2834
intro 2835
dne 2836
mp 225 2831 2837
intro 2838
mp 234 2839 701
intro 2840
intro 2841
gen 2842
gen 2843
gen 2844
gen 2845
mp 252 2636 2846
intro 2847
s 2654
+ 2849 1
= 2850 2654
imp 2851 76
all 2852
imp 2853 76
spec 159 207 701
+ 2676 1
= 2856 2654
imp 2857 76
all 2858
imp 2859 76
= 2850 2676
imp 2861 76
all 2862
imp 2863 76
+ 1847 200
s 2865
+ 2866 1
* 420 17
+ 2868 114
= 2867 2869
imp 2870 76
all 2871
imp 2872 76
+ 2869 1
= 2874 5
imp 2875 76
all 2876
imp 2877 76
= 2867 5
imp 2879 76
all 2880
imp 2881 76
imp 2878 2882
imp 2873 2883
* 584 114
+ 2885 338
s 2886
+ 2887 1
= 2888 17
imp 2889 76
all 2890
imp 2891 76
= 2888 5
imp 2893 76
all 2894
imp 2895 76
imp 95 2896
imp 2892 2897
all 2898
s 207
spec 112 2900 701
spec 2899 210 2901
spec 2884 207 2902
+ 1450 201
+ 2904 1
= 2905 2676
imp 2906 76
all 2907
imp 2908 76
= 2850 2904
imp 2910 76
all 2911
imp 2912 76
+ 1847 420
= 2867 2914
imp 2915 76
all 2916
imp 2917 76
+ 2914 1
= 2919 5
imp 2920 76
all 2921
imp 2922 76
imp 2923 2882
imp 2918 2924
spec 2899 2256 2901
spec 2925 210 2926
+ 1450 198
+ 2928 1
= 2929 2904
imp 2930 76
all 2931
imp 2932 76
= 2850 2928
imp 2934 76
all 2935
imp 2936 76
+ 1847 201
= 2867 2938
imp 2939 76
all 2940
imp 2941 76
+ 2938 1
= 2943 5
imp 2944 76
all 2945
imp 2946 76
imp 2947 2882
imp 2942 2948
+ 206 221
spec 2899 2950 2901
spec 2949 2256 2951
= 2900 2950
= 2849 1
imp 2954 2882
spec 97 2900 701
spec 2955 2950 2956
= 1 2928
addS 206 99
law 2959
refl 2950
law 2961
subst 2958 2950 2900 2960 2962
mp 2953 2957 2963
mp 2937 2952 2964
+ 1450 1
= 2966 1450
imp 2967 76
all 2968
imp 2969 76
+ 1847 1
= 2971 1847
imp 2972 76
all 2973
imp 2974 76
= 1238 5
imp 2976 76
all 2977
imp 2978 76
+ 1847 5
= 2943 2980
imp 2981 76
all 2982
imp 2983 76
imp 2979 2984
imp 2975 2985
+ 2885 1
= 2987 2885
imp 2988 76
all 2989
imp 2990 76
+ 2885 17
+ 2992 1
+ 2885 5
= 2993 2994
imp 2995 76
all 2996
imp 2997 76
imp 95 2998
imp 2991 2999
all 3000
* 814 200
+ 3002 1
= 3003 99
imp 3004 76
all 3005
imp 3006 76
+ 3002 17
+ 3008 1
= 3009 122
imp 3010 76
all 3011
imp 3012 76
imp 95 3013
imp 3007 3014
all 3015
all 3016
spec 131 206 701
spec 3017 206 3018
spec 3001 221 3019
spec 2986 198 3020
spec 79 206 701
mp 2970 3021 3022
mp 205 3023 701
mp 2933 2965 3024
mp 2913 2927 3025
+ 497 1
= 3027 2676
imp 3028 76
all 3029
imp 3030 76
= 2905 497
imp 3032 76
all 3033
imp 3034 76
= 2919 2868
imp 3036 76
all 3037
imp 3038 76
+ 2868 1
= 3040 5
imp 3041 76
all 3042
imp 3043 76
imp 3044 2923
imp 3039 3045
+ 2885 584
+ 3047 1
= 3048 17
imp 3049 76
all 3050
imp 3051 76
= 3048 5
imp 3053 76
all 3054
imp 3055 76
imp 95 3056
imp 3052 3057
all 3058
spec 112 2256 701
spec 3059 209 3060
spec 3046 210 3061
* 201 146
+ 3063 1
= 3064 497
imp 3065 76
all 3066
imp 3067 76
= 2905 3063
imp 3069 76
all 3070
imp 3071 76
* 420 221
= 2919 3073
imp 3074 76
all 3075
imp 3076 76
+ 3073 1
= 3078 5
imp 3079 76
all 3080
imp 3081 76
imp 3082 2923
imp 3077 3083
spec 3059 2252 3060
spec 3084 209 3085
= 2256 2252
= 2904 1
imp 3088 2923
spec 97 2256 701
spec 3089 2252 3090
= 1 3063
mulS 198 5
law 3093
refl 2252
law 3095
subst 3092 2252 2256 3094 3096
mp 3087 3091 3097
mp 3072 3086 3098
= 3078 780
imp 3100 76
all 3101
imp 3102 76
imp 1675 3103
imp 1846 3104
= 2765 584
imp 3106 76
all 3107
imp 3108 76
* 584 17
+ 3110 1
= 3111 874
imp 3112 76
all 3113
imp 3114 76
imp 95 3115
imp 3109 3116
all 3117
+ 814 1
= 3119 99
imp 3120 76
all 3121
imp 3122 76
* 814 17
+ 3124 1
= 3125 135
imp 3126 76
all 3127
imp 3128 76
imp 95 3129
imp 3123 3130
all 3131
all 3132
spec 144 198 701
spec 3133 198 3134
spec 3118 6 3135
spec 3105 1 3136
mp 1841 3137 1880
mp 182 3138 701
mp 3068 3099 3139
mp 3035 3062 3140
= 210 210
spec 3029 17 701
mp 3142 3143 2791
intro 3144
mp 3031 3141 3145
mp 2909 3026 3146
mp 2864 2903 3147
= 210 207
= 2676 1
imp 3150 2878
spec 97 210 701
spec 3151 207 3152
= 1 2654
refl 207
law 3155
subst 3154 207 200 701 3156
subst 3150 200 207 3157 701
mp 3149 3153 3158
mp 2860 3148 3159
mp 2854 2855 3160
intro 3161
imp 174 76
spec 196 1 701
spec 195 5 3164
mp 3163 3165 701
mp 182 3162 3166
intro 3167
dne 3168
intro 3169
intro 3170
intro 3171
gen 3172
gen 3173
gen 3174
gen 3175
gen 3176
gen 3177
mp 220 2848 3178
intro 3179
imp 704 76
spec 185 1 701
spec 184 5 3182
imp 108 76
imp 3184 2663
spec 176 5 701
spec 3185 1 3186
mp 170 3187 701
mp 174 3183 3188
subst 704 1 5 701 744
mp 91 703 3190
mp 95 701 3191
intro 3192
mp 3181 3189 3193
intro 3194
gen 3195
gen 3196
mp 197 3180 3197
intro 3198
= 147 17
imp 3200 76
all 3201
imp 3202 76
spec 159 5 701
= 362 17
imp 3205 76
all 3206
imp 3207 76
imp 95 1675
imp 3208 3209
spec 1688 1 1689
spec 3210 5 3211
imp 699 76
imp 3213 1675
imp 108 3214
spec 185 5 701
spec 3215 1 3216
mp 95 3217 701
mp 178 3218 701
mp 182 3212 3219
mp 174 3220 701
mp 3203 3204 3221
intro 3222
dne 3223
intro 3224
intro 3225
gen 3226
gen 3227
mp 190 3199 3228
intro 3229
spec 168 1 701
mp 162 3231 701
= 199 99
imp 3233 76
all 3234
imp 3235 76
spec 3234 1 701
+ 198 5
= 3238 1
= 1 120
refl 122
law 3241
subst 3240 122 17 701 3242
subst 1358 17 122 3243 1360
= 3238 115
subst 705 5 163 701 725
+ 316 2642
+ 99 163
+ 114 6
= 1 3249
= 3249 1
+ 99 391
+ 316 5
+ 114 3253
= 3254 1
+ 316 100
+ 114 5
+ 316 3257
= 3258 391
= 115 2641
spec 15 99 701
spec 3260 1 3261
refl 3256
law 3263
subst 3259 100 2642 3262 3264
+ 114 391
+ 316 115
= 3266 3267
+ 200 8
+ 5 1103
= 3269 3270
all 3271
spec 34 99 701
spec 3272 316 3273
spec 3268 1 3274
subst 3255 3256 3247 3265 3275
= 3249 115
= 6 1
+ 1 316
spec 15 1 701
spec 14 316 3280
+ 5 316
= 1 3282
= 3282 1
+ 1 0
s 3285
+ 5 0
s 3287
= 3288 163
add0 1
law 3290
refl 3286
law 3292
subst 3289 3285 1 3291 3293
addS 1 0
law 3295
subst 3284 3286 163 3294 3296
refl 3279
law 3298
subst 3283 3279 163 3297 3299
subst 3278 3279 391 3281 3300
refl 3248
law 3302
subst 3277 163 391 3301 3303
subst 3251 3252 3247 3276 3304
subst 3250 3248 3247 3305 3303
+ 316 99
+ 3307 1
+ 316 114
+ 3309 5
= 3310 1
+ 3309 1
= 3312 3267
+ 3253 1
+ 316 8
= 3314 3315
all 3316
spec 23 316 701
spec 3317 99 3318
spec 3313 1 3319
subst 3311 3256 3247 3265 3320
= 3238 13
= 198 1
+ 99 316
spec 3260 316 3261
+ 114 316
= 1 3326
= 3326 1
+ 99 0
s 3329
+ 114 0
s 3331
= 3332 163
add0 99
law 3334
refl 3330
law 3336
subst 3333 3329 99 3335 3337
addS 99 0
law 3339
subst 3328 3330 221 3338 3340
refl 3324
law 3342
subst 3327 3324 221 3341 3343
subst 3323 3324 3307 3325 3344
refl 362
law 3346
subst 3322 221 3307 3345 3347
subst 3239 3308 3247 3321 3348
subst 3239 3247 3248 3306 3349
subst 3245 163 5 3246 3350
subst 3239 122 17 3244 3351
mp 3205 3237 3352
intro 3353
mp 3236 701 3354
intro 3355
gen 3356
mp 166 3232 3357
intro 3358
dne 3359
mp 3208 701 3360
intro 3361
= 99 100
subst 704 1 0 701 744
= 1 3329
+ 17 0
add0 17
law 3367
refl 3366
law 3369
subst 3365 3366 17 3368 3370
subst 3363 0 1 3364 3371
subst 2351 25 5 701 3372
mp 37 701 3373
intro 3374
dne 3375
mp 3208 701 3376
intro 3377
mp 162 3362 3378
intro 3379
dne 3380
mp 3208 701 3381
intro 3382
gen 3383
mp 94 701 3384
intro 3385
dne 3386
intro 3387
intro 3388
gen 3389
gen 3390
mp 186 3230 3391
intro 3392
imp 182 76
= 8 146
imp 3395 76
all 3396
imp 3397 76
imp 3394 3398
all 3399
imp 176 3400
all 3401
imp 84 76
= 8 0
imp 3404 76
all 3405
imp 3406 76
imp 3403 3407
all 3408
ind 176
mp 84 701 2320
intro 3411
dne 3412
intro 3413
gen 3414
mp 3409 3410 3415
= 25 221
imp 3417 76
all 3418
imp 3419 76
= 8 198
imp 3421 76
all 3422
imp 3423 76
spec 153 1 701
spec 152 17 3425
= 115 5
imp 3427 76
all 3428
imp 3429 76
imp 3430 76
= 8 114
imp 3432 76
all 3433
imp 3434 76
imp 3431 3435
spec 3436 1 701
= 199 6
imp 3438 76
all 3439
imp 3440 76
imp 3430 3441
spec 153 17 701
spec 3442 1 3443
mp 108 3444 701
subst 1685 163 5 3246 3445
mp 3208 701 3446
intro 3447
mp 3184 3437 3448
mp 2663 3426 3449
subst 3424 163 5 3246 3450
mp 3420 701 3451
intro 3452
gen 3453
mp 166 3232 3454
intro 3455
dne 3456
mp 3398 701 3457
intro 3458
= 8 221
imp 3460 76
all 3461
imp 3462 76
spec 84 6 701
subst 3463 0 1 3364 3464
mp 3398 701 3465
intro 3466
mp 162 3459 3467
intro 3468
dne 3469
intro 3470
gen 3471
intro 3472
gen 3473
mp 3402 3416 3474
mp 177 3393 3475
intro 3476
= 163 0
imp 3478 76
= 6 163
imp 3480 76
all 3481
imp 3482 76
imp 3479 3483
imp 168 3484
all 3485
= 0 0
imp 3487 76
= 0 163
imp 3489 76
all 3490
imp 3491 76
imp 3488 3492
ind 168
refl 0
law 3495
mp 3487 701 3496
intro 3497
dne 3498
intro 3499
mp 3493 3494 3500
= 163 163
spec 3481 1 701
refl 163
law 3504
mp 3502 3503 3505
intro 3506
intro 3507
intro 3508
gen 3509
mp 3486 3501 3510
mp 169 3477 3511
intro 3512
nz 1
law 3514
+ 5 163
= 3516 3287
+ 1 6
= 3518 3285
= 6 0
imp 3519 3520
+ 1 146
= 3522 13
= 146 5
imp 3523 3524
all 3525
spec 46 163 701
spec 3526 0 3527
spec 3521 5 3528
+ 17 6
= 3530 1
+ 146 5
= 3532 1
= 1 3366
add0 5
law 3535
refl 3287
law 3537
subst 3534 3287 5 3536 3538
subst 3533 5 3287 3539 701
+ 316 13
= 1 3532
+ 316 17
+ 3543 5
= 3544 1
+ 316 18
= 3546 391
= 25 42
spec 15 5 701
spec 3548 1 3549
refl 3315
law 3551
subst 3547 8 13 3550 3552
+ 3543 1
+ 316 25
= 3554 3555
spec 3317 5 3318
spec 3556 1 3557
subst 3545 3315 3541 3553 3558
= 3532 13
spec 3548 316 3549
+ 17 316
= 1 3562
= 3562 1
s 3366
= 3565 163
refl 3288
law 3567
subst 3566 3287 5 3536 3568
addS 5 0
law 3570
subst 3564 3288 6 3569 3571
refl 3282
law 3573
subst 3563 3282 6 3572 3574
subst 2196 3282 3253 3561 3575
refl 7
law 3577
subst 3560 6 3253 3576 3578
subst 3533 3314 3541 3559 3579
subst 3542 7 3541 3580 3578
+ 5 391
+ 17 3253
= 3583 1
+ 17 391
= 3585 3555
+ 99 8
+ 5 100
= 3587 3588
all 3589
spec 34 5 701
spec 3590 316 3591
spec 3586 1 3592
subst 3584 3315 3541 3553 3593
= 3530 25
refl 3516
law 3596
subst 3595 163 391 3301 3597
subst 3531 3582 3541 3594 3598
subst 3531 3541 7 3581 3599
subst 3531 7 3287 3540 3600
mp 3517 3529 3601
mp 3478 3515 3602
mp 76 701 3603
intro 3604
gen 3605
mp 157 701 3606
intro 3607
dne 3608
intro 3609
gen 3610
mp 160 3513 3611
intro 3612
= 362 146
imp 3614 76
all 3615
imp 3616 76
spec 3615 1 701
+ 221 5
= 3619 163
= 1 122
refl 25
law 3622
subst 3621 25 5 701 3623
subst 705 5 25 3624 725
= 3619 1
+ 316 42
s 25
s 122
= 1 3629
= 3629 1
+ 42 316
+ 5 99
+ 3633 316
= 3634 1
+ 1 3543
= 3582 3315
spec 34 1 701
spec 33 316 3638
spec 3637 17 3639
+ 1 3562
+ 5 3324
= 3642 8
= 100 2642
spec 15 17 701
spec 3644 316 3645
refl 3641
law 3647
subst 3643 3562 3543 3646 3648
+ 3633 1
= 3650 3588
spec 23 1 701
spec 22 17 3652
spec 3651 316 3653
subst 3635 3641 3636 3649 3654
subst 3635 3636 3627 3640 3655
s 42
= 1 3634
+ 42 0
s 3659
+ 3633 0
s 3661
= 3662 163
add0 42
law 3664
refl 3660
law 3666
subst 3663 3659 42 3665 3667
addS 42 0
law 3669
subst 3635 3660 3657 3668 3670
refl 3632
law 3672
subst 3658 3632 3657 3671 3673
= 3629 163
spec 3644 1 3645
refl 3628
law 3677
subst 3675 25 42 3676 3678
subst 3631 3657 3632 3674 3679
subst 3631 3632 3627 3656 3680
subst 3630 3628 3627 3681 3678
+ 3307 5
= 3683 1
+ 316 122
= 3685 391
refl 3555
law 3687
subst 3686 25 42 3676 3688
= 3308 3256
spec 3317 17 3318
spec 3690 1 3691
subst 3684 3555 3627 3689 3692
= 3619 13
= 221 1
= 1 3324
= 3324 1
= 3330 163
refl 3565
law 3699
subst 3698 3366 17 3368 3700
addS 17 0
law 3702
subst 3697 3565 146 3701 3703
refl 3562
law 3705
subst 3696 3562 146 3704 3706
subst 3695 3562 3543 3646 3707
refl 147
law 3709
subst 3694 146 3543 3708 3710
subst 3626 3554 3627 3693 3711
subst 3626 3627 3628 3682 3712
subst 3620 25 5 3625 3713
mp 148 3618 3714
intro 3715
mp 3617 701 3716
intro 3717
gen 3718
mp 94 701 3719
intro 3720
dne 3721
intro 3722
gen 3723
gen 3724
mp 154 3613 3725
intro 3726
* 200 99
+ 3728 1
= 3729 133
imp 3730 76
all 3731
imp 3732 76
* 338 114
+ 3734 1
= 3735 3728
imp 3736 76
all 3737
imp 3738 76
* 5 99
* 114 1
+ 3740 3741
+ 3728 3742
= 3743 133
spec 3737 3742 701
* 17 114
+ 3746 57
+ 3734 3747
= 3748 524
+ 200 5
+ 338 17
= 1 3751
refl 3750
law 3753
subst 3752 3750 114 701 3754
subst 2615 114 3750 3755 2617
* 3751 5
+ 3746 3757
+ 3734 3758
* 3751 1
= 3759 3760
= 1 3257
refl 100
law 3763
subst 3762 100 17 701 3764
subst 1358 17 100 3765 1360
= 3759 1
* 99 200
+ 3740 3768
+ 807 3769
+ 57 3770
* 3750 100
* 3751 3257
= 1 3773
= 3773 1
+ 5 200
* 3776 2642
+ 17 338
+ 5 114
* 3778 3779
= 3780 1
+ 57 3740
+ 807 3768
+ 3782 3783
* 5 17
+ 3785 3746
* 114 338
+ 339 3787
+ 3786 3788
= 3789 1
+ 3740 3783
+ 57 3791
+ 3746 3788
+ 3785 3793
+ 3785 1
= 3794 3795
+ 3746 1142
+ 3746 1
+ 339 3798
= 3797 3799
+ 3768 8
+ 3768 1
+ 5 3802
= 3801 3803
all 3804
spec 34 3740 701
spec 3805 807 3806
spec 3800 3768 3807
refl 3792
law 3809
subst 3796 3791 3770 3808 3810
+ 3786 1
+ 3785 3798
= 3812 3813
* 17 99
+ 3815 5
+ 3816 1
+ 3815 8
= 3817 3818
all 3819
spec 23 57 701
spec 3820 3740 3821
spec 3814 3783 3822
subst 3790 3792 3771 3811 3823
* 5 2642
* 200 2642
+ 3825 3826
* 17 3779
* 338 3779
+ 3828 3829
= 3830 1
+ 3782 3826
+ 3786 3829
= 3833 3812
= 3829 1
* 200 1
+ 3836 3728
* 338 5
+ 3838 3734
= 3839 1
+ 807 3728
+ 339 3734
= 3842 1142
* 338 1
= 3844 901
spec 59 200 701
spec 3845 99 3846
refl 3841
law 3848
subst 3843 3728 3768 3847 3849
+ 1 3734
= 3839 3851
spec 3845 1 3846
refl 3837
law 3854
subst 3852 3836 807 3853 3855
subst 3840 3841 3783 3850 3856
* 338 8
+ 3838 3844
= 3858 3859
* 425 8
* 425 5
* 425 1
+ 3862 3863
= 3861 3864
all 3865
spec 67 200 701
spec 3866 1 3867
spec 3860 99 3868
subst 3835 3837 3783 3857 3869
refl 3832
law 3871
subst 3834 3826 3783 3870 3872
+ 1 3829
= 3830 3874
= 3828 1
+ 52 3740
+ 62 3746
+ 1 3746
= 3878 3879
* 1 17
= 63 3881
spec 59 5 701
spec 3882 1 3883
refl 3877
law 3885
subst 3880 52 57 3884 3886
* 99 8
* 99 1
+ 135 3889
= 3888 3890
all 3891
spec 67 5 701
spec 3892 1 3893
spec 65 99 3894
subst 3876 3877 3782 3887 3895
refl 3827
law 3897
subst 3875 3825 3782 3896 3898
subst 3831 3832 3784 3873 3899
* 3778 1
+ 63 3844
= 3901 3902
* 122 1
+ 3889 52
= 3904 3905
all 3906
spec 73 5 701
spec 3907 200 3908
spec 3903 2642 3909
subst 3781 3827 3784 3900 3910
subst 3781 3784 3771 3824 3911
* 3776 100
* 3778 3257
= 3914 3901
refl 3913
law 3916
subst 3915 100 2642 3262 3917
* 1 3257
= 3773 3919
+ 1 338
= 1120 3921
spec 15 200 701
spec 3922 5 3923
refl 3772
law 3925
subst 3920 3750 3776 3924 3926
subst 3775 3913 3777 3918 3927
subst 3775 3777 3771 3912 3928
subst 3774 3772 3771 3929 3926
+ 807 3740
+ 57 3931
+ 3768 3932
+ 339 3746
+ 3785 3934
+ 3787 3935
= 3936 1
+ 3768 3931
+ 57 3938
+ 3787 3934
+ 3785 3940
= 3941 3795
= 3940 1
+ 3768 3740
+ 807 3944
+ 3787 3746
+ 339 3946
= 3947 1142
+ 3787 1
+ 1 3787
= 3949 3950
spec 15 3768 701
spec 3951 3740 3952
refl 3945
law 3954
subst 3948 3944 3769 3953 3955
+ 3787 1142
+ 339 3949
= 3957 3958
* 200 425
+ 3960 8
+ 3960 1
+ 5 3962
= 3961 3963
all 3964
spec 34 3768 701
spec 3965 807 3966
spec 3959 3740 3967
subst 3943 3945 3770 3956 3968
refl 3939
law 3970
subst 3942 3938 3770 3969 3971
+ 3787 3795
+ 3785 3949
= 3973 3974
spec 3965 57 3966
spec 3975 3931 3976
subst 3937 3939 3771 3972 3977
* 3750 1
+ 3740 3979
+ 3768 3980
+ 3787 3758
= 3982 3949
= 3758 1
+ 57 807
+ 3740 3985
+ 3785 339
+ 3746 3987
= 3988 1
+ 3740 807
+ 57 3990
+ 3746 339
+ 3785 3992
= 3993 3795
= 3798 3879
spec 15 3740 701
spec 3995 807 3996
refl 3991
law 3998
subst 3994 3990 3931 3997 3999
+ 3746 3795
= 4001 3813
spec 3805 57 3806
spec 4002 807 4003
subst 3989 3991 3932 4000 4004
= 3758 3798
= 3757 1
* 3776 1
* 3778 5
= 4009 1
+ 52 3836
+ 62 3838
= 4012 1
+ 57 3836
+ 3785 3838
= 4015 3795
refl 4014
law 4017
subst 4016 3836 807 3853 4018
+ 1 3838
= 4012 4020
refl 4011
law 4022
subst 4021 52 57 3884 4023
subst 4013 4014 3985 4019 4024
spec 3903 1 3909
subst 4010 4011 3985 4025 4026
= 3757 57
refl 3979
law 4029
subst 4028 3750 3776 3924 4030
subst 4007 4008 3985 4027 4031
refl 3980
law 4033
subst 4006 3979 3985 4032 4034
subst 3984 3986 3932 4005 4035
refl 3981
law 4037
subst 3983 3980 3932 4036 4038
+ 1 3758
= 3759 4040
+ 3728 3980
refl 4042
law 4043
subst 4041 3728 3768 3847 4044
subst 3767 3981 3933 4039 4045
subst 3767 3933 3771 3978 4046
subst 3767 3771 3772 3930 4047
subst 3761 100 17 3766 4048
subst 3749 3750 114 3756 4049
mp 3744 3745 4050
intro 4051
mp 3739 701 4052
intro 4053
gen 4054
mp 103 701 4055
intro 4056
dne 4057
mp 3733 701 4058
intro 4059
gen 4060
mp 118 701 4061
intro 4062
dne 4063
intro 4064
intro 4065
gen 4066
gen 4067
gen 4068
gen 4069
mp 145 3727 4070
intro 4071
+ 200 99
+ 4073 1
= 4074 120
imp 4075 76
all 4076
imp 4077 76
+ 338 114
+ 4079 1
= 4080 4073
imp 4081 76
all 4082
imp 4083 76
+ 4073 8
= 4085 120
spec 4082 8 701
+ 4079 18
= 4088 2642
+ 3751 1
= 4088 4090
= 4088 1
+ 99 200
+ 5 4093
+ 1 4094
+ 3750 100
+ 3751 3257
= 1 4097
= 4097 1
+ 3776 2642
+ 3778 3779
= 4101 1
+ 1 4093
+ 5 4103
spec 3590 1 3591
spec 32 4093 4105
+ 200 2642
+ 5 4107
+ 338 3779
+ 17 4109
= 4110 25
= 4109 1
+ 1 4073
+ 5 4079
= 4114 8
spec 3922 99 3923
refl 4113
law 4117
subst 4115 4073 4093 4116 4118
+ 338 8
+ 5 1120
= 4120 4121
+ 425 8
+ 5 1177
= 4123 4124
all 4125
spec 34 200 701
spec 4126 1 4127
spec 4122 99 4128
subst 4112 4113 4103 4119 4129
refl 4108
law 4131
subst 4111 4107 4103 4130 4132
+ 3778 1
+ 17 1120
= 4134 4135
+ 122 1
= 4137 3587
all 4138
spec 23 5 701
spec 4139 200 4140
spec 4136 2642 4141
subst 4102 4108 4104 4133 4142
subst 4102 4104 4095 4106 4143
+ 3776 100
+ 3778 3257
= 4146 4134
refl 4145
law 4148
subst 4147 100 2642 3262 4149
+ 1 3257
= 4097 4151
refl 4096
law 4153
subst 4152 3750 3776 3924 4154
subst 4099 4145 4100 4150 4155
subst 4099 4100 4095 4144 4156
subst 4098 4096 4095 4157 4154
+ 4093 13
+ 114 338
+ 5 17
+ 4160 4161
= 4162 1
+ 1 3776
+ 99 4164
+ 5 3778
+ 114 4166
= 4167 1
+ 99 3776
+ 1 4169
+ 114 3778
+ 5 4171
= 4172 8
+ 114 25
+ 17 115
= 4174 4175
spec 3272 5 3273
spec 4176 200 4177
refl 4170
law 4179
subst 4173 4169 4094 4178 4180
+ 114 8
+ 5 115
= 4182 4183
spec 3272 1 3273
spec 4184 3776 4185
subst 4168 4170 4095 4181 4186
+ 200 13
+ 99 4188
+ 338 4161
+ 114 4190
= 4191 115
= 4190 1
+ 1 3750
+ 5 3751
= 4195 8
refl 4194
law 4197
subst 4196 3750 3776 3924 4198
spec 4122 5 4128
subst 4193 4194 4164 4199 4200
refl 4189
law 4202
subst 4192 4188 4164 4201 4203
+ 4160 1
+ 114 1120
= 4205 4206
+ 3750 1
= 4208 3269
all 4209
spec 23 99 701
spec 4210 200 4211
spec 4207 13 4212
subst 4163 4189 4165 4204 4213
subst 4163 4165 4095 4187 4214
+ 4093 8
+ 4160 18
= 4217 4205
refl 4216
law 4219
subst 4218 8 13 3550 4220
+ 1 18
= 4088 4222
refl 4085
law 4224
subst 4223 4073 4093 4116 4225
subst 4092 4216 4159 4221 4226
subst 4092 4159 4095 4215 4227
subst 4092 4095 4096 4158 4228
subst 4091 100 17 3766 4229
subst 4089 3750 114 3756 4230
mp 4086 4087 4231
intro 4232
mp 4084 701 4233
intro 4234
gen 4235
mp 103 701 4236
intro 4237
dne 4238
mp 4078 701 4239
intro 4240
gen 4241
mp 118 701 4242
intro 4243
dne 4244
intro 4245
intro 4246
gen 4247
gen 4248
gen 4249
gen 4250
mp 132 4072 4251
intro 4252
= 115 17
imp 4254 76
all 4255
imp 4256 76
= 4182 17
spec 1194 8 701
+ 200 18
= 4260 1
= 4260 13
= 1 114
+ 200 17
= 1 4264
refl 3257
law 4266
subst 4265 3257 99 701 4267
refl 99
law 4269
subst 4263 99 3257 4268 4270
+ 1 3779
+ 3257 1
+ 4264 5
= 1 4274
= 4274 1
+ 3779 1
+ 17 200
+ 4278 5
= 4279 1
+ 5 2641
spec 32 114 4105
+ 17 3750
= 4283 25
= 1103 2646
spec 15 114 701
spec 4285 1 4286
refl 4183
law 4288
subst 4284 115 2641 4287 4289
+ 4278 1
+ 17 1103
= 4291 4292
spec 4139 114 4140
spec 4293 1 4294
subst 4280 4183 4281 4290 4295
subst 4280 4281 4272 4282 4296
= 4274 13
spec 4285 5 4286
refl 4273
law 4300
subst 4298 3257 3779 4299 4301
subst 4276 4277 4272 4297 4302
subst 4275 4273 4272 4303 4301
+ 114 13
+ 200 4161
= 4306 1
+ 5 4264
= 4308 8
refl 4151
law 4310
subst 4309 3257 3779 4299 4311
all 4122
spec 34 114 701
spec 4313 1 4314
spec 3271 5 4315
subst 4307 4151 4272 4312 4316
= 4260 1103
refl 4182
law 4319
subst 4318 8 13 3550 4320
subst 4261 4305 4272 4317 4321
subst 4261 4272 4273 4304 4322
subst 4262 3257 99 4271 4323
subst 4261 100 17 3766 4324
mp 4258 4259 4325
intro 4326
mp 1196 701 4327
intro 4328
gen 4329
mp 103 701 4330
intro 4331
dne 4332
mp 4257 701 4333
intro 4334
gen 4335
mp 103 701 4336
intro 4337
dne 4338
intro 4339
intro 4340
gen 4341
gen 4342
gen 4343
mp 113 4253 4344
intro 4345
= 3287 1
spec 93 0 701
= 3366 1
subst 4349 5 1 701 3536
mp 4347 4348 4350
intro 4351
intro 4352
gen 4353
gen 4354
mp 98 4346 4355
intro 4356
= 3279 163
spec 87 316 701
= 1 6
subst 4360 163 391 3301 3505
subst 3284 391 163 4361 3281
mp 4358 4359 4362
intro 4363
gen 4364
mp 90 4357 4365
intro 4366
spec 82 1 701
spec 3 1 701
mp 3 4368 4369
intro 4370
gen 4371
mp 85 4367 4372
intro 4373
= 3285 1
spec 77 0 701
mp 4375 4376 3291
intro 4377
gen 4378
mp 80 4374 4379
intro 4380
+ 99 17
* 4382 5
= 4383 1
* 1 18
* 5 4382
= 4386 1
+ 3881 57
+ 3740 3785
= 4389 1
+ 63 57
+ 135 3785
+ 135 1
= 4392 4393
spec 59 1 701
spec 58 5 4395
refl 4391
law 4397
subst 4394 57 52 4396 4398
+ 1 3785
= 4389 4400
spec 58 17 4395
refl 4388
law 4403
subst 4401 3881 63 4402 4404
subst 4390 4391 70 4399 4405
* 5 100
+ 3740 52
= 4407 4408
spec 67 1 701
spec 66 17 4410
spec 4409 5 4411
subst 4387 4388 70 4406 4412
* 4382 1
* 1 4382
= 4414 4415
spec 59 18 701
spec 4416 1 4417
subst 4384 4385 70 4413 4418
gen 4419
gen 4420
gen 4421
mp 74 4381 4422
intro 4423
* 17 3516
* 17 163
+ 62 4426
= 4425 4427
imp 65 4428
all 4429
* 5 3285
* 5 0
+ 52 4432
= 4431 4433
ind 65
* 17 3287
= 4436 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 4440 4441
* 17 0
= 1 4443
mul0 5
law 4445
refl 4432
law 4447
subst 4444 4432 0 4446 4448
refl 4439
law 4450
subst 4442 0 4432 4449 4451
= 1 4440
add0 52
law 4454
subst 4453 4439 52 4455 4451
subst 4438 4439 4433 4452 4456
= 4436 63
refl 4431
law 4459
subst 4458 3285 1 3291 4460
subst 4437 52 4433 4457 4461
mp 4434 4435 4462
* 99 3530
= 4464 1
* 17 9
s 18
* 99 4467
= 4468 1
+ 61 17
* 99 18
+ 4471 99
= 4472 1
+ 64 17
* 99 17
+ 4475 135
+ 4476 99
= 4477 1
+ 63 17
+ 62 4479
+ 135 99
+ 4475 4481
+ 4475 1
= 4482 4483
* 99 6
= 1 4485
mulS 17 1
law 4487
refl 4426
law 4489
subst 4486 4426 4479 4488 4490
refl 4480
law 4492
subst 4484 4479 4426 4491 4493
+ 4476 1
+ 4475 4393
= 4495 4496
* 114 99
+ 4498 5
+ 4499 1
+ 4498 8
= 4500 4501
all 4502
spec 23 62 701
spec 4503 63 4504
spec 4497 17 4505
subst 4478 4480 4427 4494 4506
= 4472 2642
refl 4470
law 4509
subst 4508 61 64 701 4510
subst 4473 4474 4427 4507 4511
mulS 17 8
law 4513
subst 4469 4470 4427 4512 4514
= 4464 3889
addS 5 1
law 4517
refl 4425
law 4519
subst 4516 3516 9 4518 4520
subst 4465 4466 4427 4515 4521
intro 4522
gen 4523
mp 4430 4463 4524
gen 4525
gen 4526
mp 68 4424 4527
intro 4528
* 5 163
= 4530 1960
imp 58 4531
all 4532
* 1 0
= 4534 48
ind 58
= 4432 1
* 0 5
= 1 4538
spec 49 1 701
refl 48
law 4541
subst 4539 48 0 4540 4542
mul0 1
law 4544
subst 4537 0 48 4543 4545
mp 4535 4536 4546
* 17 6
= 4548 1
+ 52 5
+ 62 17
= 4551 1
+ 57 5
* 6 17
= 1 4554
spec 55 1 701
spec 54 5 4556
refl 1960
law 4558
subst 4555 1960 4553 4557 4559
= 4551 42
refl 4550
law 4562
subst 4561 52 57 701 4563
subst 4552 4553 1960 4560 4564
mulS 5 1
law 4566
subst 4549 4550 1960 4565 4567
intro 4568
gen 4569
mp 4533 4547 4570
gen 4571
mp 60 4529 4572
intro 4573
* 6 163
+ 4530 163
= 4575 4576
imp 54 4577
all 4578
+ 4534 0
= 2120 4580
ind 54
= 2124 1
= 0 1
+ 4432 0
= 1 4585
add0 4534
law 4587
refl 4580
law 4589
subst 4586 4580 4534 4588 4590
= 1 4432
refl 4534
law 4593
subst 4592 4534 0 4545 4594
subst 4584 4534 4580 4591 4595
subst 4583 0 4580 4596 2128
mp 4581 4582 4597
* 146 6
= 4599 1
* 146 5
+ 4601 146
= 4602 1
+ 53 6
+ 62 5
+ 4605 146
= 4606 1
+ 53 5
s 4608
+ 4605 17
s 4610
= 4611 1
+ 4550 1
s 4613
+ 4551 5
s 4615
= 4616 1
+ 4550 163
+ 4551 6
= 4619 3518
= 1 4548
refl 4530
law 4622
subst 4621 4530 4550 4567 4623
refl 4618
law 4625
subst 4620 4550 4530 4624 4626
= 1 4619
addS 4550 1
law 4629
subst 4628 4618 4614 4630 4626
subst 4617 4618 4576 4627 4631
= 4611 163
+ 4605 1
+ 4441 5
= 4634 4635
+ 4475 5
+ 4637 1
+ 4483 5
= 4638 4639
all 4640
spec 29 52 701
spec 4641 1 4642
spec 4636 5 4643
refl 4609
law 4645
subst 4633 4608 4613 4644 4646
subst 4612 4614 4576 4632 4647
addS 53 5
law 4649
subst 4607 4609 4576 4648 4650
= 4602 3522
subst 4652 51 53 701 2271
subst 4603 4604 4576 4651 4653
mulS 6 1
law 4655
subst 4600 2269 4576 4654 4656
intro 4657
gen 4658
mp 4579 4598 4659
gen 4660
mp 56 4574 4661
intro 4662
* 0 163
= 4664 0
imp 49 4665
all 4666
* 0 0
= 4668 0
ind 49
mul0 0
law 4671
mp 4669 4670 4672
* 0 6
= 4674 1
+ 48 0
+ 4538 0
= 4677 1
add0 48
law 4679
subst 4678 48 0 701 4680
mulS 0 1
law 4682
subst 4675 4676 0 4681 4683
intro 4684
gen 4685
mp 4667 4673 4686
mp 50 4663 4687
intro 4688
= 100 25
imp 4690 2639
= 115 8
= 114 5
imp 4692 4693
all 4694
spec 40 17 701
spec 4695 5 4696
spec 4691 1 4697
= 122 1
= 3633 1
spec 14 5 3280
subst 4700 13 8 4701 701
subst 4699 42 8 4702 3676
mp 36 4698 4703
intro 4704
gen 4705
gen 4706
gen 4707
mp 47 4689 4708
intro 4709
+ 17 163
= 4711 3516
imp 4712 37
imp 38 4713
all 4714
= 3287 3285
imp 4716 91
ind 38
subst 4349 3285 1 3291 701
subst 699 3287 1 4719 3539
intro 4720
mp 4717 4718 4721
= 3628 9
inj 25 8
law 4724
+ 99 6
= 4726 1
subst 4727 3516 9 4518 701
= 1 4726
addS 17 1
law 4730
refl 4711
law 4732
subst 4729 4711 3628 4731 4733
subst 3631 4711 9 4728 4734
mp 4723 4725 4735
mp 36 701 4736
intro 4737
intro 4738
gen 4739
mp 4715 4722 4740
gen 4741
gen 4742
mp 41 4710 4743
intro 4744
+ 99 18
= 4746 1
+ 4382 5
= 4748 1
+ 4161 1
+ 17 99
+ 4751 1
+ 17 100
= 4752 4753
spec 4139 17 4140
spec 4754 1 4755
= 4748 13
spec 3644 5 3645
refl 19
law 4759
subst 4757 18 4161 4758 4760
subst 4749 4750 31 4756 4761
= 1 4748
+ 4382 1
+ 99 25
= 4764 4765
= 4273 4182
all 4767
spec 23 17 701
spec 4768 5 4769
spec 4766 1 4770
subst 4763 19 20 4771 4760
subst 4747 19 31 4762 4772
gen 4773
gen 4774
gen 4775
mp 35 4745 4776
intro 4777
+ 17 13
+ 122 17
= 1 4780
spec 4768 1 4769
spec 4138 5 4782
refl 26
law 4784
subst 4781 26 4779 4783 4785
= 4746 100
refl 20
law 4788
subst 4787 8 13 3550 4789
subst 4747 4779 26 4786 4790
subst 4749 20 26 4791 4771
gen 4792
gen 4793
gen 4794
mp 30 4778 4795
intro 4796
+ 18 163
+ 17 3516
= 4798 4799
imp 21 4800
all 4801
+ 8 0
+ 5 3285
= 4803 4804
ind 21
+ 18 0
= 4807 1
= 18 25
= 1 3287
refl 3285
law 4811
subst 4810 3285 1 3291 4812
refl 8
law 4814
subst 4809 1 3285 4813 4815
add0 8
law 4817
subst 4808 8 4804 4816 4818
mp 4805 4806 4819
+ 4382 6
= 4821 1
s 19
s 4748
= 4824 1
s 20
s 4746
= 4827 1
+ 17 9
+ 99 4467
= 4830 100
= 1 3530
subst 4832 3516 9 4518 3597
refl 4829
law 4834
subst 4831 9 3516 4833 4835
= 1 4830
addS 17 8
law 4838
subst 4837 4829 4826 4839 4835
subst 4828 4829 4799 4836 4840
= 4824 163
refl 4823
law 4843
subst 4842 19 20 701 4844
subst 4825 4826 4799 4841 4845
addS 18 1
law 4847
subst 4822 4823 4799 4846 4848
intro 4849
gen 4850
mp 4802 4820 4851
gen 4852
gen 4853
mp 24 4797 4854
intro 4855
+ 163 5
= 3516 4857
imp 14 4858
all 4859
= 3285 2
ind 14
+ 0 5
= 1 4863
refl 2
law 4865
subst 4864 2 1 4369 4866
subst 4347 1 2 4867 3291
mp 4861 4862 4868
= 4467 1
s 13
+ 6 17
= 1 4872
spec 11 1 701
spec 10 5 4874
refl 4857
law 4876
subst 4873 4857 4871 4875 4877
= 4467 163
refl 9
law 4880
subst 4879 8 13 701 4881
subst 4870 4871 4857 4878 4882
subst 3531 9 4857 4883 4518
intro 4884
gen 4885
mp 4860 4869 4886
gen 4887
mp 16 4856 4888
intro 4889
+ 6 163
s 3516
= 4891 4892
imp 10 4893
all 4894
+ 163 0
= 4896 3286
ind 10
+ 6 0
= 4899 1
subst 3480 1 3285 4813 3505
add0 163
law 4902
subst 4900 163 3286 4901 4903
mp 4897 4898 4904
+ 146 6
= 4906 1
s 7
s 3532
= 4909 1
s 9
s 4467
= 4912 163
refl 4911
law 4914
subst 4913 9 3516 4833 4915
= 4909 163
refl 4908
law 4918
subst 4917 7 9 701 4919
subst 4910 4911 4892 4916 4920
addS 6 1
law 4922
subst 4907 4908 4892 4921 4923
intro 4924
gen 4925
mp 4895 4905 4926
gen 4927
mp 12 4890 4928
intro 4929
+ 0 163
= 4931 163
imp 3 4932
all 4933
+ 0 0
= 4935 0
ind 3
add0 0
law 4938
mp 4936 4937 4939
+ 0 6
= 4941 1
s 2
s 4863
= 4944 163
refl 4943
law 4946
subst 4945 2 1 701 4947
addS 0 1
law 4949
subst 4942 4943 163 4948 4950
intro 4951
gen 4952
mp 4934 4940 4953
mp 4 4930 4954"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
