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
v n8
* 103 25
= 24 104
imp 105 9
all 106
imp 107 9
v n9
* 5 109
s 110
+ 111 3
= 112 55
imp 113 9
all 114
imp 115 9
+ 60 110
= 39 117
imp 118 9
all 119
imp 120 9
imp 121 9
imp 116 122
imp 123 9
imp 48 124
imp 108 125
all 126
all 127
* 25 39
s 129
* 130 5
s 131
= 74 132
imp 133 9
all 134
imp 135 9
* 3 132
+ 137 32
= 13 138
imp 139 9
all 140
imp 141 9
imp 142 9
imp 136 143
imp 144 9
imp 145 9
imp 128 146
imp 147 9
imp 148 9
imp 22 149
imp 150 9
imp 151 9
all 152
imp 153 9
imp 154 9
all 155
imp 156 9
imp 102 157
all 158
all 159
imp 102 160
all 161
all 162
all 163"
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
* 5 225
s 415
+ 416 1
= 417 368
imp 418 89
all 419
imp 420 89
+ 373 415
= 127 422
imp 423 89
all 424
imp 425 89
imp 426 89
imp 421 427
imp 428 89
imp 292 429
imp 361 430
all 431
all 432
imp 357 89
imp 433 434
imp 435 89
imp 436 89
imp 357 437
imp 438 89
imp 439 89
all 440
imp 441 89
imp 442 89
all 443
imp 444 89
all 445
+ 51 1
= 447 6
imp 448 89
all 449
imp 450 89
all 451
= 264 17
imp 453 89
all 454
imp 455 89
imp 456 89
imp 263 457
imp 458 89
imp 459 89
all 460
imp 461 89
all 462
all 463
imp 301 292
all 465
all 466
all 467
all 468
imp 292 89
all 470
imp 471 89
all 472
all 473
all 474
s 362
= 169 476
imp 477 89
all 478
imp 479 89
v n7
* 5 481
s 482
+ 483 1
= 484 368
imp 485 89
all 486
imp 487 89
+ 373 482
= 127 489
imp 490 89
all 491
imp 492 89
imp 493 89
imp 488 494
imp 495 89
imp 292 496
imp 480 497
all 498
all 499
s 223
* 501 5
s 502
= 386 503
imp 504 89
all 505
imp 506 89
* 1 503
+ 508 112
= 17 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 507 514
imp 515 89
imp 516 89
imp 500 517
imp 518 89
imp 519 89
imp 357 520
imp 521 89
imp 522 89
all 523
imp 524 89
imp 525 89
all 526
imp 527 89
= 169 481
imp 529 89
all 530
imp 531 89
v n8
* 5 533
s 534
+ 535 1
= 536 368
imp 537 89
all 538
imp 539 89
+ 373 534
= 127 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 540 546
imp 547 89
imp 292 548
imp 532 549
all 550
all 551
* 226 5
s 553
= 386 554
imp 555 89
all 556
imp 557 89
* 1 554
+ 559 112
= 17 560
imp 561 89
all 562
imp 563 89
imp 564 89
imp 558 565
imp 566 89
imp 567 89
imp 552 568
imp 569 89
imp 570 89
imp 357 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
* 1 112
= 5 580
imp 581 89
imp 579 582
imp 583 89
imp 584 89
all 585
imp 586 89
imp 528 587
all 588
all 589
all 590
= 447 17
imp 592 89
all 593
imp 594 89
= 447 5
imp 596 89
all 597
imp 598 89
= 447 69
imp 600 89
all 601
imp 602 89
imp 599 603
imp 595 604
all 605
all 606
* 112 1
= 608 17
imp 609 89
all 610
imp 611 89
= 608 69
imp 613 89
all 614
imp 615 89
imp 612 616
all 617
all 618
all 619
imp 173 108
all 621
all 622
= 25 69
imp 624 89
all 625
imp 626 89
imp 599 627
all 628
all 629
= 8 112
imp 631 89
all 632
imp 633 89
= 59 17
imp 635 89
all 636
imp 637 89
imp 634 638
imp 599 639
all 640
imp 121 89
imp 641 642
imp 643 89
imp 644 89
imp 599 645
imp 646 89
imp 647 89
all 648
imp 649 89
all 650
all 651
imp 599 197
all 653
* 5 5
* 5 655
s 656
= 58 657
imp 658 89
all 659
imp 660 89
imp 599 661
all 662
* 112 17
* 664 59
* 148 70
= 665 666
all 667
all 668
all 669
all 670
= 447 127
imp 672 89
all 673
imp 674 89
= 8 127
imp 676 89
all 677
imp 678 89
= 59 225
imp 680 89
all 681
imp 682 89
imp 679 683
imp 599 684
all 685
= 25 112
imp 687 89
all 688
imp 689 89
* 168 225
s 691
* 692 5
* 246 225
s 694
* 695 1
s 696
= 693 697
imp 698 89
all 699
imp 700 89
imp 701 89
all 702
imp 703 89
imp 219 704
imp 690 705
imp 686 706
imp 675 707
all 708
all 709
all 710
all 711
s 70
* 5 713
+ 714 1
* 17 715
s 716
s 69
* 718 713
= 717 719
all 720
all 721
all 722
= 59 112
imp 724 89
all 725
imp 726 89
imp 204 727
imp 599 728
all 729
= 7 112
imp 731 89
all 732
imp 733 89
* 6 127
s 735
* 736 1
* 308 17
s 738
= 737 739
imp 740 89
all 741
imp 742 89
imp 734 743
all 744
imp 745 89
all 746
imp 747 89
imp 730 748
imp 595 749
all 750
all 751
s 251
+ 664 5
* 753 754
+ 17 755
* 1 754
+ 757 17
* 758 246
+ 759 5
= 756 760
all 761
all 762
all 763
all 764
* 308 1
= 766 5
imp 767 89
all 768
imp 769 89
+ 225 5
= 771 314
imp 772 89
all 773
imp 774 89
imp 775 89
imp 312 776
imp 777 89
imp 770 778
imp 321 779
all 780
all 781
all 782
all 783
all 784
= 447 112
imp 786 89
all 787
imp 788 89
= 59 127
imp 790 89
all 791
imp 792 89
imp 634 793
imp 599 794
all 795
= 5 314
imp 797 89
all 798
imp 799 89
imp 800 89
imp 312 801
imp 802 89
= 169 225
imp 804 89
all 805
imp 806 89
* 168 362
s 808
= 7 809
imp 810 89
all 811
imp 812 89
* 1 809
+ 814 5
= 481 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 813 820
imp 821 89
= 112 815
imp 823 89
all 824
imp 825 89
imp 826 89
imp 813 827
imp 828 89
imp 822 829
imp 807 830
all 831
all 832
imp 833 89
imp 803 834
imp 835 89
imp 836 89
all 837
imp 838 89
imp 634 839
imp 796 840
imp 789 841
all 842
all 843
all 844
all 845
imp 292 679
all 847
all 848
all 849
all 850
= 128 5
imp 852 89
all 853
imp 854 89
* 168 127
s 856
= 7 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 5
= 112 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 822 870
imp 807 871
all 872
all 873
imp 874 89
all 875
imp 876 89
imp 855 877
imp 641 878
imp 599 879
all 880
all 881
all 882
all 883
s 231
= 386 885
imp 886 89
all 887
imp 888 89
* 1 885
+ 890 112
= 17 891
imp 892 89
all 893
imp 894 89
imp 895 89
imp 889 896
imp 897 89
= 169 362
imp 899 89
all 900
imp 901 89
* 168 481
s 903
= 7 904
imp 905 89
all 906
imp 907 89
* 1 904
+ 909 5
= 533 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 908 915
imp 916 89
imp 917 292
imp 902 918
all 919
all 920
imp 921 89
imp 898 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
all 930
all 931
all 932
all 933
* 168 533
s 935
= 7 936
imp 937 89
all 938
imp 939 89
v n9
* 1 936
+ 942 5
= 941 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 940 948
imp 949 89
imp 950 822
imp 807 951
all 952
all 953
= 169 112
imp 955 89
all 956
imp 957 89
= 225 863
imp 959 89
all 960
imp 961 89
imp 962 89
imp 861 963
imp 964 89
imp 965 822
imp 958 966
imp 954 967
all 968
all 969
all 970
all 971
all 972
all 973
all 974
imp 902 497
all 976
all 977
imp 898 89
imp 978 979
imp 980 89
imp 981 89
imp 357 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
* 112 225
s 991
+ 992 1
= 993 503
imp 994 89
all 995
imp 996 89
+ 508 991
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
imp 1005 89
imp 500 1006
imp 1007 89
imp 1008 89
imp 357 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 990 1017
all 1018
all 1019
all 1020
* 5 941
s 1022
+ 1023 1
= 1024 368
imp 1025 89
all 1026
imp 1027 89
+ 373 1022
= 127 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1028 1034
imp 1035 89
imp 292 1036
imp 902 1037
all 1038
all 1039
imp 1040 979
imp 1041 89
imp 1042 89
imp 357 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
+ 533 362
= 169 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 1037
all 1057
all 1058
* 225 112
s 1060
+ 1061 1
+ 362 127
s 1063
* 1064 5
s 1065
= 1062 1066
imp 1067 89
all 1068
imp 1069 89
* 1 1066
+ 1071 1060
= 17 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1070 1077
imp 1078 89
imp 1079 89
imp 1059 1080
imp 1081 89
imp 1082 89
imp 357 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1051 1091
all 1092
all 1093
imp 990 1094
all 1095
all 1096
all 1097
* 533 362
= 169 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 1037
all 1104
all 1105
* 362 127
s 1107
* 1108 5
s 1109
= 386 1110
imp 1111 89
all 1112
imp 1113 89
* 1 1110
+ 1115 112
= 17 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1114 1121
imp 1122 89
imp 1123 89
imp 1106 1124
imp 1125 89
imp 1126 89
imp 357 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 990 1135
all 1136
* 533 476
= 169 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 1037
all 1143
all 1144
* 362 223
s 1146
* 1147 5
s 1148
= 386 1149
imp 1150 89
all 1151
imp 1152 89
* 1 1149
+ 1154 112
= 17 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1153 1160
imp 1161 89
imp 1162 89
imp 1145 1163
imp 1164 89
imp 1165 89
imp 357 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 528 1174
all 1175
imp 1137 1176
all 1177
* 481 0
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 549
all 1184
all 1185
* 225 0
s 1187
* 1188 5
s 1189
= 386 1190
imp 1191 89
all 1192
imp 1193 89
* 1 1190
+ 1195 112
= 17 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1194 1201
imp 1202 89
imp 1203 89
imp 1186 1204
imp 1205 89
imp 1206 89
imp 357 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 410 1215
all 1216
ind 1137
* 533 0
= 169 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 1037
all 1224
all 1225
* 362 0
s 1227
* 1228 5
s 1229
= 386 1230
imp 1231 89
all 1232
imp 1233 89
* 1 1230
+ 1235 112
= 17 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1234 1241
imp 1242 89
imp 1243 89
imp 1226 1244
imp 1245 89
imp 1246 89
imp 357 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
= 1 5
imp 361 497
all 1257
all 1258
imp 1259 399
imp 1260 89
imp 1261 89
imp 357 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 411
hyp
spec 413 5 1272
spec 1271 1 1273
mp 410 1274 1272
refl 1
law 1276
subst 1256 1 51 1275 1277
imp 807 1037
all 1279
all 1280
* 246 5
s 1282
= 342 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 51
= 17 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1281 1297
imp 1298 89
imp 1299 89
imp 357 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
* 17 0
* 112 0
= 1 1310
mul0 17
law 1312
refl 1309
law 1314
subst 1311 1309 0 1313 1315
spec 445 112 1272
subst 1308 0 1309 1316 1317
subst 1255 51 1 1278 1318
intro 1319
gen 1320
mp 1217 1218 1321
s 481
= 169 1323
imp 1324 89
all 1325
imp 1326 89
imp 1327 549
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
= 169 533
imp 1359 89
all 1360
imp 1361 89
imp 1362 1037
all 1363
all 1364
* 476 5
s 1366
= 386 1367
imp 1368 89
all 1369
imp 1370 89
* 1 1367
+ 1372 112
= 17 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1371 1378
imp 1379 89
imp 1380 89
imp 1365 1381
imp 1382 89
imp 1383 89
imp 357 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
* 1 127
= 5 1393
imp 1394 89
imp 1392 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1358 1400
imp 480 1037
all 1402
all 1403
imp 1404 517
imp 1405 89
imp 1406 89
imp 357 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
v n10
* 5 1416
s 1417
+ 1418 1
= 1419 368
imp 1420 89
all 1421
imp 1422 89
+ 373 1417
= 127 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
imp 1423 1429
imp 1430 89
imp 292 1431
imp 532 1432
all 1433
all 1434
imp 1435 568
imp 1436 89
imp 1437 89
imp 357 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
* 1 225
= 5 1447
imp 1448 89
imp 1446 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1415 1454
all 1455
spec 590 17 1272
spec 1456 5 1457
spec 1401 1 1458
mp 528 1459 1272
* 941 1323
= 169 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 1432
all 1466
all 1467
* 481 226
s 1469
* 1470 5
s 1471
= 224 1472
imp 1473 89
all 1474
imp 1475 89
* 1 1472
+ 1477 127
= 17 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 1476 1483
imp 1484 89
imp 1485 89
imp 1468 1486
imp 1487 89
imp 1488 89
imp 357 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
s 533
* 1416 1498
= 169 1499
imp 1500 89
all 1501
imp 1502 89
v n11
* 5 1504
s 1505
+ 1506 1
= 1507 368
imp 1508 89
all 1509
imp 1510 89
+ 373 1505
= 127 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 292 1519
imp 1503 1520
all 1521
all 1522
s 1138
* 1524 5
s 1525
= 386 1526
imp 1527 89
all 1528
imp 1529 89
* 1 1526
+ 1531 112
= 17 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1530 1537
imp 1538 89
imp 1539 89
imp 1523 1540
imp 1541 89
imp 1542 89
imp 357 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
= 1 17
refl 5
law 1553
subst 1552 5 580 1272 1554
imp 807 1520
all 1556
all 1557
* 127 481
s 1559
+ 1560 1
= 1561 1283
imp 1562 89
all 1563
imp 1564 89
+ 1288 1559
= 17 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1565 1571
imp 1572 89
imp 1573 89
imp 1558 1574
imp 1575 89
imp 1576 89
imp 357 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
+ 146 127
* 127 168
+ 1060 225
= 1588 1
* 17 127
+ 1590 127
* 225 246
= 1 1592
= 1592 1
+ 51 17
* 127 1595
+ 51 112
* 225 1597
= 1598 1
+ 127 1590
+ 225 1
+ 1 225
= 1601 1602
spec 15 127 1272
spec 1603 1590 1604
* 127 51
+ 1606 146
* 225 51
+ 1608 1060
= 1609 1
+ 127 146
+ 225 1060
= 1612 1601
* 225 1
= 1614 1447
spec 66 127 1272
spec 1615 17 1616
refl 1611
law 1618
subst 1613 146 1590 1617 1619
+ 1 1060
= 1609 1621
spec 53 127 1272
refl 1607
law 1624
subst 1622 1606 127 1623 1625
subst 1610 1611 1600 1620 1626
* 225 447
+ 1608 1614
= 1628 1629
* 362 8
* 362 5
* 362 1
+ 1632 1633
= 1631 1634
all 1635
spec 74 127 1272
spec 1636 51 1637
spec 1630 17 1638
subst 1599 1607 1600 1627 1639
subst 1599 1600 1591 1605 1640
= 1592 1614
= 246 1
+ 17 51
+ 1 112
= 113 1645
spec 15 17 1272
spec 1646 51 1647
+ 112 51
= 1 1649
= 1649 1
+ 17 0
s 1652
+ 112 0
s 1654
= 1655 193
add0 17
law 1657
refl 1653
law 1659
subst 1656 1652 17 1658 1660
addS 17 0
law 1662
subst 1651 1653 168 1661 1663
refl 1644
law 1665
subst 1650 1644 168 1664 1666
subst 1643 1644 1595 1648 1667
refl 1587
law 1669
subst 1642 168 1595 1668 1670
subst 1594 1596 1591 1641 1671
subst 1593 1587 1591 1672 1670
= 1588 1602
refl 1586
law 1675
subst 1674 146 1590 1617 1676
subst 1589 1591 1587 1673 1677
= 169 941
imp 1679 89
all 1680
imp 1681 89
imp 1682 1432
all 1683
all 1684
+ 476 1
* 1323 5
s 1687
= 1686 1688
imp 1689 89
all 1690
imp 1691 89
* 1 1688
+ 1693 362
= 17 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1692 1699
imp 1700 89
imp 1701 89
imp 1685 1702
imp 1703 89
imp 1704 89
imp 357 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
= 169 1416
imp 1714 89
all 1715
imp 1716 89
imp 1717 1520
all 1718
all 1719
* 1498 5
s 1721
= 386 1722
imp 1723 89
all 1724
imp 1725 89
* 1 1722
+ 1727 112
= 17 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1726 1733
imp 1734 89
imp 1735 89
imp 1720 1736
imp 1737 89
imp 1738 89
imp 357 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
* 1416 533
+ 1748 1416
= 169 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 1520
all 1754
all 1755
* 127 112
s 1757
+ 1758 1
+ 1099 533
s 1760
* 1761 5
s 1762
= 1759 1763
imp 1764 89
all 1765
imp 1766 89
* 1 1763
+ 1768 1757
= 17 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 1767 1774
imp 1775 89
imp 1776 89
imp 1756 1777
imp 1778 89
imp 1779 89
imp 357 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1747 1788
v n12
* 5 1790
s 1791
+ 1792 1
= 1793 368
imp 1794 89
all 1795
imp 1796 89
+ 373 1791
= 127 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1797 1803
imp 1804 89
imp 292 1805
imp 902 1806
all 1807
all 1808
imp 1809 979
imp 1810 89
imp 1811 89
imp 357 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
* 1504 941
+ 1821 362
= 169 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 1806
all 1827
all 1828
* 941 481
+ 1830 127
s 1831
* 1832 5
s 1833
= 1062 1834
imp 1835 89
all 1836
imp 1837 89
* 1 1834
+ 1839 1060
= 17 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1838 1845
imp 1846 89
imp 1847 89
imp 1829 1848
imp 1849 89
imp 1850 89
imp 357 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1820 1859
all 1860
= 169 1830
imp 1862 89
all 1863
imp 1864 89
imp 1865 1432
all 1866
all 1867
* 481 225
s 1869
* 1870 5
s 1871
= 386 1872
imp 1873 89
all 1874
imp 1875 89
* 1 1872
+ 1877 112
= 17 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1876 1883
imp 1884 89
imp 1885 89
imp 1868 1886
imp 1887 89
imp 1888 89
imp 357 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
= 169 1748
imp 1898 89
all 1899
imp 1900 89
imp 1901 1520
all 1902
all 1903
s 1099
* 1905 5
s 1906
= 386 1907
imp 1908 89
all 1909
imp 1910 89
* 1 1907
+ 1912 112
= 17 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1911 1918
imp 1919 89
imp 1920 89
imp 1904 1921
imp 1922 89
imp 1923 89
imp 357 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
v n13
* 5 1933
s 1934
+ 1935 1
= 1936 368
imp 1937 89
all 1938
imp 1939 89
+ 373 1934
= 127 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1940 1946
imp 1947 89
imp 292 1948
imp 902 1949
all 1950
all 1951
imp 1952 979
imp 1953 89
imp 1954 89
imp 357 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
* 1790 1416
+ 1964 362
= 169 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 1949
all 1970
all 1971
+ 1748 127
s 1973
* 1974 5
s 1975
= 1062 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 1060
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 1989 89
imp 1972 1990
imp 1991 89
imp 1992 89
imp 357 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 1963 2001
all 2002
all 2003
imp 1932 2004
v n14
* 5 2006
s 2007
+ 2008 1
= 2009 368
imp 2010 89
all 2011
imp 2012 89
+ 373 2007
= 127 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2013 2019
imp 2020 89
imp 292 2021
imp 902 2022
all 2023
all 2024
imp 2025 979
imp 2026 89
imp 2027 89
imp 357 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 1056 2022
all 2037
all 2038
imp 2039 1080
imp 2040 89
imp 2041 89
imp 357 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2036 2050
all 2051
all 2052
imp 1820 2053
all 2054
spec 1097 225 1272
spec 2055 146 2056
spec 2005 1 2057
imp 1392 1932
spec 2059 1 1272
mp 579 2060 1272
mp 1897 2058 2061
spec 1861 127 2062
spec 1789 112 2063
mp 1713 2064 1272
subst 1585 1586 1587 1678 2065
subst 1551 580 5 1555 2066
intro 2067
mp 581 1272 1272
intro 2069
intro 2070
mp 583 1272 2071
intro 2072
dne 2073
mp 581 2068 2074
intro 2075
mp 579 1272 1272
intro 2077
intro 2078
mp 583 1272 2079
intro 2080
dne 2081
mp 579 2076 2082
intro 2083
mp 584 2084 1272
mp 1497 1272 2085
intro 2086
gen 2087
mp 586 1460 2088
intro 2089
dne 2090
intro 2091
gen 2092
intro 2093
gen 2094
mp 1178 1322 2095
intro 2096
gen 2097
gen 2098
gen 2099
intro 2100
+ 533 476
= 169 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 1037
all 2107
all 2108
+ 362 223
s 2110
* 2111 5
s 2112
= 1062 2113
imp 2114 89
all 2115
imp 2116 89
* 1 2113
+ 2118 1060
= 17 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2117 2124
imp 2125 89
imp 2126 89
imp 2109 2127
imp 2128 89
imp 2129 89
imp 357 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 1415 2138
all 2139
imp 1093 2140
all 2141
imp 361 549
all 2143
all 2144
imp 2145 399
imp 2146 89
imp 2147 89
imp 357 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
+ 481 0
= 169 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 549
all 2162
all 2163
+ 225 0
s 2165
* 2166 5
s 2167
= 1759 2168
imp 2169 89
all 2170
imp 2171 89
* 1 2168
+ 2173 1757
= 17 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2172 2179
imp 2180 89
imp 2181 89
imp 2164 2182
imp 2183 89
imp 2184 89
imp 357 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2156 2193
all 2194
ind 1093
+ 533 0
= 169 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 1037
all 2202
all 2203
+ 362 0
s 2205
* 2206 5
s 2207
= 386 2208
imp 2209 89
all 2210
imp 2211 89
* 1 2208
+ 2213 112
= 17 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2212 2219
imp 2220 89
imp 2221 89
imp 2204 2222
imp 2223 89
imp 2224 89
imp 357 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
= 1 69
= 70 17
imp 361 1037
all 2236
all 2237
imp 2238 399
imp 2239 89
imp 2240 89
imp 357 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 411
spec 413 112 1272
spec 2250 1 2251
mp 2156 2252 1272
subst 1256 1 51 2253 1277
spec 53 5 1272
subst 2235 51 1 2254 2255
refl 59
law 2257
subst 2234 59 5 2256 2258
+ 226 1
= 2260 1283
imp 2261 89
all 2262
imp 2263 89
+ 1288 225
= 17 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2264 2270
imp 2271 89
imp 2272 89
imp 1281 2273
imp 2274 89
imp 2275 89
imp 357 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
= 1 1654
refl 1652
law 2286
subst 2285 1652 17 1658 2287
subst 2284 17 1652 2288 1272
subst 2233 5 59 2259 2289
intro 2290
gen 2291
mp 2195 2196 2292
imp 1327 1432
all 2294
all 2295
imp 2296 1347
imp 2297 89
imp 2298 89
imp 357 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 1362 1520
all 2308
all 2309
imp 2310 1381
imp 2311 89
imp 2312 89
imp 357 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
* 1 362
= 5 2322
imp 2323 89
imp 2321 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2307 2329
imp 480 1520
all 2331
all 2332
imp 2333 517
imp 2334 89
imp 2335 89
imp 357 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 532 1806
all 2345
all 2346
imp 2347 568
imp 2348 89
imp 2349 89
imp 357 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
* 1 481
= 5 2359
imp 2360 89
imp 2358 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2344 2366
all 2367
spec 590 127 1272
spec 2368 5 2369
spec 2330 1 2370
mp 1415 2371 1272
+ 941 1323
= 169 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 1432
all 2378
all 2379
+ 1108 1
+ 481 226
s 2382
* 2383 5
s 2384
= 2381 2385
imp 2386 89
all 2387
imp 2388 89
* 1 2385
+ 2390 1107
= 17 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2389 2396
imp 2397 89
imp 2398 89
imp 2380 2399
imp 2400 89
imp 2401 89
imp 357 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
+ 1416 1498
= 169 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 1520
all 2416
all 2417
s 2102
* 2419 5
s 2420
= 386 2421
imp 2422 89
all 2423
imp 2424 89
* 1 2421
+ 2426 112
= 17 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
imp 2425 2432
imp 2433 89
imp 2434 89
imp 2418 2435
imp 2436 89
imp 2437 89
imp 357 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
* 608 225
* 127 5
* 2448 362
= 2449 1
* 112 1447
* 127 363
* 127 1
= 2452 2453
subst 1552 5 1447 1272 1554
refl 2451
law 2456
subst 2454 1447 5 2455 2457
* 1 991
= 1 2452
= 2452 1
* 580 225
* 5 127
* 2463 1
* 5 2453
= 2464 2465
spec 86 1 1272
spec 85 112 2467
spec 2466 225 2468
= 2449 2322
= 2453 1393
spec 66 112 1272
spec 2471 1 2472
refl 2447
law 2474
subst 2470 608 580 2473 2475
= 1 2449
* 2448 1
* 127 59
= 2478 2479
* 225 5
* 2481 1
* 225 59
= 2482 2483
all 2484
spec 86 112 1272
spec 2485 1 2486
spec 2480 225 2487
subst 2477 2447 2451 2488 2475
subst 2461 2447 2462 2476 2489
subst 2461 2462 2459 2469 2490
subst 2460 2451 2459 2491 2457
subst 2450 2462 2459 2469 2476
subst 2450 2459 2451 2492 2493
subst 2450 2451 148 2458 2494
* 481 127
* 2496 941
s 2497
+ 2498 1
= 2499 1283
imp 2500 89
all 2501
imp 2502 89
+ 1288 2497
= 17 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2503 2509
imp 2510 89
imp 2511 89
imp 1558 2512
imp 2513 89
imp 2514 89
imp 357 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
s 133
+ 127 168
+ 225 112
s 2526
= 2527 1
+ 17 127
+ 51 2529
+ 225 246
= 1 2531
= 2531 1
+ 127 1595
+ 225 1597
= 2535 1
+ 51 133
+ 51 2526
= 2538 447
spec 1603 17 1604
refl 2537
law 2541
subst 2539 133 2529 2540 2542
+ 225 447
+ 51 1601
= 2544 2545
+ 362 8
+ 362 1
+ 5 2548
= 2547 2549
all 2550
spec 34 127 1272
spec 2551 51 2552
spec 2546 17 2553
subst 2536 2537 2530 2543 2554
= 2531 1601
refl 2525
law 2557
subst 2556 168 1595 1668 2558
subst 2533 2534 2530 2555 2559
subst 2532 2525 2530 2560 2558
+ 2529 51
+ 112 225
+ 2563 51
= 2564 1
+ 51 127
+ 17 2566
+ 112 447
+ 51 113
= 2568 2569
+ 127 8
+ 5 128
= 2571 2572
all 2573
spec 34 17 1272
spec 2574 51 2575
spec 2570 127 2576
+ 127 51
+ 17 2578
+ 225 51
+ 112 2580
= 2581 113
spec 1603 51 1604
refl 2579
law 2584
subst 2582 2578 2566 2583 2585
+ 2563 1
+ 112 1601
= 2587 2588
+ 127 5
+ 2590 1
= 2591 2571
all 2592
spec 23 17 1272
spec 2593 127 2594
spec 2589 51 2595
subst 2565 2579 2567 2586 2596
subst 2565 2567 2530 2577 2597
s 2529
= 1 2564
+ 2529 0
s 2601
+ 2563 0
s 2603
= 2604 193
add0 2529
law 2606
refl 2602
law 2608
subst 2605 2601 2529 2607 2609
addS 2529 0
law 2611
subst 2565 2602 2599 2610 2612
refl 2562
law 2614
subst 2600 2562 2599 2613 2615
= 2527 193
refl 2524
law 2618
subst 2617 133 2529 2540 2619
subst 2528 2599 2562 2616 2620
subst 2528 2562 2530 2598 2621
subst 2528 2530 2525 2561 2622
+ 941 481
= 169 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 1432
all 2629
all 2630
* 362 112
s 2632
+ 2633 1
+ 481 225
s 2635
* 2636 5
s 2637
= 2634 2638
imp 2639 89
all 2640
imp 2641 89
* 1 2638
+ 2643 2632
= 17 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2642 2649
imp 2650 89
imp 2651 89
imp 2631 2652
imp 2653 89
imp 2654 89
imp 357 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
+ 1416 533
= 169 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 1520
all 2669
all 2670
s 1052
* 2672 5
s 2673
= 386 2674
imp 2675 89
all 2676
imp 2677 89
* 1 2674
+ 2679 112
= 17 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2678 2685
imp 2686 89
imp 2687 89
imp 2671 2688
imp 2689 89
imp 2690 89
imp 357 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
s 2664
= 169 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 1520
all 2705
all 2706
* 112 941
s 2708
+ 2709 1
s 2672
* 2711 5
s 2712
= 2710 2713
imp 2714 89
all 2715
imp 2716 89
* 1 2713
+ 2718 2708
= 17 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2717 2724
imp 2725 89
imp 2726 89
imp 2707 2727
imp 2728 89
imp 2729 89
imp 357 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2699 2738
imp 480 1806
all 2740
all 2741
* 112 1416
s 2743
+ 2744 1
= 2745 503
imp 2746 89
all 2747
imp 2748 89
+ 508 2743
= 17 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2749 2755
imp 2756 89
imp 2757 89
imp 2742 2758
imp 2759 89
imp 2760 89
imp 357 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 1820 2769
all 2770
spec 1020 225 1272
spec 2771 133 2772
spec 2739 608 2773
* 481 112
s 2775
+ 2776 1
= 2777 2674
imp 2778 89
all 2779
imp 2780 89
+ 2679 2775
= 17 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2781 2787
imp 2788 89
imp 2789 89
imp 2671 2790
imp 2791 89
imp 2792 89
imp 357 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2321 2801
spec 2802 1 1272
mp 1446 2803 1272
mp 2663 2774 2804
subst 2523 2524 2525 2623 2805
subst 2446 2447 148 2495 2806
intro 2807
mp 1448 1272 1272
intro 2809
intro 2810
mp 1450 1272 2811
intro 2812
dne 2813
mp 1448 2808 2814
intro 2815
mp 1446 1272 1272
intro 2817
intro 2818
mp 1450 1272 2819
intro 2820
dne 2821
mp 1446 2816 2822
intro 2823
mp 1451 2824 1272
mp 2410 1272 2825
intro 2826
gen 2827
mp 1453 2372 2828
intro 2829
dne 2830
intro 2831
gen 2832
intro 2833
gen 2834
mp 2142 2293 2835
intro 2836
gen 2837
gen 2838
gen 2839
mp 1098 2101 2840
intro 2841
* 127 362
s 2843
+ 2844 1
= 2845 1333
imp 2846 89
all 2847
imp 2848 89
+ 1338 2843
= 17 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2849 2855
imp 2856 89
imp 2857 89
imp 1330 2858
imp 2859 89
imp 2860 89
imp 357 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
= 169 1498
imp 2870 89
all 2871
imp 2872 89
imp 2873 1037
all 2874
all 2875
* 225 481
s 2877
+ 2878 1
s 476
* 2880 5
s 2881
= 2879 2882
imp 2883 89
all 2884
imp 2885 89
* 1 2882
+ 2887 2877
= 17 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2886 2893
imp 2894 89
imp 2895 89
imp 2876 2896
imp 2897 89
imp 2898 89
imp 357 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
= 7 692
imp 2908 89
all 2909
imp 2910 89
* 1 692
+ 2912 5
= 362 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2911 2918
imp 2919 89
imp 2920 292
imp 2873 2921
all 2922
all 2923
imp 2924 89
imp 2895 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
s 1323
* 2933 5
s 2934
= 386 2935
imp 2936 89
all 2937
imp 2938 89
* 1 2935
+ 2940 112
= 17 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2939 2946
imp 2947 89
s 941
= 169 2949
imp 2950 89
all 2951
imp 2952 89
imp 822 292
imp 2953 2954
all 2955
all 2956
imp 2957 89
imp 2948 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
= 941 910
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 908 2971
imp 2972 89
imp 2973 292
imp 902 2974
all 2975
all 2976
imp 2977 89
imp 898 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
all 2986
all 2987
spec 933 5 1272
spec 2988 1 2989
spec 931 246 2990
spec 2966 1590 2991
imp 2953 1432
all 2993
all 2994
* 362 533
s 2996
+ 2997 1
= 2998 2935
imp 2999 89
all 3000
imp 3001 89
+ 2940 2996
= 17 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3002 3008
imp 3009 89
imp 3010 89
imp 2995 3011
imp 3012 89
imp 3013 89
imp 357 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
s 1416
= 169 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 1520
all 3028
all 3029
* 481 941
s 3031
+ 3032 1
s 1498
* 3034 5
s 3035
= 3033 3036
imp 3037 89
all 3038
imp 3039 89
* 1 3036
+ 3041 3031
= 17 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3040 3047
imp 3048 89
imp 3049 89
imp 3030 3050
imp 3051 89
imp 3052 89
imp 357 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
= 112 350
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 348 3066
imp 3067 89
= 225 285
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 283 3073
imp 3074 89
= 225 1424
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 1423 3080
imp 3081 89
imp 3075 3082
imp 2953 3083
all 3084
all 3085
= 112 3003
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3002 3091
imp 3092 89
imp 3093 89
imp 3086 3094
imp 3095 89
imp 3096 89
imp 3068 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
spec 3059 5 1272
spec 3100 1 1272
* 51 112
s 3105
= 342 3106
imp 3107 89
all 3108
imp 3109 89
* 1 3106
+ 3111 51
= 127 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3110 3117
imp 3118 89
= 447 476
imp 3120 89
all 3121
imp 3122 89
= 447 1323
imp 3124 89
all 3125
imp 3126 89
* 51 127
s 3128
= 7 3129
imp 3130 89
all 3131
imp 3132 89
* 1 3129
+ 3134 5
= 225 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3133 3140
imp 3141 89
* 51 17
s 3143
= 7 3144
imp 3145 89
all 3146
imp 3147 89
* 1 3144
+ 3149 5
= 112 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 3148 3155
imp 3156 89
imp 3142 3157
imp 3127 3158
spec 2923 0 1272
spec 3159 51 3160
spec 451 225 1272
mp 3123 3161 3162
mp 3119 3163 1272
mp 357 1272 3164
= 5 481
imp 3166 89
* 366 225
s 3168
= 1024 3169
imp 3170 89
all 3171
imp 3172 89
* 1 3169
+ 3174 1022
= 362 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3173 3180
imp 3181 89
+ 366 1
= 3183 1498
imp 3184 89
all 3185
imp 3186 89
s 246
+ 3188 1
= 3189 2949
imp 3190 89
all 3191
imp 3192 89
* 3188 362
s 3194
= 7 3195
imp 3196 89
all 3197
imp 3198 89
* 1 3195
+ 3200 5
= 481 3201
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 3199 3206
imp 3207 89
* 3188 127
s 3209
= 7 3210
imp 3211 89
all 3212
imp 3213 89
* 1 3210
+ 3215 5
= 225 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 3214 3221
imp 3222 89
imp 3208 3223
imp 3193 3224
* 1 533
imp 917 2920
imp 3027 3227
all 3228
spec 3229 6 1272
spec 3225 3226 3230
= 386 5
imp 3232 89
all 3233
imp 3234 89
= 3189 6
imp 3236 89
all 3237
imp 3238 89
imp 3235 3239
spec 175 6 1272
spec 3240 481 3241
mp 1362 3242 1272
mp 3187 3231 3243
= 386 941
imp 3245 89
all 3246
imp 3247 89
* 246 362
s 3249
= 7 3250
imp 3251 89
all 3252
imp 3253 89
* 1 3250
+ 3255 5
= 481 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3254 3261
imp 3262 89
= 1419 3195
imp 3264 89
all 3265
imp 3266 89
+ 3200 1417
= 481 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3267 3273
imp 3274 89
imp 3263 3275
imp 3248 3276
* 366 481
s 3278
= 1507 3279
imp 3280 89
all 3281
imp 3282 89
* 1 3279
+ 3284 1505
= 533 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 3283 3290
imp 3291 89
imp 917 3292
imp 1717 3293
all 3294
spec 3295 5 1272
spec 3277 1 3296
mp 1362 3297 1272
all 3229
s 1504
= 169 3300
imp 3301 89
all 3302
imp 3303 89
imp 3304 951
all 3305
all 3306
= 386 2949
imp 3308 89
all 3309
imp 3310 89
imp 333 3263
imp 3311 3312
imp 3307 3313
s 1790
= 169 3315
imp 3316 89
all 3317
imp 3318 89
* 168 941
s 3320
= 7 3321
imp 3322 89
all 3323
imp 3324 89
* 1 3321
+ 3326 5
= 1416 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3325 3332
imp 3333 89
imp 3334 917
imp 3319 3335
all 3336
all 3337
imp 2920 917
imp 3027 3339
imp 3338 3340
all 3341
* 168 1416
s 3343
= 7 3344
imp 3345 89
all 3346
imp 3347 89
* 1 3344
+ 3349 5
= 1504 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3348 3355
imp 3356 89
imp 3357 950
imp 807 3358
all 3359
all 3360
imp 822 950
imp 958 3362
imp 3361 3363
all 3364
all 3365
* 168 1504
s 3367
= 7 3368
imp 3369 89
all 3370
imp 3371 89
* 1 3368
+ 3373 5
= 1790 3374
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
imp 3372 3379
imp 3380 89
= 1416 815
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 813 3386
imp 3387 89
imp 3381 3388
imp 807 3389
all 3390
all 3391
= 533 863
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 861 3397
imp 3398 89
imp 3399 3334
imp 958 3400
imp 3392 3401
all 3402
all 3403
all 3404
* 168 1790
s 3406
= 7 3407
imp 3408 89
all 3409
imp 3410 89
* 1 3407
+ 3412 5
= 1933 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 3411 3418
imp 3419 89
imp 3420 822
imp 807 3421
all 3422
all 3423
imp 965 3357
imp 958 3425
imp 3424 3426
all 3427
all 3428
all 3429
all 3430
= 2006 943
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 940 3436
imp 3437 89
imp 3438 822
imp 807 3439
all 3440
all 3441
= 1790 815
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 813 3447
imp 3448 89
imp 965 3449
imp 958 3450
imp 3442 3451
all 3452
all 3453
all 3454
all 3455
all 3456
spec 974 225 1272
spec 3457 127 3458
spec 3431 112 3459
spec 3405 17 3460
spec 3366 1323 3461
spec 3342 5 3462
spec 3314 1 3463
mp 3299 3464 1272
mp 2873 3465 1272
mp 292 3466 1272
mp 2920 3298 3467
mp 3182 3244 3468
intro 3469
= 25 533
imp 3471 89
all 3472
imp 3473 89
= 17 1
imp 3475 89
imp 3476 3235
imp 121 3477
spec 210 5 1272
spec 3478 481 3479
= 386 6
imp 3481 89
all 3482
imp 3483 89
imp 3484 121
spec 622 5 1272
spec 3485 481 3486
mp 2873 3487 1272
mp 3474 3480 3488
mp 3167 3489 1272
mp 1362 3470 3490
mp 1036 1272 3491
intro 3492
* 17 1416
s 3494
+ 3495 1
s 6
* 3497 127
s 3498
= 3496 3499
imp 3500 89
all 3501
imp 3502 89
* 1 3499
+ 3504 3494
= 225 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 3503 3510
imp 3511 89
subst 1552 5 481 1272 1554
s 2949
* 3514 127
s 3515
= 1419 3516
imp 3517 89
all 3518
imp 3519 89
* 1 3516
+ 3521 1417
= 225 3522
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
imp 3520 3527
imp 3528 89
* 1498 112
s 3530
= 7 3531
imp 3532 89
all 3533
imp 3534 89
* 1 3531
+ 3536 5
= 127 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3535 3542
imp 3543 89
+ 1323 1
= 3545 3531
imp 3546 89
all 3547
imp 3548 89
+ 3536 481
= 127 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 3549 3555
imp 3556 89
+ 1498 1
* 2949 127
s 3559
= 3558 3560
imp 3561 89
all 3562
imp 3563 89
* 1 3560
+ 3565 533
= 225 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
imp 3564 3571
imp 3572 89
= 7 3560
imp 3574 89
all 3575
imp 3576 89
+ 3565 5
= 225 3578
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
imp 3577 3583
imp 3584 89
= 481 1
imp 3585 3586
imp 3573 3587
* 3023 225
s 3589
= 169 3590
imp 3591 89
all 3592
imp 3593 89
* 1 3590
+ 3595 17
= 362 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3594 3601
imp 3602 89
= 7 3590
imp 3604 89
all 3605
imp 3606 89
+ 3595 5
= 362 3608
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 3607 3613
imp 3614 89
imp 3615 104
imp 3603 3616
all 3617
= 169 3250
imp 3619 89
all 3620
imp 3621 89
+ 3255 17
= 481 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3622 3628
imp 3629 89
imp 3263 104
imp 3630 3631
all 3632
all 3633
= 533 314
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
imp 312 3639
imp 3640 89
= 533 326
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 325 3646
imp 3647 89
imp 3648 104
imp 3641 3649
all 3650
all 3651
all 3652
spec 339 112 1272
spec 3653 17 3654
spec 3634 481 3655
spec 3618 362 3656
spec 3588 1 3657
* 1498 225
s 3659
= 3545 3660
imp 3661 89
all 3662
imp 3663 89
* 1 3660
+ 3665 481
= 362 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3664 3671
imp 3672 89
= 3558 1498
imp 3674 89
all 3675
imp 3676 89
+ 2949 1
= 3678 2949
imp 3679 89
all 3680
imp 3681 89
* 2949 362
s 3683
= 7 3684
imp 3685 89
all 3686
imp 3687 89
* 1 3684
+ 3689 5
= 481 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3688 3695
imp 3696 89
imp 3697 3585
imp 3682 3698
spec 3229 481 1272
spec 3699 362 3700
spec 92 1323 1272
mp 3677 3701 3702
mp 3673 3703 1272
mp 3557 3658 3704
= 169 736
imp 3706 89
all 3707
imp 3708 89
* 1 736
+ 3710 17
= 225 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3709 3716
imp 3717 89
subst 3718 5 481 1272 1272
mp 3544 3705 3719
subst 3529 362 1 3720 1272
subst 3512 481 5 3513 3721
mp 1036 1272 3722
intro 3723
mp 3167 3493 3724
intro 3725
dne 3726
intro 3727
intro 3728
gen 3729
gen 3730
mp 2876 1272 3731
mp 2895 3732 1272
intro 3733
mp 2898 3165 3734
intro 3735
mp 2901 3104 3736
intro 3737
mp 3102 3103 3738
intro 3739
intro 3740
mp 2924 1272 1272
intro 3742
intro 3743
mp 2926 1272 3744
intro 3745
dne 3746
mp 2924 3741 3747
intro 3748
mp 2895 1272 1272
intro 3750
intro 3751
mp 2926 1272 3752
intro 3753
dne 3754
mp 2895 3749 3755
intro 3756
mp 2927 3757 1272
mp 3061 1272 3758
intro 3759
gen 3760
mp 2929 1272 3761
intro 3762
dne 3763
mp 3022 1272 3764
intro 3765
gen 3766
mp 2932 2992 3767
intro 3768
dne 3769
intro 3770
mp 898 1272 1272
intro 3772
intro 3773
mp 980 1272 3774
intro 3775
dne 3776
mp 898 3771 3777
intro 3778
mp 978 1272 1272
intro 3780
intro 3781
mp 980 1272 3782
intro 3783
dne 3784
mp 978 3779 3785
intro 3786
mp 981 1272 1272
intro 3788
intro 3789
mp 983 1272 3790
intro 3791
dne 3792
mp 981 3787 3793
intro 3794
mp 357 1272 1272
intro 3796
intro 3797
mp 983 1272 3798
intro 3799
dne 3800
mp 357 3795 3801
intro 3802
mp 984 3803 1272
mp 2907 1272 3804
intro 3805
gen 3806
mp 986 1272 3807
intro 3808
dne 3809
mp 2869 1272 3810
intro 3811
gen 3812
mp 989 1272 3813
intro 3814
dne 3815
intro 3816
gen 3817
gen 3818
gen 3819
mp 1021 2842 3820
intro 3821
* 246 481
s 3823
= 7 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 5
= 533 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
imp 3837 89
all 3838
imp 950 89
all 3840
imp 3841 89
= 1416 285
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 283 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
all 3852
spec 474 362 1272
spec 3853 225 3854
spec 3842 5 3855
= 169 3824
imp 3857 89
all 3858
imp 3859 89
+ 3829 17
= 533 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3860 3866
imp 3867 89
* 223 533
s 3869
= 7 3870
imp 3871 89
all 3872
imp 3873 89
* 1 3870
+ 3875 5
= 941 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3874 3881
imp 3882 89
= 169 695
imp 3884 89
all 3885
imp 3886 89
* 1 695
+ 3888 17
= 362 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3887 3894
imp 3895 89
= 7 695
imp 3897 89
all 3898
imp 3899 89
+ 3888 5
= 362 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3900 3906
imp 3907 89
* 223 362
s 3909
= 169 3910
imp 3911 89
all 3912
imp 3913 89
* 1 3910
+ 3915 17
= 481 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 3914 3921
imp 3922 89
= 7 3910
imp 3924 89
all 3925
imp 3926 89
+ 3915 5
= 481 3928
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
imp 3927 3933
imp 3934 89
imp 3935 104
imp 3923 3936
* 226 481
s 3938
= 169 3939
imp 3940 89
all 3941
imp 3942 89
* 1 3939
+ 3944 17
= 533 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 3943 3950
imp 3951 89
= 7 3939
imp 3953 89
all 3954
imp 3955 89
+ 3944 5
= 533 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3956 3962
imp 3963 89
imp 3964 104
imp 3952 3965
all 3966
* 246 533
s 3968
= 169 3969
imp 3970 89
all 3971
imp 3972 89
* 1 3969
+ 3974 17
= 941 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3973 3980
imp 3981 89
= 7 3969
imp 3983 89
all 3984
imp 3985 89
+ 3974 5
= 941 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3986 3992
imp 3993 89
imp 3994 104
imp 3982 3995
all 3996
all 3997
= 1416 314
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 312 4003
imp 4004 89
= 1416 326
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
imp 325 4010
imp 4011 89
imp 4012 104
imp 4005 4013
all 4014
all 4015
all 4016
spec 339 225 1272
spec 4017 127 4018
spec 3998 17 4019
spec 3967 1 4020
spec 3937 5 4021
= 386 127
imp 4023 89
all 4024
imp 4025 89
= 224 225
imp 4027 89
all 4028
imp 4029 89
imp 3883 3935
imp 4030 4031
imp 902 3335
all 4033
spec 4034 17 1272
spec 4032 1 4035
mp 4026 4036 1272
mp 3837 4037 1272
mp 3908 4022 4038
mp 3896 4039 1272
subst 3883 1 5 4040 1272
mp 3868 1272 4041
intro 4042
gen 4043
mp 3839 3856 4044
intro 4045
dne 4046
intro 4047
intro 4048
intro 4049
gen 4050
gen 4051
gen 4052
gen 4053
gen 4054
gen 4055
gen 4056
mp 975 3822 4057
intro 4058
imp 679 638
imp 599 4060
all 4061
+ 225 17
+ 4063 1
= 4064 5
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4062 4069
imp 4070 89
imp 4071 89
imp 599 4072
imp 4073 89
imp 4074 89
all 4075
+ 362 112
+ 4077 1
= 4078 5
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
imp 641 4083
imp 4084 89
imp 4085 89
imp 599 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
spec 651 113 1272
spec 4091 5 4092
= 224 554
imp 4094 89
all 4095
imp 4096 89
+ 559 127
= 17 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4097 4103
imp 4104 89
imp 950 292
imp 532 4106
all 4107
all 4108
imp 4109 89
imp 4105 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 917 870
imp 902 4119
all 4120
all 4121
imp 4122 89
all 4123
= 1601 5
imp 4125 89
all 4126
imp 4127 89
= 8 225
imp 4129 89
all 4130
imp 4131 89
imp 4132 638
imp 599 4133
all 4134
= 2548 5
imp 4136 89
all 4137
imp 4138 89
imp 950 870
imp 532 4140
all 4141
all 4142
imp 4143 89
all 4144
imp 4145 89
imp 4139 4146
imp 4135 4147
imp 599 4148
+ 481 1
= 4150 5
imp 4151 89
all 4152
imp 4153 89
imp 3334 870
imp 807 4155
all 4156
all 4157
imp 4158 89
all 4159
imp 4160 89
imp 4154 4161
imp 641 4162
imp 599 4163
all 4164
+ 533 1
= 4166 5
imp 4167 89
all 4168
imp 4169 89
= 1504 815
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 813 4175
imp 4176 89
imp 4177 870
imp 807 4178
all 4179
all 4180
imp 4181 89
all 4182
imp 4183 89
imp 4170 4184
imp 641 4185
imp 599 4186
all 4187
all 4188
spec 883 127 1272
spec 4189 112 4190
spec 4165 17 4191
spec 4149 1 4192
mp 599 4193 1272
mp 4062 4194 1272
= 1601 4063
imp 4196 89
all 4197
imp 4198 89
= 2548 4077
imp 4200 89
all 4201
imp 4202 89
imp 4082 4139
imp 4203 4204
= 4150 17
imp 4206 89
all 4207
imp 4208 89
imp 108 4154
imp 4209 4210
all 4211
spec 125 127 1272
spec 4212 2590 4213
spec 4205 1 4214
= 2590 2590
spec 4197 5 1272
refl 2590
law 4218
mp 4216 4217 4219
intro 4220
mp 4199 4215 4221
mp 4068 4222 1272
mp 4128 4195 4223
= 2260 1367
imp 4225 89
all 4226
imp 4227 89
+ 1372 225
= 17 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4228 4234
imp 4235 89
imp 3334 292
imp 1362 4237
all 4238
all 4239
imp 4240 89
imp 4236 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
* 226 112
s 4250
= 224 4251
imp 4252 89
all 4253
imp 4254 89
* 1 4251
+ 4256 127
= 5 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 4255 4262
imp 4263 89
= 127 2913
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
imp 2911 4269
imp 4270 89
= 112 2913
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 2911 4276
imp 4277 89
imp 4271 4278
imp 532 4279
all 4280
all 4281
imp 4282 89
imp 4264 4283
imp 4284 89
imp 4285 89
all 4286
imp 4132 727
imp 599 4288
all 4289
= 8 362
imp 4291 89
all 4292
imp 4293 89
imp 4294 793
imp 599 4295
all 4296
* 476 127
s 4298
= 169 4299
imp 4300 89
all 4301
imp 4302 89
* 1 4299
+ 4304 17
= 5 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
imp 4303 4310
imp 4311 89
= 225 815
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 813 4317
imp 4318 89
imp 4319 829
imp 1362 4320
all 4321
all 4322
imp 4323 89
imp 4312 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 634 4329
imp 4297 4330
imp 789 4331
imp 634 683
imp 599 4333
all 4334
= 5 3889
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
imp 3887 4340
imp 4341 89
= 362 910
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 908 4347
imp 4348 89
= 112 910
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 908 4354
imp 4355 89
imp 4349 4356
imp 807 4357
all 4358
all 4359
imp 4360 89
imp 4342 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 679 4366
imp 4335 4367
imp 675 4368
all 4369
spec 845 1 1272
spec 844 5 4371
spec 4370 112 4372
spec 4332 17 4373
mp 595 4374 1272
mp 4290 4375 1272
= 4078 17
imp 4377 89
all 4378
imp 4379 89
= 113 4077
imp 4381 89
all 4382
imp 4383 89
+ 481 127
= 128 4385
imp 4386 89
all 4387
imp 4388 89
+ 4385 1
= 4390 5
imp 4391 89
all 4392
imp 4393 89
imp 4394 855
imp 4389 4395
= 1601 17
imp 4397 89
all 4398
imp 4399 89
imp 108 4128
imp 4400 4401
all 4402
spec 125 17 1272
spec 4403 4063 4404
spec 4396 5 4405
+ 17 225
= 4407 4063
spec 4382 225 1272
spec 1646 225 1647
mp 4408 4409 4410
intro 4411
mp 4384 4406 4412
mp 4380 4413 1272
mp 117 4376 4414
imp 3357 292
imp 1682 4416
all 4417
all 4418
imp 4419 89
imp 1701 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
spec 4426 1 1272
imp 950 4278
imp 532 4430
all 4431
all 4432
imp 4433 89
imp 4264 4434
imp 4435 89
spec 4244 17 1272
mp 4264 1272 1272
= 386 533
imp 4439 89
all 4440
imp 4441 89
= 225 3256
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 3254 4447
imp 4448 89
= 127 3256
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 3254 4454
imp 4455 89
imp 4449 4456
imp 4442 4457
= 225 910
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 908 4463
imp 4464 89
imp 4349 4465
imp 1682 4466
all 4467
spec 4468 5 1272
spec 4458 1 4469
mp 532 4470 1272
* 246 941
s 4472
= 7 4473
imp 4474 89
all 4475
imp 4476 89
* 1 4473
+ 4478 5
= 1416 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4477 4484
imp 4485 89
imp 4486 4449
imp 4442 4487
imp 3357 4349
imp 1682 4489
all 4490
spec 4491 5 1272
spec 4488 1 4492
mp 532 4493 1272
mp 950 4494 1272
mp 4271 4471 4495
intro 4496
intro 4497
gen 4498
gen 4499
mp 4433 4438 4500
intro 4501
mp 4436 4437 4502
intro 4503
mp 4246 4429 4504
intro 4505
intro 4506
mp 4282 1272 1272
intro 4508
intro 4509
mp 4284 1272 4510
intro 4511
dne 4512
mp 4282 4507 4513
intro 4514
intro 4438
intro 4516
mp 4284 1272 4517
intro 4518
dne 4519
mp 4264 4515 4520
intro 4521
mp 4285 4522 1272
mp 4428 1272 4523
intro 4524
gen 4525
mp 4287 4415 4526
intro 4527
dne 4528
mp 4249 1272 4529
intro 4530
gen 4531
mp 4124 4224 4532
intro 4533
dne 4534
intro 4535
mp 4068 1272 1272
intro 4537
intro 4538
mp 4070 1272 4539
intro 4540
dne 4541
mp 4068 4536 4542
intro 4543
mp 4062 1272 1272
intro 4545
intro 4546
mp 4070 1272 4547
intro 4548
dne 4549
mp 4062 4544 4550
intro 4551
mp 4071 1272 1272
intro 4553
intro 4554
mp 4073 1272 4555
intro 4556
dne 4557
mp 4071 4552 4558
intro 4559
mp 599 1272 1272
intro 4561
intro 4562
mp 4073 1272 4563
intro 4564
dne 4565
mp 599 4560 4566
intro 4567
mp 4074 4568 1272
mp 4118 1272 4569
intro 4570
gen 4571
mp 4076 4093 4572
intro 4573
dne 4574
gen 4575
gen 4576
gen 4577
gen 4578
mp 934 4059 4579
intro 4580
= 169 127
imp 4582 89
all 4583
imp 4584 89
imp 917 4278
imp 4585 4586
all 4587
all 4588
imp 4589 89
all 4590
imp 4591 89
imp 634 4592
all 4593
= 25 17
imp 4595 89
all 4596
imp 4597 89
spec 4593 5 1272
spec 92 5 1272
mp 4598 4599 4600
intro 4601
= 169 223
imp 4603 89
all 4604
imp 4605 89
imp 4606 4586
all 4607
all 4608
imp 4609 89
all 4610
imp 4611 89
imp 734 4612
imp 4593 4613
all 4614
= 2 17
imp 4616 89
all 4617
imp 4618 89
imp 361 871
all 4620
all 4621
imp 4622 89
all 4623
imp 4624 89
imp 4619 4625
ind 4593
= 0 285
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 283 4632
imp 4633 89
imp 2920 4634
imp 361 4635
all 4636
all 4637
spec 4623 0 1272
= 169 17
imp 4640 89
all 4641
imp 4642 89
spec 181 5 1272
= 386 0
imp 4645 89
all 4646
imp 4647 89
imp 97 3235
imp 4648 4649
= 224 17
imp 4651 89
all 4652
imp 4653 89
= 224 5
imp 4655 89
all 4656
imp 4657 89
imp 108 4658
imp 4654 4659
all 4660
spec 125 6 1272
spec 4661 0 4662
spec 4650 5 4663
mp 361 4664 1272
spec 97 5 1272
mp 4619 4665 4666
mp 4643 4644 4667
intro 4668
dne 4669
intro 4670
intro 4671
gen 4672
gen 4673
mp 4638 4639 4674
intro 4675
intro 4676
mp 4626 4627 4677
mp 634 1272 1272
= 169 226
imp 4680 89
all 4681
imp 4682 89
imp 950 829
imp 4683 4684
all 4685
all 4686
imp 4687 89
all 4688
imp 4689 89
imp 3263 89
all 4691
imp 917 89
all 4693
imp 4694 89
= 941 285
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 283 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
all 4705
spec 474 225 1272
spec 4706 127 4707
spec 4695 5 4708
imp 3334 4356
imp 480 4710
all 4711
all 4712
imp 4713 89
all 4714
imp 4715 89
* 223 225
s 4717
= 169 4718
imp 4719 89
all 4720
imp 4721 89
* 1 4718
+ 4723 17
= 5 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4722 4729
imp 4730 89
imp 4465 4356
imp 902 4732
all 4733
all 4734
imp 4735 89
imp 4731 4736
imp 4737 89
imp 4738 89
all 4739
= 447 225
imp 4741 89
all 4742
imp 4743 89
= 59 362
imp 4745 89
all 4746
imp 4747 89
imp 4132 4748
imp 599 4749
all 4750
* 226 362
s 4752
= 169 4753
imp 4754 89
all 4755
imp 4756 89
* 1 4753
+ 4758 17
= 5 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4757 4764
imp 4765 89
= 362 943
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 940 4771
imp 4772 89
= 112 943
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 940 4778
imp 4779 89
imp 4773 4780
imp 532 4781
all 4782
all 4783
imp 4784 89
imp 4766 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4132 4790
imp 4751 4791
imp 4744 4792
= 447 362
imp 4794 89
all 4795
imp 4796 89
= 59 481
imp 4798 89
all 4799
imp 4800 89
imp 634 4801
imp 599 4802
all 4803
= 5 3861
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 3860 4809
imp 4810 89
= 481 3327
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 3325 4816
imp 4817 89
= 112 3327
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 3325 4823
imp 4824 89
imp 4818 4825
imp 807 4826
all 4827
all 4828
imp 4829 89
imp 4811 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4294 4835
imp 4804 4836
imp 4797 4837
all 4838
= 533 815
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
imp 813 4844
imp 4845 89
imp 4846 829
imp 807 4847
all 4848
all 4849
imp 4850 89
imp 803 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 634 4856
imp 796 4857
imp 789 4858
all 4859
all 4860
spec 845 5 1272
spec 4861 112 4862
spec 4839 17 4863
spec 4793 1 4864
mp 675 4865 1272
= 8 481
imp 4867 89
all 4868
imp 4869 89
imp 4870 4748
imp 599 4871
spec 4872 1 1272
mp 599 4873 1272
= 128 362
imp 4875 89
all 4876
imp 4877 89
= 25 225
imp 4879 89
all 4880
imp 4881 89
imp 4128 108
imp 4882 4883
spec 125 1 1272
spec 124 112 4885
spec 4884 225 4886
mp 679 4887 1272
mp 4878 4888 1272
mp 4294 4874 4889
intro 4890
intro 4891
gen 4892
mp 686 4866 4893
= 4150 127
imp 4895 89
all 4896
imp 4897 89
imp 4170 108
imp 3474 4899
spec 124 362 4885
spec 4900 112 4901
* 223 481
s 4903
= 7 4904
imp 4905 89
all 4906
imp 4907 89
* 1 4904
+ 4909 5
= 533 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 4908 4915
imp 4916 89
= 8 533
imp 4918 89
all 4919
imp 4920 89
imp 4917 4921
= 8 941
imp 4923 89
all 4924
imp 4925 89
imp 950 4926
all 4927
= 8 1416
imp 4929 89
all 4930
imp 4931 89
imp 3849 4932
all 4933
all 4934
spec 850 362 1272
spec 4935 225 4936
spec 4928 17 4937
spec 4922 1 4938
mp 3263 4939 1272
mp 4870 4902 4940
mp 4898 4941 1272
mp 679 4894 4942
imp 3357 4780
imp 1327 4944
all 4945
all 4946
imp 4947 89
all 4948
imp 4949 89
spec 4948 1 1272
= 5 225
imp 4952 89
= 386 481
imp 4954 89
all 4955
imp 4956 89
= 362 3987
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 3986 4962
imp 4963 89
= 127 3987
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 3986 4969
imp 4970 89
imp 4964 4971
imp 4957 4972
= 225 3327
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 3325 4978
imp 4979 89
imp 4818 4980
imp 1362 4981
all 4982
spec 4983 5 1272
spec 4973 1 4984
mp 902 4985 1272
* 246 1416
s 4987
= 7 4988
imp 4989 89
all 4990
imp 4991 89
* 1 4988
+ 4993 5
= 1504 4994
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
imp 4992 4999
imp 5000 89
imp 5001 4964
imp 4957 5002
imp 3381 4818
imp 1362 5004
all 5005
spec 5006 5 1272
spec 5003 1 5007
mp 902 5008 1272
mp 3334 5009 1272
mp 4465 4986 5010
intro 5011
= 25 362
imp 5013 89
all 5014
imp 5015 89
spec 3478 225 3479
spec 3485 225 3486
mp 480 5018 1272
mp 5016 5017 5019
mp 4953 5020 1272
mp 902 5012 5021
mp 4356 1272 5022
intro 5023
* 6 533
s 5025
= 169 5026
imp 5027 89
all 5028
imp 5029 89
* 1 5026
+ 5031 17
= 127 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5030 5037
imp 5038 89
subst 1552 5 225 1272 1554
* 476 941
s 5041
= 7 5042
imp 5043 89
all 5044
imp 5045 89
* 1 5042
+ 5047 5
= 1416 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5046 5053
imp 5054 89
* 1323 533
s 5056
= 7 5057
imp 5058 89
all 5059
imp 5060 89
* 1 5057
+ 5062 5
= 127 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5061 5068
imp 5069 89
= 224 5042
imp 5071 89
all 5072
imp 5073 89
+ 5047 127
= 1416 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 5074 5080
imp 5081 89
* 1323 1416
s 5083
= 2260 5084
imp 5085 89
all 5086
imp 5087 89
* 1 5084
+ 5089 225
= 1504 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 5088 5095
imp 5096 89
= 7 5084
imp 5098 89
all 5099
imp 5100 89
+ 5089 5
= 1504 5102
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
imp 5101 5107
imp 5108 89
= 127 1
imp 5109 5110
imp 5097 5111
* 1498 1504
s 5113
= 169 5114
imp 5115 89
all 5116
imp 5117 89
* 1 5114
+ 5119 17
= 1790 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5118 5125
imp 5126 89
= 7 5114
imp 5128 89
all 5129
imp 5130 89
+ 5119 5
= 1790 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5131 5137
imp 5138 89
imp 5139 104
imp 5127 5140
all 5141
* 246 1790
s 5143
= 169 5144
imp 5145 89
all 5146
imp 5147 89
* 1 5144
+ 5149 17
= 1933 5150
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 5148 5155
imp 5156 89
= 7 5144
imp 5158 89
all 5159
imp 5160 89
+ 5149 5
= 1933 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5161 5167
imp 5168 89
imp 5169 104
imp 5157 5170
all 5171
all 5172
= 2006 314
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 312 5178
imp 5179 89
= 2006 326
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 325 5185
imp 5186 89
imp 5187 104
imp 5180 5188
all 5189
all 5190
all 5191
spec 339 941 1272
spec 5192 533 5193
spec 5173 225 5194
spec 5142 112 5195
spec 5112 1 5196
mp 5082 5197 1272
mp 5055 5198 1272
subst 5070 112 1 5199 1272
intro 5200
* 6 1416
s 5202
= 169 5203
imp 5204 89
all 5205
imp 5206 89
* 1 5203
+ 5208 17
= 1504 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5207 5214
imp 5215 89
= 1 362
refl 225
law 5218
subst 5217 225 5 5040 5219
subst 5216 5 225 5220 1272
mp 5055 5201 5221
subst 5039 225 5 5040 5222
mp 4356 1272 5223
intro 5224
mp 4953 5024 5225
intro 5226
dne 5227
intro 5228
intro 5229
gen 5230
gen 5231
mp 4713 4951 5232
intro 5233
intro 5234
mp 4735 1272 1272
intro 5236
intro 5237
mp 4737 1272 5238
intro 5239
dne 5240
mp 4735 5235 5241
intro 5242
mp 4731 1272 1272
intro 5244
intro 5245
mp 4737 1272 5246
intro 5247
dne 5248
mp 4731 5243 5249
intro 5250
mp 4738 5251 1272
mp 4950 1272 5252
intro 5253
gen 5254
mp 4740 4943 5255
intro 5256
dne 5257
mp 4716 1272 5258
intro 5259
gen 5260
mp 4692 4709 5261
intro 5262
dne 5263
mp 4690 1272 5264
intro 5265
gen 5266
mp 4591 4679 5267
intro 5268
dne 5269
intro 5270
= 25 168
imp 5272 89
all 5273
imp 5274 89
imp 186 108
imp 5275 5276
spec 124 193 4885
spec 5277 17 5278
spec 102 1 1272
mp 102 5279 5280
mp 734 5281 1272
mp 634 5271 5282
intro 5283
intro 5284
gen 5285
mp 4615 4678 5286
mp 4594 4602 5287
intro 5288
intro 5289
intro 5290
gen 5291
gen 5292
gen 5293
gen 5294
mp 884 4581 5295
intro 5296
mp 289 1272 1272
intro 5298
intro 5299
mp 291 1272 5300
intro 5301
dne 5302
+ 5 284
= 5304 127
spec 4880 284 1272
* 5 308
+ 17 5307
= 5308 1
= 1 225
refl 127
law 5311
subst 5310 127 285 1272 5312
= 25 42
spec 15 5 1272
spec 5314 284 5315
subst 5309 285 127 5313 5316
mp 5305 5306 5317
intro 5318
mp 4882 1272 5319
intro 5320
gen 5321
mp 288 5303 5322
intro 5323
dne 5324
intro 5325
gen 5326
gen 5327
gen 5328
gen 5329
mp 851 5297 5330
intro 5331
= 7 127
imp 5333 89
all 5334
imp 5335 89
* 6 225
s 5337
* 5338 1
* 4718 17
s 5340
= 5339 5341
imp 5342 89
all 5343
imp 5344 89
imp 5336 5345
all 5346
imp 5347 89
all 5348
imp 204 683
imp 599 5350
all 5351
* 6 362
s 5353
* 5354 1
* 3250 17
s 5356
= 5355 5357
imp 5358 89
all 5359
imp 5360 89
imp 734 5361
all 5362
imp 5363 89
all 5364
imp 5365 89
imp 5352 5366
imp 675 5367
spec 751 17 1272
spec 5368 5 5369
mp 789 5370 1272
mp 796 5371 1272
= 386 4718
imp 5373 89
all 5374
imp 5375 89
+ 4723 112
= 5 5377
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
imp 5376 5382
imp 5383 89
imp 917 4356
imp 902 5385
all 5386
all 5387
imp 5388 89
imp 5384 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
* 308 5
s 5395
* 307 225
+ 5397 17
* 5396 5398
+ 225 5399
= 5400 314
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 312 5405
imp 5406 89
* 4753 112
s 5408
* 4752 481
+ 5410 127
* 5409 5411
+ 481 5412
= 5413 815
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 813 5418
imp 5419 89
imp 822 5420
imp 807 5421
all 5422
all 5423
imp 5424 89
imp 5407 5425
imp 5426 89
s 293
* 278 127
+ 5429 5
* 5428 5430
+ 127 5431
spec 5392 5432 1272
= 25 307
imp 5434 89
all 5435
imp 5436 89
imp 121 3484
spec 175 5 1272
spec 5438 278 5439
= 128 307
imp 5441 89
all 5442
imp 5443 89
= 25 127
imp 5445 89
all 5446
imp 5447 89
= 113 225
imp 5449 89
all 5450
imp 5451 89
imp 4128 121
imp 5452 5453
= 128 17
imp 5455 89
all 5456
imp 5457 89
imp 108 855
imp 5458 5459
all 5460
spec 125 5 1272
spec 5461 112 5462
spec 5454 278 5463
mp 5448 5464 1272
+ 3128 1
= 5466 307
imp 5467 89
all 5468
imp 5469 89
= 128 3128
imp 5471 89
all 5472
imp 5473 89
* 51 225
= 1601 5475
imp 5476 89
all 5477
imp 5478 89
+ 5475 1
= 5480 5
imp 5481 89
all 5482
imp 5483 89
imp 5484 4128
imp 5479 5485
= 2548 17
imp 5487 89
all 5488
imp 5489 89
imp 108 4139
imp 5490 5491
all 5492
spec 125 112 1272
spec 5493 3105 5494
spec 5486 278 5495
= 112 3105
imp 5110 4128
spec 110 112 1272
spec 5498 3105 5499
= 1 3128
spec 56 112 1272
refl 3105
law 5503
subst 5501 3105 112 5502 5504
mp 5497 5500 5505
mp 5474 5496 5506
= 128 127
imp 5508 89
all 5509
imp 5510 89
= 447 246
imp 5512 89
all 5513
imp 5514 89
= 447 223
imp 5516 89
all 5517
imp 5518 89
= 5480 231
imp 5520 89
all 5521
imp 5522 89
imp 4128 5523
imp 5519 5524
= 447 226
imp 5526 89
all 5527
imp 5528 89
+ 3143 1
= 5530 553
imp 5531 89
all 5532
imp 5533 89
imp 108 5534
imp 5529 5535
all 5536
= 5530 148
imp 5538 89
all 5539
imp 5540 89
imp 108 5541
imp 789 5542
all 5543
all 5544
spec 157 51 1272
spec 5545 168 5546
spec 5537 112 5547
spec 5525 112 5548
spec 451 17 1272
mp 5515 5549 5550
spec 92 112 1272
mp 5511 5551 5552
mp 5470 5507 5553
mp 5444 5465 5554
mp 5437 5440 5555
mp 312 1272 5556
* 1 5430
+ 5558 127
* 5559 279
+ 5560 5
= 5432 5561
spec 5402 5559 1272
s 766
* 5564 5398
+ 225 5565
* 1 5398
+ 5567 225
* 5568 308
+ 5569 17
= 5566 5570
* 4718 1
s 5572
* 4717 362
+ 5574 5
* 5573 5575
+ 362 5576
* 1 5575
+ 5578 362
* 5579 4718
+ 5580 5
= 5577 5581
all 5582
* 4753 1
s 5584
* 4752 17
+ 5586 5
* 5585 5587
+ 17 5588
* 1 5587
+ 5590 17
* 5591 4753
+ 5592 5
= 5589 5593
all 5594
all 5595
spec 764 278 1272
spec 5596 127 5597
spec 5583 5 5598
spec 5571 1 5599
mp 5562 5563 5600
intro 5601
mp 5404 5557 5602
intro 5603
mp 5407 1272 5604
* 809 1
= 5606 5412
imp 5607 89
all 5608
imp 5609 89
* 3824 1
= 5611 5
imp 5612 89
all 5613
imp 5614 89
+ 533 5
= 5616 3861
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 3860 5621
imp 5622 89
imp 5615 5623
imp 3868 5624
+ 5574 112
* 5341 5626
= 169 3870
imp 5628 89
all 5629
imp 5630 89
+ 3875 17
= 941 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5631 5637
imp 5638 89
* 3870 1
= 5640 5
imp 5641 89
all 5642
imp 5643 89
+ 941 5
= 5645 5632
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5631 5650
imp 5651 89
imp 5644 5652
imp 5639 5653
all 5654
= 169 4473
imp 5656 89
all 5657
imp 5658 89
+ 4478 17
= 1416 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 5659 5665
imp 5666 89
* 4473 1
= 5668 5
imp 5669 89
all 5670
imp 5671 89
+ 1416 5
= 5673 5660
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
imp 5659 5678
imp 5679 89
imp 5672 5680
imp 5667 5681
all 5682
all 5683
= 1504 314
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 312 5689
imp 5690 89
+ 1504 5
= 5692 314
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 312 5697
imp 5698 89
imp 770 5699
imp 5691 5700
all 5701
all 5702
all 5703
spec 784 362 1272
spec 5704 225 5705
spec 5684 5 5706
spec 5655 1 5707
spec 5625 5627 5708
mp 822 5709 1272
= 5606 5409
imp 5711 89
all 5712
imp 5713 89
* 476 481
s 5715
* 5716 127
s 5717
= 5611 5718
imp 5719 89
all 5720
imp 5721 89
* 5718 5
= 5611 5723
imp 5724 89
all 5725
imp 5726 89
imp 5722 5727
= 5640 17
imp 5729 89
all 5730
imp 5731 89
= 5640 69
imp 5733 89
all 5734
imp 5735 89
imp 5732 5736
all 5737
spec 619 5338 1272
spec 5738 5341 5739
spec 5728 5626 5740
= 7 362
imp 5742 89
all 5743
imp 5744 89
* 6 481
s 5746
* 5747 1
= 5748 5718
imp 5749 89
all 5750
imp 5751 89
imp 5745 5752
spec 5753 5 1272
mp 807 5754 1272
mp 5714 5741 5755
mp 5610 5710 5756
intro 5757
intro 5758
gen 5759
gen 5760
mp 5424 5605 5761
intro 5762
mp 5427 5433 5763
intro 5764
mp 5394 1272 5765
intro 5766
gen 5767
mp 5349 5372 5768
intro 5769
dne 5770
intro 5771
intro 5772
intro 5773
gen 5774
gen 5775
gen 5776
gen 5777
mp 846 5332 5778
intro 5779
mp 312 1272 1272
intro 5781
intro 5782
mp 320 1272 5783
intro 5784
dne 5785
mp 312 1272 5786
mp 318 1272 1272
intro 5788
intro 5789
mp 320 1272 5790
intro 5791
dne 5792
+ 362 17
= 5794 5377
imp 5795 89
all 5796
imp 5797 89
= 5572 17
imp 5799 89
all 5800
+ 481 112
+ 4758 127
= 5802 5803
imp 5804 89
all 5805
imp 5806 89
* 8 4718
+ 5808 112
= 5794 5809
spec 5805 8 1272
* 18 4753
+ 5812 127
= 1645 5813
* 5 4718
+ 5815 112
= 1 481
refl 362
law 5818
subst 5817 362 5816 1272 5819
* 17 4753
+ 5821 127
+ 5822 1
= 5823 5813
= 1 112
* 4753 5
= 1 5826
refl 5572
law 5828
subst 5827 5572 17 1272 5829
refl 17
law 5831
subst 5825 17 5572 5830 5832
+ 5822 5826
= 5834 1
* 127 225
* 1 5836
* 5 5836
+ 415 112
+ 5838 5839
+ 5 5840
+ 1447 5841
+ 5837 5842
+ 1 5843
= 1 5813
= 5813 1
+ 5838 415
+ 5 5847
+ 1447 5848
+ 5837 5849
+ 1 5850
+ 5851 112
* 225 362
* 5 5853
* 17 5853
* 17 362
+ 5855 5856
+ 17 5857
+ 363 5858
+ 5854 5859
+ 5 5860
+ 5861 127
= 5862 1
+ 5850 112
+ 1 5864
+ 5860 127
+ 5 5866
= 5867 8
= 5866 1
+ 5849 112
+ 5837 5870
+ 5859 127
+ 5854 5872
+ 5854 1
= 5873 5874
= 5872 1
+ 5848 112
+ 1447 5877
+ 5858 127
+ 363 5879
+ 363 1
= 5880 5881
= 5879 1
+ 5847 112
+ 5 5884
+ 5857 127
+ 17 5886
= 5887 25
+ 5857 1
+ 5856 1
+ 5855 5890
= 5889 5891
* 362 481
* 112 5893
+ 5894 5
+ 5895 1
+ 5894 8
= 5896 5897
all 5898
spec 23 5838 1272
spec 5899 415 5900
spec 5892 112 5901
refl 5885
law 5903
subst 5888 5884 5840 5902 5904
+ 5858 1
+ 17 5889
= 5906 5907
+ 112 8
= 159 5909
all 5910
spec 23 5 1272
spec 5911 5847 5912
spec 5908 112 5913
subst 5883 5885 5841 5905 5914
refl 5878
law 5916
subst 5882 5877 5841 5915 5917
+ 5859 1
+ 363 5906
= 5919 5920
* 17 481
+ 5922 5
+ 5923 1
+ 5922 8
= 5924 5925
all 5926
spec 23 1447 1272
spec 5927 5848 5928
spec 5921 112 5929
subst 5876 5878 5842 5918 5930
refl 5871
law 5932
subst 5875 5870 5842 5931 5933
+ 5860 1
+ 5854 5919
= 5935 5936
* 17 5893
+ 5938 5
+ 5939 1
+ 5938 8
= 5940 5941
all 5942
spec 23 5837 1272
spec 5943 5849 5944
spec 5937 112 5945
subst 5869 5871 5843 5934 5946
refl 5865
law 5948
subst 5868 5864 5843 5947 5949
+ 5861 1
+ 5 5935
= 5951 5952
spec 23 1 1272
spec 22 5850 5954
spec 5953 112 5955
subst 5863 5865 5844 5950 5956
+ 1 127
= 5813 5958
= 5812 1
+ 5836 225
+ 51 5961
* 13 5962
+ 5 17
+ 5853 362
+ 51 5965
* 5964 5966
= 5967 1
+ 5837 1447
+ 1 5969
+ 5970 5848
+ 5854 363
+ 5 5972
+ 5973 5858
= 5974 1
+ 5969 5848
+ 1 5976
+ 5972 5858
+ 5 5978
= 5979 8
+ 5972 1
+ 5854 5881
= 5981 5982
spec 5943 1447 5944
spec 5983 5848 5984
refl 5977
law 5986
subst 5980 5976 5850 5985 5987
+ 5973 1
+ 5 5981
= 5989 5990
spec 22 5969 5954
spec 5991 5848 5992
subst 5975 5977 5851 5988 5993
* 1 5962
* 5 5962
+ 5995 5996
* 5 5966
* 17 5966
+ 5998 5999
= 6000 1
+ 5970 5996
+ 5973 5999
= 6003 5989
= 5999 1
* 5 51
* 5 5961
+ 6006 6007
* 17 51
* 17 5965
+ 6009 6010
= 6011 1
+ 5 6007
+ 17 6010
= 6014 25
+ 5853 1
* 17 6016
+ 5855 70
= 6017 6018
* 112 8
+ 148 608
= 6020 6021
all 6022
spec 74 5 1272
spec 6023 5836 6024
spec 6019 225 6025
refl 6013
law 6027
subst 6015 6007 5847 6026 6028
+ 1 6010
= 6011 6030
refl 6008
law 6032
subst 6031 6006 5 2255 6033
subst 6012 6013 5848 6029 6034
* 17 447
+ 6009 70
= 6036 6037
spec 6023 51 6024
spec 6038 5961 6039
subst 6005 6008 5848 6035 6040
refl 6002
law 6042
subst 6004 5996 5848 6041 6043
+ 1 5999
= 6000 6045
= 5998 1
* 1 5961
+ 52 6048
* 5 5965
+ 6006 6050
= 6051 1
+ 1 6048
+ 5 6050
= 6054 8
* 5 6016
+ 5854 59
= 6056 6057
spec 74 1 1272
spec 73 5836 6059
spec 6058 225 6060
refl 6053
law 6062
subst 6055 6048 5969 6061 6063
+ 1 6050
= 6051 6065
spec 53 1 1272
refl 6049
law 6068
subst 6066 52 1 6067 6069
subst 6052 6053 5970 6064 6070
* 5 447
+ 6006 59
= 6072 6073
spec 73 51 6059
spec 6074 5961 6075
subst 6047 6049 5970 6071 6076
refl 5997
law 6078
subst 6046 5995 5970 6077 6079
subst 6001 6002 5971 6044 6080
* 5964 1
+ 59 70
= 6082 6083
spec 80 1 1272
spec 79 5 6085
spec 6084 5962 6086
subst 5968 5997 5971 6081 6087
subst 5968 5971 5851 5994 6088
* 13 4718
* 5964 4753
= 6091 6082
= 4753 1
+ 5961 51
+ 5965 51
= 6095 1
+ 51 225
+ 5836 6097
+ 5853 447
+ 51 6016
= 6099 6100
+ 5893 8
+ 5893 1
+ 5 6103
= 6102 6104
all 6105
spec 34 5836 1272
spec 6106 51 6107
spec 6101 225 6108
+ 5836 2580
+ 362 51
+ 5853 6111
= 6112 6016
+ 1 362
= 2548 6114
spec 15 225 1272
spec 6115 51 6116
refl 6110
law 6118
subst 6113 2580 6097 6117 6119
+ 5965 1
+ 5853 2548
= 6121 6122
+ 5893 5
+ 6124 1
= 6125 6102
all 6126
spec 23 5836 1272
spec 6127 225 6128
spec 6123 51 6129
subst 6096 6110 6098 6120 6130
subst 6096 6098 5962 6109 6131
s 5961
= 1 6095
+ 5961 0
s 6135
+ 5965 0
s 6137
= 6138 193
add0 5961
law 6140
refl 6136
law 6142
subst 6139 6135 5961 6141 6143
addS 5961 0
law 6145
subst 6096 6136 6133 6144 6146
refl 6094
law 6148
subst 6134 6094 6133 6147 6149
= 4753 193
= 4752 1
* 2566 225
* 6097 362
= 6154 1
+ 225 5836
spec 6115 5836 6116
+ 5475 5836
* 51 362
+ 6159 5853
+ 1 5853
= 6160 6161
spec 56 225 1272
refl 6158
law 6164
subst 6162 5475 225 6163 6165
* 6097 1
+ 55 1614
= 6167 6168
+ 51 5
* 6170 1
+ 55 59
= 6171 6172
all 6173
spec 80 51 1272
spec 6174 127 6175
spec 6169 225 6176
subst 6155 6158 6156 6166 6177
subst 6155 6156 5961 6157 6178
= 4752 2322
= 226 1
= 1 2580
= 2580 1
+ 127 0
s 6184
= 2166 193
add0 127
law 6187
refl 6185
law 6189
subst 6186 6184 127 6188 6190
addS 127 0
law 6192
subst 6183 6185 223 6191 6193
refl 2578
law 6195
subst 6182 2578 223 6194 6196
subst 6181 2578 2566 2583 6197
refl 4717
law 6199
subst 6180 223 2566 6198 6200
subst 6152 6153 5961 6179 6201
refl 4718
law 6203
subst 6151 4717 5961 6202 6204
subst 6093 6133 6094 6150 6205
subst 6093 6094 5962 6132 6206
refl 6090
law 6208
subst 6092 4718 5962 6207 6209
= 5812 4758
spec 5314 1 5315
refl 5808
law 6213
subst 6211 8 13 6212 6214
subst 5960 6090 5963 6210 6215
subst 5960 5963 5851 6089 6216
refl 5809
law 6218
subst 5959 5808 5851 6217 6219
subst 5846 5852 5844 5957 6220
subst 5845 5809 5844 6221 6219
+ 5841 5970
+ 5856 127
+ 5855 6224
+ 17 6225
+ 6226 5973
= 6227 1
+ 1447 5840
+ 5837 6229
+ 1 6230
+ 5 6231
+ 363 6225
+ 5854 6233
+ 5 6234
+ 17 6235
= 6236 1
+ 5 6230
+ 1 6238
+ 17 6234
+ 5 6240
= 6241 8
= 6240 1
+ 5 6229
+ 5837 6244
+ 17 6233
+ 5854 6246
= 6247 5874
+ 17 5881
+ 363 25
= 6249 6250
+ 5 113
= 5909 6252
all 6253
spec 34 5 1272
spec 6254 1447 6255
spec 6251 5840 6256
refl 6245
law 6258
subst 6248 6244 5842 6257 6259
+ 17 5874
+ 5854 25
= 6261 6262
spec 6254 5837 6255
spec 6263 6229 6264
subst 6243 6245 5843 6260 6265
refl 6239
law 6267
subst 6242 6238 5843 6266 6268
spec 6254 1 6255
spec 32 6230 6270
subst 6237 6239 5844 6269 6271
+ 5840 5970
+ 5 6273
+ 6225 5973
+ 17 6275
= 6276 25
= 6275 1
+ 1447 5839
+ 5837 6279
+ 1 6280
+ 5838 6281
+ 363 6224
+ 5854 6283
+ 5 6284
+ 5855 6285
= 6286 1
+ 5838 6280
+ 1 6288
+ 5855 6284
+ 5 6290
= 6291 8
= 6290 1
+ 5838 6279
+ 5837 6294
+ 5855 6283
+ 5854 6296
= 6297 5874
+ 5855 5881
+ 5855 1
+ 363 6300
= 6299 6301
+ 5894 1
+ 5 6303
= 5897 6304
all 6305
spec 34 5838 1272
spec 6306 1447 6307
spec 6302 5839 6308
refl 6295
law 6310
subst 6298 6294 6229 6309 6311
+ 5855 5874
+ 5854 6300
= 6313 6314
spec 6306 5837 6307
spec 6315 6279 6316
subst 6293 6295 6230 6312 6317
refl 6289
law 6319
subst 6292 6288 6230 6318 6320
+ 5855 8
+ 5 6300
= 6322 6323
spec 6306 1 6307
spec 6324 6280 6325
subst 6287 6289 6231 6321 6326
+ 5839 5970
+ 5838 6328
+ 6224 5973
+ 5855 6330
= 6331 6300
= 6330 1
+ 1447 112
+ 5837 6334
+ 1 6335
+ 415 6336
+ 363 127
+ 5854 6338
+ 5 6339
+ 5856 6340
= 6341 1
+ 415 6335
+ 1 6343
+ 5856 6339
+ 5 6345
= 6346 8
= 6345 1
+ 415 6334
+ 5837 6349
+ 5856 6338
+ 5854 6351
= 6352 5874
+ 5856 5881
+ 363 5890
= 6354 6355
* 112 481
+ 6357 8
+ 6357 1
+ 5 6359
= 6358 6360
all 6361
spec 34 415 1272
spec 6362 1447 6363
spec 6356 112 6364
refl 6350
law 6366
subst 6353 6349 6279 6365 6367
+ 5856 5874
+ 5854 5890
= 6369 6370
spec 6362 5837 6363
spec 6371 6334 6372
subst 6348 6350 6280 6368 6373
refl 6344
law 6375
subst 6347 6343 6280 6374 6376
+ 5856 8
+ 5 5890
= 6378 6379
spec 6362 1 6363
spec 6380 6335 6381
subst 6342 6344 6281 6377 6382
+ 112 5970
+ 415 6384
+ 127 5973
+ 5856 6386
= 6387 5890
= 6386 1
+ 112 5969
+ 1 6390
+ 127 5972
+ 5 6392
= 6393 8
= 6392 1
+ 112 1447
+ 5837 6396
+ 127 363
+ 5854 6398
= 6399 5874
= 128 5958
spec 15 112 1272
spec 6401 1447 6402
refl 6397
law 6404
subst 6400 6396 6334 6403 6405
+ 127 5874
+ 5854 128
= 6407 6408
+ 225 8
+ 5 1601
= 6410 6411
all 6412
spec 34 112 1272
spec 6413 5837 6414
spec 6409 1447 6415
subst 6395 6397 6335 6406 6416
refl 6391
law 6418
subst 6394 6390 6335 6417 6419
spec 6413 1 6414
spec 2573 5969 6421
subst 6389 6391 6336 6420 6422
refl 6385
law 6424
subst 6388 6384 6336 6423 6425
+ 6224 1
+ 5856 128
= 6427 6428
+ 6357 5
+ 6430 1
= 6431 6358
all 6432
spec 23 415 1272
spec 6433 112 6434
spec 6429 5970 6435
subst 6333 6385 6337 6426 6436
subst 6333 6337 6281 6383 6437
refl 6329
law 6439
subst 6332 6328 6281 6438 6440
+ 6225 1
+ 5855 6427
= 6442 6443
spec 5899 5839 5900
spec 6444 5970 6445
subst 6278 6329 6282 6441 6446
subst 6278 6282 6231 6327 6447
refl 6274
law 6449
subst 6277 6273 6231 6448 6450
+ 6226 1
+ 17 6442
= 6452 6453
spec 5911 5840 5912
spec 6454 5970 6455
subst 6228 6274 6232 6451 6456
subst 6228 6232 5844 6272 6457
+ 5841 5572
+ 6226 5826
= 6460 6452
= 5826 1
* 5962 1
* 5966 5
= 6464 1
* 5961 1
+ 55 6466
* 5965 5
+ 343 6468
= 6469 1
+ 1 6466
+ 5 6468
= 6472 8
= 6468 1
* 5836 1
+ 6475 1614
* 5853 5
+ 6477 1632
= 6478 1
+ 5837 1614
+ 5854 1632
= 6481 5874
= 1633 2322
spec 66 225 1272
spec 6483 1 6484
refl 6480
law 6486
subst 6482 1614 1447 6485 6487
+ 1 1632
= 6478 6489
= 6477 1
* 127 1447
* 225 363
= 6493 1
* 1393 225
* 415 1
* 5 1614
= 6496 6497
spec 85 127 2467
spec 6498 225 6499
* 2453 225
* 2481 362
= 6502 2322
spec 1615 1 1616
refl 6501
law 6505
subst 6503 2453 1393 6504 6506
= 1 6502
* 1632 1
* 362 59
= 6509 6510
all 6511
spec 86 127 1272
spec 6512 1 6513
spec 2484 225 6514
subst 6508 6501 6492 6515 6506
subst 6494 6501 6495 6507 6516
subst 6494 6495 5837 6500 6517
* 127 1614
* 225 1632
= 6520 1614
refl 6519
law 6522
subst 6521 1614 1447 6485 6523
* 5853 1
* 225 1633
= 6525 6526
spec 6512 225 6513
spec 6527 1 6528
subst 6491 6519 6492 6524 6529
subst 6491 6492 5837 6518 6530
refl 6476
law 6532
subst 6490 6475 5837 6531 6533
subst 6479 6480 5969 6488 6534
* 5965 1
+ 6525 1633
= 6536 6537
* 6124 1
* 5893 1
+ 6540 59
= 6539 6541
all 6542
spec 80 5836 1272
spec 6543 225 6544
spec 6538 1 6545
subst 6474 6476 5969 6535 6546
refl 6471
law 6548
subst 6473 6466 5969 6547 6549
+ 1 6468
= 6469 6551
spec 56 1 1272
refl 6467
law 6554
subst 6552 55 1 6553 6555
subst 6470 6471 5970 6550 6556
* 5966 1
+ 55 6536
= 6558 6559
spec 6174 5961 6175
spec 6560 1 6561
subst 6465 6467 5970 6557 6562
= 5826 64
subst 6564 4718 5962 6207 5829
subst 6462 6463 5970 6563 6565
refl 6459
law 6567
subst 6461 5572 5970 6566 6568
+ 1 5826
= 5834 6570
= 5822 1
= 5822 5958
= 5821 1
= 5821 70
refl 5815
law 6576
subst 6575 4718 5962 6207 6577
subst 6574 5996 5848 6041 6578
refl 5816
law 6580
subst 6573 5815 5848 6579 6581
subst 6572 5877 5841 5915 6582
+ 5816 5572
refl 6584
law 6585
subst 6571 5816 5841 6583 6586
subst 5835 6459 6223 6569 6587
subst 5835 6223 5844 6458 6588
subst 5835 5844 5809 6222 6589
subst 5824 5572 17 5833 6590
subst 5814 5816 362 5820 6591
mp 5810 5811 6592
intro 6593
mp 5807 1272 6594
intro 6595
gen 6596
mp 5801 1272 6597
intro 6598
dne 6599
mp 5798 1272 6600
intro 6601
gen 6602
mp 317 5793 6603
intro 6604
dne 6605
mp 775 5787 6606
intro 6607
intro 6608
intro 6609
gen 6610
gen 6611
gen 6612
gen 6613
gen 6614
mp 785 5780 6615
intro 6616
+ 1757 17
* 885 6618
+ 112 6619
= 6620 1
* 5 112
* 1 6622
* 17 112
* 1 6624
* 112 112
* 17 6626
* 1 6627
+ 17 6624
+ 5 6629
+ 6628 6630
+ 6625 6631
+ 6623 6632
+ 64 6633
* 5 6618
+ 6635 112
* 6636 223
+ 6637 17
= 1 6638
= 6638 1
+ 6628 6629
+ 6625 6641
+ 6623 6642
+ 64 6643
+ 6644 5
* 5 17
* 5 1590
* 112 127
* 5 6648
* 127 127
* 112 6650
* 5 6651
+ 112 6648
+ 6652 6653
+ 6649 6654
+ 6647 6655
+ 6646 6656
+ 6657 17
= 6658 1
+ 6643 5
+ 64 6660
+ 6656 17
+ 6646 6662
+ 6646 1
= 6663 6664
= 6662 1
+ 6642 5
+ 6623 6667
+ 6655 17
+ 6647 6669
+ 6647 1
= 6670 6671
= 6669 1
+ 6641 5
+ 6625 6674
+ 6654 17
+ 6649 6676
+ 6649 1
= 6677 6678
= 6676 1
+ 6629 5
+ 6628 6681
+ 6653 17
+ 6652 6683
+ 6652 1
= 6684 6685
= 6683 1
+ 5 6624
+ 17 6688
+ 112 25
+ 17 113
= 6690 6691
spec 2574 5 2575
spec 6692 6624 6693
+ 6624 5
+ 17 6695
+ 6648 17
+ 112 6697
= 6698 113
+ 6648 1
+ 1 6648
= 6700 6701
spec 15 6624 1272
spec 6702 5 6703
refl 6696
law 6705
subst 6699 6695 6688 6704 6706
+ 6653 1
+ 112 6700
= 6708 6709
spec 2593 6624 2594
spec 6710 5 6711
subst 6687 6696 6689 6707 6712
subst 6687 6689 6630 6694 6713
refl 6682
law 6715
subst 6686 6681 6630 6714 6716
+ 6654 1
+ 6652 6708
= 6718 6719
* 225 225
* 127 6721
* 17 6722
+ 6723 5
+ 6724 1
+ 6723 8
= 6725 6726
all 6727
spec 23 6628 1272
spec 6728 6629 6729
spec 6720 5 6730
subst 6680 6682 6631 6717 6731
refl 6675
law 6733
subst 6679 6674 6631 6732 6734
+ 6655 1
+ 6649 6718
= 6736 6737
* 17 5836
+ 6739 5
+ 6740 1
+ 6739 8
= 6741 6742
all 6743
spec 23 6625 1272
spec 6744 6641 6745
spec 6738 5 6746
subst 6673 6675 6632 6735 6747
refl 6668
law 6749
subst 6672 6667 6632 6748 6750
+ 6656 1
+ 6647 6736
= 6752 6753
* 17 991
+ 6755 5
+ 6756 1
+ 6755 8
= 6757 6758
all 6759
spec 23 6623 1272
spec 6760 6642 6761
spec 6754 5 6762
subst 6666 6668 6633 6751 6763
refl 6661
law 6765
subst 6665 6660 6633 6764 6766
+ 6657 1
+ 6646 6752
= 6768 6769
+ 6695 1
+ 6624 8
= 6771 6772
all 6773
spec 23 64 1272
spec 6774 6643 6775
spec 6770 5 6776
subst 6659 6661 6634 6767 6777
= 6638 42
= 6637 1
+ 6625 17
+ 64 6781
* 6782 1597
+ 6649 112
+ 6646 6784
* 6785 2566
= 6786 1
+ 64 6623
+ 6788 6642
+ 6646 6647
+ 6790 1
+ 6646 6671
= 6791 6792
spec 6774 6623 6775
spec 6793 6642 6794
* 64 1597
* 6781 1597
+ 6796 6797
* 6646 2566
* 6784 2566
+ 6799 6800
= 6801 1
+ 6788 6797
+ 6790 6800
= 6804 6791
= 6800 1
+ 6625 6628
+ 6807 6629
+ 6649 6652
+ 6809 1
+ 6649 6685
= 6810 6811
spec 6744 6628 6745
spec 6812 6629 6813
* 6625 1597
* 17 1597
+ 6815 6816
* 6649 2566
* 112 2566
+ 6818 6819
= 6820 1
+ 6807 6816
+ 6809 6819
= 6823 6810
= 6819 1
+ 6009 6624
* 112 51
+ 6827 6648
= 6828 6701
spec 53 17 1272
refl 6826
law 6831
subst 6829 6009 17 6830 6832
* 112 447
+ 6827 608
= 6834 6835
* 127 8
+ 2448 2453
= 6837 6838
all 6839
spec 74 17 1272
spec 6840 51 6841
spec 6836 112 6842
subst 6825 6826 6629 6833 6843
refl 6822
law 6845
subst 6824 6816 6629 6844 6846
+ 1 6819
= 6820 6848
= 6818 1
* 6625 51
* 6625 112
+ 6851 6852
* 6649 51
* 6649 127
+ 6854 6855
= 6856 1
+ 6625 6852
+ 6649 6855
= 6859 6678
= 6855 1
* 6624 112
* 1 6862
* 6648 127
* 5 6864
= 6865 59
* 6648 1
* 112 2453
= 6867 6868
all 2480
spec 86 17 1272
spec 6870 112 6871
spec 6869 112 6872
refl 6863
law 6874
subst 6866 6862 6627 6873 6875
* 6649 1
* 5 6867
= 6877 6878
spec 85 6624 2467
spec 6879 112 6880
subst 6861 6863 6628 6876 6881
refl 6858
law 6883
subst 6860 6852 6628 6882 6884
+ 1 6855
= 6856 6886
spec 53 6625 1272
refl 6853
law 6889
subst 6887 6851 6625 6888 6890
subst 6857 6858 6807 6885 6891
* 6649 447
+ 6854 6877
= 6893 6894
* 6739 8
* 6739 5
* 6739 1
+ 6897 6898
= 6896 6899
all 6900
spec 74 6625 1272
spec 6901 51 6902
spec 6895 112 6903
subst 6850 6853 6807 6892 6904
refl 6817
law 6906
subst 6849 6815 6807 6905 6907
subst 6821 6822 6808 6847 6908
* 6784 1
+ 6877 608
= 6910 6911
* 6740 1
+ 6898 59
= 6913 6914
all 6915
spec 80 6625 1272
spec 6916 17 6917
spec 6912 1597 6918
subst 6806 6817 6808 6909 6919
subst 6806 6808 6642 6814 6920
refl 6803
law 6922
subst 6805 6797 6642 6921 6923
+ 1 6800
= 6801 6925
= 6799 1
* 64 51
* 64 112
+ 6928 6929
* 6646 51
* 6646 127
+ 6931 6932
= 6933 1
+ 64 6929
+ 6646 6932
= 6936 6664
* 6646 1
* 5 70
= 6938 6939
spec 85 5 2467
spec 6940 112 6941
refl 6935
law 6943
subst 6937 6929 6623 6942 6944
+ 1 6932
= 6933 6946
spec 53 64 1272
refl 6930
law 6949
subst 6947 6928 64 6948 6950
subst 6934 6935 6788 6945 6951
* 6646 447
+ 6931 6938
= 6953 6954
* 6624 8
* 6624 5
* 6624 1
+ 6957 6958
= 6956 6959
all 6960
spec 74 64 1272
spec 6961 51 6962
spec 6955 112 6963
subst 6927 6930 6788 6952 6964
refl 6798
law 6966
subst 6926 6796 6788 6965 6967
subst 6802 6803 6789 6924 6968
* 6785 1
+ 6938 6910
= 6970 6971
* 6695 1
+ 6958 59
= 6973 6974
all 6975
spec 80 64 1272
spec 6976 6781 6977
spec 6972 1597 6978
subst 6787 6798 6789 6969 6979
subst 6787 6789 6644 6795 6980
* 6782 246
* 6785 223
= 6983 6970
= 223 1
spec 6401 51 6402
= 1 2578
= 2578 1
= 6185 193
add0 112
law 6990
refl 1655
law 6992
subst 6989 1654 112 6991 6993
addS 112 0
law 6995
subst 6988 1655 246 6994 6996
refl 1649
law 6998
subst 6987 1649 246 6997 6999
subst 6985 1649 1597 6986 7000
refl 6982
law 7002
subst 6984 246 1597 7001 7003
* 1 223
= 6637 7005
= 6636 1
+ 64 6625
+ 7008 17
+ 6646 6649
+ 7010 1
+ 6646 6678
= 7011 7012
spec 6774 6625 6775
spec 7013 17 7014
= 6636 1645
= 6635 1
* 1 6688
* 5 25
+ 6646 59
= 7019 7020
spec 73 5 6059
spec 7021 6624 7022
= 6635 59
= 6618 1
= 6618 42
spec 2471 17 2472
refl 754
law 7028
subst 7026 664 6624 7027 7029
subst 7025 6695 6688 6704 7030
refl 757
law 7032
subst 7024 754 6688 7031 7033
subst 7017 7018 7008 7023 7034
refl 758
law 7036
subst 7016 757 7008 7035 7037
subst 7007 7009 6782 7015 7038
refl 759
law 7040
subst 7006 758 6782 7039 7041
subst 6780 6982 6783 7004 7042
subst 6780 6783 6644 6981 7043
refl 760
law 7045
subst 6779 759 6644 7044 7046
subst 6640 6645 6634 6778 7047
subst 6639 760 6634 7048 7046
+ 6628 6688
+ 6625 7050
+ 6623 7051
+ 64 7052
+ 17 7053
+ 17 6648
+ 6652 7055
+ 6649 7056
+ 6647 7057
+ 6646 7058
+ 112 7059
= 7060 1
+ 17 7052
+ 64 7062
+ 112 7058
+ 6646 7064
= 7065 6664
= 7064 1
+ 17 7051
+ 6623 7068
+ 112 7057
+ 6647 7070
= 7071 6671
= 7070 1
+ 17 7050
+ 6625 7074
+ 112 7056
+ 6649 7076
= 7077 6678
= 7076 1
+ 6628 6689
+ 112 7055
+ 6652 7081
= 7082 6685
refl 7080
law 7084
subst 7083 6689 6630 6694 7085
+ 112 6685
+ 6652 113
= 7087 7088
spec 2574 6628 2575
spec 7089 6688 7090
subst 7079 7080 6631 7086 7091
refl 7075
law 7093
subst 7078 7074 6631 7092 7094
+ 112 6678
+ 6649 113
= 7096 7097
spec 2574 6625 2575
spec 7098 7050 7099
subst 7073 7075 6632 7095 7100
refl 7069
law 7102
subst 7072 7068 6632 7101 7103
+ 112 6671
+ 6647 113
= 7105 7106
spec 2574 6623 2575
spec 7107 7051 7108
subst 7067 7069 6633 7104 7109
refl 7063
law 7111
subst 7066 7062 6633 7110 7112
+ 112 6664
+ 6646 113
= 7114 7115
spec 2574 64 2575
spec 7116 7052 7117
subst 7061 7063 6634 7113 7118
= 6620 113
= 6619 1
+ 1 580
+ 51 7122
* 7123 6688
+ 5 2463
+ 51 7125
* 7126 7055
= 7127 1
+ 6623 6807
+ 64 7129
+ 6688 7130
+ 6647 6809
+ 6646 7132
+ 7055 7133
= 7134 1
+ 6628 6624
+ 6625 7136
+ 6623 7137
+ 64 7138
+ 5 7139
+ 6652 6648
+ 6649 7141
+ 6647 7142
+ 6646 7143
+ 17 7144
= 7145 1
+ 5 7138
+ 64 7147
+ 17 7143
+ 6646 7149
= 7150 6664
= 7149 1
+ 5 7137
+ 6623 7153
+ 17 7142
+ 6647 7155
= 7156 6671
= 7155 1
+ 5 7136
+ 6625 7159
+ 17 7141
+ 6649 7161
= 7162 6678
+ 17 6685
+ 6652 25
= 7164 7165
spec 6254 6628 6255
spec 7166 6624 7167
refl 7160
law 7169
subst 7163 7159 7050 7168 7170
+ 17 6678
+ 6649 25
= 7172 7173
spec 6254 6625 6255
spec 7174 7136 7175
subst 7158 7160 7051 7171 7176
refl 7154
law 7178
subst 7157 7153 7051 7177 7179
+ 17 6671
+ 6647 25
= 7181 7182
spec 6254 6623 6255
spec 7183 7137 7184
subst 7152 7154 7052 7180 7185
refl 7148
law 7187
subst 7151 7147 7052 7186 7188
+ 17 6664
+ 6646 25
= 7190 7191
spec 6254 64 6255
spec 7192 7138 7193
subst 7146 7148 7053 7189 7194
+ 6624 7130
+ 5 7196
+ 6648 7133
+ 17 7198
= 7199 25
= 7198 1
+ 6624 7129
+ 64 7202
+ 6648 7132
+ 6646 7204
= 7205 6664
= 7204 1
+ 6624 6807
+ 6623 7208
+ 6648 6809
+ 6647 7210
= 7211 6671
= 7210 1
+ 6624 6628
+ 6625 7214
+ 6648 6652
+ 6649 7216
= 7217 6678
spec 6702 6628 6703
refl 7215
law 7220
subst 7218 7214 7136 7219 7221
+ 6648 6678
+ 6649 6700
= 7223 7224
+ 5836 8
+ 5836 1
+ 5 7227
= 7226 7228
all 7229
spec 34 6624 1272
spec 7230 6625 7231
spec 7225 6628 7232
subst 7213 7215 7137 7222 7233
refl 7209
law 7235
subst 7212 7208 7137 7234 7236
+ 6648 6671
+ 6647 6700
= 7238 7239
spec 7230 6623 7231
spec 7240 6807 7241
subst 7207 7209 7138 7237 7242
refl 7203
law 7244
subst 7206 7202 7138 7243 7245
+ 6648 6664
+ 6646 6700
= 7247 7248
spec 7230 64 7231
spec 7249 7129 7250
subst 7201 7203 7139 7246 7251
refl 7197
law 7253
subst 7200 7196 7139 7252 7254
+ 7055 1
+ 17 6700
= 7256 7257
spec 5911 6624 5912
spec 7258 7130 7259
subst 7135 7197 7140 7255 7260
subst 7135 7140 7053 7195 7261
* 51 6688
* 7122 6688
+ 7263 7264
* 51 7055
* 7125 7055
+ 7266 7267
= 7268 1
+ 6688 7264
+ 7055 7267
= 7271 7256
= 7267 1
+ 6623 6628
+ 7008 7274
+ 6647 6652
+ 7010 7276
= 7277 1
+ 6625 7274
+ 64 7279
+ 6649 7276
+ 6646 7281
= 7282 6664
+ 6649 6671
+ 6647 6678
= 7284 7285
+ 6739 1
+ 5 7287
= 6742 7288
all 7289
spec 34 6625 1272
spec 7290 6623 7291
spec 7286 6628 7292
refl 7280
law 7294
subst 7283 7279 7129 7293 7295
spec 7013 7274 7014
subst 7278 7280 7130 7296 7297
* 580 6688
+ 7018 7299
* 5 7055
* 2463 7055
+ 7301 7302
= 7303 1
+ 7008 7299
+ 7010 7302
= 7306 7011
= 7302 1
* 580 5
* 580 6624
+ 7309 7310
* 2463 17
* 2463 6648
+ 7312 7313
= 7314 1
+ 6623 7310
+ 6647 7313
= 7317 6671
= 7313 1
* 112 6624
* 1 7320
* 127 6648
* 5 7322
= 7323 59
= 7322 1
* 664 112
* 1757 127
= 7327 1393
refl 7326
law 7329
subst 7328 664 6624 7027 7330
= 1 7327
* 1757 1
* 127 608
= 7333 7334
spec 2485 17 2486
spec 7335 112 7336
subst 7332 7326 7320 7337 7330
subst 7325 7326 6862 7331 7338
subst 7325 6862 6627 6873 7339
refl 7321
law 7341
subst 7324 7320 6627 7340 7342
spec 2466 6624 2468
subst 7319 7321 6628 7343 7344
refl 7316
law 7346
subst 7318 7310 6628 7345 7347
+ 1 7313
= 7314 7349
= 7312 1
* 1 148
* 5 146
= 7353 59
spec 2471 5 2472
refl 7352
law 7356
subst 7354 148 6622 7355 7357
spec 2466 5 2468
subst 7351 7352 6623 7358 7359
refl 7311
law 7361
subst 7350 7309 6623 7360 7362
subst 7315 7316 7274 7348 7363
* 2463 25
+ 7312 2464
= 7365 7366
* 17 225
* 7368 8
* 7368 5
* 7368 1
+ 7370 7371
= 7369 7372
all 7373
spec 74 580 1272
spec 7374 5 7375
spec 7367 6624 7376
subst 7308 7311 7274 7364 7377
refl 7305
law 7379
subst 7307 7299 7274 7378 7380
+ 1 7302
= 7303 7382
refl 7300
law 7384
subst 7383 7018 7008 7023 7385
subst 7304 7305 7275 7381 7386
* 7125 1
+ 59 2464
= 7388 7389
spec 79 580 6085
spec 7390 6688 7391
subst 7273 7300 7275 7387 7392
subst 7273 7275 7130 7298 7393
refl 7270
law 7395
subst 7272 7264 7130 7394 7396
+ 1 7267
= 7268 7398
= 7266 1
* 51 6624
+ 343 7401
* 51 6648
+ 3143 7403
= 7404 1
+ 5 7401
+ 17 7403
= 7407 25
spec 56 6624 1272
refl 7406
law 7410
subst 7408 7401 6624 7409 7411
+ 1 7403
= 7404 7413
spec 56 5 1272
refl 7402
law 7416
subst 7414 343 5 7415 7417
subst 7405 7406 6688 7412 7418
* 51 25
+ 3143 55
= 7420 7421
* 51 8
+ 343 55
= 7423 7424
all 7425
spec 74 51 1272
spec 7426 5 7427
spec 7422 6624 7428
subst 7400 7402 6688 7419 7429
refl 7265
law 7431
subst 7399 7263 6688 7430 7432
subst 7269 7270 7131 7397 7433
* 7126 1
+ 55 7388
= 7435 7436
spec 6174 7122 6175
spec 7437 6688 7438
subst 7128 7265 7131 7434 7439
subst 7128 7131 7053 7262 7440
* 7123 754
* 7126 6618
= 7443 7435
refl 7442
law 7445
subst 7444 754 6688 7031 7446
* 1 6618
= 6619 7448
= 885 1
+ 7122 51
+ 7125 51
= 7452 1
+ 51 580
+ 1 7454
+ 5 447
+ 51 8
= 7456 7457
spec 34 1 1272
spec 33 51 7459
spec 7458 580 7460
+ 580 51
+ 1 7462
+ 2463 51
+ 5 7464
= 7465 8
+ 2463 1
+ 1 2463
= 7467 7468
spec 15 580 1272
spec 7469 51 7470
refl 7463
law 7472
subst 7466 7462 7454 7471 7473
+ 7125 1
+ 5 7467
= 7475 7476
spec 22 580 5954
spec 7477 51 7478
subst 7453 7463 7455 7474 7479
subst 7453 7455 7123 7461 7480
s 7122
= 1 7452
+ 7122 0
s 7484
+ 7125 0
s 7486
= 7487 193
add0 7122
law 7489
refl 7485
law 7491
subst 7488 7484 7122 7490 7492
addS 7122 0
law 7494
subst 7453 7485 7482 7493 7495
refl 7451
law 7497
subst 7483 7451 7482 7496 7498
= 885 193
= 231 1
* 1597 1
* 2566 5
= 7503 1
+ 55 608
+ 343 2448
= 7506 1
+ 1 608
+ 5 2448
= 7509 8
refl 7508
law 7511
subst 7510 608 580 2473 7512
+ 1 2448
= 7506 7514
refl 7505
law 7516
subst 7515 55 1 6553 7517
subst 7507 7508 7122 7513 7518
* 2566 1
+ 55 2453
= 7520 7521
spec 6174 112 6175
spec 7522 1 7523
subst 7504 7505 7122 7519 7524
= 231 64
refl 251
law 7527
subst 7526 246 1597 7001 7528
subst 7501 7502 7122 7525 7529
refl 753
law 7531
subst 7500 251 7122 7530 7532
subst 7450 7482 7451 7499 7533
subst 7450 7451 7123 7481 7534
refl 755
law 7536
subst 7449 753 7123 7535 7537
subst 7121 7442 7124 7447 7538
subst 7121 7124 7053 7441 7539
refl 756
law 7541
subst 7120 755 7053 7540 7542
subst 6621 7054 6634 7119 7543
subst 6621 6634 760 7049 7544
gen 7545
gen 7546
gen 7547
gen 7548
mp 765 6617 7549
intro 7550
imp 734 5345
all 7552
imp 7553 89
all 7554
imp 7555 89
imp 204 7556
all 7557
spec 7557 1 1272
spec 92 1 1272
mp 92 7559 7560
intro 7561
imp 263 5345
all 7563
imp 7564 89
all 7565
imp 7566 89
imp 219 7567
imp 7557 7568
all 7569
= 7 0
imp 7571 89
all 7572
imp 7573 89
imp 7574 743
all 7575
imp 7576 89
all 7577
imp 7578 89
imp 97 7579
ind 7557
* 6 112
s 7582
* 7583 1
* 279 0
s 7585
= 7584 7586
imp 7587 89
all 7588
imp 7589 89
imp 7574 7590
all 7591
spec 7577 0 1272
spec 181 1 1272
imp 97 186
imp 361 7595
= 386 17
imp 7597 89
all 7598
imp 7599 89
imp 108 3235
imp 7600 7601
all 7602
spec 125 193 1272
spec 7603 0 7604
spec 7596 1 7605
mp 7574 7606 1272
spec 97 1 1272
mp 97 7607 7608
mp 180 7594 7609
intro 7610
dne 7611
intro 7612
gen 7613
mp 7592 7593 7614
intro 7615
intro 7616
mp 7580 7581 7617
spec 5277 5 5278
mp 102 7619 5280
mp 219 7620 1272
mp 204 1272 7621
= 7 223
imp 7623 89
all 7624
imp 7625 89
* 4753 17
s 7627
= 5355 7628
imp 7629 89
all 7630
imp 7631 89
imp 7626 7632
all 7633
imp 7634 89
all 7635
imp 7636 89
* 695 5
= 7638 5573
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
= 113 112
imp 7645 89
all 7646
imp 7647 89
* 809 5
= 7649 5585
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 5336 7656
imp 5511 7657
imp 4751 7658
imp 4744 7659
imp 4294 4801
imp 599 7661
all 7662
* 904 5
s 5611
= 7664 7665
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 219 7672
imp 4882 7673
imp 7663 7674
imp 4797 7675
all 7676
= 447 481
imp 7678 89
all 7679
imp 7680 89
= 59 533
imp 7682 89
all 7683
imp 7684 89
imp 679 7685
imp 599 7686
all 7687
* 936 5
* 3969 1
s 7690
= 7689 7691
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 219 7698
imp 690 7699
imp 7688 7700
imp 7681 7701
all 7702
all 7703
spec 711 112 1272
spec 7704 17 7705
spec 7677 17 7706
spec 7660 5 7707
mp 675 7708 1272
mp 686 7709 1272
spec 92 17 1272
mp 7648 7710 7711
mp 958 7712 1272
= 7 226
imp 7714 89
all 7715
imp 7716 89
* 5716 17
s 7718
= 5748 7719
imp 7720 89
all 7721
imp 7722 89
imp 7717 7723
all 7724
imp 7725 89
all 7726
imp 7727 89
= 7 476
imp 7729 89
all 7730
imp 7731 89
* 5026 1
* 5057 17
s 7734
= 7733 7735
imp 7736 89
all 7737
imp 7738 89
imp 7732 7739
all 7740
imp 7741 89
all 7742
imp 7743 89
* 127 7719
+ 7745 17
* 5716 7746
s 7747
= 5748 7748
imp 7749 89
all 7750
imp 7751 89
imp 7717 7752
all 7753
* 17 5573
+ 7755 1
spec 7742 7756 1272
* 936 1
= 7758 5
imp 7759 89
all 7760
imp 7761 89
s 5826
* 5409 7763
* 112 7763
+ 7765 5
* 4753 7766
s 7767
= 1 7748
* 5716 1
s 7770
* 127 7771
+ 7772 1
* 5716 7773
s 7774
* 5718 7771
= 7775 7776
* 5057 1
s 7778
* 5 7779
+ 7780 1
* 5057 7781
s 7782
* 5057 5
s 7784
* 7785 7779
= 7783 7786
all 7787
spec 722 4753 1272
spec 7788 112 7789
spec 7777 5 7790
refl 7768
law 7792
subst 7769 7768 7764 7791 7793
= 1 127
imp 7795 89
* 5718 7719
= 5748 7797
imp 7798 89
all 7799
imp 7800 89
* 5057 225
s 7802
= 7758 7803
imp 7804 89
all 7805
imp 7806 89
* 7803 5
= 7758 7808
imp 7809 89
all 7810
imp 7811 89
imp 7807 7812
= 5668 17
imp 7814 89
all 7815
imp 7816 89
= 5668 69
imp 7818 89
all 7819
imp 7820 89
imp 7817 7821
all 7822
* 193 362
s 7824
spec 619 7825 1272
spec 7823 5409 7826
spec 7813 7763 7827
= 7 225
imp 7829 89
all 7830
imp 7831 89
= 7733 7803
imp 7833 89
all 7834
imp 7835 89
imp 5745 7836
spec 7837 1 1272
spec 210 1 1272
spec 209 127 7839
spec 622 1 1272
spec 621 127 7841
mp 7717 7842 1272
mp 4132 7840 7843
mp 7796 7844 1272
mp 7832 7838 7845
mp 5752 7828 7846
mp 7801 1272 7847
intro 7848
* 5057 112
s 7850
* 7803 7851
= 7733 7852
imp 7853 89
all 7854
imp 7855 89
subst 1256 1 127 1272 1277
* 476 533
s 7858
* 7859 1
= 7860 5
imp 7861 89
all 7862
imp 7863 89
* 7763 5409
= 1 7797
* 5718 1
* 1 5718
= 7867 7868
spec 66 5409 1272
spec 7869 7763 7870
refl 7764
law 7872
subst 7866 7764 7865 7871 7873
* 3939 1
= 7875 7719
imp 7876 89
all 7877
imp 7878 89
= 7860 7851
imp 7880 89
all 7881
imp 7882 89
* 7851 5
= 7860 7884
imp 7885 89
all 7886
imp 7887 89
imp 7883 7888
* 1323 941
s 7890
* 7891 1
= 7892 17
imp 7893 89
all 7894
imp 7895 89
= 7892 69
imp 7897 89
all 7898
imp 7899 89
imp 7896 7900
all 7901
spec 619 3910 1272
spec 7902 7763 7903
spec 7889 5409 7904
* 3910 17
= 7906 7763
spec 7877 17 1272
mp 7907 7908 1272
intro 7909
mp 7879 7905 7910
subst 7864 7865 7764 7874 7911
subst 7856 127 1 7857 7912
mp 7801 1272 7913
intro 7914
mp 7796 7849 7915
intro 7916
dne 7917
subst 7762 7764 7768 7794 7918
intro 7919
gen 7920
mp 7754 7757 7921
intro 7922
mp 7744 1272 7923
intro 7924
gen 7925
mp 7641 1272 7926
intro 7927
dne 7928
mp 7728 1272 7929
intro 7930
gen 7931
mp 7644 7713 7932
intro 7933
dne 7934
mp 7637 1272 7935
intro 7936
gen 7937
mp 7555 7622 7938
intro 7939
dne 7940
intro 7941
intro 7942
gen 7943
mp 7570 7618 7944
mp 7558 7562 7945
intro 7946
intro 7947
gen 7948
gen 7949
mp 752 7551 7950
intro 7951
s 148
* 17 7953
+ 7954 5
* 112 7955
s 7956
= 7957 1
* 17 17
* 5 7959
* 1 7960
* 1 17
+ 7962 6646
+ 7961 7963
+ 51 7964
s 664
* 7966 7953
= 1 7967
= 7967 1
+ 51 6646
+ 51 7962
* 7970 7971
+ 51 6624
+ 51 6622
* 7973 7974
= 7975 1
+ 7961 6646
+ 7971 7977
* 5 6627
+ 7979 6624
+ 7974 7980
= 7981 1
+ 7962 7977
+ 51 7983
+ 6622 7980
+ 51 7985
= 7986 447
+ 7979 1
+ 6622 7988
+ 6622 1
+ 7979 7990
= 7989 7991
+ 1590 8
+ 1590 1
+ 5 7994
= 7993 7995
all 7996
spec 34 7962 1272
spec 7997 7961 7998
spec 7992 6646 7999
refl 7984
law 8001
subst 7987 7983 7964 8000 8002
+ 7974 1
+ 51 7990
= 8004 8005
+ 6170 1
= 8007 7457
all 8008
spec 23 51 1272
spec 8009 7962 8010
spec 8006 7977 8011
subst 7982 7984 7965 8003 8012
* 51 7971
* 6646 7971
+ 8014 8015
* 51 7974
* 6624 7974
+ 8017 8018
= 8019 1
+ 7971 8015
+ 7974 8018
= 8022 8004
= 8018 1
+ 6646 7961
+ 6624 1
+ 1 6624
= 8026 8027
spec 15 6646 1272
spec 8028 7961 8029
* 6646 7962
+ 6931 8031
* 6624 51
* 6624 6622
+ 8033 8034
= 8035 1
+ 6646 8031
+ 6624 8034
= 8038 8026
= 8034 1
* 1 7959
* 5 8041
* 5 6626
* 17 8043
= 8044 1
* 64 7959
spec 6940 7959 6941
* 59 7959
* 69 6626
* 1 6626
= 8049 8050
= 70 7962
spec 66 5 1272
spec 8052 1 8053
refl 8048
law 8055
subst 8051 59 64 8054 8056
= 1 8049
* 148 1
* 112 59
= 8059 8060
all 8061
spec 86 5 1272
spec 8062 1 8063
spec 84 7959 8064
subst 8058 8048 8042 8065 8056
subst 8045 8048 8046 8057 8066
subst 8045 8046 7961 8047 8067
* 17 7962
* 5 8069
* 112 6622
* 17 8071
= 8072 70
= 8071 1
* 7962 17
* 6622 1
* 5 608
= 8076 8077
spec 85 17 2467
spec 8078 17 8079
* 70 17
* 148 112
= 8082 580
= 608 580
spec 66 17 1272
spec 8084 1 8085
refl 8081
law 8087
subst 8083 70 7962 8086 8088
= 1 8082
spec 6870 1 6871
spec 8061 17 8091
subst 8090 8081 8069 8092 8088
subst 8074 8081 8075 8089 8093
subst 8074 8075 8041 8080 8094
refl 8070
law 8096
subst 8073 8069 8041 8095 8097
* 17 608
= 6958 8099
spec 8062 17 8063
spec 8100 7962 8101
subst 8040 8070 8042 8098 8102
subst 8040 8042 7961 8068 8103
refl 8037
law 8105
subst 8039 8031 7961 8104 8106
+ 1 8034
= 8035 8108
spec 53 6646 1272
refl 8032
law 8111
subst 8109 6931 6646 8110 8112
subst 8036 8037 8025 8107 8113
* 6624 447
+ 8033 6958
= 8115 8116
* 6648 8
* 6648 5
+ 8119 6867
= 8118 8120
all 8121
spec 74 6646 1272
spec 8122 51 8123
spec 8117 7962 8124
subst 8024 8032 8025 8114 8125
subst 8024 8025 7977 8030 8126
refl 8021
law 8128
subst 8023 8015 7977 8127 8129
+ 1 8018
= 8019 8131
= 8017 1
* 51 51
* 51 7962
+ 8134 8135
* 51 6622
+ 8134 8137
= 8138 1
+ 51 8135
+ 51 8137
= 8141 447
spec 56 7962 1272
refl 8140
law 8144
subst 8142 8135 7962 8143 8145
+ 1 8137
= 8138 8147
spec 56 51 1272
refl 8136
law 8150
subst 8148 8134 51 8149 8151
subst 8139 8140 7971 8146 8152
* 51 447
+ 8134 55
= 8154 8155
spec 7426 51 7427
spec 8156 7962 8157
subst 8133 8136 7971 8153 8158
refl 8016
law 8160
subst 8132 8014 7971 8159 8161
subst 8020 8021 7978 8130 8162
* 7973 1
+ 55 6958
= 8164 8165
spec 6174 6646 6175
spec 8166 7971 8167
subst 7976 8016 7978 8163 8168
subst 7976 7978 7965 8013 8169
* 7970 713
* 7973 7953
= 8172 8164
= 7953 1
+ 7962 51
+ 1 6622
= 7990 8176
spec 15 7962 1272
spec 8177 51 8178
s 7962
+ 6622 51
= 1 8181
= 8181 1
+ 7962 0
s 8184
+ 6622 0
s 8186
= 8187 193
add0 7962
law 8189
refl 8185
law 8191
subst 8188 8184 7962 8190 8192
addS 7962 0
law 8194
subst 8183 8185 8180 8193 8195
refl 8175
law 8197
subst 8182 8175 8180 8196 8198
= 7953 193
refl 713
law 8201
subst 8200 70 7962 8086 8202
subst 8174 8180 8175 8199 8203
subst 8174 8175 7971 8179 8204
refl 8171
law 8206
subst 8173 713 7971 8205 8207
* 1 7953
= 7967 8209
= 7966 1
+ 6646 51
spec 8028 51 8029
s 6646
+ 6624 51
= 1 8215
= 8215 1
+ 6646 0
s 8218
+ 6624 0
s 8220
= 8221 193
add0 6646
law 8223
refl 8219
law 8225
subst 8222 8218 6646 8224 8226
addS 6646 0
law 8228
subst 8217 8219 8214 8227 8229
refl 8212
law 8231
subst 8216 8212 8214 8230 8232
= 7966 193
spec 8084 5 8085
refl 718
law 8236
subst 8234 69 6646 8235 8237
subst 8211 8214 8212 8233 8238
subst 8211 8212 7970 8213 8239
refl 719
law 8241
subst 8210 718 7970 8240 8242
subst 7969 8171 7972 8208 8243
subst 7969 7972 7965 8170 8244
subst 7968 719 7965 8245 8242
+ 7964 51
+ 6622 6624
+ 7979 8248
+ 8249 51
= 8250 1
+ 51 7963
+ 7961 8252
+ 7979 447
+ 51 7988
= 8254 8255
* 17 6651
+ 8257 8
+ 8257 1
+ 5 8259
= 8258 8260
all 8261
spec 34 7961 1272
spec 8262 51 8263
spec 8256 7963 8264
+ 7963 51
+ 7961 8266
+ 8248 51
+ 7979 8268
= 8269 7988
= 8268 1
+ 7962 7970
+ 6622 447
= 8273 8005
spec 7997 51 7998
spec 8274 6646 8275
+ 7962 8212
+ 6622 8215
= 8278 7990
refl 8277
law 8280
subst 8279 8212 7970 8213 8281
+ 8248 1
+ 6622 8026
= 8283 8284
+ 1590 5
+ 8286 1
= 8287 7993
all 8288
spec 23 7962 1272
spec 8289 6646 8290
spec 8285 51 8291
subst 8271 8277 8272 8282 8292
subst 8271 8272 8252 8276 8293
refl 8267
law 8295
subst 8270 8266 8252 8294 8296
+ 8249 1
+ 7979 8283
= 8298 8299
+ 8257 5
+ 8301 1
= 8302 8258
all 8303
spec 23 7961 1272
spec 8304 7963 8305
spec 8300 51 8306
subst 8251 8267 8253 8297 8307
subst 8251 8253 7965 8265 8308
s 7964
= 1 8250
+ 7964 0
s 8312
+ 8249 0
s 8314
= 8315 193
add0 7964
law 8317
refl 8313
law 8319
subst 8316 8312 7964 8318 8320
addS 7964 0
law 8322
subst 8251 8313 8310 8321 8323
refl 8247
law 8325
subst 8311 8247 8310 8324 8326
= 7957 193
= 7956 1
* 1 6646
+ 8330 5
+ 1 8331
* 17 8332
* 5 6624
+ 8334 17
+ 5 8335
* 112 8336
= 8337 1
* 17 8331
+ 70 8339
* 112 8335
+ 148 8341
= 8342 1
+ 7962 8339
+ 6622 8341
= 8345 7990
= 8341 1
* 17 8330
+ 8348 69
* 112 8334
+ 8350 664
= 8351 1
+ 7961 69
+ 7979 664
= 8354 7988
refl 8353
law 8356
subst 8355 69 6646 8235 8357
+ 1 664
= 8351 8359
= 8350 1
* 17 6646
* 1 8362
* 5 7320
= 8364 59
= 7320 1
* 6646 17
spec 8100 17 8101
* 69 17
= 7326 580
refl 8369
law 8371
subst 8370 69 6646 8235 8372
= 1 7326
* 664 1
* 112 70
= 8375 8376
spec 6870 5 6871
spec 8377 17 8378
subst 8374 8369 8362 8379 8372
subst 8366 8369 8367 8373 8380
subst 8366 8367 7960 8368 8381
refl 8363
law 8383
subst 8365 8362 7960 8382 8384
* 7962 6646
spec 8078 6646 8079
* 70 6646
* 148 6624
= 8389 6625
refl 8388
law 8391
subst 8390 70 7962 8086 8392
= 1 8389
spec 8061 6646 8091
subst 8394 8388 8348 8395 8392
subst 8361 8388 8386 8393 8396
subst 8361 8386 8363 8387 8397
subst 8361 8363 7961 8385 8398
refl 8349
law 8400
subst 8360 8348 7961 8399 8401
subst 8352 8353 7977 8358 8402
+ 8334 1
* 112 8404
+ 8350 608
= 8405 8406
spec 6840 8330 6841
spec 8407 5 8408
subst 8347 8349 7977 8403 8409
refl 8344
law 8411
subst 8346 8339 7977 8410 8412
+ 1 8341
= 8342 8414
refl 8340
law 8416
subst 8415 70 7962 8086 8417
subst 8343 8344 7983 8413 8418
spec 6840 1 6841
spec 6022 8331 8420
subst 8338 8340 7983 8419 8421
subst 8338 7983 7964 8000 8422
= 7956 608
= 7955 1
+ 8331 1
+ 8335 5
= 8427 1
+ 8330 13
+ 8334 8
+ 5 8404
= 8430 8431
* 17 6648
+ 8433 8
+ 8433 1
+ 5 8435
= 8434 8436
all 8437
spec 34 8330 1272
spec 8438 1 8439
spec 8432 5 8440
+ 8330 8
+ 8334 18
= 8443 8404
refl 8442
law 8445
subst 8444 8 13 6212 8446
+ 8335 1
+ 8334 25
= 8448 8449
+ 8433 5
+ 8451 1
= 8452 8434
all 8453
spec 23 8330 1272
spec 8454 5 8455
spec 8450 1 8456
subst 8428 8442 8429 8447 8457
subst 8428 8429 8332 8441 8458
= 7955 13
= 7954 1
* 5 7971
* 17 7974
= 8463 1
+ 5 8330
spec 5314 8330 5315
* 5 7962
+ 6006 8467
* 17 6622
+ 6009 8469
= 8470 1
+ 5 8467
+ 17 8469
= 8473 25
= 8469 1
* 64 17
spec 6940 17 6941
* 59 17
* 69 112
= 8479 580
refl 8478
law 8481
subst 8480 59 64 8054 8482
= 1 8479
spec 84 17 8064
subst 8484 8478 8467 8485 8482
subst 8475 8478 8476 8483 8486
subst 8475 8476 8330 8477 8487
refl 8472
law 8489
subst 8474 8467 8330 8488 8490
+ 1 8469
= 8470 8492
refl 8468
law 8494
subst 8493 6006 5 2255 8495
subst 8471 8472 8465 8491 8496
spec 6038 7962 6039
subst 8464 8468 8465 8497 8498
subst 8464 8465 8331 8466 8499
= 7954 70
refl 714
law 8502
subst 8501 713 7971 8205 8503
subst 8461 8462 8331 8500 8504
refl 715
law 8506
subst 8460 714 8331 8505 8507
subst 8425 8426 8332 8459 8508
refl 716
law 8510
subst 8424 715 8332 8509 8511
subst 8329 8333 7964 8423 8512
refl 717
law 8514
subst 8328 716 7964 8513 8515
subst 7958 8310 8247 8327 8516
subst 7958 8247 7965 8309 8517
subst 7958 7965 719 8246 8518
gen 8519
gen 8520
gen 8521
mp 723 7952 8522
intro 8523
* 3250 5
* 3910 1
s 8526
= 8525 8527
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
= 58 225
imp 8535 89
all 8536
spec 4750 193 1272
spec 451 1 1272
mp 451 8538 8539
= 113 127
imp 8541 89
all 8542
imp 8543 89
imp 855 186
imp 4585 8545
spec 7603 17 7604
spec 8546 112 8547
+ 193 5
= 8549 17
spec 732 5 1272
+ 6 17
= 8552 1
+ 51 13
+ 168 5
= 1 8555
= 8555 1
+ 1595 5
= 8558 1
+ 51 18
= 8560 447
refl 7457
law 8562
subst 8561 8 13 6212 8563
+ 1595 1
+ 51 25
= 8565 8566
spec 8009 5 8010
spec 8567 1 8568
subst 8559 7457 8554 8564 8569
= 8555 13
= 168 1
+ 5 51
spec 5314 51 5315
= 1 1644
= 1644 1
+ 5 0
s 8577
= 1653 193
add0 5
law 8580
refl 8578
law 8582
subst 8579 8577 5 8581 8583
addS 5 0
law 8585
subst 8576 8578 6 8584 8586
refl 8573
law 8588
subst 8575 8573 6 8587 8589
subst 8572 8573 6170 8574 8590
refl 7
law 8592
subst 8571 6 6170 8591 8593
subst 8557 8007 8554 8570 8594
subst 8556 7 8554 8595 8593
+ 447 5
spec 8009 1 8010
spec 8008 5 8598
= 8552 42
= 6 1
+ 1 51
spec 15 1 1272
spec 14 51 8603
= 1 8573
= 8573 1
+ 1 0
s 8607
= 8578 193
add0 1
law 8610
refl 8608
law 8612
subst 8609 8607 1 8611 8613
addS 1 0
law 8615
subst 8606 8608 193 8614 8616
refl 8602
law 8618
subst 8605 8602 193 8617 8619
subst 8601 8602 447 8604 8620
refl 8549
law 8622
subst 8600 193 447 8621 8623
subst 8553 8597 8554 8599 8624
subst 8553 8554 7 8596 8625
subst 8553 7 17 1272 8626
mp 8550 8551 8627
intro 8628
mp 734 8548 8629
mp 8544 8630 1272
mp 5336 8540 8631
* 4904 5
s 7875
= 8633 8634
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
* 3250 1
* 3249 3249
* 3249 8643
s 8644
= 8642 8645
imp 8646 89
all 8647
= 447 3249
imp 8649 89
all 8650
imp 8651 89
spec 662 691 1272
= 447 231
imp 8654 89
all 8655
imp 8656 89
imp 599 8657
imp 5519 8658
spec 606 168 1272
spec 8659 225 8660
mp 5515 8661 5550
mp 4797 8662 1272
mp 8652 8653 8663
* 226 533
s 8665
* 8666 5
s 7860
= 8667 8668
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
* 223 17
* 223 4903
* 8676 8677
+ 8678 5
* 4904 8679
= 8680 8634
imp 8681 89
all 8682
imp 8683 89
* 246 3249
* 1282 8685
+ 8686 1
spec 8673 8687 1272
* 3250 8687
* 3910 8686
s 8690
= 8689 8691
spec 8682 8686 1272
= 8680 1
* 3250 8686
+ 8695 8642
* 4904 8678
+ 8697 8633
= 8698 1
+ 8695 8645
* 4903 4903
* 4903 8701
s 8702
+ 8697 8703
= 8704 1
* 808 8686
s 8706
+ 8695 8707
* 3823 8678
s 8709
+ 8697 8710
= 8711 1
+ 3250 808
* 8713 8686
s 8714
+ 4904 3823
* 8716 8678
s 8717
* 1 8678
s 8719
= 8718 8720
= 1 3939
= 3939 1
+ 246 168
* 8724 362
s 8725
+ 223 246
* 8727 481
s 8728
= 8729 1
+ 3249 808
s 8731
= 1 8716
+ 4904 1
+ 4903 1
s 8735
= 8734 8736
spec 11 3249 1272
spec 8737 808 8738
refl 8713
law 8740
subst 8733 8713 8732 8739 8741
= 8729 193
* 8727 1
+ 234 251
= 8744 8745
+ 226 5
* 8747 1
* 226 1
+ 8749 59
= 8748 8750
all 8751
spec 80 246 1272
spec 8752 168 8753
spec 8746 362 8754
refl 8726
law 8756
subst 8743 8725 8731 8755 8757
subst 8730 8732 8713 8742 8758
s 2359
= 3939 8760
+ 246 17
s 8762
= 1 8727
addS 246 17
law 8765
refl 8724
law 8767
subst 8764 8724 8763 8766 8768
= 226 193
+ 223 112
= 1 8771
refl 8762
law 8773
subst 8772 8762 127 1272 8774
refl 223
law 8776
subst 8770 127 8762 8775 8777
subst 6181 8763 8724 8769 8778
refl 3910
law 8780
subst 8761 223 8724 8779 8781
subst 8723 8726 8713 8759 8782
subst 8722 3910 8713 8783 8781
refl 8715
law 8785
subst 8721 8713 3910 8784 8786
+ 8695 8706
s 8788
+ 8697 8709
s 8790
= 8791 193
= 1 8717
* 8716 1
* 4904 1
* 3823 1
+ 8795 8796
= 8794 8797
+ 8666 5
* 8799 1
* 8666 1
+ 8801 59
= 8800 8802
all 8803
spec 80 3250 1272
spec 8804 808 8805
spec 8798 8686 8806
refl 8714
law 8808
subst 8793 8714 8788 8807 8809
refl 8789
law 8811
subst 8792 8788 8714 8810 8812
addS 8695 8706
law 8814
subst 8712 8789 8715 8813 8815
subst 8712 8715 8691 8787 8816
+ 8697 193
= 8704 8818
= 1 8709
= 8709 1
* 168 1282
* 362 8685
* 8822 8823
* 481 8677
* 1 8825
= 8826 8702
* 246 8676
= 1 8828
= 8828 1
* 168 5
* 246 8831
* 246 17
* 223 8833
= 8834 234
refl 8832
law 8836
subst 8835 8831 362 1272 8837
+ 8334 6622
+ 6646 8839
+ 5 8840
= 1 8834
= 8834 1
+ 5 6646
* 1597 8844
* 2566 6629
= 8846 1
+ 8844 8839
+ 6629 1
+ 17 8026
= 8849 8850
spec 5911 6646 5912
spec 8851 8839 8852
* 51 8844
* 112 8844
+ 8854 8855
* 51 6629
* 127 6629
+ 8857 8858
= 8859 1
+ 8844 8855
+ 6629 8858
= 8862 8849
= 8858 1
+ 6622 8334
+ 1 1590
= 7994 8866
spec 15 6622 1272
spec 8867 8334 8868
* 112 6646
+ 148 8870
* 127 6624
+ 146 8872
= 8873 1
+ 6622 8870
+ 1590 8872
= 8876 7994
= 8872 1
* 5 664
* 17 1757
= 8880 70
refl 8879
law 8882
subst 8881 664 6624 7027 8883
* 6622 17
* 1590 1
* 17 2453
= 8886 8887
spec 8062 112 8063
spec 8888 17 8889
* 148 17
* 146 112
= 8892 580
refl 8891
law 8894
subst 8893 148 6622 7355 8895
= 1 8892
* 146 1
* 127 70
= 8898 8899
spec 2485 5 2486
spec 8900 17 8901
subst 8897 8891 8870 8902 8895
subst 8878 8891 8885 8896 8903
subst 8878 8885 8879 8890 8904
subst 8878 8879 8334 8884 8905
refl 8875
law 8907
subst 8877 8870 8334 8906 8908
+ 1 8872
= 8873 8910
refl 8871
law 8912
subst 8911 148 6622 7355 8913
subst 8874 8875 8865 8909 8914
* 127 25
+ 146 2453
= 8916 8917
* 225 8
+ 2481 1614
= 8919 8920
all 8921
spec 74 112 1272
spec 8922 5 8923
spec 8918 6646 8924
subst 8864 8871 8865 8915 8925
subst 8864 8865 8839 8869 8926
refl 8861
law 8928
subst 8863 8855 8839 8927 8929
+ 1 8858
= 8859 8931
= 8857 1
* 51 6646
+ 343 8934
+ 3143 7401
= 8936 1
+ 5 8934
+ 17 7401
= 8939 25
spec 56 6646 1272
refl 8938
law 8942
subst 8940 8934 6646 8941 8943
+ 1 7401
= 8936 8945
refl 8935
law 8947
subst 8946 343 5 7415 8948
subst 8937 8938 8844 8944 8949
spec 7422 6646 7428
subst 8933 8935 8844 8950 8951
refl 8856
law 8953
subst 8932 8854 8844 8952 8954
subst 8860 8861 8848 8930 8955
spec 7522 8844 7523
subst 8847 8856 8848 8956 8957
subst 8847 8848 8841 8853 8958
* 1597 8831
* 2566 8833
= 8961 7520
= 8833 1
* 1595 5
* 1597 17
= 8965 1
+ 343 69
+ 3143 664
= 8968 1
+ 5 69
+ 17 664
= 8971 25
refl 8970
law 8973
subst 8972 69 6646 8235 8974
= 8968 8359
refl 8967
law 8977
subst 8976 343 5 7415 8978
subst 8969 8970 8844 8975 8979
= 7502 7505
spec 6174 17 6175
spec 8981 5 8982
subst 8966 8967 8844 8980 8983
= 8833 7962
refl 8831
law 8986
subst 8985 168 1595 1668 8987
subst 8963 8964 8844 8984 8988
refl 8960
law 8990
subst 8962 8831 8844 8989 8991
* 1 8833
= 8834 8993
subst 8994 246 1597 7001 8837
subst 8843 8960 8845 8992 8995
subst 8843 8845 8841 8959 8996
subst 8842 8832 8841 8997 8837
+ 5 6622
* 1595 8999
+ 17 1590
* 1597 9001
= 9002 1
+ 6646 8334
+ 8999 9004
+ 6624 8433
+ 9001 9006
= 9007 1
+ 6622 9004
+ 5 9009
+ 1590 9006
+ 17 9011
= 9012 25
= 9011 1
+ 6646 8865
+ 1590 8433
+ 6624 9016
= 9017 8026
refl 9015
law 9019
subst 9018 8865 8839 8869 9020
+ 1590 8026
+ 6624 7994
= 9022 9023
+ 991 8
+ 991 1
+ 5 9026
= 9025 9027
all 9028
spec 34 6622 1272
spec 9029 6646 9030
spec 9024 8334 9031
subst 9014 9015 8840 9021 9032
refl 9010
law 9034
subst 9013 9009 8840 9033 9035
+ 9001 1
+ 17 7994
= 9037 9038
spec 5911 6622 5912
spec 9039 9004 9040
subst 9008 9010 8841 9036 9041
* 51 8999
* 17 8999
+ 9043 9044
* 51 9001
* 112 9001
+ 9046 9047
= 9048 1
+ 8999 9044
+ 9001 9047
= 9051 9037
= 9047 1
+ 69 8469
* 112 1590
+ 664 9055
= 9056 1
+ 6646 8469
+ 6624 9055
= 9059 8026
= 9055 1
* 6646 112
spec 8100 112 8101
* 664 127
= 9064 1393
refl 8479
law 9066
subst 9065 69 6646 8235 9067
= 1 9064
spec 8377 112 8378
subst 9069 8479 8469 9070 9067
subst 9061 8479 9062 9068 9071
subst 9061 9062 8334 9063 9072
refl 9058
law 9074
subst 9060 8469 8334 9073 9075
+ 1 9055
= 9056 9077
refl 9054
law 9079
subst 9078 69 6646 8235 9080
subst 9057 9058 9004 9076 9081
* 112 25
+ 664 608
= 9083 9084
spec 6840 5 6841
spec 9085 6622 9086
subst 9053 9054 9004 9082 9087
refl 9050
law 9089
subst 9052 9044 9004 9088 9090
+ 1 9047
= 9048 9092
= 9046 1
+ 343 8137
* 51 1590
+ 3143 9096
= 9097 1
+ 5 8137
+ 17 9096
= 9100 25
spec 56 6622 1272
refl 9099
law 9103
subst 9101 8137 6622 9102 9104
+ 1 9096
= 9097 9106
refl 9095
law 9108
subst 9107 343 5 7415 9109
subst 9098 9099 8999 9105 9110
spec 7422 6622 7428
subst 9094 9095 8999 9111 9112
refl 9045
law 9114
subst 9093 9043 8999 9113 9115
subst 9049 9050 9005 9091 9116
spec 8981 8999 8982
subst 9003 9045 9005 9117 9118
subst 9003 9005 8841 9042 9119
* 1595 1282
* 1597 8676
= 9122 7502
= 8676 1
* 1597 5
* 2566 17
= 9126 1
+ 343 148
+ 3143 146
= 9129 1
+ 5 148
+ 17 146
= 9132 25
refl 9131
law 9134
subst 9133 148 6622 7355 9135
+ 1 146
= 9129 9137
refl 9128
law 9139
subst 9138 343 5 7415 9140
subst 9130 9131 8999 9136 9141
spec 7522 5 7523
subst 9127 9128 8999 9142 9143
= 8676 7962
refl 1282
law 9146
subst 9145 246 1597 7001 9147
subst 9124 9125 8999 9144 9148
refl 9121
law 9150
subst 9123 1282 8999 9149 9151
* 1 8676
= 8828 9153
refl 8822
law 9155
subst 9154 168 1595 1668 9156
subst 8830 9121 9000 9152 9157
subst 8830 9000 8841 9120 9158
subst 8830 8841 8832 8998 9159
subst 8830 8832 3249 8838 9160
subst 8829 8822 3249 9161 9156
* 4903 1
= 9163 8702
= 1 8825
= 8825 1
* 362 246
* 9167 3249
* 481 223
* 9169 4903
* 1 4903
= 9170 9171
* 481 1
= 9173 2359
spec 66 362 1272
spec 9174 246 9175
refl 9168
law 9177
subst 9172 9167 3249 9176 9178
= 1 9170
* 9169 1
* 481 234
= 9181 9182
* 533 5
* 9184 1
* 533 59
= 9185 9186
all 9187
spec 86 362 1272
spec 9188 246 9189
spec 9183 3249 9190
subst 9180 9168 8823 9191 9178
subst 9166 9168 8643 9179 9192
refl 8823
law 9194
subst 9165 8823 8643 9193 9195
refl 8644
law 9197
subst 9164 8643 8823 9196 9198
subst 8827 3249 8822 9162 9199
* 8676 1
* 3823 9201
* 8828 9173
= 9202 9203
* 3869 59
* 533 1
* 231 9206
= 9205 9207
all 9208
* 226 17
* 9210 59
* 553 70
= 9211 9212
all 9213
all 9214
spec 670 168 1272
spec 9215 362 9216
spec 9209 1282 9217
spec 9204 8685 9218
subst 8821 8824 8644 9200 9219
refl 8706
law 9221
subst 8820 8706 8644 9220 9222
refl 8700
law 9224
subst 8819 8644 8706 9223 9225
subst 8705 8708 8691 8817 9226
+ 8697 1
= 8698 9228
refl 8696
law 9230
subst 9229 8642 8645 1272 9231
subst 8699 8700 8691 9227 9232
+ 8678 1
* 4904 9234
+ 8697 8795
= 9235 9236
* 8666 8
+ 8667 8801
= 9238 9239
all 9240
spec 74 3250 1272
spec 9241 8686 9242
spec 9237 1 9243
subst 8694 8696 8691 9233 9244
mp 8692 8693 9245
intro 9246
mp 8684 8688 9247
intro 9248
mp 8675 1272 9249
intro 9250
gen 9251
mp 8648 8664 9252
intro 9253
dne 9254
mp 8641 1272 9255
intro 9256
gen 9257
mp 8537 8632 9258
intro 9259
dne 9260
mp 8534 1272 9261
intro 9262
gen 9263
mp 218 1272 9264
intro 9265
dne 9266
intro 9267
intro 9268
intro 9269
intro 9270
gen 9271
gen 9272
gen 9273
gen 9274
mp 712 8524 9275
intro 9276
* 1757 69
= 9278 1
* 112 83
* 112 69
* 127 9281
= 9282 1
* 112 6939
* 146 148
= 1 9285
spec 8900 70 8901
refl 666
law 9288
subst 9286 666 9284 9287 9289
= 9282 2453
= 9281 1
* 17 148
= 1 9293
= 9293 1
= 9293 70
refl 6939
law 9297
subst 9296 70 7962 8086 9298
subst 9295 8467 8330 8488 9299
subst 9294 6939 8330 9300 9298
* 17 64
= 8870 1
* 1 69
= 8879 59
refl 9304
law 9306
subst 9305 69 6646 8235 9307
* 7962 5
spec 8078 5 8079
* 70 5
= 8891 7962
refl 9311
law 9313
subst 9312 70 7962 8086 9314
= 1 8891
spec 8061 5 8091
subst 9316 9311 9302 9317 9314
subst 9303 9311 9309 9315 9318
subst 9303 9309 9304 9310 9319
subst 9303 9304 8330 9308 9320
= 9281 608
refl 83
law 9323
subst 9322 59 64 8054 9324
subst 9292 9302 8330 9321 9325
subst 9292 8330 6939 9301 9326
refl 9280
law 9328
subst 9291 83 6939 9327 9329
subst 9283 9284 666 9290 9330
spec 7335 59 7336
subst 9279 9280 666 9331 9332
gen 9333
gen 9334
gen 9335
gen 9336
mp 671 9277 9337
intro 9338
spec 653 1 1272
mp 599 9340 1272
* 168 1
* 17 7959
s 9343
= 9342 9344
imp 9345 89
all 9346
imp 9347 89
s 59
* 6 9349
= 9350 657
spec 9346 9349 1272
s 64
* 193 9353
* 1 1
* 1 9355
s 9356
= 9354 9357
subst 1552 5 193 1272 1554
* 6 5
s 9360
* 3497 9361
= 9362 1
+ 9355 9356
+ 9355 9364
+ 9355 9365
+ 1 9366
+ 1 9367
+ 1 9368
+ 51 9369
+ 51 9370
* 193 193
* 193 9372
s 9373
* 6 6
* 6 9375
s 9376
= 1 9377
= 9377 1
+ 9370 51
+ 655 656
+ 655 9381
+ 655 9382
+ 5 9383
+ 5 9384
+ 5 9385
+ 51 9386
+ 9387 51
= 9388 1
+ 9369 51
+ 51 9390
+ 9386 51
+ 51 9392
= 9393 447
= 9392 1
+ 51 9368
+ 1 9396
spec 7458 9368 7460
+ 9368 51
+ 1 9399
+ 9385 51
+ 5 9401
= 9402 8
= 9401 1
+ 51 9367
+ 1 9405
spec 7458 9367 7460
+ 9367 51
+ 1 9408
+ 9384 51
+ 5 9410
= 9411 8
= 9410 1
+ 51 9366
+ 1 9414
spec 7458 9366 7460
+ 9366 51
+ 1 9417
+ 9383 51
+ 5 9419
= 9420 8
= 9419 1
+ 51 9365
+ 9355 9423
+ 655 447
+ 655 1
+ 51 9426
= 9425 9427
+ 7959 8
+ 7959 1
+ 5 9430
= 9429 9431
all 9432
spec 34 9355 1272
spec 9433 51 9434
spec 9428 9365 9435
+ 9365 51
+ 9355 9437
+ 9382 51
+ 655 9439
= 9440 9426
= 9439 1
+ 51 9364
+ 9355 9443
spec 9428 9364 9435
+ 9364 51
+ 9355 9446
+ 9381 51
+ 655 9448
= 9449 9426
= 9448 1
+ 51 9356
+ 9355 9452
spec 9428 9356 9435
+ 9356 51
+ 9355 9455
+ 656 51
+ 655 9457
= 9458 9426
+ 656 1
+ 1 656
= 9460 9461
spec 15 9356 1272
spec 9462 51 9463
refl 9456
law 9465
subst 9459 9455 9452 9464 9466
+ 9381 1
+ 655 9460
= 9468 9469
+ 7959 5
+ 9471 1
= 9472 9429
all 9473
spec 23 9355 1272
spec 9474 9356 9475
spec 9470 51 9476
subst 9451 9456 9453 9467 9477
subst 9451 9453 9443 9454 9478
refl 9447
law 9480
subst 9450 9446 9443 9479 9481
+ 9382 1
+ 655 9468
= 9483 9484
spec 9474 9364 9475
spec 9485 51 9486
subst 9442 9447 9444 9482 9487
subst 9442 9444 9423 9445 9488
refl 9438
law 9490
subst 9441 9437 9423 9489 9491
+ 9383 1
+ 655 9483
= 9493 9494
spec 9474 9365 9475
spec 9495 51 9496
subst 9422 9438 9424 9492 9497
subst 9422 9424 9414 9436 9498
refl 9418
law 9500
subst 9421 9417 9414 9499 9501
+ 9384 1
+ 5 9493
= 9503 9504
spec 22 9366 5954
spec 9505 51 9506
subst 9413 9418 9415 9502 9507
subst 9413 9415 9405 9416 9508
refl 9409
law 9510
subst 9412 9408 9405 9509 9511
+ 9385 1
+ 5 9503
= 9513 9514
spec 22 9367 5954
spec 9515 51 9516
subst 9404 9409 9406 9512 9517
subst 9404 9406 9396 9407 9518
refl 9400
law 9520
subst 9403 9399 9396 9519 9521
+ 9386 1
+ 5 9513
= 9523 9524
spec 22 9368 5954
spec 9525 51 9526
subst 9395 9400 9397 9522 9527
subst 9395 9397 9370 9398 9528
refl 9391
law 9530
subst 9394 9390 9370 9529 9531
+ 9387 1
+ 51 9523
= 9533 9534
spec 8009 9369 8010
spec 9535 51 9536
subst 9389 9391 9371 9532 9537
s 9370
= 1 9388
+ 9370 0
s 9541
+ 9387 0
s 9543
= 9544 193
add0 9370
law 9546
refl 9542
law 9548
subst 9545 9541 9370 9547 9549
addS 9370 0
law 9551
subst 9389 9542 9539 9550 9552
refl 9380
law 9554
subst 9540 9380 9539 9553 9555
= 9377 193
= 9376 1
+ 1 9355
+ 1 9559
+ 51 9560
* 447 9561
+ 5 655
+ 5 9563
+ 51 9564
* 6170 9565
= 9566 1
+ 1 9365
+ 9561 9568
+ 5 9382
+ 9565 9570
= 9571 1
+ 9560 9568
+ 51 9573
+ 9564 9570
+ 51 9575
= 9576 447
= 9575 1
+ 9559 9568
+ 1 9579
+ 9563 9570
+ 5 9581
= 9582 8
= 9581 1
+ 9355 9568
+ 1 9585
+ 655 9570
+ 5 9587
= 9588 8
+ 655 8
+ 5 9426
= 9590 9591
spec 9433 1 9434
spec 9592 9365 9593
refl 9586
law 9595
subst 9589 9585 9367 9594 9596
+ 9563 1
= 9598 9591
spec 22 9355 5954
spec 9599 9568 9600
subst 9584 9586 9368 9597 9601
refl 9580
law 9603
subst 9583 9579 9368 9602 9604
+ 9564 1
+ 5 9598
= 9606 9607
spec 22 9559 5954
spec 9608 9568 9609
subst 9578 9580 9369 9605 9610
refl 9574
law 9612
subst 9577 9573 9369 9611 9613
+ 9565 1
+ 51 9606
= 9615 9616
spec 8009 9560 8010
spec 9617 9568 9618
subst 9572 9574 9370 9614 9619
* 51 9561
* 1 9561
+ 9621 9622
* 51 9565
* 5 9565
+ 9624 9625
= 9626 1
+ 9561 9622
+ 9565 9625
= 9629 9615
= 9625 1
* 1 9560
+ 52 9632
* 5 9564
+ 6006 9634
= 9635 1
+ 1 9632
+ 5 9634
= 9638 8
= 9634 1
* 1 9559
+ 9355 9641
* 5 9563
+ 655 9643
= 9644 9426
* 5 8
+ 655 59
= 9646 9647
spec 73 1 6059
spec 9648 9355 9649
refl 9642
law 9651
subst 9645 9641 9364 9650 9652
spec 9648 9559 9649
subst 9640 9642 9365 9653 9654
refl 9637
law 9656
subst 9639 9632 9365 9655 9657
+ 1 9634
= 9635 9659
refl 9633
law 9661
subst 9660 52 1 6067 9662
subst 9636 9637 9568 9658 9663
spec 6074 9560 6075
subst 9631 9633 9568 9664 9665
refl 9628
law 9667
subst 9630 9622 9568 9666 9668
+ 1 9625
= 9626 9670
= 9624 1
* 51 9560
+ 8134 9673
* 51 9564
+ 8134 9675
= 9676 1
+ 51 9673
+ 51 9675
= 9679 447
= 9675 1
* 51 9559
+ 55 9682
* 51 9563
+ 343 9684
= 9685 1
+ 1 9682
+ 5 9684
= 9688 8
= 9684 1
* 51 9355
+ 55 9691
* 51 655
+ 343 9693
= 9694 1
+ 1 9691
+ 5 9693
= 9697 8
spec 56 9355 1272
refl 9696
law 9700
subst 9698 9691 9355 9699 9701
+ 1 9693
= 9694 9703
refl 9692
law 9705
subst 9704 55 1 6553 9706
subst 9695 9696 9559 9702 9707
spec 7426 1 7427
spec 7425 9355 9709
subst 9690 9692 9559 9708 9710
refl 9687
law 9712
subst 9689 9682 9559 9711 9713
+ 1 9684
= 9685 9715
refl 9683
law 9717
subst 9716 55 1 6553 9718
subst 9686 9687 9560 9714 9719
spec 7425 9559 9709
subst 9681 9683 9560 9720 9721
refl 9678
law 9723
subst 9680 9673 9560 9722 9724
+ 1 9675
= 9676 9726
refl 9674
law 9728
subst 9727 8134 51 8149 9729
subst 9677 9678 9561 9725 9730
spec 8156 9560 8157
subst 9672 9674 9561 9731 9732
refl 9623
law 9734
subst 9671 9621 9561 9733 9735
subst 9627 9628 9569 9669 9736
spec 6174 1 6175
spec 6173 9561 9738
subst 9567 9623 9569 9737 9739
subst 9567 9569 9370 9620 9740
* 447 9372
* 6170 9375
= 9743 6171
= 9375 1
* 447 447
* 6170 6170
= 9747 1
+ 447 9559
spec 8008 9559 8598
* 1 447
+ 8154 9751
* 51 6170
* 5 6170
+ 9753 9754
= 9755 1
+ 447 9751
+ 6170 9754
= 9758 8007
= 9754 1
+ 52 9355
+ 6006 655
+ 1 655
= 9762 9763
refl 9761
law 9765
subst 9764 52 1 6067 9766
spec 6074 1 6075
subst 9760 9761 9559 9767 9768
refl 9757
law 9770
subst 9759 9751 9559 9769 9771
+ 1 9754
= 9755 9773
= 9753 1
+ 8134 343
= 9776 1
+ 51 55
+ 51 343
= 9779 447
refl 9778
law 9781
subst 9780 55 1 6553 9782
+ 1 343
= 9776 9784
refl 8155
law 9786
subst 9785 8134 51 8149 9787
subst 9777 9778 447 9783 9788
spec 8156 1 8157
subst 9775 8155 447 9789 9790
refl 9752
law 9792
subst 9774 8154 447 9791 9793
subst 9756 9757 9749 9772 9794
spec 6173 447 9738
subst 9748 9752 9749 9795 9796
subst 9748 9749 9561 9750 9797
* 447 193
* 6170 6
= 9800 6171
refl 9799
law 9802
subst 9801 193 447 8621 9803
* 1 6
= 9375 9805
refl 9372
law 9807
subst 9806 193 447 8621 9808
subst 9745 9799 9746 9804 9809
subst 9745 9746 9561 9798 9810
refl 9742
law 9812
subst 9744 9372 9561 9811 9813
* 1 9375
= 9376 9815
refl 9373
law 9817
subst 9816 193 447 8621 9818
subst 9558 9742 9562 9814 9819
subst 9558 9562 9370 9741 9820
refl 9374
law 9822
subst 9557 9373 9370 9821 9823
subst 9379 9539 9380 9556 9824
subst 9379 9380 9371 9538 9825
subst 9378 9374 9371 9826 9823
+ 51 447
+ 51 9559
* 9828 9829
+ 51 6170
+ 51 9563
* 9831 9832
= 9833 1
+ 1 9568
+ 51 9835
+ 9829 9836
+ 5 9570
+ 51 9838
+ 9832 9839
= 9840 1
+ 9559 9836
+ 51 9842
+ 9563 9839
+ 51 9844
= 9845 447
= 9844 1
+ 9355 9836
+ 1 9848
+ 655 9839
+ 5 9850
= 9851 8
= 9850 1
+ 9355 9835
+ 51 9854
+ 655 9838
+ 51 9856
= 9857 447
= 9856 1
spec 9592 9568 9593
subst 9859 9586 9368 9597 9860
refl 9855
law 9862
subst 9858 9854 9368 9861 9863
spec 9428 9835 9435
subst 9853 9855 9396 9864 9865
refl 9849
law 9867
subst 9852 9848 9396 9866 9868
spec 9599 9836 9600
subst 9847 9849 9397 9869 9870
subst 9847 9397 9370 9398 9871
refl 9843
law 9873
subst 9846 9842 9370 9872 9874
+ 9832 1
+ 51 9598
= 9876 9877
spec 8009 9559 8010
spec 9878 9836 9879
subst 9841 9843 9371 9875 9880
* 51 9829
* 447 9829
+ 9882 9883
* 51 9832
* 6170 9832
+ 9885 9886
= 9887 1
+ 9829 9883
+ 9832 9886
= 9890 9876
= 9886 1
+ 1 9364
+ 9829 9893
+ 5 9381
+ 9832 9895
= 9896 1
+ 9559 9893
+ 51 9898
+ 9563 9895
+ 51 9900
= 9901 447
= 9900 1
+ 9355 9893
+ 1 9904
+ 655 9895
+ 5 9906
= 9907 8
spec 9592 9364 9593
refl 9905
law 9910
subst 9908 9904 9568 9909 9911
spec 9599 9893 9600
subst 9903 9905 9835 9912 9913
refl 9899
law 9915
subst 9902 9898 9835 9914 9916
spec 9878 9893 9879
subst 9897 9899 9836 9917 9918
* 1 9829
+ 9882 9920
* 5 9832
+ 9885 9922
= 9923 1
+ 9829 9920
+ 9832 9922
= 9926 9876
= 9922 1
+ 52 9641
+ 6006 9643
= 9930 1
+ 1 9641
+ 5 9643
= 9933 8
refl 9932
law 9935
subst 9934 9641 9364 9650 9936
+ 1 9643
= 9930 9938
refl 9929
law 9940
subst 9939 52 1 6067 9941
subst 9931 9932 9893 9937 9942
spec 6074 9559 6075
subst 9928 9929 9893 9943 9944
refl 9925
law 9946
subst 9927 9920 9893 9945 9947
+ 1 9922
= 9923 9949
= 9885 1
+ 8134 9682
+ 8134 9684
= 9953 1
+ 51 9682
+ 51 9684
= 9956 447
refl 9955
law 9958
subst 9957 9682 9559 9711 9959
= 9953 9715
refl 9952
law 9962
subst 9961 8134 51 8149 9963
subst 9954 9955 9829 9960 9964
spec 8156 9559 8157
subst 9951 9952 9829 9965 9966
refl 9921
law 9968
subst 9950 9882 9829 9967 9969
subst 9924 9925 9894 9948 9970
spec 6173 9829 9738
subst 9892 9921 9894 9971 9972
subst 9892 9894 9836 9919 9973
refl 9889
law 9975
subst 9891 9883 9836 9974 9976
+ 1 9886
= 9887 9978
refl 9884
law 9980
subst 9979 9882 9829 9967 9981
subst 9888 9889 9837 9977 9982
* 9831 1
+ 55 6171
= 9984 9985
spec 6174 447 6175
spec 9986 9829 9987
subst 9834 9884 9837 9983 9988
subst 9834 9837 9371 9881 9989
* 193 1
s 9991
* 9828 9992
* 9831 9361
= 9994 9984
= 9361 1
+ 9559 51
+ 9563 51
= 9998 1
+ 51 9355
+ 1 10000
spec 7458 9355 7460
+ 9355 51
+ 1 10003
+ 655 51
+ 5 10005
= 10006 8
= 9426 9763
spec 15 9355 1272
spec 10008 51 10009
refl 10004
law 10011
subst 10007 10003 10000 10010 10012
spec 9599 51 9600
subst 9999 10004 10001 10013 10014
subst 9999 10001 9829 10002 10015
s 9559
= 1 9998
+ 9559 0
s 10019
+ 9563 0
s 10021
= 10022 193
add0 9559
law 10024
refl 10020
law 10026
subst 10023 10019 9559 10025 10027
addS 9559 0
law 10029
subst 9999 10020 10017 10028 10030
refl 9997
law 10032
subst 10018 9997 10017 10031 10033
= 9361 193
= 9360 1
* 447 1
* 6170 5
= 10038 1
+ 55 9355
+ 343 655
= 10041 9763
refl 10040
law 10043
subst 10042 55 1 6553 10044
spec 6173 1 9738
subst 10039 10040 9559 10045 10046
= 9360 64
refl 9991
law 10049
subst 10048 193 447 8621 10050
subst 10036 10037 9559 10047 10051
refl 9992
law 10053
subst 10035 9991 9559 10052 10054
subst 9996 10017 9997 10034 10055
subst 9996 9997 9829 10016 10056
refl 9993
law 10058
subst 9995 9992 9829 10057 10059
* 1 9361
= 9362 10061
s 193
= 3497 1
+ 447 51
+ 6170 51
= 10066 1
+ 51 8602
+ 51 8573
= 10069 447
refl 10068
law 10071
subst 10070 8602 447 8604 10072
spec 8008 51 8598
subst 10067 10068 9828 10073 10074
s 447
= 1 10066
+ 447 0
s 10078
+ 6170 0
s 10080
= 10081 193
add0 447
law 10083
refl 10079
law 10085
subst 10082 10078 447 10084 10086
addS 447 0
law 10088
subst 10067 10079 10076 10087 10089
refl 10065
law 10091
subst 10077 10065 10076 10090 10092
= 3497 193
refl 10063
law 10095
subst 10094 193 447 8621 10096
subst 10064 10076 10065 10093 10097
subst 10064 10065 9828 10075 10098
* 10063 9992
refl 10100
law 10101
subst 10062 10063 9828 10099 10102
subst 9363 9993 9830 10060 10103
subst 9363 9830 9371 9990 10104
subst 9363 9371 9374 9827 10105
subst 9358 193 5 9359 10106
mp 9351 9352 10107
intro 10108
mp 9348 1272 10109
intro 10110
gen 10111
mp 196 9341 10112
intro 10113
dne 10114
intro 10115
gen 10116
mp 663 9339 10117
intro 10118
spec 198 1 1272
= 0 1
imp 10121 89
imp 599 10122
spec 189 0 1272
spec 10123 1 10124
mp 599 10125 1272
subst 1256 1 0 1272 1277
mp 10121 10126 10127
intro 10128
mp 192 10120 10129
intro 10130
gen 10131
mp 654 10119 10132
intro 10133
= 8 246
imp 10135 89
all 10136
imp 10137 89
imp 10138 638
imp 599 10139
all 10140
imp 10141 642
imp 10142 89
imp 10143 89
imp 599 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 650 10149
all 10150
= 8 0
imp 10152 89
all 10153
imp 10154 89
imp 10155 638
imp 599 10156
all 10157
imp 10158 200
imp 10159 89
imp 10160 89
imp 599 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
ind 650
= 59 168
imp 10168 89
all 10169
imp 10170 89
imp 10155 10171
imp 599 10172
all 10173
imp 102 89
imp 10174 10175
imp 10176 89
imp 10177 89
imp 451 10178
imp 10179 89
spec 10164 193 1272
mp 451 1272 8539
= 447 0
imp 10183 89
all 10184
imp 10185 89
spec 181 0 1272
imp 108 599
imp 595 10188
all 10189
spec 125 51 1272
spec 10190 1 10191
spec 10189 0 10192
mp 599 10193 1272
mp 10155 10194 1272
mp 10186 10187 10195
intro 10196
dne 10197
intro 10198
intro 10199
gen 10200
mp 10174 1272 10201
mp 102 10202 5280
intro 10203
mp 10177 10182 10204
intro 10205
mp 10180 10181 10206
intro 10207
mp 10166 10167 10208
= 8 223
imp 10210 89
all 10211
imp 10212 89
imp 10213 638
imp 599 10214
all 10215
imp 855 89
imp 10216 10217
imp 10218 89
imp 10219 89
imp 599 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
* 5 168
= 447 10226
imp 10227 89
all 10228
imp 10229 89
* 17 246
= 59 10231
imp 10232 89
all 10233
imp 10234 89
imp 10138 10235
imp 599 10236
all 10237
= 113 10226
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
imp 10238 10243
imp 10244 89
imp 10245 89
imp 10230 10246
imp 10247 89
spec 10223 9805 1272
= 447 168
imp 10250 89
all 10251
imp 10252 89
spec 606 1 1272
spec 605 6 10254
mp 599 10255 1272
spec 451 5 1272
mp 10253 10256 10257
mp 10230 1272 10258
= 1 168
imp 10260 89
= 70 112
imp 10262 89
all 10263
imp 10264 89
= 70 148
imp 10266 89
all 10267
imp 10268 89
imp 10265 10269
spec 619 1 1272
spec 618 5 10271
spec 10270 168 10272
imp 679 727
imp 599 10274
spec 10275 1 1272
mp 599 10276 1272
spec 621 17 7841
spec 209 168 7839
mp 10138 10279 1272
mp 10261 10280 1272
mp 263 10278 10281
mp 634 10277 10282
mp 638 10273 10283
mp 10235 1272 10284
intro 10285
= 64 10226
spec 10233 5 1272
= 7962 10231
subst 1256 1 168 1272 1277
* 1 246
= 251 10291
spec 66 168 1272
spec 10292 5 10293
subst 10289 168 1 10290 10294
mp 10287 10288 10295
intro 10296
mp 10235 1272 10297
intro 10298
mp 10261 10286 10299
intro 10300
dne 10301
intro 10302
intro 10303
gen 10304
mp 10238 1272 10305
= 8 10226
imp 10307 89
all 10308
imp 10309 89
spec 4403 1 4404
spec 5460 9805 10311
mp 121 10312 1272
spec 629 1 1272
spec 628 6 10314
mp 10253 10315 10257
mp 10310 10313 10316
mp 10242 10306 10317
intro 10318
mp 10245 10259 10319
intro 10320
mp 10248 10249 10321
intro 10322
intro 10323
mp 121 1272 1272
intro 10325
intro 10326
mp 643 1272 10327
intro 10328
dne 10329
mp 121 10324 10330
intro 10331
mp 641 1272 1272
intro 10333
intro 10334
mp 643 1272 10335
intro 10336
dne 10337
mp 641 10332 10338
intro 10339
mp 644 1272 1272
intro 10341
intro 10342
mp 646 1272 10343
intro 10344
dne 10345
mp 644 10340 10346
intro 10347
mp 646 1272 4563
intro 10349
dne 10350
mp 599 10348 10351
intro 10352
mp 647 10353 1272
mp 10225 1272 10354
intro 10355
gen 10356
mp 649 1272 10357
intro 10358
dne 10359
intro 10360
gen 10361
mp 10151 10209 10362
gen 10363
mp 652 10134 10364
intro 10365
+ 6009 1
= 10367 69
imp 10368 89
all 10369
imp 10370 89
= 25 6009
imp 10372 89
all 10373
imp 10374 89
= 113 6827
imp 10376 89
all 10377
imp 10378 89
+ 6827 1
= 10380 5
imp 10381 89
all 10382
imp 10383 89
imp 10384 121
imp 10379 10385
spec 5461 6006 5462
spec 10386 59 10387
= 5 6006
imp 3475 121
spec 110 5 1272
spec 10390 6006 10391
= 1 6009
refl 6006
law 10394
subst 10393 6006 5 2255 10395
mp 10389 10392 10396
mp 10375 10388 10397
= 10380 148
imp 10399 89
all 10400
imp 10401 89
imp 599 10402
imp 7648 10403
= 147 2448
imp 10405 89
all 10406
imp 10407 89
imp 108 10408
imp 5511 10409
all 10410
= 1601 112
imp 10412 89
all 10413
imp 10414 89
* 225 17
+ 10416 1
= 10417 148
imp 10418 89
all 10419
imp 10420 89
imp 108 10421
imp 10415 10422
all 10423
all 10424
spec 157 5 1272
spec 10425 5 10426
spec 10411 51 10427
spec 10404 1 10428
mp 4598 10429 4600
mp 599 10430 1272
mp 10371 10398 10431
intro 10432
gen 10433
gen 10434
mp 630 10366 10435
intro 10436
+ 1644 1
= 10438 8573
imp 10439 89
all 10440
imp 10441 89
= 2591 18
imp 10443 89
all 10444
imp 10445 89
imp 10446 5458
all 10447
spec 166 5 1272
spec 10448 1 10449
spec 164 51 10450
= 169 8573
imp 10452 89
all 10453
imp 10454 89
= 10438 168
imp 10456 89
all 10457
imp 10458 89
+ 1649 1
= 10460 246
imp 10461 89
all 10462
imp 10463 89
= 10460 5
imp 10465 89
all 10466
imp 10467 89
imp 3235 10468
imp 10464 10469
+ 2578 1
= 10471 17
imp 10472 89
all 10473
imp 10474 89
= 10471 5
imp 10476 89
all 10477
imp 10478 89
imp 108 10479
imp 10475 10480
all 10481
spec 125 8573 1272
spec 10482 6 10483
spec 10470 8602 10484
= 8573 6
imp 8576 10468
spec 110 8573 1272
spec 10487 6 10488
refl 6
law 10490
subst 10260 6 6170 8591 10491
subst 8576 6170 6 10492 8574
mp 10486 10489 10493
mp 10459 10485 10494
= 7 8573
imp 10496 89
all 10497
imp 10498 89
= 386 168
imp 10500 89
all 10501
imp 10502 89
imp 186 3235
imp 10503 10504
spec 4661 193 4662
spec 10505 8602 10506
mp 173 10507 1272
= 193 8602
imp 8601 186
spec 110 193 1272
spec 10510 8602 10511
subst 8605 8602 447 8604 8619
subst 8601 447 8602 10513 8621
mp 10509 10512 10514
mp 10499 10508 10515
mp 10455 10495 10516
mp 10442 10451 10517
intro 10518
gen 10519
gen 10520
mp 623 10437 10521
intro 10522
= 2453 664
imp 10524 89
all 10525
imp 10526 89
* 112 64
= 10528 69
spec 10525 64 1272
* 127 6646
= 10531 1
* 608 5
* 2448 17
= 10534 7962
refl 10533
law 10536
subst 10535 608 17 1272 10537
= 1 10534
spec 2480 5 2487
subst 10539 10533 10528 10540 10537
subst 10532 10533 69 10538 10541
mp 10529 10530 10542
intro 10543
mp 10527 1272 10544
intro 10545
gen 10546
mp 611 1272 10547
intro 10548
dne 10549
intro 10550
gen 10551
gen 10552
gen 10553
mp 620 10523 10554
intro 10555
+ 8134 1
= 10557 69
imp 10558 89
all 10559
imp 10560 89
= 447 8134
imp 10562 89
all 10563
imp 10564 89
= 10557 5
imp 10566 89
all 10567
imp 10568 89
imp 10569 599
imp 10565 10570
spec 10190 8134 10191
spec 10571 59 10572
= 51 8134
= 51 1
imp 10575 599
spec 110 51 1272
spec 10576 8134 10577
= 1 8134
refl 8134
law 10580
subst 10579 8134 51 8149 10581
mp 10574 10578 10582
mp 10565 10573 10583
= 10557 148
imp 10585 89
all 10586
imp 10587 89
imp 599 10588
imp 789 10589
= 5530 2448
imp 10591 89
all 10592
imp 10593 89
imp 108 10594
imp 675 10595
all 10596
spec 5545 5 5546
spec 10597 51 10598
spec 10590 1 10599
mp 595 10600 1272
mp 599 10601 1272
mp 10561 10584 10602
intro 10603
intro 10604
gen 10605
gen 10606
mp 607 10556 10607
intro 10608
= 17 1393
imp 10610 89
imp 1392 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
= 386 1688
imp 10617 89
all 10618
imp 10619 89
+ 1693 112
= 17 10621
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
imp 10620 10626
imp 10627 89
imp 10628 89
imp 1685 10629
imp 10630 89
imp 10631 89
imp 357 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
= 112 1447
imp 10641 89
imp 10640 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
s 9210
= 7 10648
imp 10649 89
all 10650
imp 10651 89
* 1 10648
+ 10653 5
= 112 10654
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
imp 10652 10659
imp 10660 89
imp 10661 89
all 10662
imp 3075 89
all 10664
imp 10665 89
all 10666
spec 474 5 1272
spec 10667 1 10668
spec 472 112 10669
= 127 2322
imp 10671 89
imp 1747 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
spec 10675 1 1272
= 127 350
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 348 10683
imp 10684 89
= 362 285
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
imp 283 10690
imp 10691 89
= 362 1029
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
imp 1028 10697
imp 10698 89
imp 10692 10699
imp 1362 10700
all 10701
all 10702
= 169 1367
imp 10704 89
all 10705
imp 10706 89
+ 1372 17
= 127 10708
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 10707 10713
imp 10714 89
imp 10715 89
imp 10703 10716
imp 10717 89
imp 10718 89
imp 10685 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
spec 10638 17 1272
= 342 3144
imp 10726 89
all 10727
imp 10728 89
+ 3149 51
= 112 10730
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
imp 10729 10735
imp 10736 89
* 366 127
s 10738
= 536 10739
imp 10740 89
all 10741
imp 10742 89
* 1 10739
+ 10744 534
= 225 10745
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
imp 10743 10750
imp 10751 89
imp 965 10752
imp 532 10753
all 10754
all 10755
imp 10756 10662
imp 10757 89
imp 10758 89
imp 10737 10759
imp 10760 89
spec 10722 5 1272
mp 10737 1272 1272
= 386 1498
imp 10764 89
all 10765
imp 10766 89
* 3188 225
s 10768
= 1024 10769
imp 10770 89
all 10771
imp 10772 89
* 1 10769
+ 10774 1022
= 362 10775
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
imp 10773 10780
imp 10781 89
imp 3908 10782
imp 10767 10783
* 366 362
s 10785
= 1419 10786
imp 10787 89
all 10788
imp 10789 89
* 1 10786
+ 10791 1417
= 481 10792
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
imp 10790 10797
imp 10798 89
imp 822 10799
imp 2953 10800
all 10801
spec 10802 5 1272
spec 10784 1 10803
= 4150 1323
imp 10805 89
all 10806
imp 10807 89
imp 4170 3235
imp 4442 10809
spec 4661 362 4662
spec 10810 476 10811
mp 532 10812 1272
spec 102 362 1272
mp 10808 10813 10814
mp 1327 10804 10815
mp 965 10816 1272
intro 10817
intro 10818
gen 10819
gen 10820
mp 10756 1272 10821
mp 10661 10822 1272
intro 10823
mp 10758 10763 10824
intro 10825
mp 10761 10762 10826
intro 10827
mp 10724 10725 10828
intro 10829
mp 10640 1272 10830
* 1331 17
s 10832
= 365 10833
imp 10834 89
all 10835
imp 10836 89
* 1 10833
+ 10838 363
= 112 10839
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
imp 10837 10844
imp 10845 89
= 224 10833
imp 10847 89
all 10848
imp 10849 89
+ 10838 127
= 112 10851
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
imp 10850 10856
imp 10857 89
* 2880 112
s 10859
= 2260 10860
imp 10861 89
all 10862
imp 10863 89
* 1 10860
+ 10865 225
= 127 10866
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
imp 10864 10871
imp 10872 89
= 7 10860
imp 10874 89
all 10875
imp 10876 89
+ 10865 5
= 127 10878
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
imp 10877 10883
imp 10884 89
imp 10885 5110
imp 10873 10886
* 2933 127
s 10888
= 169 10889
imp 10890 89
all 10891
imp 10892 89
* 1 10889
+ 10894 17
= 225 10895
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 10893 10900
imp 10901 89
= 7 10889
imp 10903 89
all 10904
imp 10905 89
+ 10894 5
= 225 10907
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
imp 10906 10912
imp 10913 89
imp 10914 104
imp 10902 10915
all 10916
imp 3908 104
imp 3896 10918
all 10919
all 10920
= 481 314
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 312 10926
imp 10927 89
= 481 326
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
imp 325 10933
imp 10934 89
imp 10935 104
imp 10928 10936
all 10937
all 10938
all 10939
spec 339 17 1272
spec 10940 5 10941
spec 10921 223 10942
spec 10917 112 10943
spec 10887 1447 10944
mp 10858 10945 1272
= 2260 226
imp 10947 89
all 10948
imp 10949 89
= 1686 476
imp 10951 89
all 10952
imp 10953 89
* 476 112
s 10955
= 7 10956
imp 10957 89
all 10958
imp 10959 89
* 1 10956
+ 10961 5
= 127 10962
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
imp 10960 10967
imp 10968 89
= 484 10860
imp 10970 89
all 10971
imp 10972 89
+ 10865 482
= 127 10974
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
imp 10973 10979
imp 10980 89
imp 10969 10981
imp 10954 10982
imp 1327 10753
all 10984
spec 10985 127 1272
spec 10983 1 10986
spec 92 223 1272
mp 10950 10987 10988
mp 10661 10989 1272
mp 10846 10946 10990
mp 10641 10831 10991
intro 10992
mp 10644 10678 10993
intro 10994
mp 10677 1272 10995
intro 10996
gen 10997
mp 10663 10670 10998
intro 10999
dne 11000
intro 11001
mp 516 1272 1272
intro 11003
intro 11004
mp 518 1272 11005
intro 11006
dne 11007
mp 516 11002 11008
intro 11009
mp 500 1272 1272
intro 11011
intro 11012
mp 518 1272 11013
intro 11014
dne 11015
mp 500 11010 11016
intro 11017
mp 519 1272 1272
intro 11019
intro 11020
mp 521 1272 11021
intro 11022
dne 11023
mp 519 11018 11024
intro 11025
mp 521 1272 3798
intro 11027
dne 11028
mp 357 11026 11029
intro 11030
mp 522 11031 1272
mp 10647 1272 11032
intro 11033
gen 11034
mp 524 1272 11035
intro 11036
dne 11037
mp 10616 1272 11038
intro 11039
gen 11040
mp 527 1272 11041
intro 11042
dne 11043
intro 11044
gen 11045
gen 11046
gen 11047
mp 591 10609 11048
intro 11049
imp 301 89
all 11051
+ 766 5
= 11053 17
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 325 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
* 193 5
spec 463 11064 1272
spec 11063 17 11065
imp 333 89
all 11067
imp 11068 89
spec 11067 1 1272
= 11053 225
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
imp 325 11075
imp 11076 89
imp 11077 333
* 692 1
+ 11079 5
= 11080 362
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 2911 11085
imp 11086 89
imp 11087 2920
all 11088
= 294 481
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
imp 283 11094
imp 11095 89
= 481 285
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
imp 283 11101
imp 11102 89
imp 11096 11103
all 11104
all 11105
spec 468 112 1272
spec 11106 17 11107
spec 11089 5 11108
spec 11078 1 11109
mp 301 11110 1272
mp 292 11070 11111
intro 11112
mp 11069 1272 11113
intro 11114
gen 11115
mp 11052 11066 11116
intro 11117
dne 11118
gen 11119
gen 11120
gen 11121
mp 475 11050 11122
intro 11123
mp 283 1272 1272
intro 11125
intro 11126
mp 300 1272 11127
intro 11128
dne 11129
mp 283 1272 11130
mp 298 1272 1272
intro 11132
intro 11133
mp 300 1272 11134
intro 11135
dne 11136
spec 316 1 1272
= 225 1
+ 5395 17
= 11140 42
= 766 313
spec 66 279 1272
spec 11142 1 11143
refl 294
law 11145
subst 11141 293 284 11144 11146
= 1 11140
subst 11148 294 127 1272 11146
subst 11139 294 285 11147 11149
mp 286 11138 11150
intro 11151
mp 318 1272 11152
intro 11153
gen 11154
mp 297 11137 11155
intro 11156
dne 11157
mp 289 11131 11158
intro 11159
intro 11160
gen 11161
gen 11162
gen 11163
gen 11164
mp 469 11124 11165
intro 11166
= 264 168
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 263 11172
imp 11173 89
imp 11174 89
all 11175
imp 11176 89
imp 462 11177
all 11178
= 7 168
imp 11180 89
all 11181
imp 11182 89
+ 9342 5
= 11184 0
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 11183 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
ind 462
+ 58 0
= 11196 0
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
imp 451 11201
imp 11202 89
spec 11192 0 1272
* 193 0
+ 11205 0
= 11206 0
spec 11198 0 1272
* 6 0
+ 11209 0
= 11210 1
mul0 193
law 11212
add0 11205
law 11214
subst 11211 11205 0 11213 11215
mp 11207 11208 11216
intro 11217
mp 11200 10182 11218
intro 11219
mp 11203 11204 11220
intro 11221
mp 11194 11195 11222
+ 234 5
= 11224 246
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 7626 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
mp 456 1272 1272
intro 11235
intro 11236
mp 458 1272 11237
intro 11238
dne 11239
+ 8749 5
= 11241 223
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
imp 7717 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
= 6 246
imp 11252 89
= 3183 223
imp 11254 89
all 11255
imp 11256 89
+ 234 168
= 11258 246
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 11257 11263
imp 11264 89
spec 11249 6 1272
imp 8572 89
= 3189 5
imp 11268 89
all 11269
imp 11270 89
imp 11267 11271
imp 3235 11272
spec 210 6 1272
spec 11273 246 11274
mp 4606 11275 1272
mp 11253 11276 1272
mp 11257 1272 11277
+ 251 6
= 11279 168
spec 11260 1 1272
+ 231 168
= 11282 1
s 264
+ 231 17
s 11285
= 11286 193
refl 11284
law 11288
subst 11287 264 17 1272 11289
addS 251 5
law 11291
subst 11283 11284 168 11290 11292
mp 11280 11281 11293
intro 11294
mp 11262 11278 11295
intro 11296
mp 11265 11266 11297
intro 11298
mp 11251 1272 11299
intro 11300
+ 234 0
= 11302 246
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 5519 11307
imp 11308 89
spec 11249 0 1272
spec 451 112 1272
mp 5519 1272 11311
* 246 193
+ 11313 0
= 11314 168
spec 11304 193 1272
* 223 6
+ 11317 0
= 11318 1
+ 251 246
+ 231 223
= 11321 1
+ 64 1
+ 64 168
= 11323 11324
= 1 223
subst 10260 6 246 1272 10491
refl 246
law 11328
subst 11326 246 6 11327 11329
+ 58 6
refl 11331
law 11332
subst 11325 6 246 11330 11333
subst 11322 11279 168 11293 11334
mulS 246 1
law 11336
add0 11313
law 11338
subst 11319 11313 11320 11337 11339
subst 11319 11320 168 11335 11340
mp 11315 11316 11341
intro 11342
mp 11306 11312 11343
intro 11344
mp 11309 11310 11345
intro 11346
mp 11251 1272 11347
intro 11348
mp 11253 11301 11349
intro 11350
dne 11351
mp 11251 1272 11352
intro 11353
gen 11354
mp 455 11240 11355
intro 11356
dne 11357
intro 11358
mp 263 1272 1272
intro 11360
intro 11361
mp 458 1272 11362
intro 11363
dne 11364
mp 263 11359 11365
mp 11234 1272 11366
intro 11367
gen 11368
mp 461 1272 11369
intro 11370
dne 11371
intro 11372
gen 11373
mp 11179 11223 11374
gen 11375
mp 464 11167 11376
intro 11377
imp 97 451
spec 175 0 1272
spec 11379 1 11380
mp 97 11381 7608
gen 11382
mp 452 11378 11383
intro 11384
= 51 350
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
imp 348 11390
imp 11391 89
= 51 285
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
imp 283 11397
imp 11398 89
s 2463
+ 11400 1
= 11401 368
imp 11402 89
all 11403
imp 11404 89
+ 373 2463
= 51 11406
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
imp 11405 11411
imp 11412 89
imp 11399 11413
imp 361 11414
all 11415
all 11416
imp 11392 89
imp 11417 11418
imp 11419 89
imp 11420 89
imp 11392 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
spec 443 51 1272
s 8134
= 342 11428
imp 11429 89
all 11430
imp 11431 89
* 1 11428
+ 11433 51
= 51 11434
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
imp 11432 11439
imp 11440 89
* 168 51
s 11442
= 7 11443
imp 11444 89
all 11445
imp 11446 89
* 1 11443
+ 11448 5
= 51 11449
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
imp 11447 11454
imp 11455 89
s 6622
+ 11457 1
* 366 51
s 11459
= 11458 11460
imp 11461 89
all 11462
imp 11463 89
* 1 11460
+ 11465 6622
= 51 11466
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
imp 11464 11471
imp 11472 89
imp 11456 11473
imp 361 11474
all 11475
all 11476
imp 11441 89
imp 11477 11478
imp 11479 89
imp 11480 89
imp 11441 11481
imp 11482 89
spec 11424 51 1272
+ 341 0
= 11485 11428
spec 11430 0 1272
= 11485 1
+ 51 51
= 1 11428
= 11428 1
= 1 11489
= 11489 1
+ 51 0
s 11494
= 11495 193
add0 51
law 11497
refl 11495
law 11499
subst 11496 11494 51 11498 11500
addS 51 0
law 11502
subst 11493 11495 341 11501 11503
refl 11489
law 11505
subst 11492 11489 341 11504 11506
= 11428 193
refl 11428
law 11509
subst 11508 8134 51 8149 11510
subst 11491 341 11489 11507 11511
subst 11490 11428 11489 11512 11510
+ 11489 0
add0 11489
law 11515
= 11485 8607
refl 11485
law 11518
subst 11517 341 11489 11507 11519
subst 11488 11514 11489 11516 11520
subst 11488 11489 11428 11513 11521
mp 11486 11487 11522
intro 11523
mp 11432 1272 11524
* 0 11428
+ 11526 51
= 51 11527
spec 11436 0 1272
= 1 11527
= 11527 1
+ 0 51
spec 3 51 1272
= 11527 8602
= 11526 1
* 0 11489
spec 49 11489 1272
= 11526 48
refl 11526
law 11539
subst 11538 11428 11489 11512 11540
subst 11535 11536 0 11537 11541
refl 11527
law 11543
subst 11534 11526 0 11542 11544
subst 11531 11532 51 11533 11545
subst 11530 11527 51 11546 11544
mp 11528 11529 11547
intro 11548
mp 11438 11525 11549
intro 11550
mp 11441 1272 11551
mp 11477 1272 4674
mp 11441 11553 11551
intro 11554
mp 11480 11552 11555
intro 11556
mp 11483 11484 11557
intro 11558
mp 11426 11427 11559
intro 11560
gen 11561
mp 446 11385 11562
intro 11563
= 5 51
= 17 51
= 224 3144
imp 11567 89
all 11568
imp 11569 89
+ 3149 127
= 112 11571
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 11570 11576
imp 11577 89
= 112 1
imp 3157 11579
imp 11578 11580
= 169 3106
imp 11582 89
all 11583
imp 11584 89
+ 3111 17
= 127 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
imp 11585 11591
imp 11592 89
= 7 3106
imp 11594 89
all 11595
imp 11596 89
+ 3111 5
= 127 11598
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
imp 11597 11603
imp 11604 89
imp 11605 104
imp 11593 11606
all 11607
= 362 314
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
imp 312 11613
imp 11614 89
= 362 326
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
imp 325 11620
imp 11621 89
imp 11622 104
imp 11615 11623
all 11624
all 11625
all 11626
spec 339 5 1272
spec 11627 1 11628
spec 337 0 11629
spec 11608 17 11630
spec 11581 51 11631
mp 398 11632 1272
mp 357 11633 1272
intro 11634
mp 398 1272 1272
intro 11636
intro 11637
mp 400 1272 11638
intro 11639
dne 11640
mp 398 11635 11641
intro 11642
mp 385 1272 1272
intro 11644
intro 11645
mp 400 1272 11646
intro 11647
dne 11648
mp 385 11643 11649
intro 11650
mp 401 1272 1272
intro 11652
intro 11653
mp 403 1272 11654
intro 11655
dne 11656
mp 401 11651 11657
intro 11658
mp 403 1272 3798
intro 11660
dne 11661
mp 357 11659 11662
intro 11663
mp 404 11664 1272
mp 11566 1272 11665
intro 11666
gen 11667
mp 406 1272 11668
intro 11669
dne 11670
mp 11565 1272 11671
intro 11672
gen 11673
mp 409 1272 11674
intro 11675
dne 11676
intro 11677
gen 11678
gen 11679
mp 414 11564 11680
intro 11681
+ 766 17
= 11683 225
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
imp 312 11688
imp 11689 89
+ 5572 112
= 11691 362
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 5376 11696
imp 11697 89
= 7 4718
imp 11699 89
all 11700
imp 11701 89
+ 5572 5
= 11703 362
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
imp 11702 11708
imp 11709 89
imp 11710 3475
imp 11698 11711
+ 5584 17
= 11713 481
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
imp 4757 11718
imp 11719 89
= 7 4753
imp 11721 89
all 11722
imp 11723 89
+ 5584 5
= 11725 481
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
imp 11724 11730
imp 11731 89
imp 11732 104
imp 11720 11733
all 11734
= 252 533
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
imp 250 11740
imp 11741 89
= 264 533
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
imp 263 11747
imp 11748 89
imp 11749 104
imp 11742 11750
all 11751
all 11752
spec 276 127 1272
spec 11753 278 11754
spec 11735 5 11755
spec 11712 1 11756
+ 4723 5
= 362 11758
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
imp 11702 11763
imp 11764 89
imp 11765 11710
+ 5606 5
= 11767 481
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
imp 813 11772
imp 11773 89
imp 822 11774
all 11775
= 533 285
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
imp 283 11781
imp 11782 89
= 294 533
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
imp 283 11788
imp 11789 89
imp 11783 11790
all 11791
all 11792
spec 305 127 1272
spec 11793 112 11794
spec 11776 17 11795
spec 11766 5 11796
mp 321 11797 1272
mp 11690 11757 11798
spec 11766 1 11796
mp 333 11800 1272
mp 11077 11799 11801
intro 11802
intro 11803
gen 11804
gen 11805
gen 11806
gen 11807
gen 11808
mp 340 11682 11809
intro 11810
mp 291 1272 11127
intro 11812
dne 11813
mp 283 1272 11814
spec 11685 1 1272
= 11140 1
subst 11817 285 127 5313 11147
mp 295 11816 11818
intro 11819
mp 11687 1272 11820
intro 11821
gen 11822
mp 288 5303 11823
intro 11824
dne 11825
mp 298 11815 11826
intro 11827
intro 11828
gen 11829
gen 11830
gen 11831
gen 11832
mp 306 11811 11833
intro 11834
imp 236 89
all 11836
= 112 17
= 232 11285
= 5958 1645
= 127 112
imp 11840 11841
= 1602 13
= 225 5
imp 11843 11844
all 11845
spec 46 112 1272
spec 11846 17 11847
spec 11842 231 11848
+ 9210 127
= 11850 1
= 362 1
+ 8749 112
+ 9210 112
= 11853 11854
imp 634 3475
imp 121 11856
spec 214 5 1272
spec 11857 1 11858
= 386 226
imp 11860 89
all 11861
imp 11862 89
= 224 476
imp 11864 89
all 11865
imp 11866 89
+ 553 112
= 11868 362
+ 8749 127
= 11870 362
imp 11871 204
imp 11869 11872
imp 11867 11873
= 2260 1323
imp 11875 89
all 11876
imp 11877 89
+ 1366 127
= 11879 481
* 476 1
+ 11881 225
= 11882 481
imp 11883 204
imp 11880 11884
imp 11878 11885
all 11886
= 1686 1498
imp 11888 89
all 11889
imp 11890 89
+ 1687 225
= 11892 533
* 1323 1
+ 11894 17
= 11895 533
imp 11896 204
imp 11893 11897
imp 11891 11898
all 11899
all 11900
= 224 2949
imp 11902 89
all 11903
imp 11904 89
+ 1721 112
= 11906 941
* 1498 1
+ 11908 17
= 11909 941
imp 11910 204
imp 11907 11911
imp 11905 11912
all 11913
all 11914
all 11915
= 232 1416
= 235 1416
imp 11918 204
imp 11917 11919
imp 230 11920
all 11921
all 11922
all 11923
all 11924
spec 244 225 1272
spec 11925 127 11926
spec 11916 17 11927
spec 11901 112 11928
spec 11887 1 11929
spec 11874 5 11930
mp 11863 11931 1272
mp 236 11932 1272
mp 233 11933 1272
mp 108 11859 11934
= 2260 476
imp 11936 89
all 11937
imp 11938 89
= 11850 362
= 11853 362
imp 11941 634
imp 11940 11942
imp 11939 11943
= 1686 1323
imp 11945 89
all 11946
imp 11947 89
+ 1366 225
= 11949 481
+ 11881 127
= 11951 481
imp 11952 204
imp 11950 11953
imp 11948 11954
all 11955
= 3545 1498
imp 11957 89
all 11958
imp 11959 89
+ 1687 362
= 11961 533
imp 11962 11897
imp 11960 11963
all 11964
all 11965
spec 11916 112 11927
spec 11966 17 11967
spec 11956 5 11968
spec 11944 1 11969
mp 230 11970 1272
mp 233 11971 1272
mp 236 11972 1272
mp 204 11935 11973
subst 1552 5 1 11974 1554
subst 1256 1 5 11975 1277
refl 11285
law 11977
subst 11855 5 1 11976 11978
= 1 11868
refl 235
law 11981
subst 11980 235 225 1272 11982
subst 11852 235 11285 11979 11983
subst 11851 225 11285 11984 1272
mp 11839 11849 11985
mp 11838 1272 11986
intro 11987
gen 11988
mp 11837 1272 11989
intro 11990
dne 11991
mp 37 1272 11992
intro 11993
gen 11994
mp 255 1272 11995
intro 11996
dne 11997
intro 11998
mp 268 1272 1272
intro 12000
intro 12001
mp 270 1272 12002
intro 12003
dne 12004
mp 268 11999 12005
intro 12006
mp 270 1272 11362
intro 12008
dne 12009
mp 263 12007 12010
intro 12011
mp 271 12012 1272
intro 12013
mp 256 1272 1272
intro 12015
intro 12016
mp 258 1272 12017
intro 12018
dne 12019
mp 256 12014 12020
intro 12021
mp 250 1272 1272
intro 12023
intro 12024
mp 258 1272 12025
intro 12026
dne 12027
mp 250 12022 12028
intro 12029
mp 259 12030 1272
intro 12031
intro 12032
gen 12033
gen 12034
gen 12035
gen 12036
mp 277 11835 12037
intro 12038
s 11850
+ 12040 1
= 12041 11850
imp 12042 89
all 12043
imp 12044 89
spec 181 232 1272
+ 11868 1
= 12047 11850
imp 12048 89
all 12049
imp 12050 89
= 12041 11868
imp 12052 89
all 12053
imp 12054 89
+ 10955 225
s 12056
+ 12057 1
* 476 17
+ 12059 127
= 12058 12060
imp 12061 89
all 12062
imp 12063 89
+ 12060 1
= 12065 5
imp 12066 89
all 12067
imp 12068 89
= 12058 5
imp 12070 89
all 12071
imp 12072 89
imp 12069 12073
imp 12064 12074
* 1323 127
+ 12076 362
s 12077
+ 12078 1
= 12079 17
imp 12080 89
all 12081
imp 12082 89
= 12079 5
imp 12084 89
all 12085
imp 12086 89
imp 108 12087
imp 12083 12088
all 12089
s 232
spec 125 12091 1272
spec 12090 235 12092
spec 12075 232 12093
+ 9210 226
+ 12095 1
= 12096 11868
imp 12097 89
all 12098
imp 12099 89
= 12041 12095
imp 12101 89
all 12102
imp 12103 89
+ 10955 476
= 12058 12105
imp 12106 89
all 12107
imp 12108 89
+ 12105 1
= 12110 5
imp 12111 89
all 12112
imp 12113 89
imp 12114 12073
imp 12109 12115
spec 12090 11321 12092
spec 12116 235 12117
+ 9210 223
+ 12119 1
= 12120 12095
imp 12121 89
all 12122
imp 12123 89
= 12041 12119
imp 12125 89
all 12126
imp 12127 89
+ 10955 226
= 12058 12129
imp 12130 89
all 12131
imp 12132 89
+ 12129 1
= 12134 5
imp 12135 89
all 12136
imp 12137 89
imp 12138 12073
imp 12133 12139
+ 231 246
spec 12090 12141 12092
spec 12140 11321 12142
= 12091 12141
= 12040 1
imp 12145 12073
spec 110 12091 1272
spec 12146 12141 12147
= 1 12119
addS 231 112
law 12150
refl 12141
law 12152
subst 12149 12141 12091 12151 12153
mp 12144 12148 12154
mp 12128 12143 12155
+ 9210 1
= 12157 9210
imp 12158 89
all 12159
imp 12160 89
+ 10955 1
= 12162 10955
imp 12163 89
all 12164
imp 12165 89
= 2260 5
imp 12167 89
all 12168
imp 12169 89
+ 10955 5
= 12134 12171
imp 12172 89
all 12173
imp 12174 89
imp 12170 12175
imp 12166 12176
+ 12076 1
= 12178 12076
imp 12179 89
all 12180
imp 12181 89
+ 12076 17
+ 12183 1
+ 12076 5
= 12184 12185
imp 12186 89
all 12187
imp 12188 89
imp 108 12189
imp 12182 12190
all 12191
+ 3659 1
= 12193 112
imp 12194 89
all 12195
imp 12196 89
+ 3659 17
+ 12198 1
= 12199 135
imp 12200 89
all 12201
imp 12202 89
imp 108 12203
imp 12197 12204
all 12205
all 12206
spec 144 231 1272
spec 12207 231 12208
spec 12192 246 12209
spec 12177 223 12210
spec 92 231 1272
mp 12161 12211 12212
mp 230 12213 1272
mp 12124 12156 12214
mp 12104 12118 12215
+ 553 1
= 12217 11868
imp 12218 89
all 12219
imp 12220 89
= 12096 553
imp 12222 89
all 12223
imp 12224 89
= 12110 12059
imp 12226 89
all 12227
imp 12228 89
+ 12059 1
= 12230 5
imp 12231 89
all 12232
imp 12233 89
imp 12234 12114
imp 12229 12235
+ 12076 1323
+ 12237 1
= 12238 17
imp 12239 89
all 12240
imp 12241 89
= 12238 5
imp 12243 89
all 12244
imp 12245 89
imp 108 12246
imp 12242 12247
all 12248
spec 125 11321 1272
spec 12249 234 12250
spec 12236 235 12251
* 226 168
+ 12253 1
= 12254 553
imp 12255 89
all 12256
imp 12257 89
= 12096 12253
imp 12259 89
all 12260
imp 12261 89
* 476 246
= 12110 12263
imp 12264 89
all 12265
imp 12266 89
+ 12263 1
= 12268 5
imp 12269 89
all 12270
imp 12271 89
imp 12272 12114
imp 12267 12273
spec 12249 11317 12250
spec 12274 234 12275
= 11321 11317
= 12095 1
imp 12278 12114
spec 110 11321 1272
spec 12279 11317 12280
= 1 12253
mulS 223 5
law 12283
refl 11317
law 12285
subst 12282 11317 11321 12284 12286
mp 12277 12281 12287
mp 12262 12276 12288
= 12268 1366
imp 12290 89
all 12291
imp 12292 89
imp 3235 12293
imp 10954 12294
= 3545 1323
imp 12296 89
all 12297
imp 12298 89
* 1323 17
+ 12300 1
= 12301 1687
imp 12302 89
all 12303
imp 12304 89
imp 108 12305
imp 12299 12306
all 12307
= 3558 112
imp 12309 89
all 12310
imp 12311 89
* 1498 17
+ 12313 1
= 12314 148
imp 12315 89
all 12316
imp 12317 89
imp 108 12318
imp 12312 12319
all 12320
all 12321
spec 157 223 1272
spec 12322 223 12323
spec 12308 6 12324
spec 12295 1 12325
mp 10950 12326 10988
mp 186 12327 1272
mp 12258 12289 12328
mp 12225 12252 12329
= 235 235
spec 12219 17 1272
mp 12331 12332 11982
intro 12333
mp 12221 12330 12334
mp 12100 12216 12335
mp 12055 12094 12336
= 235 232
= 11868 1
imp 12339 12069
spec 110 235 1272
spec 12340 232 12341
= 1 11850
refl 232
law 12344
subst 12343 232 225 1272 12345
subst 12339 225 232 12346 1272
mp 12338 12342 12347
mp 12051 12337 12348
mp 12045 12046 12349
intro 12350
imp 204 89
spec 221 1 1272
spec 220 5 12353
mp 12352 12354 1272
mp 186 12351 12355
intro 12356
dne 12357
intro 12358
intro 12359
intro 12360
gen 12361
gen 12362
gen 12363
gen 12364
gen 12365
gen 12366
mp 245 12039 12367
intro 12368
imp 1256 89
spec 209 5 7839
imp 642 634
spec 206 5 1272
spec 12372 1 12373
mp 200 12374 1272
mp 204 12371 12375
spec 10390 1 10391
subst 1256 1 5 1272 1277
mp 104 12377 12378
mp 108 1272 12379
intro 12380
mp 12370 12376 12381
intro 12382
gen 12383
gen 12384
mp 222 12369 12385
intro 12386
spec 4661 1 4662
spec 7602 5 12388
spec 3478 1 3479
mp 108 12390 1272
mp 187 12391 1272
mp 186 12389 12392
mp 204 12393 1272
mp 4643 4644 12394
intro 12395
dne 12396
intro 12397
intro 12398
gen 12399
gen 12400
mp 215 12387 12401
intro 12402
mp 192 10120 1272
= 224 112
imp 12405 89
all 12406
imp 12407 89
spec 12406 1 1272
+ 223 5
= 12410 1
= 1 133
refl 135
law 12413
subst 12412 135 17 1272 12414
subst 5825 17 135 12415 5832
= 12410 128
+ 51 1645
+ 112 193
+ 127 6
= 1 12420
= 12420 1
+ 127 6170
= 12423 1
+ 51 2590
= 12425 447
spec 6401 1 6402
refl 2569
law 12428
subst 12426 113 1645 12427 12429
+ 127 447
+ 51 128
= 12431 12432
spec 6413 51 6414
spec 12433 1 12434
subst 12424 2569 12418 12430 12435
= 12420 128
refl 12419
law 12438
subst 12437 193 447 8621 12439
subst 12422 2568 12418 12436 12440
subst 12421 12419 12418 12441 12439
+ 1597 1
+ 2566 5
= 12444 1
+ 2566 1
= 12446 12432
spec 8009 112 8010
spec 12447 1 12448
subst 12445 2569 12418 12430 12449
= 12410 13
refl 386
law 12452
subst 12451 246 1597 7001 12453
subst 12411 12443 12418 12450 12454
subst 12411 12418 12419 12442 12455
subst 12417 193 5 9359 12456
subst 12411 135 17 12416 12457
mp 7597 12409 12458
intro 12459
mp 12408 1272 12460
intro 12461
gen 12462
mp 196 12404 12463
intro 12464
dne 12465
mp 7600 1272 12466
intro 12467
= 112 113
subst 12469 0 1 10127 2288
subst 11579 25 5 1272 12470
mp 37 1272 12471
intro 12472
dne 12473
mp 7600 1272 12474
intro 12475
mp 192 12468 12476
intro 12477
dne 12478
mp 7600 1272 12479
intro 12480
gen 12481
mp 107 1272 12482
intro 12483
dne 12484
intro 12485
intro 12486
gen 12487
gen 12488
mp 211 12403 12489
intro 12490
imp 186 89
= 8 168
imp 12493 89
all 12494
imp 12495 89
imp 12492 12496
all 12497
imp 206 12498
all 12499
imp 97 89
imp 12501 10155
all 12502
ind 206
mp 97 1272 7608
intro 12505
dne 12506
intro 12507
gen 12508
mp 12503 12504 12509
= 25 246
imp 12511 89
all 12512
imp 12513 89
spec 175 1 1272
spec 174 17 12515
imp 10217 679
spec 12517 1 1272
= 224 6
imp 12519 89
all 12520
imp 12521 89
imp 855 12522
spec 175 17 1272
spec 12523 1 12524
mp 121 12525 1272
subst 4658 193 5 9359 12526
mp 7600 1272 12527
intro 12528
mp 642 12518 12529
mp 634 12516 12530
subst 10213 193 5 9359 12531
mp 12514 1272 12532
intro 12533
gen 12534
mp 196 12404 12535
intro 12536
dne 12537
mp 12496 1272 12538
intro 12539
spec 97 6 1272
subst 10138 0 1 10127 12541
mp 12496 1272 12542
intro 12543
mp 192 12540 12544
intro 12545
dne 12546
intro 12547
gen 12548
intro 12549
gen 12550
mp 12500 12510 12551
mp 207 12491 12552
intro 12553
= 193 0
imp 12555 89
= 6 193
imp 12557 89
all 12558
imp 12559 89
imp 12556 12560
imp 198 12561
all 12562
= 0 0
imp 12564 89
= 0 193
imp 12566 89
all 12567
imp 12568 89
imp 12565 12569
ind 198
refl 0
law 12572
mp 12564 1272 12573
intro 12574
dne 12575
intro 12576
mp 12570 12571 12577
= 193 193
spec 12558 1 1272
refl 193
law 12581
mp 12579 12580 12582
intro 12583
intro 12584
intro 12585
gen 12586
mp 12563 12578 12587
mp 199 12554 12588
intro 12589
mp 186 12389 1272
spec 110 1 1272
spec 109 5 12592
subst 1552 5 1 1272 1554
mp 1256 12593 12594
mp 204 12591 12595
mp 4643 4644 12596
intro 12597
intro 12598
gen 12599
gen 12600
mp 190 12590 12601
intro 12602
nz 1
law 12604
+ 5 193
= 12606 8577
+ 1 6
= 12608 8607
= 6 0
imp 12609 12610
+ 1 168
= 12612 13
= 168 5
imp 12613 12614
all 12615
spec 46 193 1272
spec 12616 0 12617
spec 12611 5 12618
+ 17 6
= 12620 1
= 1 1652
refl 8577
law 12623
subst 12622 8577 5 8581 12624
subst 8557 5 8577 12625 1272
+ 17 6170
= 12627 1
+ 17 447
= 12629 8566
spec 6254 51 6255
spec 12630 1 12631
subst 12628 7457 8554 8564 12632
= 12620 25
refl 12606
law 12635
subst 12634 193 447 8621 12636
subst 12621 7456 8554 12633 12637
subst 12621 8554 7 8596 12638
subst 12621 7 8577 12626 12639
mp 12607 12619 12640
mp 12555 12605 12641
mp 89 1272 12642
intro 12643
gen 12644
mp 179 1272 12645
intro 12646
dne 12647
intro 12648
gen 12649
mp 182 12603 12650
intro 12651
spec 10501 1 1272
+ 246 5
= 12654 193
= 1 135
refl 25
law 12657
subst 12656 25 5 1272 12658
subst 1552 5 25 12659 1554
= 12654 1
+ 51 42
s 25
s 135
= 1 12664
= 12664 1
+ 42 51
+ 5 112
+ 12668 51
= 12669 1
+ 1 1595
spec 7458 17 7460
+ 1 1644
+ 5 1649
= 12674 8
refl 12673
law 12676
subst 12675 1644 1595 1648 12677
+ 12668 1
= 12679 6252
spec 22 17 5954
spec 12680 51 12681
subst 12670 12673 12671 12678 12682
subst 12670 12671 12662 12672 12683
s 42
= 1 12669
+ 42 0
s 12687
+ 12668 0
s 12689
= 12690 193
add0 42
law 12692
refl 12688
law 12694
subst 12691 12687 42 12693 12695
addS 42 0
law 12697
subst 12670 12688 12685 12696 12698
refl 12667
law 12700
subst 12686 12667 12685 12699 12701
= 12664 193
spec 1646 1 1647
refl 12663
law 12705
subst 12703 25 42 12704 12706
subst 12666 12685 12667 12702 12707
subst 12666 12667 12662 12684 12708
subst 12665 12663 12662 12709 12706
+ 1597 5
= 12711 1
+ 51 135
= 12713 447
refl 8566
law 12715
subst 12714 25 42 12704 12716
= 12443 2569
spec 8009 17 8010
spec 12718 1 12719
subst 12712 8566 12662 12717 12720
= 12654 13
refl 169
law 12723
subst 12722 168 1595 1668 12724
subst 12661 8565 12662 12721 12725
subst 12661 12662 12663 12710 12726
subst 12655 25 5 12660 12727
mp 170 12653 12728
intro 12729
mp 10503 1272 12730
intro 12731
gen 12732
mp 107 1272 12733
intro 12734
dne 12735
intro 12736
gen 12737
gen 12738
mp 176 12652 12739
intro 12740
spec 130 1 1272
+ 113 5
= 12743 18
= 2591 113
= 2590 112
imp 12745 12746
= 4064 8
= 4063 5
imp 12748 12749
all 12750
spec 40 113 1272
spec 12751 17 12752
spec 12747 5 12753
+ 2590 17
= 12755 1
+ 1 12668
+ 133 5
= 1 12758
= 12758 1
+ 2529 5
= 12761 1
+ 5 1645
spec 32 112 6270
+ 17 2590
= 12765 25
refl 6252
law 12767
subst 12766 113 1645 12427 12768
+ 2529 1
+ 17 128
= 12770 12771
spec 5911 112 5912
spec 12772 1 12773
subst 12762 6252 12763 12769 12774
subst 12762 12763 12757 12764 12775
= 12758 13
spec 6401 5 6402
refl 159
law 12779
subst 12777 135 12668 12778 12780
subst 12760 12679 12757 12776 12781
subst 12759 159 12757 12782 12780
+ 1645 5
+ 5 127
+ 12785 17
= 12786 1
+ 1 135
+ 5 133
= 12789 8
refl 12788
law 12791
subst 12790 135 12668 12778 12792
+ 12785 1
= 12794 2572
spec 22 112 5954
spec 12795 5 12796
subst 12787 12788 12757 12793 12797
= 12755 42
refl 12743
law 12800
subst 12799 113 1645 12427 12801
subst 12756 12784 12757 12798 12802
subst 12756 12757 159 12783 12803
subst 12756 159 18 1272 12804
mp 12744 12754 12805
mp 114 12742 12806
intro 12807
mp 132 1272 12808
intro 12809
gen 12810
mp 162 1272 12811
intro 12812
dne 12813
intro 12814
gen 12815
gen 12816
gen 12817
mp 167 12741 12818
intro 12819
+ 1060 1
= 12821 146
imp 12822 89
all 12823
imp 12824 89
+ 1107 1
= 12826 1060
imp 12827 89
all 12828
imp 12829 89
+ 6622 2453
+ 1060 12831
= 12832 146
spec 12828 12831 1272
+ 1590 64
+ 1107 12835
= 12836 580
= 1 5794
refl 771
law 12839
subst 12838 771 127 1272 12840
subst 5310 127 771 12841 5312
* 5794 5
+ 1590 12843
+ 1107 12844
* 5794 1
= 12845 12846
= 1 2590
refl 113
law 12849
subst 12848 113 17 1272 12850
subst 5825 17 113 12851 5832
= 12845 1
+ 6622 991
+ 1447 12854
+ 64 12855
* 771 113
* 5794 2590
= 1 12858
= 12858 1
+ 5 225
* 12861 1645
+ 17 362
* 12863 12785
= 12864 1
+ 64 6622
+ 1447 991
+ 12866 12867
+ 6646 1590
+ 363 2843
+ 12869 12870
= 12871 1
+ 6622 12867
+ 64 12873
+ 1590 12870
+ 6646 12875
= 12876 6664
+ 1590 5881
+ 363 7994
= 12878 12879
spec 9029 1447 9030
spec 12880 991 12881
refl 12874
law 12883
subst 12877 12873 12855 12882 12884
+ 12869 1
+ 6646 7994
= 12886 12887
spec 6774 6622 6775
spec 12888 12867 12889
subst 12872 12874 12856 12885 12890
* 5 1645
* 225 1645
+ 12892 12893
* 17 12785
* 362 12785
+ 12895 12896
= 12897 1
+ 12866 12893
+ 12869 12896
= 12900 12886
= 12896 1
+ 1614 1060
+ 1632 1107
= 12904 1
+ 1447 1060
+ 363 1107
= 12907 5881
spec 6483 112 6484
refl 12906
law 12910
subst 12908 1060 991 12909 12911
+ 1 1107
= 12904 12913
refl 12903
law 12915
subst 12914 1614 1447 6485 12916
subst 12905 12906 12867 12912 12917
* 481 8
* 481 5
+ 12920 9173
= 12919 12921
all 12922
spec 74 225 1272
spec 12923 1 12924
spec 1635 112 12925
subst 12902 12903 12867 12918 12926
refl 12899
law 12928
subst 12901 12893 12867 12927 12929
+ 1 12896
= 12897 12931
= 12895 1
+ 59 6622
+ 69 1590
= 12935 8866
refl 12934
law 12937
subst 12936 59 64 8054 12938
spec 6023 1 6024
spec 72 112 12940
subst 12933 12934 12866 12939 12941
refl 12894
law 12943
subst 12932 12892 12866 12942 12944
subst 12898 12899 12868 12930 12945
* 12863 1
+ 70 1633
= 12947 12948
* 135 1
+ 608 59
= 12950 12951
all 12952
spec 80 5 1272
spec 12953 225 12954
spec 12949 1645 12955
subst 12865 12894 12868 12946 12956
subst 12865 12868 12856 12891 12957
* 12861 113
* 12863 2590
= 12960 12947
refl 12959
law 12962
subst 12961 113 1645 12427 12963
* 1 2590
= 12858 12965
spec 6115 5 6116
refl 12857
law 12968
subst 12966 771 12861 12967 12969
subst 12860 12959 12862 12964 12970
subst 12860 12862 12856 12958 12971
subst 12859 12857 12856 12972 12969
+ 1447 6622
+ 64 12974
+ 991 12975
+ 363 1590
+ 6646 12977
+ 2843 12978
= 12979 1
+ 991 12974
+ 64 12981
+ 2843 12977
+ 6646 12983
= 12984 6664
= 12983 1
+ 991 6622
+ 1447 12987
+ 2843 1590
+ 363 12989
= 12990 5881
+ 2843 1
+ 1 2843
= 12992 12993
spec 15 991 1272
spec 12994 6622 12995
refl 12988
law 12997
subst 12991 12987 12854 12996 12998
+ 2843 5881
+ 363 12992
= 13000 13001
+ 2877 8
+ 2877 1
+ 5 13004
= 13003 13005
all 13006
spec 34 991 1272
spec 13007 1447 13008
spec 13002 6622 13009
subst 12986 12988 12855 12999 13010
refl 12982
law 13012
subst 12985 12981 12855 13011 13013
+ 2843 6664
+ 6646 12992
= 13015 13016
spec 13007 64 13008
spec 13017 12974 13018
subst 12980 12982 12856 13014 13019
* 771 1
+ 6622 13021
+ 991 13022
+ 2843 12844
= 13024 12992
= 12844 1
+ 64 1447
+ 6622 13027
+ 6646 363
+ 1590 13029
= 13030 1
+ 6622 1447
+ 64 13032
+ 1590 363
+ 6646 13034
= 13035 6664
spec 8867 1447 8868
refl 13033
law 13038
subst 13036 13032 12974 13037 13039
+ 1590 6664
= 13041 12887
spec 9029 64 9030
spec 13042 1447 13043
subst 13031 13033 12975 13040 13044
= 12844 7994
= 12843 1
* 12861 1
* 12863 5
= 13049 1
+ 59 1614
+ 69 1632
= 13052 1
+ 64 1614
+ 6646 1632
= 13055 6664
refl 13054
law 13057
subst 13056 1614 1447 6485 13058
= 13052 6489
refl 13051
law 13061
subst 13060 59 64 8054 13062
subst 13053 13054 13027 13059 13063
spec 12949 1 12955
subst 13050 13051 13027 13064 13065
= 12843 64
refl 13021
law 13068
subst 13067 771 12861 12967 13069
subst 13047 13048 13027 13066 13070
refl 13022
law 13072
subst 13046 13021 13027 13071 13073
subst 13026 13028 12975 13045 13074
refl 13023
law 13076
subst 13025 13022 12975 13075 13077
+ 1 12844
= 12845 13079
+ 1060 13022
refl 13081
law 13082
subst 13080 1060 991 12909 13083
subst 12853 13023 12976 13078 13084
subst 12853 12976 12856 13020 13085
subst 12853 12856 12857 12973 13086
subst 12847 113 17 12852 13087
subst 12837 771 127 12842 13088
mp 12833 12834 13089
intro 13090
mp 12830 1272 13091
intro 13092
gen 13093
mp 116 1272 13094
intro 13095
dne 13096
mp 12825 1272 13097
intro 13098
gen 13099
mp 131 1272 13100
intro 13101
dne 13102
intro 13103
intro 13104
gen 13105
gen 13106
gen 13107
gen 13108
mp 158 12820 13109
intro 13110
+ 2526 1
= 13112 133
imp 13113 89
all 13114
imp 13115 89
+ 1063 1
= 13117 2526
imp 13118 89
all 13119
imp 13120 89
+ 2526 8
= 13122 133
spec 13119 8 1272
+ 1063 18
= 13125 1645
+ 5794 1
= 13125 13127
= 13125 1
+ 5 2563
+ 1 13130
+ 771 113
+ 5794 2590
= 1 13133
= 13133 1
+ 12861 1645
+ 12863 12785
= 13137 1
+ 1 2563
+ 5 13139
spec 32 2563 6270
+ 225 1645
+ 5 13142
+ 362 12785
+ 17 13144
= 13145 25
= 13144 1
+ 1 2526
+ 5 1063
= 13149 8
spec 6115 112 6116
refl 13148
law 13152
subst 13150 2526 2563 13151 13153
+ 481 8
+ 5 4150
= 13155 13156
all 13157
spec 34 225 1272
spec 13158 1 13159
spec 2550 112 13160
subst 13147 13148 13139 13154 13161
refl 13143
law 13163
subst 13146 13142 13139 13162 13164
+ 12863 1
+ 17 2548
= 13166 13167
spec 5911 225 5912
spec 13168 1645 13169
subst 13138 13143 13140 13165 13170
subst 13138 13140 13131 13141 13171
+ 12861 113
+ 12863 2590
= 13174 13166
refl 13173
law 13176
subst 13175 113 1645 12427 13177
+ 1 2590
= 13133 13179
refl 13132
law 13181
subst 13180 771 12861 12967 13182
subst 13135 13173 13136 13178 13183
subst 13135 13136 13131 13172 13184
subst 13134 13132 13131 13185 13182
+ 2563 13
+ 127 362
+ 13188 5964
= 13189 1
+ 1 12861
+ 112 13191
+ 5 12863
+ 127 13193
= 13194 1
+ 112 12861
+ 1 13196
+ 127 12863
+ 5 13198
= 13199 8
+ 127 25
= 13201 12771
spec 6413 5 6414
spec 13202 225 13203
refl 13197
law 13205
subst 13200 13196 13130 13204 13206
spec 2573 12861 6421
subst 13195 13197 13131 13207 13208
+ 225 13
+ 112 13210
+ 362 5964
+ 127 13212
= 13213 128
= 13212 1
+ 1 771
+ 5 5794
= 13217 8
refl 13216
law 13219
subst 13218 771 12861 12967 13220
spec 2550 5 13160
subst 13215 13216 13191 13221 13222
refl 13211
law 13224
subst 13214 13210 13191 13223 13225
+ 13188 1
+ 127 2548
= 13227 13228
+ 771 1
= 13230 6410
all 13231
spec 23 112 1272
spec 13232 225 13233
spec 13229 13 13234
subst 13190 13211 13192 13226 13235
subst 13190 13192 13131 13209 13236
+ 2563 8
+ 13188 18
= 13239 13227
refl 13238
law 13241
subst 13240 8 13 6212 13242
+ 1 18
= 13125 13244
refl 13122
law 13246
subst 13245 2526 2563 13151 13247
subst 13129 13238 13187 13243 13248
subst 13129 13187 13131 13237 13249
subst 13129 13131 13132 13186 13250
subst 13128 113 17 12852 13251
subst 13126 771 127 12842 13252
mp 13123 13124 13253
intro 13254
mp 13121 1272 13255
intro 13256
gen 13257
mp 116 1272 13258
intro 13259
dne 13260
mp 13116 1272 13261
intro 13262
gen 13263
mp 131 1272 13264
intro 13265
dne 13266
intro 13267
intro 13268
gen 13269
gen 13270
gen 13271
gen 13272
mp 145 13111 13273
intro 13274
= 2571 17
spec 10413 8 1272
+ 225 18
= 13278 1
= 13278 13
= 1 4063
subst 13281 2590 112 1272 4219
refl 112
law 13283
subst 7795 112 2590 13282 13284
+ 1 12785
+ 4063 5
= 1 13287
= 13287 1
+ 4407 5
= 13290 1
+ 5 5958
spec 32 127 6270
+ 17 771
= 13294 25
spec 1603 1 1604
refl 2572
law 13297
subst 13295 128 5958 13296 13298
+ 4407 1
+ 17 1601
= 13300 13301
spec 5911 127 5912
spec 13302 1 13303
subst 13291 2572 13292 13299 13304
subst 13291 13292 13286 13293 13305
= 13287 13
spec 1603 5 1604
refl 2591
law 13309
subst 13307 2590 12785 13308 13310
subst 13289 12794 13286 13306 13311
subst 13288 2591 13286 13312 13310
+ 127 13
+ 225 5964
= 13315 1
+ 5 4063
= 13317 8
refl 13179
law 13319
subst 13318 2590 12785 13308 13320
spec 2551 1 2552
spec 6412 5 13322
subst 13316 13179 13286 13321 13323
= 13278 1601
refl 2571
law 13326
subst 13325 8 13 6212 13327
subst 13279 13314 13286 13324 13328
subst 13279 13286 2591 13313 13329
subst 13280 2590 112 13285 13330
subst 13279 113 17 12852 13331
mp 13276 13277 13332
intro 13333
mp 10415 1272 13334
intro 13335
gen 13336
mp 116 1272 13337
intro 13338
dne 13339
mp 5458 1272 13340
intro 13341
gen 13342
mp 116 1272 13343
intro 13344
dne 13345
intro 13346
intro 13347
gen 13348
gen 13349
gen 13350
mp 126 13275 13351
intro 13352
= 8577 1
spec 106 0 1272
= 1652 1
subst 13356 5 1 1272 8581
mp 13354 13355 13357
intro 13358
intro 13359
gen 13360
gen 13361
mp 111 13353 13362
intro 13363
= 8602 193
spec 100 51 1272
= 1 6
subst 13367 193 447 8621 12582
subst 8606 447 193 13368 8604
mp 13365 13366 13369
intro 13370
gen 13371
mp 103 13364 13372
intro 13373
spec 95 1 1272
spec 3 1 1272
mp 3 13375 13376
intro 13377
gen 13378
mp 98 13374 13379
intro 13380
= 8607 1
spec 90 0 1272
mp 13382 13383 8611
intro 13384
gen 13385
mp 93 13381 13386
intro 13387
* 69 193
* 5 193
* 17 13390
= 13389 13391
imp 84 13392
all 13393
* 59 0
* 1 0
* 5 13396
= 13395 13397
ind 84
* 69 0
= 13400 1
* 5 0
= 1309 70
= 1 13402
mul0 1
law 13405
refl 13396
law 13407
subst 13404 13396 0 13406 13408
refl 13402
law 13410
subst 13403 0 13396 13409 13411
= 1 1309
mul0 5
law 13414
subst 13413 13402 0 13415 13411
subst 10121 13402 13397 13412 13416
mul0 59
law 13418
subst 13401 0 13397 13417 13419
mp 13398 13399 13420
* 664 6
= 13422 1
+ 82 69
* 664 5
+ 13425 664
= 13426 1
+ 83 69
+ 9281 664
= 13429 1
+ 59 5
* 17 13431
+ 69 17
* 112 13433
= 13434 608
* 17 6
= 1 13436
mulS 5 1
law 13438
refl 13390
law 13440
subst 13437 13390 13431 13439 13441
refl 13432
law 13443
subst 13435 13431 13390 13442 13444
= 1 13434
+ 69 1
* 112 13447
+ 9281 608
= 13448 13449
spec 6840 59 6841
spec 13450 5 13451
subst 13446 13432 13428 13452 13444
subst 13430 13432 13391 13445 13453
= 13426 8359
refl 13424
law 13456
subst 13455 82 83 1272 13457
subst 13427 13428 13391 13454 13458
mulS 69 1
law 13460
subst 13423 13424 13391 13459 13461
intro 13462
gen 13463
mp 13394 13421 13464
gen 13465
gen 13466
mp 87 13388 13467
intro 13468
+ 112 17
* 13470 5
= 13471 1
* 1 18
* 5 13470
= 13474 1
+ 7962 64
+ 6622 6646
= 13477 1
+ 70 64
+ 148 6646
+ 148 1
= 13480 13481
spec 66 1 1272
spec 65 5 13483
refl 13479
law 13485
subst 13482 64 59 13484 13486
+ 1 6646
= 13477 13488
spec 65 17 13483
refl 13476
law 13491
subst 13489 7962 70 13490 13492
subst 13478 13479 77 13487 13493
* 5 113
+ 6622 59
= 13495 13496
spec 73 17 6059
spec 13497 5 13498
subst 13475 13476 77 13494 13499
* 13470 1
* 1 13470
= 13501 13502
spec 66 18 1272
spec 13503 1 13504
subst 13472 13473 77 13500 13505
gen 13506
gen 13507
gen 13508
mp 81 13469 13509
intro 13510
* 17 12606
* 17 193
+ 69 13513
= 13512 13514
imp 72 13515
all 13516
* 5 8607
+ 59 13402
= 13518 13519
ind 72
* 17 8577
= 13522 1
= 69 1
+ 59 0
+ 69 0
= 13526 13447
refl 13525
law 13528
subst 13527 0 13402 13416 13529
= 1 13526
add0 59
law 13532
subst 13531 13525 59 13533 13529
subst 13524 13525 13519 13530 13534
= 13522 70
refl 13518
law 13537
subst 13536 8607 1 8611 13538
subst 13523 59 13519 13535 13539
mp 13520 13521 13540
* 112 12620
= 13542 1
* 17 9
s 18
* 112 13545
= 13546 1
+ 68 17
* 112 18
+ 13549 112
= 13550 1
+ 71 17
+ 664 148
+ 13553 112
= 13554 1
+ 70 17
+ 69 13556
+ 148 112
+ 664 13558
+ 664 1
= 13559 13560
* 112 6
= 1 13562
mulS 17 1
law 13564
refl 13513
law 13566
subst 13563 13513 13556 13565 13567
refl 13557
law 13569
subst 13561 13556 13513 13568 13570
+ 13553 1
+ 664 13481
= 13572 13573
+ 1757 5
+ 13575 1
+ 1757 8
= 13576 13577
all 13578
spec 23 69 1272
spec 13579 70 13580
spec 13574 17 13581
subst 13555 13557 13514 13571 13582
= 13550 1645
refl 13548
law 13585
subst 13584 68 71 1272 13586
subst 13551 13552 13514 13583 13587
mulS 17 8
law 13589
subst 13547 13548 13514 13588 13590
= 13542 608
addS 5 1
law 13593
refl 13512
law 13595
subst 13592 12606 9 13594 13596
subst 13543 13544 13514 13591 13597
intro 13598
gen 13599
mp 13517 13541 13600
gen 13601
gen 13602
mp 75 13511 13603
intro 13604
= 13390 11064
imp 65 13606
all 13607
= 13396 48
ind 65
= 13402 1
* 0 5
= 1 13612
spec 49 1 1272
refl 48
law 13615
subst 13613 48 0 13614 13616
subst 13611 0 48 13617 13406
mp 13609 13610 13618
= 13436 1
= 13433 1
+ 64 5
* 6 17
= 1 13623
spec 62 1 1272
spec 61 5 13625
refl 11064
law 13627
subst 13624 11064 13622 13626 13628
= 13433 42
refl 13431
law 13631
subst 13630 59 64 1272 13632
subst 13621 13622 11064 13629 13633
subst 13620 13431 11064 13634 13439
intro 13635
gen 13636
mp 13608 13619 13637
gen 13638
mp 67 13605 13639
intro 13640
* 6 193
+ 13390 193
= 13642 13643
imp 61 13644
all 13645
+ 13396 0
= 11205 13647
ind 61
= 11209 1
+ 13402 0
= 1 13651
add0 13396
law 13653
refl 13647
law 13655
subst 13652 13647 13396 13654 13656
subst 10121 13396 13647 13657 13409
subst 13650 0 13647 13658 11213
mp 13648 13649 13659
* 168 6
= 13661 1
+ 8831 168
= 13663 1
+ 60 6
+ 69 5
+ 13666 168
= 13667 1
+ 60 5
s 13669
+ 13666 17
s 13671
= 13672 1
+ 13431 1
s 13674
+ 13433 5
s 13676
= 13677 1
+ 13431 193
+ 13433 6
= 13680 12608
refl 13679
law 13682
subst 13681 13431 13390 13442 13683
= 1 13680
addS 13431 1
law 13686
subst 13685 13679 13675 13687 13683
subst 13678 13679 13643 13684 13688
= 13672 193
+ 13666 1
+ 13447 5
= 13691 13692
+ 754 1
+ 13560 5
= 13694 13695
all 13696
spec 29 59 1272
spec 13697 1 13698
spec 13693 5 13699
refl 13670
law 13701
subst 13690 13669 13674 13700 13702
subst 13673 13675 13643 13689 13703
addS 60 5
law 13705
subst 13668 13670 13643 13704 13706
= 13663 12612
subst 13708 58 60 1272 11333
subst 13664 13665 13643 13707 13709
mulS 6 1
law 13711
subst 13662 11331 13643 13710 13712
intro 13713
gen 13714
mp 13646 13660 13715
gen 13716
mp 63 13641 13717
intro 13718
* 51 193
= 13720 193
imp 56 13721
all 13722
* 51 0
= 13724 0
ind 56
mul0 51
law 13727
mp 13725 13726 13728
* 51 6
= 13730 1
+ 55 51
+ 343 51
= 13733 1
+ 55 0
s 13735
+ 343 0
s 13737
= 13738 1
s 55
= 344 193
refl 13740
law 13742
subst 13741 55 1 1272 13743
= 13738 193
add0 55
law 13746
refl 13736
law 13748
subst 13745 13735 55 13747 13749
subst 13739 13740 193 13744 13750
addS 55 0
law 13752
subst 13734 13736 193 13751 13753
mulS 51 1
law 13755
subst 13731 13732 193 13754 13756
intro 13757
gen 13758
mp 13723 13729 13759
mp 57 13719 13760
intro 13761
= 6006 1
+ 13396 1
+ 13402 5
= 13765 1
= 13765 13
refl 13764
law 13768
subst 13767 13396 0 13406 13769
subst 13766 2 1 13376 13770
mulS 1 0
law 13772
subst 13763 13764 1 13771 13773
gen 13774
mp 54 13762 13775
intro 13776
* 0 193
= 13778 0
imp 49 13779
all 13780
* 0 0
= 13782 0
ind 49
mul0 0
law 13785
mp 13783 13784 13786
* 0 6
= 13788 1
+ 48 0
+ 13612 0
= 13791 1
add0 48
law 13793
subst 13792 48 0 1272 13794
mulS 0 1
law 13796
subst 13789 13790 0 13795 13797
intro 13798
gen 13799
mp 13781 13787 13800
mp 50 13777 13801
intro 13802
= 113 25
imp 13804 11838
= 128 8
= 127 5
imp 13806 13807
all 13808
spec 40 17 1272
spec 13809 5 13810
spec 13805 1 13811
= 135 1
= 12668 1
spec 14 5 8603
subst 13814 13 8 13815 1272
subst 13813 42 8 13816 12704
mp 36 13812 13817
intro 13818
gen 13819
gen 13820
gen 13821
mp 47 13803 13822
intro 13823
+ 17 193
= 13825 12606
imp 13826 37
imp 38 13827
all 13828
= 8577 8607
imp 13830 104
ind 38
subst 13356 8607 1 8611 1272
subst 3475 8577 1 13833 12625
intro 13834
mp 13831 13832 13835
= 12663 9
inj 25 8
law 13838
+ 112 6
= 13840 1
subst 13841 12606 9 13594 1272
= 1 13840
addS 17 1
law 13844
refl 13825
law 13846
subst 13843 13825 12663 13845 13847
subst 12666 13825 9 13842 13848
mp 13837 13839 13849
mp 36 1272 13850
intro 13851
intro 13852
gen 13853
mp 13829 13836 13854
gen 13855
gen 13856
mp 41 13824 13857
intro 13858
+ 112 18
= 13860 1
+ 13470 5
= 13862 1
+ 5964 1
+ 17 112
+ 13865 1
= 13866 6691
spec 5911 17 5912
spec 13867 1 13868
= 13862 13
spec 1646 5 1647
refl 19
law 13872
subst 13870 18 5964 13871 13873
subst 13863 13864 31 13869 13874
= 1 13862
+ 13470 1
= 13877 6690
spec 2593 5 2594
spec 13878 1 13879
subst 13876 19 20 13880 13873
subst 13861 19 31 13875 13881
gen 13882
gen 13883
gen 13884
mp 35 13859 13885
intro 13886
+ 17 13
+ 135 17
= 1 13889
spec 2593 1 2594
spec 5910 5 13891
refl 26
law 13893
subst 13890 26 13888 13892 13894
= 13860 113
refl 20
law 13897
subst 13896 8 13 6212 13898
subst 13861 13888 26 13895 13899
subst 13863 20 26 13900 13880
gen 13901
gen 13902
gen 13903
mp 30 13887 13904
intro 13905
+ 18 193
+ 17 12606
= 13907 13908
imp 21 13909
all 13910
+ 8 0
+ 5 8607
= 13912 13913
ind 21
+ 18 0
= 13916 1
= 18 25
= 1 8577
refl 8607
law 13920
subst 13919 8607 1 8611 13921
refl 8
law 13923
subst 13918 1 8607 13922 13924
add0 8
law 13926
subst 13917 8 13913 13925 13927
mp 13914 13915 13928
+ 13470 6
= 13930 1
s 19
s 13862
= 13933 1
s 20
s 13860
= 13936 1
+ 17 9
+ 112 13545
= 13939 113
= 1 12620
subst 13941 12606 9 13594 12636
refl 13938
law 13943
subst 13940 9 12606 13942 13944
= 1 13939
addS 17 8
law 13947
subst 13946 13938 13935 13948 13944
subst 13937 13938 13908 13945 13949
= 13933 193
refl 13932
law 13952
subst 13951 19 20 1272 13953
subst 13934 13935 13908 13950 13954
addS 18 1
law 13956
subst 13931 13932 13908 13955 13957
intro 13958
gen 13959
mp 13911 13929 13960
gen 13961
gen 13962
mp 24 13906 13963
intro 13964
= 12606 8549
imp 14 13966
all 13967
= 8607 2
ind 14
+ 0 5
= 1 13971
refl 2
law 13973
subst 13972 2 1 13376 13974
subst 13354 1 2 13975 8611
mp 13969 13970 13976
= 13545 1
s 13
= 1 8552
spec 11 1 1272
spec 10 5 13981
subst 13980 8549 13979 13982 8623
= 13545 193
refl 9
law 13985
subst 13984 8 13 1272 13986
subst 13978 13979 8549 13983 13987
subst 12621 9 8549 13988 13594
intro 13989
gen 13990
mp 13968 13977 13991
gen 13992
mp 16 13965 13993
intro 13994
+ 6 193
s 12606
= 13996 13997
imp 10 13998
all 13999
+ 193 0
= 14001 8608
ind 10
+ 6 0
= 14004 1
subst 12557 1 8607 13922 12582
add0 193
law 14007
subst 14005 193 8608 14006 14008
mp 14002 14003 14009
+ 168 6
= 14011 1
s 7
s 8555
= 14014 1
s 9
s 13545
= 14017 193
refl 14016
law 14019
subst 14018 9 12606 13942 14020
= 14014 193
refl 14013
law 14023
subst 14022 7 9 1272 14024
subst 14015 14016 13997 14021 14025
addS 6 1
law 14027
subst 14012 14013 13997 14026 14028
intro 14029
gen 14030
mp 14000 14010 14031
gen 14032
mp 12 13995 14033
intro 14034
+ 0 193
= 14036 193
imp 3 14037
all 14038
+ 0 0
= 14040 0
ind 3
add0 0
law 14043
mp 14041 14042 14044
+ 0 6
= 14046 1
s 2
s 13971
= 14049 193
refl 14048
law 14051
subst 14050 2 1 1272 14052
addS 0 1
law 14054
subst 14047 14048 193 14053 14055
intro 14056
gen 14057
mp 14039 14045 14058
mp 4 14035 14059"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n1 * n3)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n1 * n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n1 * n3)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n1 * n3))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n1 * n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n1 * n3)) * n6))) + n4))))))))))))))) :=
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
