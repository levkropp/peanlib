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
s 25
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
v n7
* 5 50
s 51
+ 52 3
s 23
* 54 33
s 55
= 53 56
imp 57 9
all 58
imp 59 9
* 3 56
+ 61 51
= 40 62
imp 63 9
all 64
imp 65 9
imp 66 9
imp 60 67
imp 68 9
imp 49 69
imp 30 70
all 71
all 72
s 33
+ 74 3
s 40
s 76
* 77 5
s 78
= 75 79
imp 80 9
all 81
imp 82 9
* 3 79
+ 84 33
= 13 85
imp 86 9
all 87
imp 88 9
imp 89 9
imp 83 90
imp 91 9
imp 92 9
imp 73 93
imp 94 9
imp 95 9
imp 22 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
= 24 50
imp 105 9
all 106
imp 107 9
v n8
* 5 109
s 110
+ 111 3
= 112 56
imp 113 9
all 114
imp 115 9
+ 61 110
= 40 117
imp 118 9
all 119
imp 120 9
imp 121 9
imp 116 122
imp 123 9
imp 49 124
imp 108 125
all 126
all 127
v n5
s 129
* 130 5
s 131
= 75 132
imp 133 9
all 134
imp 135 9
* 3 132
+ 137 33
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
* 3 33
= 5 158
imp 159 9
imp 157 160
imp 161 9
imp 162 9
all 163
imp 164 9
imp 104 165
all 166
all 167
all 168"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
+ 51 1
= 204 6
imp 205 89
all 206
imp 207 89
all 208
s 112
= 7 210
imp 211 89
all 212
imp 213 89
* 210 1
+ 215 5
= 216 17
imp 217 89
all 218
imp 219 89
imp 220 89
imp 214 221
imp 222 89
imp 223 89
all 224
imp 225 89
all 226
all 227
* 159 112
s 229
= 7 230
imp 231 89
all 232
imp 233 89
* 230 1
+ 235 5
= 236 127
imp 237 89
all 238
imp 239 89
imp 240 89
imp 234 241
imp 242 89
* 1 230
+ 244 5
= 127 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 234 250
imp 251 89
imp 243 252
all 253
all 254
all 255
all 256
imp 252 89
all 258
imp 259 89
all 260
all 261
all 262
= 7 17
imp 264 89
all 265
imp 266 89
imp 183 267
all 268
all 269
s 127
+ 271 1
v n5
s 273
= 272 274
imp 275 89
all 276
imp 277 89
* 271 5
+ 279 112
= 280 273
* 271 1
+ 282 17
= 283 273
imp 284 187
imp 281 285
imp 278 286
all 287
all 288
all 289
all 290
all 291
all 292
= 160 210
imp 294 89
all 295
imp 296 89
+ 215 17
= 298 127
imp 299 89
all 300
imp 301 89
imp 302 89
imp 297 303
imp 304 89
= 216 127
imp 306 89
all 307
imp 308 89
imp 309 89
imp 214 310
imp 311 89
imp 312 104
imp 305 313
all 314
all 315
all 316
all 317
imp 252 243
all 319
all 320
all 321
all 322
* 210 127
s 324
= 160 325
imp 326 89
all 327
imp 328 89
* 1 325
+ 330 17
= 273 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 329 336
imp 337 89
= 7 325
imp 339 89
all 340
imp 341 89
+ 330 5
= 273 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 342 348
imp 349 89
imp 350 104
imp 338 351
all 352
all 353
all 354
all 355
all 356
s 51
+ 358 1
* 51 5
s 360
= 359 361
imp 362 89
all 363
imp 364 89
* 1 361
+ 366 51
= 17 367
imp 368 89
all 369
imp 370 89
imp 371 89
imp 365 372
imp 373 89
v n6
s 375
= 160 376
imp 377 89
all 378
imp 379 89
v n7
* 5 381
s 382
+ 383 1
s 159
* 385 112
s 386
= 384 387
imp 388 89
all 389
imp 390 89
* 1 387
+ 392 382
= 127 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 391 398
imp 399 89
imp 252 400
imp 380 401
all 402
all 403
+ 210 1
s 271
* 406 5
s 407
= 405 408
imp 409 89
all 410
imp 411 89
* 1 408
+ 413 112
= 17 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 412 419
imp 420 89
imp 421 89
imp 404 422
imp 423 89
imp 424 89
imp 374 425
imp 426 89
imp 427 89
all 428
imp 429 89
imp 430 89
all 431
hyp
v n8
= 160 434
imp 435 89
all 436
imp 437 89
v n9
* 5 439
s 440
+ 441 1
= 442 387
imp 443 89
all 444
imp 445 89
+ 392 440
= 127 447
imp 448 89
all 449
imp 450 89
imp 451 89
imp 446 452
imp 453 89
imp 252 454
imp 438 455
all 456
all 457
* 376 5
s 459
= 405 460
imp 461 89
all 462
imp 463 89
* 1 460
+ 465 112
= 17 466
imp 467 89
all 468
imp 469 89
imp 470 89
imp 464 471
imp 472 89
imp 473 89
imp 458 474
imp 475 89
imp 476 89
imp 374 477
imp 478 89
imp 479 89
all 480
imp 481 89
imp 482 89
all 483
imp 484 89
* 1 127
= 17 486
imp 487 89
imp 485 488
imp 489 89
imp 490 89
all 491
imp 492 89
= 160 439
imp 494 89
all 495
imp 496 89
v n10
* 5 498
s 499
+ 500 1
= 501 387
imp 502 89
all 503
imp 504 89
+ 392 499
= 127 506
imp 507 89
all 508
imp 509 89
imp 510 89
imp 505 511
imp 512 89
imp 252 513
imp 497 514
all 515
all 516
s 381
* 518 5
s 519
= 405 520
imp 521 89
all 522
imp 523 89
* 1 520
+ 525 112
= 17 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 524 531
imp 532 89
imp 533 89
imp 517 534
imp 535 89
imp 536 89
imp 374 537
imp 538 89
imp 539 89
all 540
imp 541 89
imp 542 89
all 543
imp 544 89
* 1 273
= 112 546
imp 547 89
imp 545 548
imp 549 89
imp 550 89
all 551
imp 552 89
* 274 17
s 554
= 7 555
imp 556 89
all 557
imp 558 89
* 1 555
+ 560 5
= 112 561
imp 562 89
all 563
imp 564 89
imp 565 89
imp 559 566
imp 567 89
imp 568 89
all 569
= 273 245
imp 571 89
all 572
imp 573 89
imp 574 89
imp 234 575
imp 576 89
imp 577 89
all 578
imp 579 89
all 580
spec 262 5 433
spec 581 1 582
spec 260 112 583
= 160 498
imp 585 89
all 586
imp 587 89
v n11
* 5 589
s 590
+ 591 1
= 592 387
imp 593 89
all 594
imp 595 89
+ 392 590
= 127 597
imp 598 89
all 599
imp 600 89
imp 601 89
imp 596 602
imp 603 89
imp 252 604
imp 588 605
all 606
all 607
s 434
* 609 5
s 610
= 405 611
imp 612 89
all 613
imp 614 89
* 1 611
+ 616 112
= 17 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
imp 624 89
imp 608 625
imp 626 89
imp 627 89
imp 374 628
imp 629 89
imp 630 89
all 631
imp 632 89
imp 633 89
all 634
imp 635 89
* 1 375
= 127 637
imp 638 89
imp 636 639
imp 640 89
imp 641 89
all 642
imp 643 89
spec 642 1 433
= 127 367
imp 646 89
all 647
imp 648 89
imp 649 89
imp 365 650
imp 651 89
= 375 245
imp 653 89
all 654
imp 655 89
imp 656 89
imp 234 657
imp 658 89
= 375 447
imp 660 89
all 661
imp 662 89
imp 663 89
imp 446 664
imp 665 89
imp 659 666
imp 438 667
all 668
all 669
= 160 460
imp 671 89
all 672
imp 673 89
+ 465 17
= 127 675
imp 676 89
all 677
imp 678 89
imp 679 89
imp 674 680
imp 681 89
imp 682 89
imp 670 683
imp 684 89
imp 685 89
imp 652 686
imp 687 89
imp 688 89
all 689
imp 690 89
spec 543 17 433
* 51 17
s 693
= 359 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 51
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
= 160 381
imp 708 89
all 709
imp 710 89
* 159 127
s 712
= 7 713
imp 714 89
all 715
imp 716 89
* 1 713
+ 718 5
= 273 719
imp 720 89
all 721
imp 722 89
imp 723 89
imp 717 724
imp 725 89
* 5 434
s 727
+ 728 1
* 385 127
s 730
= 729 731
imp 732 89
all 733
imp 734 89
* 1 731
+ 736 727
= 273 737
imp 738 89
all 739
imp 740 89
imp 741 89
imp 735 742
imp 743 89
imp 726 744
imp 711 745
all 746
all 747
imp 748 569
imp 749 89
imp 750 89
imp 707 751
imp 752 89
spec 689 5 433
mp 707 433 433
= 160 518
imp 756 89
all 757
imp 758 89
= 405 609
imp 760 89
all 761
imp 762 89
* 210 273
s 764
= 7 765
imp 766 89
all 767
imp 768 89
* 1 765
+ 770 5
= 375 771
imp 772 89
all 773
imp 774 89
imp 775 89
imp 769 776
imp 777 89
s 210
* 779 273
s 780
= 442 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 440
= 375 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
imp 778 794
imp 763 795
s 439
= 160 797
imp 798 89
all 799
imp 800 89
* 159 375
s 802
= 7 803
imp 804 89
all 805
imp 806 89
* 1 803
+ 808 5
= 381 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 807 814
imp 815 89
* 385 375
s 817
= 501 818
imp 819 89
all 820
imp 821 89
* 1 818
+ 823 499
= 381 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 822 829
imp 830 89
imp 816 831
imp 801 832
all 833
spec 834 5 433
spec 796 1 835
+ 381 1
= 837 518
imp 838 89
all 839
imp 840 89
= 405 434
imp 842 89
all 843
imp 844 89
+ 434 1
= 846 5
imp 847 89
all 848
imp 849 89
= 405 5
imp 851 89
all 852
imp 853 89
imp 850 854
imp 845 855
= 272 17
imp 857 89
all 858
imp 859 89
= 272 5
imp 861 89
all 862
imp 863 89
imp 108 864
imp 860 865
all 866
spec 125 6 433
spec 867 375 868
spec 856 376 869
mp 711 870 433
spec 102 375 433
mp 841 871 872
mp 759 836 873
mp 726 874 433
intro 875
intro 876
gen 877
gen 878
mp 748 433 879
mp 568 880 433
intro 881
mp 750 755 882
intro 883
mp 753 754 884
intro 885
mp 691 692 886
intro 887
mp 545 433 888
* 5 375
s 890
+ 891 1
s 274
* 893 17
s 894
= 892 895
imp 896 89
all 897
imp 898 89
* 1 895
+ 900 890
= 112 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 899 906
imp 907 89
= 272 895
imp 909 89
all 910
imp 911 89
+ 900 127
= 112 913
imp 914 89
all 915
imp 916 89
imp 917 89
imp 912 918
imp 919 89
+ 274 1
s 376
* 922 112
s 923
= 921 924
imp 925 89
all 926
imp 927 89
* 1 924
+ 929 273
= 127 930
imp 931 89
all 932
imp 933 89
imp 934 89
imp 928 935
imp 936 89
= 7 924
imp 938 89
all 939
imp 940 89
+ 929 5
= 127 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 941 947
imp 948 89
= 127 1
imp 949 950
imp 937 951
s 518
* 953 127
s 954
= 160 955
imp 956 89
all 957
imp 958 89
* 1 955
+ 960 17
= 273 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 959 966
imp 967 89
= 7 955
imp 969 89
all 970
imp 971 89
+ 960 5
= 273 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 104
imp 968 981
all 982
= 160 765
imp 984 89
all 985
imp 986 89
+ 770 17
= 375 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 778 104
imp 995 996
all 997
all 998
= 381 331
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 329 1004
imp 1005 89
= 381 343
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 342 1011
imp 1012 89
imp 1013 104
imp 1006 1014
all 1015
all 1016
all 1017
spec 356 17 433
spec 1018 5 1019
spec 999 271 1020
spec 983 112 1021
spec 952 546 1022
mp 920 1023 433
= 921 274
imp 1025 89
all 1026
imp 1027 89
+ 376 1
= 1029 376
imp 1030 89
all 1031
imp 1032 89
* 376 112
s 1034
= 7 1035
imp 1036 89
all 1037
imp 1038 89
* 1 1035
+ 1040 5
= 127 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1039 1046
imp 1047 89
= 384 924
imp 1049 89
all 1050
imp 1051 89
+ 929 382
= 127 1053
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 1052 1058
imp 1059 89
imp 1048 1060
imp 1033 1061
imp 759 745
all 1063
spec 1064 127 433
spec 1062 1 1065
spec 92 271 433
mp 1028 1066 1067
mp 568 1068 433
mp 908 1024 1069
mp 547 889 1070
intro 1071
mp 550 645 1072
intro 1073
mp 644 433 1074
intro 1075
gen 1076
mp 570 584 1077
intro 1078
dne 1079
intro 1080
mp 421 433 433
intro 1082
intro 1083
mp 423 433 1084
intro 1085
dne 1086
mp 421 1081 1087
intro 1088
mp 404 433 433
intro 1090
intro 1091
mp 423 433 1092
intro 1093
dne 1094
mp 404 1089 1095
intro 1096
mp 424 433 433
intro 1098
intro 1099
mp 426 433 1100
intro 1101
dne 1102
mp 424 1097 1103
intro 1104
mp 374 433 433
intro 1106
intro 1107
mp 426 433 1108
intro 1109
dne 1110
mp 374 1105 1111
intro 1112
mp 427 1113 433
mp 553 433 1114
intro 1115
gen 1116
mp 429 433 1117
intro 1118
dne 1119
mp 493 433 1120
intro 1121
gen 1122
mp 432 433 1123
intro 1124
dne 1125
intro 1126
gen 1127
gen 1128
gen 1129
intro 1130
* 325 1
+ 1132 5
= 1133 273
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 342 1138
imp 1139 89
+ 1132 17
= 1141 273
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 329 1146
imp 1147 89
* 271 273
s 1149
= 405 1150
imp 1151 89
all 1152
imp 1153 89
* 1150 1
+ 1155 112
= 1156 375
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
= 7 1150
imp 1164 89
all 1165
imp 1166 89
+ 1155 5
= 1168 375
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1167 1173
imp 1174 89
= 17 1
imp 1175 1176
imp 1163 1177
* 274 375
s 1179
= 160 1180
imp 1181 89
all 1182
imp 1183 89
* 1180 1
+ 1185 17
= 1186 381
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
= 7 1180
imp 1194 89
all 1195
imp 1196 89
+ 1185 5
= 1198 381
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
imp 1197 1203
imp 1204 89
imp 1205 104
imp 1193 1206
all 1207
= 298 434
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 297 1213
imp 1214 89
= 216 434
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 214 1220
imp 1221 89
imp 1222 104
imp 1215 1223
all 1224
all 1225
spec 317 127 433
spec 1226 229 1227
spec 1208 5 1228
spec 1178 1 1229
* 1 1150
+ 1231 5
= 375 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1167 1237
imp 1238 89
imp 1239 1175
* 803 1
+ 1241 5
= 1242 381
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 807 1247
imp 1248 89
imp 816 1249
all 1250
= 434 245
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 234 1256
imp 1257 89
= 236 434
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 234 1263
imp 1264 89
imp 1258 1265
all 1266
all 1267
spec 322 127 433
spec 1268 112 1269
spec 1251 17 1270
spec 1240 5 1271
mp 338 1272 433
mp 1148 1230 1273
spec 1240 1 1271
mp 350 1275 433
mp 1140 1274 1276
intro 1277
intro 1278
gen 1279
gen 1280
gen 1281
gen 1282
gen 1283
mp 357 1131 1284
intro 1285
mp 234 433 433
intro 1287
intro 1288
mp 251 433 1289
intro 1290
dne 1291
mp 234 433 1292
mp 249 433 433
intro 1294
intro 1295
mp 251 433 1296
intro 1297
dne 1298
spec 1143 1 433
* 325 5
+ 1301 17
= 1302 1
= 1 273
refl 127
law 1305
subst 1304 127 245 433 1306
= 1302 42
= 1132 330
spec 66 230 433
spec 1309 1 1310
refl 236
law 1312
subst 1308 235 244 1311 1313
subst 1303 245 127 1307 1314
mp 237 1300 1315
intro 1316
mp 1145 433 1317
intro 1318
gen 1319
mp 248 1299 1320
intro 1321
dne 1322
mp 240 1293 1323
intro 1324
intro 1325
gen 1326
gen 1327
gen 1328
gen 1329
mp 323 1286 1330
intro 1331
imp 284 89
all 1333
= 112 17
+ 279 17
= 280 1336
+ 1 127
+ 1 112
= 1338 1339
= 127 112
imp 1340 1341
+ 1 273
= 1343 13
= 273 5
imp 1344 1345
all 1346
spec 46 112 433
spec 1347 17 1348
spec 1342 279 1349
+ 554 127
= 1351 1
= 375 1
* 274 1
+ 1354 112
+ 554 112
= 1355 1356
= 1 5
= 1 17
= 8 112
imp 1360 89
all 1361
imp 1362 89
imp 1363 1176
imp 121 1364
spec 202 5 433
spec 1365 1 1366
= 405 274
imp 1368 89
all 1369
imp 1370 89
= 272 376
imp 1372 89
all 1373
imp 1374 89
* 274 5
+ 1376 112
= 1377 375
+ 1354 127
= 1379 375
imp 1380 187
imp 1378 1381
imp 1375 1382
= 921 518
imp 1384 89
all 1385
imp 1386 89
+ 459 127
= 1388 381
* 376 1
+ 1390 273
= 1391 381
imp 1392 187
imp 1389 1393
imp 1387 1394
all 1395
= 1029 609
imp 1397 89
all 1398
imp 1399 89
+ 519 273
= 1401 434
* 518 1
+ 1403 17
= 1404 434
imp 1405 187
imp 1402 1406
imp 1400 1407
all 1408
all 1409
= 272 797
imp 1411 89
all 1412
imp 1413 89
+ 610 112
= 1415 439
* 609 1
+ 1417 17
= 1418 439
imp 1419 187
imp 1416 1420
imp 1414 1421
all 1422
all 1423
all 1424
= 280 498
= 283 498
imp 1427 187
imp 1426 1428
imp 278 1429
all 1430
all 1431
all 1432
all 1433
spec 292 273 433
spec 1434 127 1435
spec 1425 17 1436
spec 1410 112 1437
spec 1396 1 1438
spec 1383 5 1439
mp 1371 1440 433
mp 284 1441 433
mp 281 1442 433
mp 108 1367 1443
= 921 376
imp 1445 89
all 1446
imp 1447 89
= 1351 375
= 1355 375
imp 1450 1363
imp 1449 1451
imp 1448 1452
= 1029 518
imp 1454 89
all 1455
imp 1456 89
+ 459 273
= 1458 381
+ 1390 127
= 1460 381
imp 1461 187
imp 1459 1462
imp 1457 1463
all 1464
+ 518 1
= 1466 609
imp 1467 89
all 1468
imp 1469 89
+ 519 375
= 1471 434
imp 1472 1406
imp 1470 1473
all 1474
all 1475
spec 1425 112 1436
spec 1476 17 1477
spec 1465 5 1478
spec 1453 1 1479
mp 278 1480 433
mp 281 1481 433
mp 284 1482 433
mp 187 1444 1483
refl 5
law 1485
subst 1359 5 1 1484 1486
refl 1
law 1488
subst 1358 1 5 1487 1489
refl 1336
law 1491
subst 1357 5 1 1490 1492
= 1 1377
refl 283
law 1495
subst 1494 283 273 433 1496
subst 1353 283 1336 1493 1497
subst 1352 273 1336 1498 433
mp 1337 1350 1499
mp 1335 433 1500
intro 1501
gen 1502
mp 1334 433 1503
intro 1504
dne 1505
mp 37 433 1506
intro 1507
gen 1508
mp 301 433 1509
intro 1510
dne 1511
intro 1512
mp 309 433 433
intro 1514
intro 1515
mp 311 433 1516
intro 1517
dne 1518
mp 309 1513 1519
intro 1520
mp 214 433 433
intro 1522
intro 1523
mp 311 433 1524
intro 1525
dne 1526
mp 214 1521 1527
intro 1528
mp 312 1529 433
intro 1530
mp 302 433 433
intro 1532
intro 1533
mp 304 433 1534
intro 1535
dne 1536
mp 302 1531 1537
intro 1538
mp 297 433 433
intro 1540
intro 1541
mp 304 433 1542
intro 1543
dne 1544
mp 297 1539 1545
intro 1546
mp 305 1547 433
intro 1548
intro 1549
gen 1550
gen 1551
gen 1552
gen 1553
mp 318 1332 1554
intro 1555
s 1351
+ 1557 1
= 1558 1351
imp 1559 89
all 1560
imp 1561 89
spec 172 280 433
+ 1377 1
= 1564 1351
imp 1565 89
all 1566
imp 1567 89
= 1558 1377
imp 1569 89
all 1570
imp 1571 89
+ 1034 273
s 1573
+ 1574 1
* 376 17
+ 1576 127
= 1575 1577
imp 1578 89
all 1579
imp 1580 89
+ 1577 1
= 1582 5
imp 1583 89
all 1584
imp 1585 89
= 1575 5
imp 1587 89
all 1588
imp 1589 89
imp 1586 1590
imp 1581 1591
* 518 127
+ 1593 375
s 1594
+ 1595 1
= 1596 17
imp 1597 89
all 1598
imp 1599 89
= 1596 5
imp 1601 89
all 1602
imp 1603 89
imp 108 1604
imp 1600 1605
all 1606
s 280
spec 125 1608 433
spec 1607 283 1609
spec 1592 280 1610
+ 554 274
+ 1612 1
= 1613 1377
imp 1614 89
all 1615
imp 1616 89
= 1558 1612
imp 1618 89
all 1619
imp 1620 89
+ 1034 376
= 1575 1622
imp 1623 89
all 1624
imp 1625 89
+ 1622 1
= 1627 5
imp 1628 89
all 1629
imp 1630 89
imp 1631 1590
imp 1626 1632
+ 279 271
spec 1607 1634 1609
spec 1633 283 1635
+ 554 271
+ 1637 1
= 1638 1612
imp 1639 89
all 1640
imp 1641 89
= 1558 1637
imp 1643 89
all 1644
imp 1645 89
+ 1034 274
= 1575 1647
imp 1648 89
all 1649
imp 1650 89
+ 1647 1
= 1652 5
imp 1653 89
all 1654
imp 1655 89
imp 1656 1590
imp 1651 1657
+ 279 210
spec 1607 1659 1609
spec 1658 1634 1660
= 1608 1659
= 1557 1
imp 1663 1590
spec 110 1608 433
spec 1664 1659 1665
= 1 1637
addS 279 112
law 1668
refl 1659
law 1670
subst 1667 1659 1608 1669 1671
mp 1662 1666 1672
mp 1646 1661 1673
+ 554 1
= 1675 554
imp 1676 89
all 1677
imp 1678 89
+ 1034 1
= 1680 1034
imp 1681 89
all 1682
imp 1683 89
= 921 5
imp 1685 89
all 1686
imp 1687 89
+ 1034 5
= 1652 1689
imp 1690 89
all 1691
imp 1692 89
imp 1688 1693
imp 1684 1694
+ 1593 1
= 1696 1593
imp 1697 89
all 1698
imp 1699 89
+ 1593 17
+ 1701 1
+ 1593 5
= 1702 1703
imp 1704 89
all 1705
imp 1706 89
imp 108 1707
imp 1700 1708
all 1709
* 609 273
+ 1711 1
= 1712 112
imp 1713 89
all 1714
imp 1715 89
+ 1711 17
+ 1717 1
= 1718 135
imp 1719 89
all 1720
imp 1721 89
imp 108 1722
imp 1716 1723
all 1724
all 1725
spec 144 279 433
spec 1726 279 1727
spec 1710 210 1728
spec 1695 271 1729
spec 92 279 433
mp 1679 1730 1731
mp 278 1732 433
mp 1642 1674 1733
mp 1621 1636 1734
+ 1376 1
= 1736 1377
imp 1737 89
all 1738
imp 1739 89
= 1613 1376
imp 1741 89
all 1742
imp 1743 89
= 1627 1576
imp 1745 89
all 1746
imp 1747 89
+ 1576 1
= 1749 5
imp 1750 89
all 1751
imp 1752 89
imp 1753 1631
imp 1748 1754
+ 1593 518
+ 1756 1
= 1757 17
imp 1758 89
all 1759
imp 1760 89
= 1757 5
imp 1762 89
all 1763
imp 1764 89
imp 108 1765
imp 1761 1766
all 1767
spec 125 1634 433
spec 1768 282 1769
spec 1755 283 1770
* 274 159
+ 1772 1
= 1773 1376
imp 1774 89
all 1775
imp 1776 89
= 1613 1772
imp 1778 89
all 1779
imp 1780 89
* 376 210
= 1627 1782
imp 1783 89
all 1784
imp 1785 89
+ 1782 1
= 1787 5
imp 1788 89
all 1789
imp 1790 89
imp 1791 1631
imp 1786 1792
* 271 6
spec 1768 1794 1769
spec 1793 282 1795
= 1634 1794
= 1612 1
imp 1798 1631
spec 110 1634 433
spec 1799 1794 1800
= 1 1772
mulS 271 5
law 1803
refl 1794
law 1805
subst 1802 1794 1634 1804 1806
mp 1797 1801 1807
mp 1781 1796 1808
= 1787 459
imp 1810 89
all 1811
imp 1812 89
imp 854 1813
imp 1033 1814
= 1466 518
imp 1816 89
all 1817
imp 1818 89
* 518 17
+ 1820 1
= 1821 519
imp 1822 89
all 1823
imp 1824 89
imp 108 1825
imp 1819 1826
all 1827
+ 609 1
= 1829 112
imp 1830 89
all 1831
imp 1832 89
* 609 17
+ 1834 1
= 1835 148
imp 1836 89
all 1837
imp 1838 89
imp 108 1839
imp 1833 1840
all 1841
all 1842
spec 157 271 433
spec 1843 271 1844
spec 1828 6 1845
spec 1815 1 1846
mp 1028 1847 1067
mp 195 1848 433
mp 1777 1809 1849
mp 1744 1771 1850
= 283 283
spec 1738 17 433
mp 1852 1853 1496
intro 1854
mp 1740 1851 1855
mp 1617 1735 1856
mp 1572 1611 1857
= 283 280
= 1377 1
imp 1860 1586
spec 110 283 433
spec 1861 280 1862
= 1 1351
refl 280
law 1865
subst 1864 280 273 433 1866
subst 1860 273 280 1867 433
mp 1859 1863 1868
mp 1568 1858 1869
mp 1562 1563 1870
intro 1871
imp 187 89
spec 269 1 433
spec 268 5 1874
mp 1873 1875 433
mp 195 1872 1876
intro 1877
dne 1878
intro 1879
intro 1880
intro 1881
gen 1882
gen 1883
gen 1884
gen 1885
gen 1886
gen 1887
mp 293 1556 1888
intro 1889
imp 1358 89
spec 198 1 433
spec 197 5 1892
imp 121 89
imp 1894 1363
spec 189 5 433
spec 1895 1 1896
mp 183 1897 433
mp 187 1893 1898
imp 1176 121
spec 110 5 433
spec 1900 1 1901
subst 1358 1 5 433 1489
mp 104 1902 1903
mp 108 433 1904
intro 1905
mp 1891 1899 1906
intro 1907
gen 1908
gen 1909
mp 270 1890 1910
intro 1911
imp 243 89
all 1913
= 1133 17
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
imp 342 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
* 176 5
spec 227 1925 433
spec 1924 17 1926
imp 350 89
all 1928
imp 1929 89
spec 1928 1 433
imp 1140 350
* 159 273
s 1933
= 7 1934
imp 1935 89
all 1936
imp 1937 89
* 1934 1
+ 1939 5
= 1940 375
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1938 1945
imp 1946 89
* 1 1934
+ 1948 5
= 375 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1938 1954
imp 1955 89
imp 1947 1956
all 1957
= 236 381
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 234 1963
imp 1964 89
= 381 245
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 234 1970
imp 1971 89
imp 1965 1972
all 1973
all 1974
spec 256 112 433
spec 1975 17 1976
spec 1958 5 1977
spec 1932 1 1978
mp 243 1979 433
mp 252 1931 1980
intro 1981
mp 1930 433 1982
intro 1983
gen 1984
mp 1914 1927 1985
intro 1986
dne 1987
gen 1988
gen 1989
gen 1990
mp 263 1912 1991
intro 1992
mp 242 433 1289
intro 1994
dne 1995
mp 234 433 1996
mp 240 433 433
intro 1998
intro 1999
mp 242 433 2000
intro 2001
dne 2002
spec 333 1 433
= 273 1
= 1 1302
subst 2006 236 127 433 1313
subst 2005 236 245 1314 2007
mp 246 2004 2008
intro 2009
mp 335 433 2010
intro 2011
gen 2012
mp 239 2003 2013
intro 2014
dne 2015
mp 249 1997 2016
intro 2017
intro 2018
gen 2019
gen 2020
gen 2021
gen 2022
mp 257 1993 2023
intro 2024
= 216 159
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 214 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 226 2035
all 2036
= 7 159
imp 2038 89
all 2039
imp 2040 89
* 159 1
+ 2042 5
= 2043 0
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2041 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
ind 226
+ 58 0
= 2055 0
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 208 2060
imp 2061 89
spec 2051 0 433
spec 208 1 433
mp 208 433 2064
* 176 0
+ 2066 0
= 2067 0
spec 2057 0 433
* 6 0
+ 2070 0
= 2071 1
mul0 176
law 2073
add0 2066
law 2075
subst 2072 2066 0 2074 2076
mp 2068 2069 2077
intro 2078
mp 2059 2065 2079
intro 2080
mp 2062 2063 2081
intro 2082
mp 2053 2054 2083
= 7 271
imp 2085 89
all 2086
imp 2087 89
+ 282 5
= 2089 210
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2088 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
mp 220 433 433
intro 2100
intro 2101
mp 222 433 2102
intro 2103
dne 2104
= 7 274
imp 2106 89
all 2107
imp 2108 89
+ 1354 5
= 2110 271
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2109 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
= 6 210
imp 2121 89
+ 385 1
= 2123 271
imp 2124 89
all 2125
imp 2126 89
+ 282 159
= 2128 210
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2127 2133
imp 2134 89
spec 2118 6 433
= 160 271
imp 2137 89
all 2138
imp 2139 89
= 159 1
imp 2141 89
+ 779 1
= 2143 5
imp 2144 89
all 2145
imp 2146 89
imp 2142 2147
imp 854 2148
spec 198 6 433
spec 2149 210 2150
mp 2140 2151 433
mp 2122 2152 433
mp 2127 433 2153
+ 215 6
= 2155 159
spec 2130 1 433
+ 279 159
= 2158 1
s 216
s 1336
= 2161 176
refl 2160
law 2163
subst 2162 216 17 433 2164
addS 215 5
law 2166
subst 2159 2160 159 2165 2167
mp 2156 2157 2168
intro 2169
mp 2132 2154 2170
intro 2171
mp 2135 2136 2172
intro 2173
mp 2120 433 2174
intro 2175
= 204 271
imp 2177 89
all 2178
imp 2179 89
+ 282 0
= 2181 210
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2180 2186
imp 2187 89
spec 2118 0 433
spec 208 112 433
mp 2180 433 2190
* 210 176
+ 2192 0
= 2193 159
spec 2183 176 433
+ 1794 0
= 2196 1
+ 215 210
= 1634 1
+ 64 1
+ 64 159
= 2200 2201
= 1 271
= 1 159
refl 6
law 2205
subst 2204 6 210 433 2206
refl 210
law 2208
subst 2203 210 6 2207 2209
+ 58 6
refl 2211
law 2212
subst 2202 6 210 2210 2213
subst 2199 2155 159 2168 2214
mulS 210 1
law 2216
add0 2192
law 2218
subst 2197 2192 2198 2217 2219
subst 2197 2198 159 2215 2220
mp 2194 2195 2221
intro 2222
mp 2185 2191 2223
intro 2224
mp 2188 2189 2225
intro 2226
mp 2120 433 2227
intro 2228
mp 2122 2176 2229
intro 2230
dne 2231
mp 2120 433 2232
intro 2233
gen 2234
mp 219 2105 2235
intro 2236
dne 2237
intro 2238
mp 222 433 1524
intro 2240
dne 2241
mp 214 2239 2242
mp 2099 433 2243
intro 2244
gen 2245
mp 225 433 2246
intro 2247
dne 2248
intro 2249
gen 2250
mp 2037 2084 2251
gen 2252
mp 228 2025 2253
intro 2254
imp 97 208
spec 166 0 433
spec 2256 1 2257
spec 97 1 433
mp 97 2258 2259
gen 2260
mp 209 2255 2261
intro 2262
= 160 17
imp 2264 89
all 2265
imp 2266 89
spec 172 5 433
= 405 17
imp 2269 89
all 2270
imp 2271 89
imp 108 854
imp 2272 2273
spec 867 1 868
spec 2274 5 2275
imp 1176 89
imp 2277 854
imp 121 2278
spec 198 5 433
spec 2279 1 2280
mp 108 2281 433
mp 191 2282 433
mp 195 2276 2283
mp 187 2284 433
mp 2267 2268 2285
intro 2286
dne 2287
intro 2288
intro 2289
gen 2290
gen 2291
mp 203 2263 2292
intro 2293
spec 181 1 433
mp 175 2295 433
= 272 112
imp 2297 89
all 2298
imp 2299 89
spec 2298 1 433
+ 271 5
= 2302 1
= 1 112
= 1 133
refl 135
law 2306
subst 2305 135 17 433 2307
refl 17
law 2309
subst 2304 17 135 2308 2310
= 2302 128
subst 1359 5 176 433 1486
+ 51 1339
+ 112 176
+ 127 6
= 1 2316
= 2316 1
+ 112 204
+ 51 5
+ 127 2320
= 2321 1
+ 51 113
+ 127 5
+ 51 2324
= 2325 204
= 128 1338
spec 15 112 433
spec 2327 1 2328
refl 2323
law 2330
subst 2326 113 1339 2329 2331
+ 127 204
+ 51 128
= 2333 2334
+ 273 8
+ 273 1
+ 5 2337
= 2336 2338
all 2339
spec 34 112 433
spec 2340 51 2341
spec 2335 1 2342
subst 2322 2323 2314 2332 2343
= 2316 128
= 6 1
+ 1 51
spec 15 1 433
spec 14 51 2348
+ 5 51
= 1 2350
= 2350 1
+ 1 0
s 2353
+ 5 0
s 2355
= 2356 176
add0 1
law 2358
refl 2354
law 2360
subst 2357 2353 1 2359 2361
addS 1 0
law 2363
subst 2352 2354 176 2362 2364
refl 2347
law 2366
subst 2351 2347 176 2365 2367
subst 2346 2347 204 2349 2368
refl 2315
law 2370
subst 2345 176 204 2369 2371
subst 2318 2319 2314 2344 2372
subst 2317 2315 2314 2373 2371
+ 51 112
+ 2375 1
+ 51 127
+ 2377 5
= 2378 1
+ 2377 1
= 2380 2334
+ 2320 1
+ 51 8
= 2382 2383
all 2384
spec 23 51 433
spec 2385 112 2386
spec 2381 1 2387
subst 2379 2323 2314 2332 2388
= 2302 13
= 271 1
+ 112 51
spec 2327 51 2328
+ 127 51
= 1 2394
= 2394 1
+ 112 0
s 2397
+ 127 0
s 2399
= 2400 176
add0 112
law 2402
refl 2398
law 2404
subst 2401 2397 112 2403 2405
addS 112 0
law 2407
subst 2396 2398 210 2406 2408
refl 2392
law 2410
subst 2395 2392 210 2409 2411
subst 2391 2392 2375 2393 2412
refl 405
law 2414
subst 2390 210 2375 2413 2415
subst 2303 2376 2314 2389 2416
subst 2303 2314 2315 2374 2417
subst 2312 176 5 2313 2418
subst 2303 135 17 2311 2419
mp 2269 2301 2420
intro 2421
mp 2300 433 2422
intro 2423
gen 2424
mp 179 2296 2425
intro 2426
dne 2427
mp 2272 433 2428
intro 2429
= 112 1
= 112 113
subst 1358 1 0 433 1489
= 1 2397
+ 17 0
add0 17
law 2436
refl 2435
law 2438
subst 2434 2435 17 2437 2439
subst 2432 0 1 2433 2440
subst 2431 25 5 433 2441
mp 37 433 2442
intro 2443
dne 2444
mp 2272 433 2445
intro 2446
mp 175 2430 2447
intro 2448
dne 2449
mp 2272 433 2450
intro 2451
gen 2452
mp 107 433 2453
intro 2454
dne 2455
intro 2456
intro 2457
gen 2458
gen 2459
mp 199 2294 2460
intro 2461
imp 195 89
= 8 159
imp 2464 89
all 2465
imp 2466 89
imp 2463 2467
all 2468
imp 189 2469
all 2470
imp 97 89
= 8 0
imp 2473 89
all 2474
imp 2475 89
imp 2472 2476
all 2477
ind 189
mp 97 433 2259
intro 2480
dne 2481
intro 2482
gen 2483
mp 2478 2479 2484
= 25 210
imp 2486 89
all 2487
imp 2488 89
= 8 271
imp 2490 89
all 2491
imp 2492 89
spec 166 1 433
spec 165 17 2494
= 128 5
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
= 8 127
imp 2501 89
all 2502
imp 2503 89
imp 2500 2504
spec 2505 1 433
= 272 6
imp 2507 89
all 2508
imp 2509 89
imp 2499 2510
spec 166 17 433
spec 2511 1 2512
mp 121 2513 433
subst 864 176 5 2313 2514
mp 2272 433 2515
intro 2516
mp 1894 2506 2517
mp 1363 2495 2518
subst 2493 176 5 2313 2519
mp 2489 433 2520
intro 2521
gen 2522
mp 179 2296 2523
intro 2524
dne 2525
mp 2467 433 2526
intro 2527
= 8 210
imp 2529 89
all 2530
imp 2531 89
spec 97 6 433
subst 2532 0 1 2433 2533
mp 2467 433 2534
intro 2535
mp 175 2528 2536
intro 2537
dne 2538
intro 2539
gen 2540
intro 2541
gen 2542
mp 2471 2485 2543
mp 190 2462 2544
intro 2545
= 176 0
imp 2547 89
= 6 176
imp 2549 89
all 2550
imp 2551 89
imp 2548 2552
imp 181 2553
all 2554
= 0 0
imp 2556 89
= 0 176
imp 2558 89
all 2559
imp 2560 89
imp 2557 2561
ind 181
refl 0
law 2564
mp 2556 433 2565
intro 2566
dne 2567
intro 2568
mp 2562 2563 2569
= 176 176
spec 2550 1 433
refl 176
law 2573
mp 2571 2572 2574
intro 2575
intro 2576
intro 2577
gen 2578
mp 2555 2570 2579
mp 182 2546 2580
intro 2581
nz 1
law 2583
+ 5 176
= 2585 2355
+ 1 6
= 2587 2353
= 6 0
imp 2588 2589
+ 1 159
= 2591 13
= 159 5
imp 2592 2593
all 2594
spec 46 176 433
spec 2595 0 2596
spec 2590 5 2597
+ 17 6
= 2599 1
+ 159 5
= 2601 1
= 1 2435
add0 5
law 2604
refl 2355
law 2606
subst 2603 2355 5 2605 2607
subst 2602 5 2355 2608 433
+ 51 13
= 1 2601
+ 51 17
+ 2612 5
= 2613 1
+ 51 18
= 2615 204
= 25 42
spec 15 5 433
spec 2617 1 2618
refl 2383
law 2620
subst 2616 8 13 2619 2621
+ 2612 1
+ 51 25
= 2623 2624
spec 2385 5 2386
spec 2625 1 2626
subst 2614 2383 2610 2622 2627
= 2601 13
spec 2617 51 2618
+ 17 51
= 1 2631
= 2631 1
s 2435
= 2634 176
refl 2356
law 2636
subst 2635 2355 5 2605 2637
addS 5 0
law 2639
subst 2633 2356 6 2638 2640
refl 2350
law 2642
subst 2632 2350 6 2641 2643
subst 2141 2350 2320 2630 2644
refl 7
law 2646
subst 2629 6 2320 2645 2647
subst 2602 2382 2610 2628 2648
subst 2611 7 2610 2649 2647
+ 5 204
+ 17 2320
= 2652 1
+ 17 204
= 2654 2624
+ 112 8
+ 5 113
= 2656 2657
all 2658
spec 34 5 433
spec 2659 51 2660
spec 2655 1 2661
subst 2653 2383 2610 2622 2662
= 2599 25
refl 2585
law 2665
subst 2664 176 204 2369 2666
subst 2600 2651 2610 2663 2667
subst 2600 2610 7 2650 2668
subst 2600 7 2355 2609 2669
mp 2586 2598 2670
mp 2547 2584 2671
mp 89 433 2672
intro 2673
gen 2674
mp 170 433 2675
intro 2676
dne 2677
intro 2678
gen 2679
mp 173 2582 2680
intro 2681
= 405 159
imp 2683 89
all 2684
imp 2685 89
spec 2684 1 433
+ 210 5
= 2688 176
= 1 135
refl 25
law 2691
subst 2690 25 5 433 2692
subst 1359 5 25 2693 1486
= 2688 1
+ 51 42
s 25
s 135
= 1 2698
= 2698 1
+ 42 51
+ 5 112
+ 2702 51
= 2703 1
+ 1 2612
= 2651 2383
spec 34 1 433
spec 33 51 2707
spec 2706 17 2708
+ 1 2631
+ 5 2392
= 2711 8
= 113 1339
spec 15 17 433
spec 2713 51 2714
refl 2710
law 2716
subst 2712 2631 2612 2715 2717
+ 2702 1
= 2719 2657
spec 23 1 433
spec 22 17 2721
spec 2720 51 2722
subst 2704 2710 2705 2718 2723
subst 2704 2705 2696 2709 2724
s 42
= 1 2703
+ 42 0
s 2728
+ 2702 0
s 2730
= 2731 176
add0 42
law 2733
refl 2729
law 2735
subst 2732 2728 42 2734 2736
addS 42 0
law 2738
subst 2704 2729 2726 2737 2739
refl 2701
law 2741
subst 2727 2701 2726 2740 2742
= 2698 176
spec 2713 1 2714
refl 2697
law 2746
subst 2744 25 42 2745 2747
subst 2700 2726 2701 2743 2748
subst 2700 2701 2696 2725 2749
subst 2699 2697 2696 2750 2747
+ 2375 5
= 2752 1
+ 51 135
= 2754 204
refl 2624
law 2756
subst 2755 25 42 2745 2757
= 2376 2323
spec 2385 17 2386
spec 2759 1 2760
subst 2753 2624 2696 2758 2761
= 2688 13
= 210 1
= 1 2392
= 2392 1
= 2398 176
refl 2634
law 2768
subst 2767 2435 17 2437 2769
addS 17 0
law 2771
subst 2766 2634 159 2770 2772
refl 2631
law 2774
subst 2765 2631 159 2773 2775
subst 2764 2631 2612 2715 2776
refl 160
law 2778
subst 2763 159 2612 2777 2779
subst 2695 2623 2696 2762 2780
subst 2695 2696 2697 2751 2781
subst 2689 25 5 2694 2782
mp 161 2687 2783
intro 2784
mp 2686 433 2785
intro 2786
gen 2787
mp 107 433 2788
intro 2789
dne 2790
intro 2791
gen 2792
gen 2793
mp 167 2682 2794
intro 2795
* 273 112
+ 2797 1
= 2798 146
imp 2799 89
all 2800
imp 2801 89
* 375 127
+ 2803 1
= 2804 2797
imp 2805 89
all 2806
imp 2807 89
* 5 112
* 127 1
+ 2809 2810
+ 2797 2811
= 2812 146
spec 2806 2811 433
* 17 127
+ 2815 64
+ 2803 2816
* 1 112
= 2817 2818
+ 273 5
+ 375 17
= 1 2821
refl 2820
law 2823
subst 2822 2820 127 433 2824
subst 1304 127 2820 2825 1306
* 2821 5
+ 2815 2827
+ 2803 2828
* 2821 1
= 2829 2830
= 1 2324
refl 113
law 2833
subst 2832 113 17 433 2834
subst 2304 17 113 2835 2310
= 2829 1
* 112 273
+ 2809 2838
+ 546 2839
+ 64 2840
* 2820 113
* 2821 2324
= 1 2843
= 2843 1
+ 5 273
* 2846 1339
+ 17 375
+ 5 127
* 2848 2849
= 2850 1
+ 64 2809
+ 546 2838
+ 2852 2853
* 5 17
+ 2855 2815
* 127 375
+ 890 2857
+ 2856 2858
= 2859 1
+ 2809 2853
+ 64 2861
+ 2815 2858
+ 2855 2863
+ 2855 1
= 2864 2865
+ 890 1
+ 2815 2867
+ 2815 1
+ 890 2869
= 2868 2870
+ 2838 8
+ 2838 1
+ 5 2873
= 2872 2874
all 2875
spec 34 2809 433
spec 2876 546 2877
spec 2871 2838 2878
refl 2862
law 2880
subst 2866 2861 2840 2879 2881
+ 2856 1
+ 2855 2869
= 2883 2884
* 17 112
+ 2886 5
+ 2887 1
+ 2886 8
= 2888 2889
all 2890
spec 23 64 433
spec 2891 2809 2892
spec 2885 2853 2893
subst 2860 2862 2841 2882 2894
* 5 1339
* 273 1339
+ 2896 2897
* 17 2849
* 375 2849
+ 2899 2900
= 2901 1
+ 2852 2897
+ 2856 2900
= 2904 2883
= 2900 1
* 273 1
+ 2907 2797
* 375 5
+ 2909 2803
= 2910 1
+ 546 2797
+ 890 2803
= 2913 2867
* 375 1
= 2915 637
spec 66 273 433
spec 2916 112 2917
refl 2912
law 2919
subst 2914 2797 2838 2918 2920
+ 1 2803
= 2910 2922
spec 2916 1 2917
refl 2908
law 2925
subst 2923 2907 546 2924 2926
subst 2911 2912 2853 2921 2927
* 375 8
+ 2909 2915
= 2929 2930
* 381 8
* 381 5
* 381 1
+ 2933 2934
= 2932 2935
all 2936
spec 74 273 433
spec 2937 1 2938
spec 2931 112 2939
subst 2906 2908 2853 2928 2940
refl 2903
law 2942
subst 2905 2897 2853 2941 2943
+ 1 2900
= 2901 2945
= 2899 1
+ 59 2809
+ 69 2815
+ 1 2815
= 2949 2950
* 1 17
= 70 2952
spec 66 5 433
spec 2953 1 2954
refl 2948
law 2956
subst 2951 59 64 2955 2957
* 112 8
* 112 1
+ 148 2960
= 2959 2961
all 2962
spec 74 5 433
spec 2963 1 2964
spec 72 112 2965
subst 2947 2948 2852 2958 2966
refl 2898
law 2968
subst 2946 2896 2852 2967 2969
subst 2902 2903 2854 2944 2970
* 2848 1
+ 70 2915
= 2972 2973
* 135 1
+ 2960 59
= 2975 2976
all 2977
spec 80 5 433
spec 2978 273 2979
spec 2974 1339 2980
subst 2851 2898 2854 2971 2981
subst 2851 2854 2841 2895 2982
* 2846 113
* 2848 2324
= 2985 2972
refl 2984
law 2987
subst 2986 113 1339 2329 2988
* 1 2324
= 2843 2990
+ 375 1
+ 1 375
= 2992 2993
spec 15 273 433
spec 2994 5 2995
refl 2842
law 2997
subst 2991 2820 2846 2996 2998
subst 2845 2984 2847 2989 2999
subst 2845 2847 2841 2983 3000
subst 2844 2842 2841 3001 2998
+ 546 2809
+ 64 3003
+ 2838 3004
+ 890 2815
+ 2855 3006
+ 2857 3007
= 3008 1
+ 2838 3003
+ 64 3010
+ 2857 3006
+ 2855 3012
= 3013 2865
= 3012 1
+ 2838 2809
+ 546 3016
+ 2857 2815
+ 890 3018
= 3019 2867
+ 2857 1
+ 1 2857
= 3021 3022
spec 15 2838 433
spec 3023 2809 3024
refl 3017
law 3026
subst 3020 3016 2839 3025 3027
+ 2857 2867
+ 890 3021
= 3029 3030
* 273 381
+ 3032 8
+ 3032 1
+ 5 3034
= 3033 3035
all 3036
spec 34 2838 433
spec 3037 546 3038
spec 3031 2809 3039
subst 3015 3017 2840 3028 3040
refl 3011
law 3042
subst 3014 3010 2840 3041 3043
+ 2857 2865
+ 2855 3021
= 3045 3046
spec 3037 64 3038
spec 3047 3003 3048
subst 3009 3011 2841 3044 3049
* 2820 1
+ 2809 3051
+ 2838 3052
+ 2857 2828
= 3054 3021
= 2828 1
+ 64 546
+ 2809 3057
+ 2855 890
+ 2815 3059
= 3060 1
+ 2809 546
+ 64 3062
+ 2815 890
+ 2855 3064
= 3065 2865
= 2869 2950
spec 15 2809 433
spec 3067 546 3068
refl 3063
law 3070
subst 3066 3062 3003 3069 3071
+ 2815 2865
= 3073 2884
spec 2876 64 2877
spec 3074 546 3075
subst 3061 3063 3004 3072 3076
= 2828 2869
= 2827 1
* 2846 1
* 2848 5
= 3081 1
+ 59 2907
+ 69 2909
= 3084 1
+ 64 2907
+ 2855 2909
= 3087 2865
refl 3086
law 3089
subst 3088 2907 546 2924 3090
+ 1 2909
= 3084 3092
refl 3083
law 3094
subst 3093 59 64 2955 3095
subst 3085 3086 3057 3091 3096
spec 2974 1 2980
subst 3082 3083 3057 3097 3098
= 2827 64
refl 3051
law 3101
subst 3100 2820 2846 2996 3102
subst 3079 3080 3057 3099 3103
refl 3052
law 3105
subst 3078 3051 3057 3104 3106
subst 3056 3058 3004 3077 3107
refl 3053
law 3109
subst 3055 3052 3004 3108 3110
+ 1 2828
= 2829 3112
+ 2797 3052
refl 3114
law 3115
subst 3113 2797 2838 2918 3116
subst 2837 3053 3005 3111 3117
subst 2837 3005 2841 3050 3118
subst 2837 2841 2842 3002 3119
subst 2831 113 17 2836 3120
subst 2819 2820 127 2826 3121
mp 2813 2814 3122
intro 3123
mp 2808 433 3124
intro 3125
gen 3126
mp 116 433 3127
intro 3128
dne 3129
mp 2802 433 3130
intro 3131
gen 3132
mp 131 433 3133
intro 3134
dne 3135
intro 3136
intro 3137
gen 3138
gen 3139
gen 3140
gen 3141
mp 158 2796 3142
intro 3143
+ 273 112
+ 3145 1
= 3146 133
imp 3147 89
all 3148
imp 3149 89
+ 375 127
+ 3151 1
= 3152 3145
imp 3153 89
all 3154
imp 3155 89
+ 3145 8
= 3157 133
spec 3154 8 433
+ 3151 18
= 3160 1339
+ 2821 1
= 3160 3162
= 3160 1
+ 112 273
+ 5 3165
+ 1 3166
+ 2820 113
+ 2821 2324
= 1 3169
= 3169 1
+ 2846 1339
+ 2848 2849
= 3173 1
+ 1 3165
+ 5 3175
spec 2659 1 2660
spec 32 3165 3177
+ 273 1339
+ 5 3179
+ 375 2849
+ 17 3181
= 3182 25
= 3181 1
+ 1 3145
+ 5 3151
= 3186 8
spec 2994 112 2995
refl 3185
law 3189
subst 3187 3145 3165 3188 3190
+ 375 8
+ 5 2992
= 3192 3193
+ 381 8
+ 5 837
= 3195 3196
all 3197
spec 34 273 433
spec 3198 1 3199
spec 3194 112 3200
subst 3184 3185 3175 3191 3201
refl 3180
law 3203
subst 3183 3179 3175 3202 3204
+ 2848 1
+ 17 2992
= 3206 3207
+ 135 1
= 3209 2656
all 3210
spec 23 5 433
spec 3211 273 3212
spec 3208 1339 3213
subst 3174 3180 3176 3205 3214
subst 3174 3176 3167 3178 3215
+ 2846 113
+ 2848 2324
= 3218 3206
refl 3217
law 3220
subst 3219 113 1339 2329 3221
+ 1 2324
= 3169 3223
refl 3168
law 3225
subst 3224 2820 2846 2996 3226
subst 3171 3217 3172 3222 3227
subst 3171 3172 3167 3216 3228
subst 3170 3168 3167 3229 3226
+ 3165 13
+ 127 375
+ 5 17
+ 3232 3233
= 3234 1
+ 1 2846
+ 112 3236
+ 5 2848
+ 127 3238
= 3239 1
+ 112 2846
+ 1 3241
+ 127 2848
+ 5 3243
= 3244 8
+ 127 25
+ 17 128
= 3246 3247
spec 2340 5 2341
spec 3248 273 3249
refl 3242
law 3251
subst 3245 3241 3166 3250 3252
+ 127 8
+ 5 128
= 3254 3255
spec 2340 1 2341
spec 3256 2846 3257
subst 3240 3242 3167 3253 3258
+ 273 13
+ 112 3260
+ 375 3233
+ 127 3262
= 3263 128
= 3262 1
+ 1 2820
+ 5 2821
= 3267 8
refl 3266
law 3269
subst 3268 2820 2846 2996 3270
spec 3194 5 3200
subst 3265 3266 3236 3271 3272
refl 3261
law 3274
subst 3264 3260 3236 3273 3275
+ 3232 1
+ 127 2992
= 3277 3278
+ 2820 1
= 3280 2336
all 3281
spec 23 112 433
spec 3282 273 3283
spec 3279 13 3284
subst 3235 3261 3237 3276 3285
subst 3235 3237 3167 3259 3286
+ 3165 8
+ 3232 18
= 3289 3277
refl 3288
law 3291
subst 3290 8 13 2619 3292
+ 1 18
= 3160 3294
refl 3157
law 3296
subst 3295 3145 3165 3188 3297
subst 3164 3288 3231 3293 3298
subst 3164 3231 3167 3287 3299
subst 3164 3167 3168 3230 3300
subst 3163 113 17 2836 3301
subst 3161 2820 127 2826 3302
mp 3158 3159 3303
intro 3304
mp 3156 433 3305
intro 3306
gen 3307
mp 116 433 3308
intro 3309
dne 3310
mp 3150 433 3311
intro 3312
gen 3313
mp 131 433 3314
intro 3315
dne 3316
intro 3317
intro 3318
gen 3319
gen 3320
gen 3321
gen 3322
mp 145 3144 3323
intro 3324
= 128 17
imp 3326 89
all 3327
imp 3328 89
= 2337 112
imp 3330 89
all 3331
imp 3332 89
= 3254 17
spec 3331 8 433
+ 273 18
= 3336 1
= 3336 13
= 1 127
+ 273 17
= 1 3340
refl 2324
law 3342
subst 3341 2324 112 433 3343
refl 112
law 3345
subst 3339 112 2324 3344 3346
+ 1 2849
+ 2324 1
+ 3340 5
= 1 3350
= 3350 1
+ 2849 1
+ 17 273
+ 3354 5
= 3355 1
+ 5 1338
spec 32 127 3177
+ 17 2820
= 3359 25
= 2337 1343
spec 15 127 433
spec 3361 1 3362
refl 3255
law 3364
subst 3360 128 1338 3363 3365
+ 3354 1
+ 17 2337
= 3367 3368
spec 3211 127 3212
spec 3369 1 3370
subst 3356 3255 3357 3366 3371
subst 3356 3357 3348 3358 3372
= 3350 13
spec 3361 5 3362
refl 3349
law 3376
subst 3374 2324 2849 3375 3377
subst 3352 3353 3348 3373 3378
subst 3351 3349 3348 3379 3377
+ 127 13
+ 273 3233
= 3382 1
+ 5 3340
= 3384 8
refl 3223
law 3386
subst 3385 2324 2849 3375 3387
all 3194
spec 34 127 433
spec 3389 1 3390
spec 2339 5 3391
subst 3383 3223 3348 3388 3392
= 3336 2337
refl 3254
law 3395
subst 3394 8 13 2619 3396
subst 3337 3381 3348 3393 3397
subst 3337 3348 3349 3380 3398
subst 3338 2324 112 3347 3399
subst 3337 113 17 2836 3400
mp 3334 3335 3401
intro 3402
mp 3333 433 3403
intro 3404
gen 3405
mp 116 433 3406
intro 3407
dne 3408
mp 3329 433 3409
intro 3410
gen 3411
mp 116 433 3412
intro 3413
dne 3414
intro 3415
intro 3416
gen 3417
gen 3418
gen 3419
mp 126 3325 3420
intro 3421
= 2355 1
spec 106 0 433
= 2435 1
subst 3425 5 1 433 2605
mp 3423 3424 3426
intro 3427
intro 3428
gen 3429
gen 3430
mp 111 3422 3431
intro 3432
= 2347 176
spec 100 51 433
= 1 6
subst 3436 176 204 2369 2574
subst 2352 204 176 3437 2349
mp 3434 3435 3438
intro 3439
gen 3440
mp 103 3433 3441
intro 3442
spec 95 1 433
spec 3 1 433
mp 3 3444 3445
intro 3446
gen 3447
mp 98 3443 3448
intro 3449
= 2353 1
spec 90 0 433
mp 3451 3452 2359
intro 3453
gen 3454
mp 93 3450 3455
intro 3456
* 69 176
* 5 176
* 17 3459
= 3458 3460
imp 84 3461
all 3462
* 59 0
* 1 0
* 5 3465
= 3464 3466
ind 84
* 69 0
= 3469 1
= 0 1
* 5 0
* 17 0
= 3473 70
= 1 3472
mul0 1
law 3476
refl 3465
law 3478
subst 3475 3465 0 3477 3479
refl 3472
law 3481
subst 3474 0 3465 3480 3482
= 1 3473
mul0 5
law 3485
subst 3484 3472 0 3486 3482
subst 3471 3472 3466 3483 3487
mul0 59
law 3489
subst 3470 0 3466 3488 3490
mp 3467 3468 3491
* 112 17
* 3493 6
= 3494 1
+ 82 69
* 3493 5
+ 3497 3493
= 3498 1
+ 83 69
* 112 69
+ 3501 3493
= 3502 1
+ 59 5
* 17 3504
+ 69 17
* 112 3506
= 3507 2960
* 17 6
= 1 3509
mulS 5 1
law 3511
refl 3459
law 3513
subst 3510 3459 3504 3512 3514
refl 3505
law 3516
subst 3508 3504 3459 3515 3517
= 1 3507
+ 69 1
* 112 3520
+ 3501 2960
= 3521 3522
* 127 8
* 127 5
+ 3525 2810
= 3524 3526
all 3527
spec 74 17 433
spec 3528 59 3529
spec 3523 5 3530
subst 3519 3505 3500 3531 3517
subst 3503 3505 3460 3518 3532
+ 1 3493
= 3498 3534
refl 3496
law 3536
subst 3535 82 83 433 3537
subst 3499 3500 3460 3533 3538
mulS 69 1
law 3540
subst 3495 3496 3460 3539 3541
intro 3542
gen 3543
mp 3463 3492 3544
gen 3545
gen 3546
mp 87 3457 3547
intro 3548
+ 112 17
* 3550 5
= 3551 1
* 1 18
* 5 3550
= 3554 1
+ 2952 64
+ 2809 2855
= 3557 1
+ 70 64
+ 148 2855
+ 148 1
= 3560 3561
spec 66 1 433
spec 65 5 3563
refl 3559
law 3565
subst 3562 64 59 3564 3566
+ 1 2855
= 3557 3568
spec 65 17 3563
refl 3556
law 3571
subst 3569 2952 70 3570 3572
subst 3558 3559 77 3567 3573
* 5 113
+ 2809 59
= 3575 3576
spec 74 1 433
spec 73 17 3578
spec 3577 5 3579
subst 3555 3556 77 3574 3580
* 3550 1
* 1 3550
= 3582 3583
spec 66 18 433
spec 3584 1 3585
subst 3552 3553 77 3581 3586
gen 3587
gen 3588
gen 3589
mp 81 3549 3590
intro 3591
* 17 2585
* 17 176
+ 69 3594
= 3593 3595
imp 72 3596
all 3597
* 5 2353
+ 59 3472
= 3599 3600
ind 72
* 17 2355
= 3603 1
= 69 1
+ 59 0
+ 69 0
= 3607 3520
refl 3606
law 3609
subst 3608 0 3472 3487 3610
= 1 3607
add0 59
law 3613
subst 3612 3606 59 3614 3610
subst 3605 3606 3600 3611 3615
= 3603 70
refl 3599
law 3618
subst 3617 2353 1 2359 3619
subst 3604 59 3600 3616 3620
mp 3601 3602 3621
* 112 2599
= 3623 1
* 17 9
s 18
* 112 3626
= 3627 1
+ 68 17
* 112 18
+ 3630 112
= 3631 1
+ 71 17
+ 3493 148
+ 3634 112
= 3635 1
+ 70 17
+ 69 3637
+ 148 112
+ 3493 3639
+ 3493 1
= 3640 3641
* 112 6
= 1 3643
mulS 17 1
law 3645
refl 3594
law 3647
subst 3644 3594 3637 3646 3648
refl 3638
law 3650
subst 3642 3637 3594 3649 3651
+ 3634 1
+ 3493 3561
= 3653 3654
* 127 112
+ 3656 5
+ 3657 1
+ 3656 8
= 3658 3659
all 3660
spec 23 69 433
spec 3661 70 3662
spec 3655 17 3663
subst 3636 3638 3595 3652 3664
= 3631 1339
refl 3629
law 3667
subst 3666 68 71 433 3668
subst 3632 3633 3595 3665 3669
mulS 17 8
law 3671
subst 3628 3629 3595 3670 3672
= 3623 2960
addS 5 1
law 3675
refl 3593
law 3677
subst 3674 2585 9 3676 3678
subst 3624 3625 3595 3673 3679
intro 3680
gen 3681
mp 3598 3622 3682
gen 3683
gen 3684
mp 75 3592 3685
intro 3686
= 3459 1925
imp 65 3688
all 3689
= 3465 48
ind 65
= 3472 1
* 0 5
= 1 3694
spec 49 1 433
refl 48
law 3697
subst 3695 48 0 3696 3698
subst 3693 0 48 3699 3477
mp 3691 3692 3700
= 3509 1
= 3506 1
+ 64 5
* 6 17
= 1 3705
spec 62 1 433
spec 61 5 3707
refl 1925
law 3709
subst 3706 1925 3704 3708 3710
= 3506 42
refl 3504
law 3713
subst 3712 59 64 433 3714
subst 3703 3704 1925 3711 3715
subst 3702 3504 1925 3716 3512
intro 3717
gen 3718
mp 3690 3701 3719
gen 3720
mp 67 3687 3721
intro 3722
* 6 176
+ 3459 176
= 3724 3725
imp 61 3726
all 3727
+ 3465 0
= 2066 3729
ind 61
= 2070 1
+ 3472 0
= 1 3733
add0 3465
law 3735
refl 3729
law 3737
subst 3734 3729 3465 3736 3738
subst 3471 3465 3729 3739 3480
subst 3732 0 3729 3740 2074
mp 3730 3731 3741
* 159 6
= 3743 1
* 159 5
+ 3745 159
= 3746 1
+ 60 6
+ 69 5
+ 3749 159
= 3750 1
+ 60 5
s 3752
+ 3749 17
s 3754
= 3755 1
+ 3504 1
s 3757
+ 3506 5
s 3759
= 3760 1
+ 3504 176
+ 3506 6
= 3763 2587
refl 3762
law 3765
subst 3764 3504 3459 3515 3766
= 1 3763
addS 3504 1
law 3769
subst 3768 3762 3758 3770 3766
subst 3761 3762 3725 3767 3771
= 3755 176
+ 3749 1
+ 3520 5
= 3774 3775
+ 3493 5
+ 3777 1
+ 3641 5
= 3778 3779
all 3780
spec 29 59 433
spec 3781 1 3782
spec 3776 5 3783
refl 3753
law 3785
subst 3773 3752 3757 3784 3786
subst 3756 3758 3725 3772 3787
addS 60 5
law 3789
subst 3751 3753 3725 3788 3790
= 3746 2591
subst 3792 58 60 433 2213
subst 3747 3748 3725 3791 3793
mulS 6 1
law 3795
subst 3744 2211 3725 3794 3796
intro 3797
gen 3798
mp 3728 3742 3799
gen 3800
mp 63 3723 3801
intro 3802
* 51 176
= 3804 176
imp 56 3805
all 3806
* 51 0
= 3808 0
ind 56
mul0 51
law 3811
mp 3809 3810 3812
* 51 6
= 3814 1
+ 55 51
+ 360 51
= 3817 1
+ 55 0
s 3819
+ 360 0
s 3821
= 3822 1
s 55
= 361 176
refl 3824
law 3826
subst 3825 55 1 433 3827
= 3822 176
add0 55
law 3830
refl 3820
law 3832
subst 3829 3819 55 3831 3833
subst 3823 3824 176 3828 3834
addS 55 0
law 3836
subst 3818 3820 176 3835 3837
mulS 51 1
law 3839
subst 3815 3816 176 3838 3840
intro 3841
gen 3842
mp 3807 3813 3843
mp 57 3803 3844
intro 3845
* 5 51
= 3847 1
+ 3465 1
+ 3472 5
= 3850 1
= 3850 13
refl 3849
law 3853
subst 3852 3465 0 3477 3854
subst 3851 2 1 3445 3855
mulS 1 0
law 3857
subst 3848 3849 1 3856 3858
gen 3859
mp 54 3846 3860
intro 3861
* 0 176
= 3863 0
imp 49 3864
all 3865
* 0 0
= 3867 0
ind 49
mul0 0
law 3870
mp 3868 3869 3871
* 0 6
= 3873 1
+ 48 0
+ 3694 0
= 3876 1
add0 48
law 3878
subst 3877 48 0 433 3879
mulS 0 1
law 3881
subst 3874 3875 0 3880 3882
intro 3883
gen 3884
mp 3866 3872 3885
mp 50 3862 3886
intro 3887
= 113 25
imp 3889 1335
= 128 8
= 127 5
imp 3891 3892
all 3893
spec 40 17 433
spec 3894 5 3895
spec 3890 1 3896
= 135 1
= 2702 1
spec 14 5 2348
subst 3899 13 8 3900 433
subst 3898 42 8 3901 2745
mp 36 3897 3902
intro 3903
gen 3904
gen 3905
gen 3906
mp 47 3888 3907
intro 3908
+ 17 176
= 3910 2585
imp 3911 37
imp 38 3912
all 3913
= 2355 2353
imp 3915 104
ind 38
subst 3425 2353 1 2359 433
subst 1176 2355 1 3918 2608
intro 3919
mp 3916 3917 3920
= 2697 9
inj 25 8
law 3923
+ 112 6
= 3925 1
subst 3926 2585 9 3676 433
= 1 3925
addS 17 1
law 3929
refl 3910
law 3931
subst 3928 3910 2697 3930 3932
subst 2700 3910 9 3927 3933
mp 3922 3924 3934
mp 36 433 3935
intro 3936
intro 3937
gen 3938
mp 3914 3921 3939
gen 3940
gen 3941
mp 41 3909 3942
intro 3943
+ 112 18
= 3945 1
+ 3550 5
= 3947 1
+ 3233 1
+ 17 112
+ 3950 1
+ 17 113
= 3951 3952
spec 3211 17 3212
spec 3953 1 3954
= 3947 13
spec 2713 5 2714
refl 19
law 3958
subst 3956 18 3233 3957 3959
subst 3948 3949 31 3955 3960
= 1 3947
+ 3550 1
+ 112 25
= 3963 3964
= 3349 3254
all 3966
spec 23 17 433
spec 3967 5 3968
spec 3965 1 3969
subst 3962 19 20 3970 3959
subst 3946 19 31 3961 3971
gen 3972
gen 3973
gen 3974
mp 35 3944 3975
intro 3976
+ 17 13
+ 135 17
= 1 3979
spec 3967 1 3968
spec 3210 5 3981
refl 26
law 3983
subst 3980 26 3978 3982 3984
= 3945 113
refl 20
law 3987
subst 3986 8 13 2619 3988
subst 3946 3978 26 3985 3989
subst 3948 20 26 3990 3970
gen 3991
gen 3992
gen 3993
mp 30 3977 3994
intro 3995
+ 18 176
+ 17 2585
= 3997 3998
imp 21 3999
all 4000
+ 8 0
+ 5 2353
= 4002 4003
ind 21
+ 18 0
= 4006 1
= 18 25
= 1 2355
refl 2353
law 4010
subst 4009 2353 1 2359 4011
refl 8
law 4013
subst 4008 1 2353 4012 4014
add0 8
law 4016
subst 4007 8 4003 4015 4017
mp 4004 4005 4018
+ 3550 6
= 4020 1
s 19
s 3947
= 4023 1
s 20
s 3945
= 4026 1
+ 17 9
+ 112 3626
= 4029 113
= 1 2599
subst 4031 2585 9 3676 2666
refl 4028
law 4033
subst 4030 9 2585 4032 4034
= 1 4029
addS 17 8
law 4037
subst 4036 4028 4025 4038 4034
subst 4027 4028 3998 4035 4039
= 4023 176
refl 4022
law 4042
subst 4041 19 20 433 4043
subst 4024 4025 3998 4040 4044
addS 18 1
law 4046
subst 4021 4022 3998 4045 4047
intro 4048
gen 4049
mp 4001 4019 4050
gen 4051
gen 4052
mp 24 3996 4053
intro 4054
+ 176 5
= 2585 4056
imp 14 4057
all 4058
= 2353 2
ind 14
+ 0 5
= 1 4062
refl 2
law 4064
subst 4063 2 1 3445 4065
subst 3423 1 2 4066 2359
mp 4060 4061 4067
= 3626 1
s 13
+ 6 17
= 1 4071
spec 11 1 433
spec 10 5 4073
refl 4056
law 4075
subst 4072 4056 4070 4074 4076
= 3626 176
refl 9
law 4079
subst 4078 8 13 433 4080
subst 4069 4070 4056 4077 4081
subst 2600 9 4056 4082 3676
intro 4083
gen 4084
mp 4059 4068 4085
gen 4086
mp 16 4055 4087
intro 4088
+ 6 176
s 2585
= 4090 4091
imp 10 4092
all 4093
+ 176 0
= 4095 2354
ind 10
+ 6 0
= 4098 1
subst 2549 1 2353 4012 2574
add0 176
law 4101
subst 4099 176 2354 4100 4102
mp 4096 4097 4103
+ 159 6
= 4105 1
s 7
s 2601
= 4108 1
s 9
s 3626
= 4111 176
refl 4110
law 4113
subst 4112 9 2585 4032 4114
= 4108 176
refl 4107
law 4117
subst 4116 7 9 433 4118
subst 4109 4110 4091 4115 4119
addS 6 1
law 4121
subst 4106 4107 4091 4120 4122
intro 4123
gen 4124
mp 4094 4104 4125
gen 4126
mp 12 4089 4127
intro 4128
+ 0 176
= 4130 176
imp 3 4131
all 4132
+ 0 0
= 4134 0
ind 3
add0 0
law 4137
mp 4135 4136 4138
+ 0 6
= 4140 1
s 2
s 4062
= 4143 176
refl 4142
law 4145
subst 4144 2 1 433 4146
addS 0 1
law 4148
subst 4141 4142 176 4147 4149
intro 4150
gen 4151
mp 4133 4139 4152
mp 4 4129 4153"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n1)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n3 * n0)) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n1))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ (n2 = (n3 * n0)))))))) :=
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
