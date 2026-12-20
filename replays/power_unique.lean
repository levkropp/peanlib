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
v n7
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
v n8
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
s 39
+ 73 3
v n5
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 39
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 72 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
s 32
+ 104 3
= 105 78
imp 106 9
all 107
imp 108 9
+ 83 32
= 13 110
imp 111 9
all 112
imp 113 9
imp 114 9
imp 109 115
imp 116 9
imp 117 9
imp 72 118
imp 119 9
imp 120 9
imp 22 121
imp 122 9
imp 123 9
all 124
imp 125 9
imp 126 9
all 127
imp 128 9
= 5 3
imp 129 130
imp 103 131
all 132
all 133
all 134
all 135"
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
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
s 51
+ 329 1
* 51 5
s 331
= 330 332
imp 333 89
all 334
imp 335 89
* 1 332
+ 337 51
= 17 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
= 160 0
imp 346 89
all 347
imp 348 89
v n6
* 5 350
s 351
+ 352 1
s 159
* 354 112
s 355
= 353 356
imp 357 89
all 358
imp 359 89
* 1 356
+ 361 351
= 127 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 280 369
imp 349 370
all 371
all 372
+ 234 1
= 374 332
imp 375 89
all 376
imp 377 89
+ 337 112
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 378 384
imp 385 89
imp 386 89
imp 373 387
imp 388 89
imp 389 89
imp 345 390
imp 391 89
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
= 1 51
imp 398 399
all 400
all 401
+ 51 1
= 403 6
imp 404 89
all 405
imp 406 89
all 407
= 252 17
imp 409 89
all 410
imp 411 89
imp 412 89
imp 251 413
imp 414 89
imp 415 89
all 416
imp 417 89
all 418
all 419
imp 289 280
all 421
all 422
all 423
all 424
imp 280 89
all 426
imp 427 89
all 428
all 429
all 430
s 350
= 160 432
imp 433 89
all 434
imp 435 89
v n7
* 5 437
s 438
+ 439 1
= 440 356
imp 441 89
all 442
imp 443 89
+ 361 438
= 127 445
imp 446 89
all 447
imp 448 89
imp 449 89
imp 444 450
imp 451 89
imp 280 452
imp 436 453
all 454
all 455
s 211
* 457 5
s 458
= 374 459
imp 460 89
all 461
imp 462 89
* 1 459
+ 464 112
= 17 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 463 470
imp 471 89
imp 472 89
imp 456 473
imp 474 89
imp 475 89
imp 345 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 481 89
all 482
imp 483 89
= 160 437
imp 485 89
all 486
imp 487 89
v n8
* 5 489
s 490
+ 491 1
= 492 356
imp 493 89
all 494
imp 495 89
+ 361 490
= 127 497
imp 498 89
all 499
imp 500 89
imp 501 89
imp 496 502
imp 503 89
imp 280 504
imp 488 505
all 506
all 507
* 214 5
s 509
= 374 510
imp 511 89
all 512
imp 513 89
* 1 510
+ 515 112
= 17 516
imp 517 89
all 518
imp 519 89
imp 520 89
imp 514 521
imp 522 89
imp 523 89
imp 508 524
imp 525 89
imp 526 89
imp 345 527
imp 528 89
imp 529 89
all 530
imp 531 89
imp 532 89
all 533
imp 534 89
* 1 112
= 5 536
imp 537 89
imp 535 538
imp 539 89
imp 540 89
all 541
imp 542 89
imp 484 543
all 544
all 545
all 546
= 212 510
imp 548 89
all 549
imp 550 89
+ 515 127
= 17 552
imp 553 89
all 554
imp 555 89
imp 556 89
imp 551 557
imp 558 89
imp 559 89
imp 508 560
imp 561 89
imp 562 89
imp 345 563
imp 564 89
imp 565 89
all 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 535 104
imp 571 572
all 573
all 574
s 437
= 160 576
imp 577 89
all 578
imp 579 89
imp 580 505
all 581
all 582
s 214
* 584 5
s 585
= 212 586
imp 587 89
all 588
imp 589 89
* 1 586
+ 591 127
= 17 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 590 597
imp 598 89
imp 599 89
imp 583 600
imp 601 89
imp 602 89
imp 345 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 608 89
all 609
imp 610 89
= 374 586
imp 612 89
all 613
imp 614 89
+ 591 112
= 17 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 615 621
imp 622 89
imp 623 89
imp 583 624
imp 625 89
imp 626 89
imp 345 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 635 104
imp 611 636
all 637
all 638
imp 575 639
all 640
imp 349 453
all 642
all 643
= 212 332
imp 645 89
all 646
imp 647 89
+ 337 127
= 17 649
imp 650 89
all 651
imp 652 89
imp 653 89
imp 648 654
imp 655 89
imp 656 89
imp 644 657
imp 658 89
imp 659 89
imp 345 660
imp 661 89
imp 662 89
all 663
imp 664 89
imp 665 89
all 666
imp 667 89
imp 644 387
imp 669 89
imp 670 89
imp 345 671
imp 672 89
imp 673 89
all 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 679 104
imp 668 680
all 681
all 682
ind 575
= 17 1
= 1 5
imp 349 505
all 687
all 688
imp 689 387
imp 690 89
imp 691 89
imp 345 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 399
hyp
spec 401 17 702
spec 701 1 703
mp 679 704 702
refl 1
law 706
subst 686 1 51 705 707
spec 701 5 703
mp 668 709 702
subst 685 51 1 708 710
intro 711
intro 712
gen 713
gen 714
mp 683 684 715
= 160 489
imp 717 89
all 718
imp 719 89
v n9
* 5 721
s 722
+ 723 1
= 724 356
imp 725 89
all 726
imp 727 89
+ 361 722
= 127 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 728 734
imp 735 89
imp 280 736
imp 720 737
all 738
all 739
* 432 5
s 741
= 374 742
imp 743 89
all 744
imp 745 89
* 1 742
+ 747 112
= 17 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 746 753
imp 754 89
imp 755 89
imp 740 756
imp 757 89
imp 758 89
imp 345 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 764 89
all 765
imp 766 89
* 1 127
= 17 768
imp 769 89
imp 767 770
imp 771 89
imp 772 89
all 773
s 489
= 160 775
imp 776 89
all 777
imp 778 89
imp 779 737
all 780
all 781
s 432
* 783 5
s 784
= 374 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 112
= 17 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
imp 798 89
imp 782 799
imp 800 89
imp 801 89
imp 345 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 807 89
all 808
imp 809 89
= 160 721
imp 811 89
all 812
imp 813 89
v n10
* 5 815
s 816
+ 817 1
= 818 356
imp 819 89
all 820
imp 821 89
+ 361 816
= 127 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 822 828
imp 829 89
imp 280 830
imp 814 831
all 832
all 833
* 576 5
s 835
= 374 836
imp 837 89
all 838
imp 839 89
* 1 836
+ 841 112
= 17 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 840 847
imp 848 89
imp 849 89
imp 834 850
imp 851 89
imp 852 89
imp 345 853
imp 854 89
imp 855 89
all 856
imp 857 89
imp 858 89
all 859
imp 860 89
* 1 213
= 5 862
imp 863 89
imp 861 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 810 869
imp 436 831
all 871
all 872
imp 873 473
imp 874 89
imp 875 89
imp 345 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
v n11
* 5 885
s 886
+ 887 1
= 888 356
imp 889 89
all 890
imp 891 89
+ 361 886
= 127 893
imp 894 89
all 895
imp 896 89
imp 897 89
imp 892 898
imp 899 89
imp 280 900
imp 488 901
all 902
all 903
imp 904 524
imp 905 89
imp 906 89
imp 345 907
imp 908 89
imp 909 89
all 910
imp 911 89
imp 912 89
all 913
imp 914 89
* 1 350
= 5 916
imp 917 89
imp 915 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 884 923
all 924
spec 546 112 702
spec 925 17 926
spec 870 5 927
mp 611 928 702
= 17 862
imp 930 89
imp 861 931
imp 932 89
imp 933 89
all 934
= 212 785
imp 936 89
all 937
imp 938 89
+ 790 127
= 17 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 939 945
imp 946 89
imp 947 89
imp 782 948
imp 949 89
imp 950 89
imp 345 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
s 721
= 160 960
imp 961 89
all 962
imp 963 89
imp 964 831
all 965
all 966
s 576
* 968 5
s 969
= 374 970
imp 971 89
all 972
imp 973 89
* 1 970
+ 975 112
= 17 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 974 981
imp 982 89
imp 983 89
imp 967 984
imp 985 89
imp 986 89
imp 345 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
= 160 815
imp 996 89
all 997
imp 998 89
imp 999 901
all 1000
all 1001
* 775 5
s 1003
= 374 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 112
= 17 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
imp 1017 89
imp 1002 1018
imp 1019 89
imp 1020 89
imp 345 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 918
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 995 1034
imp 436 901
all 1036
all 1037
imp 1038 473
imp 1039 89
imp 1040 89
imp 345 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
v n12
* 5 1050
s 1051
+ 1052 1
= 1053 356
imp 1054 89
all 1055
imp 1056 89
+ 361 1051
= 127 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1057 1063
imp 1064 89
imp 280 1065
imp 488 1066
all 1067
all 1068
imp 1069 524
imp 1070 89
imp 1071 89
imp 345 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
* 1 437
= 5 1081
imp 1082 89
imp 1080 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1049 1088
all 1089
spec 546 127 702
spec 1090 112 1091
spec 1035 5 1092
mp 959 1093 702
= 112 17
= 127 1
* 5 213
* 17 350
= 1098 1
= 1 112
mp 930 702 702
intro 1101
intro 1102
mp 932 702 1103
intro 1104
dne 1105
refl 17
law 1107
subst 1100 17 862 1106 1108
= 1098 916
= 212 836
imp 1111 89
all 1112
imp 1113 89
+ 841 127
= 17 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1114 1120
imp 1121 89
imp 1122 89
imp 834 1123
imp 1124 89
imp 1125 89
imp 345 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
+ 214 1
= 1135 1004
imp 1136 89
all 1137
imp 1138 89
+ 1009 213
= 17 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1139 1145
imp 1146 89
imp 1147 89
imp 1002 1148
imp 1149 89
imp 1150 89
imp 345 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1029 685
imp 1159 1160
= 160 885
imp 1162 89
all 1163
imp 1164 89
imp 1165 1066
all 1166
all 1167
* 960 5
s 1169
= 212 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 127
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1168 1184
imp 1185 89
imp 1186 89
imp 345 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
= 374 1170
imp 1196 89
all 1197
imp 1198 89
+ 1175 112
= 17 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
imp 1199 1205
imp 1206 89
imp 1207 89
imp 1168 1208
imp 1209 89
imp 1210 89
imp 345 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 104
imp 1195 1220
all 1221
spec 1222 5 702
spec 1161 1 1223
= 112 1097
imp 1225 89
imp 1134 1226
mp 1134 702 702
intro 1228
intro 1229
mp 1227 702 1230
intro 1231
dne 1232
mp 1134 1224 1233
mp 861 702 702
intro 1235
intro 1236
mp 932 702 1237
intro 1238
dne 1239
mp 861 1234 1240
refl 1097
law 1242
subst 1110 5 1 1241 1243
subst 1099 862 17 1109 1244
mp 1225 702 702
intro 1246
intro 1247
mp 1227 702 1248
intro 1249
dne 1250
subst 1096 1097 17 1245 1251
mp 1095 702 1252
intro 1253
gen 1254
mp 935 1094 1255
intro 1256
dne 1257
mp 37 702 1258
intro 1259
gen 1260
mp 774 929 1261
intro 1262
dne 1263
intro 1264
intro 1265
gen 1266
gen 1267
intro 1268
gen 1269
mp 641 716 1270
gen 1271
intro 1272
imp 774 89
= 112 862
imp 1275 89
imp 861 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
* 214 17
s 1282
= 7 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 5
= 112 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
all 1297
= 213 273
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 271 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
all 1308
spec 430 5 702
spec 1309 1 1310
spec 428 112 1311
= 127 916
imp 1313 89
imp 1029 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
spec 1317 1 702
= 127 338
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 336 1325
imp 1326 89
= 350 273
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 271 1332
imp 1333 89
= 350 729
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 728 1339
imp 1340 89
imp 1334 1341
imp 720 1342
all 1343
all 1344
= 160 742
imp 1346 89
all 1347
imp 1348 89
+ 747 17
= 127 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1349 1355
imp 1356 89
imp 1357 89
imp 1345 1358
imp 1359 89
imp 1360 89
imp 1327 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
spec 859 17 702
* 51 17
s 1368
= 330 1369
imp 1370 89
all 1371
imp 1372 89
* 1 1369
+ 1374 51
= 112 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1373 1380
imp 1381 89
* 159 127
s 1383
= 7 1384
imp 1385 89
all 1386
imp 1387 89
* 1 1384
+ 1389 5
= 213 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 1388 1395
imp 1396 89
* 354 127
s 1398
= 492 1399
imp 1400 89
all 1401
imp 1402 89
* 1 1399
+ 1404 490
= 213 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1403 1410
imp 1411 89
imp 1397 1412
imp 488 1413
all 1414
all 1415
imp 1416 1297
imp 1417 89
imp 1418 89
imp 1382 1419
imp 1420 89
spec 1364 5 702
mp 1382 702 702
= 374 775
imp 1424 89
all 1425
imp 1426 89
* 234 213
s 1428
= 7 1429
imp 1430 89
all 1431
imp 1432 89
* 1 1429
+ 1434 5
= 350 1435
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 1433 1440
imp 1441 89
s 234
* 1443 213
s 1444
= 724 1445
imp 1446 89
all 1447
imp 1448 89
* 1 1445
+ 1450 722
= 350 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1449 1456
imp 1457 89
imp 1442 1458
imp 1427 1459
* 159 350
s 1461
= 7 1462
imp 1463 89
all 1464
imp 1465 89
* 1 1462
+ 1467 5
= 437 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1466 1473
imp 1474 89
* 354 350
s 1476
= 818 1477
imp 1478 89
all 1479
imp 1480 89
* 1 1477
+ 1482 816
= 437 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1481 1488
imp 1489 89
imp 1475 1490
imp 964 1491
all 1492
spec 1493 5 702
spec 1460 1 1494
+ 437 1
= 1496 576
imp 1497 89
all 1498
imp 1499 89
= 374 489
imp 1501 89
all 1502
imp 1503 89
+ 489 1
= 1505 5
imp 1506 89
all 1507
imp 1508 89
= 374 5
imp 1510 89
all 1511
imp 1512 89
imp 1509 1513
imp 1504 1514
= 212 17
imp 1516 89
all 1517
imp 1518 89
= 212 5
imp 1520 89
all 1521
imp 1522 89
imp 108 1523
imp 1519 1524
all 1525
spec 125 6 702
spec 1526 350 1527
spec 1515 432 1528
mp 488 1529 702
spec 102 350 702
mp 1500 1530 1531
mp 580 1495 1532
mp 1397 1533 702
intro 1534
intro 1535
gen 1536
gen 1537
mp 1416 702 1538
mp 1296 1539 702
intro 1540
mp 1418 1423 1541
intro 1542
mp 1421 1422 1543
intro 1544
mp 1366 1367 1545
intro 1546
mp 861 702 1547
* 584 17
s 1549
= 353 1550
imp 1551 89
all 1552
imp 1553 89
* 1 1550
+ 1555 351
= 112 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1554 1561
imp 1562 89
= 212 1550
imp 1564 89
all 1565
imp 1566 89
+ 1555 127
= 112 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1567 1573
imp 1574 89
* 783 112
s 1576
= 1135 1577
imp 1578 89
all 1579
imp 1580 89
* 1 1577
+ 1582 213
= 127 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1581 1588
imp 1589 89
= 7 1577
imp 1591 89
all 1592
imp 1593 89
+ 1582 5
= 127 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1594 1600
imp 1601 89
imp 1602 1096
imp 1590 1603
* 968 127
s 1605
= 160 1606
imp 1607 89
all 1608
imp 1609 89
* 1 1606
+ 1611 17
= 213 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1610 1617
imp 1618 89
= 7 1606
imp 1620 89
all 1621
imp 1622 89
+ 1611 5
= 213 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1623 1629
imp 1630 89
imp 1631 104
imp 1619 1632
all 1633
= 160 1429
imp 1635 89
all 1636
imp 1637 89
+ 1434 17
= 350 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 1442 104
imp 1646 1647
all 1648
all 1649
= 437 302
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 300 1655
imp 1656 89
= 437 314
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 313 1662
imp 1663 89
imp 1664 104
imp 1657 1665
all 1666
all 1667
all 1668
spec 327 17 702
spec 1669 5 1670
spec 1650 211 1671
spec 1634 112 1672
spec 1604 862 1673
mp 1575 1674 702
= 1135 214
imp 1676 89
all 1677
imp 1678 89
+ 432 1
= 1680 432
imp 1681 89
all 1682
imp 1683 89
* 432 112
s 1685
= 7 1686
imp 1687 89
all 1688
imp 1689 89
* 1 1686
+ 1691 5
= 127 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1690 1697
imp 1698 89
= 440 1577
imp 1700 89
all 1701
imp 1702 89
+ 1582 438
= 127 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1703 1709
imp 1710 89
imp 1699 1711
imp 1684 1712
imp 580 1413
all 1714
spec 1715 127 702
spec 1713 1 1716
spec 92 211 702
mp 1679 1717 1718
mp 1296 1719 702
mp 1563 1675 1720
mp 1275 1548 1721
intro 1722
mp 1278 1320 1723
intro 1724
mp 1319 702 1725
intro 1726
gen 1727
mp 1298 1312 1728
intro 1729
dne 1730
intro 1731
mp 472 702 702
intro 1733
intro 1734
mp 474 702 1735
intro 1736
dne 1737
mp 472 1732 1738
intro 1739
mp 456 702 702
intro 1741
intro 1742
mp 474 702 1743
intro 1744
dne 1745
mp 456 1740 1746
intro 1747
mp 475 702 702
intro 1749
intro 1750
mp 477 702 1751
intro 1752
dne 1753
mp 475 1748 1754
intro 1755
mp 345 702 702
intro 1757
intro 1758
mp 477 702 1759
intro 1760
dne 1761
mp 345 1756 1762
intro 1763
mp 478 1764 702
mp 1281 702 1765
intro 1766
gen 1767
mp 480 702 1768
intro 1769
dne 1770
mp 1274 702 1771
intro 1772
gen 1773
mp 483 702 1774
intro 1775
dne 1776
intro 1777
gen 1778
gen 1779
gen 1780
mp 547 1273 1781
intro 1782
imp 289 89
all 1784
* 296 1
+ 1786 5
= 1787 17
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 313 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
* 176 5
spec 419 1798 702
spec 1797 17 1799
imp 321 89
all 1801
imp 1802 89
spec 1801 1 702
= 1787 213
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 313 1809
imp 1810 89
imp 1811 321
* 159 213
s 1813
= 7 1814
imp 1815 89
all 1816
imp 1817 89
* 1814 1
+ 1819 5
= 1820 350
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
imp 1818 1825
imp 1826 89
* 1 1814
+ 1828 5
= 350 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1818 1834
imp 1835 89
imp 1827 1836
all 1837
= 282 437
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 271 1843
imp 1844 89
= 437 273
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 271 1850
imp 1851 89
imp 1845 1852
all 1853
all 1854
spec 424 112 702
spec 1855 17 1856
spec 1838 5 1857
spec 1812 1 1858
mp 289 1859 702
mp 280 1804 1860
intro 1861
mp 1803 702 1862
intro 1863
gen 1864
mp 1785 1800 1865
intro 1866
dne 1867
gen 1868
gen 1869
gen 1870
mp 431 1783 1871
intro 1872
mp 271 702 702
intro 1874
intro 1875
mp 288 702 1876
intro 1877
dne 1878
mp 271 702 1879
mp 286 702 702
intro 1881
intro 1882
mp 288 702 1883
intro 1884
dne 1885
spec 304 1 702
= 213 1
* 296 5
+ 1889 17
= 1890 42
= 1786 301
spec 66 267 702
spec 1892 1 1893
refl 282
law 1895
subst 1891 281 272 1894 1896
= 1 1890
subst 1898 282 127 702 1896
subst 1888 282 273 1897 1899
mp 274 1887 1900
intro 1901
mp 306 702 1902
intro 1903
gen 1904
mp 285 1886 1905
intro 1906
dne 1907
mp 277 1880 1908
intro 1909
intro 1910
gen 1911
gen 1912
gen 1913
gen 1914
mp 425 1873 1915
intro 1916
= 252 159
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 251 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 418 1927
all 1928
= 7 159
imp 1930 89
all 1931
imp 1932 89
* 159 1
+ 1934 5
= 1935 0
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1933 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
ind 418
+ 58 0
= 1947 0
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 407 1952
imp 1953 89
spec 1943 0 702
spec 407 1 702
mp 407 702 1956
* 176 0
+ 1958 0
= 1959 0
spec 1949 0 702
* 6 0
+ 1962 0
= 1963 1
mul0 176
law 1965
add0 1958
law 1967
subst 1964 1958 0 1966 1968
mp 1960 1961 1969
intro 1970
mp 1951 1957 1971
intro 1972
mp 1954 1955 1973
intro 1974
mp 1945 1946 1975
= 7 211
imp 1977 89
all 1978
imp 1979 89
+ 222 5
= 1981 234
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1980 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
mp 412 702 702
intro 1992
intro 1993
mp 414 702 1994
intro 1995
dne 1996
= 7 214
imp 1998 89
all 1999
imp 2000 89
* 214 1
+ 2002 5
= 2003 211
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2001 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
= 6 234
imp 2014 89
+ 354 1
= 2016 211
imp 2017 89
all 2018
imp 2019 89
+ 222 159
= 2021 234
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2020 2026
imp 2027 89
spec 2011 6 702
= 160 211
imp 2030 89
all 2031
imp 2032 89
= 159 1
imp 2034 89
+ 1443 1
= 2036 5
imp 2037 89
all 2038
imp 2039 89
imp 2035 2040
imp 1513 2041
spec 198 6 702
spec 2042 234 2043
mp 2033 2044 702
mp 2015 2045 702
mp 2020 702 2046
+ 239 6
= 2048 159
spec 2023 1 702
+ 219 159
= 2051 1
s 252
+ 219 17
s 2054
= 2055 176
refl 2053
law 2057
subst 2056 252 17 702 2058
addS 239 5
law 2060
subst 2052 2053 159 2059 2061
mp 2049 2050 2062
intro 2063
mp 2025 2047 2064
intro 2065
mp 2028 2029 2066
intro 2067
mp 2013 702 2068
intro 2069
= 403 211
imp 2071 89
all 2072
imp 2073 89
+ 222 0
= 2075 234
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2074 2080
imp 2081 89
spec 2011 0 702
spec 407 112 702
mp 2074 702 2084
* 234 176
+ 2086 0
= 2087 159
spec 2077 176 702
* 211 6
+ 2090 0
= 2091 1
+ 239 234
+ 219 211
= 2094 1
+ 64 1
+ 64 159
= 2096 2097
= 1 211
= 1 159
refl 6
law 2101
subst 2100 6 234 702 2102
refl 234
law 2104
subst 2099 234 6 2103 2105
+ 58 6
refl 2107
law 2108
subst 2098 6 234 2106 2109
subst 2095 2048 159 2062 2110
mulS 234 1
law 2112
add0 2086
law 2114
subst 2092 2086 2093 2113 2115
subst 2092 2093 159 2111 2116
mp 2088 2089 2117
intro 2118
mp 2079 2085 2119
intro 2120
mp 2082 2083 2121
intro 2122
mp 2013 702 2123
intro 2124
mp 2015 2070 2125
intro 2126
dne 2127
mp 2013 702 2128
intro 2129
gen 2130
mp 411 1997 2131
intro 2132
dne 2133
intro 2134
mp 251 702 702
intro 2136
intro 2137
mp 414 702 2138
intro 2139
dne 2140
mp 251 2135 2141
mp 1991 702 2142
intro 2143
gen 2144
mp 417 702 2145
intro 2146
dne 2147
intro 2148
gen 2149
mp 1929 1976 2150
gen 2151
mp 420 1917 2152
intro 2153
imp 97 407
spec 166 0 702
spec 2155 1 2156
spec 97 1 702
mp 97 2157 2158
gen 2159
mp 408 2154 2160
intro 2161
= 5 51
= 17 51
= 212 1369
imp 2165 89
all 2166
imp 2167 89
+ 1374 127
= 112 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2168 2174
imp 2175 89
= 7 1369
imp 2177 89
all 2178
imp 2179 89
+ 1374 5
= 112 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2180 2186
imp 2187 89
= 112 1
imp 2188 2189
imp 2176 2190
* 51 112
s 2192
= 160 2193
imp 2194 89
all 2195
imp 2196 89
* 1 2193
+ 2198 17
= 127 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2197 2204
imp 2205 89
= 7 2193
imp 2207 89
all 2208
imp 2209 89
+ 2198 5
= 127 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2210 2216
imp 2217 89
imp 2218 104
imp 2206 2219
all 2220
= 350 302
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 300 2226
imp 2227 89
= 350 314
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 313 2233
imp 2234 89
imp 2235 104
imp 2228 2236
all 2237
all 2238
all 2239
spec 327 5 702
spec 2240 1 2241
spec 325 0 2242
spec 2221 17 2243
spec 2191 51 2244
mp 386 2245 702
mp 345 2246 702
intro 2247
mp 386 702 702
intro 2249
intro 2250
mp 388 702 2251
intro 2252
dne 2253
mp 386 2248 2254
intro 2255
mp 373 702 702
intro 2257
intro 2258
mp 388 702 2259
intro 2260
dne 2261
mp 373 2256 2262
intro 2263
mp 389 702 702
intro 2265
intro 2266
mp 391 702 2267
intro 2268
dne 2269
mp 389 2264 2270
intro 2271
mp 391 702 1759
intro 2273
dne 2274
mp 345 2272 2275
intro 2276
mp 392 2277 702
mp 2164 702 2278
intro 2279
gen 2280
mp 394 702 2281
intro 2282
dne 2283
mp 2163 702 2284
intro 2285
gen 2286
mp 397 702 2287
intro 2288
dne 2289
intro 2290
gen 2291
gen 2292
mp 402 2162 2293
intro 2294
+ 1786 17
= 2296 213
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 300 2301
imp 2302 89
* 211 213
s 2304
= 374 2305
imp 2306 89
all 2307
imp 2308 89
* 2305 1
+ 2310 112
= 2311 350
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2309 2316
imp 2317 89
= 7 2305
imp 2319 89
all 2320
imp 2321 89
+ 2310 5
= 2323 350
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
imp 2322 2328
imp 2329 89
imp 2330 685
imp 2318 2331
* 214 350
s 2333
= 160 2334
imp 2335 89
all 2336
imp 2337 89
* 2334 1
+ 2339 17
= 2340 437
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 2338 2345
imp 2346 89
= 7 2334
imp 2348 89
all 2349
imp 2350 89
+ 2339 5
= 2352 437
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2351 2357
imp 2358 89
imp 2359 104
imp 2347 2360
all 2361
= 240 489
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
imp 238 2367
imp 2368 89
= 252 489
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 251 2374
imp 2375 89
imp 2376 104
imp 2369 2377
all 2378
all 2379
spec 264 127 702
spec 2380 266 2381
spec 2362 5 2382
spec 2332 1 2383
* 1 2305
+ 2385 5
= 350 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 2322 2391
imp 2392 89
imp 2393 2330
* 1462 1
+ 2395 5
= 2396 437
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 1466 2401
imp 2402 89
imp 1475 2403
all 2404
= 489 273
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
imp 271 2410
imp 2411 89
= 282 489
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 271 2417
imp 2418 89
imp 2412 2419
all 2420
all 2421
spec 293 127 702
spec 2422 112 2423
spec 2405 17 2424
spec 2394 5 2425
mp 309 2426 702
mp 2303 2384 2427
spec 2394 1 2425
mp 321 2429 702
mp 1811 2428 2430
intro 2431
intro 2432
gen 2433
gen 2434
gen 2435
gen 2436
gen 2437
mp 328 2295 2438
intro 2439
mp 279 702 1876
intro 2441
dne 2442
mp 271 702 2443
mp 277 702 702
intro 2445
intro 2446
mp 279 702 2447
intro 2448
dne 2449
spec 2298 1 702
= 1890 1
= 1 213
refl 127
law 2454
subst 2453 127 273 702 2455
subst 2452 273 127 2456 1897
mp 283 2451 2457
intro 2458
mp 2300 702 2459
intro 2460
gen 2461
mp 276 2450 2462
intro 2463
dne 2464
mp 286 2444 2465
intro 2466
intro 2467
gen 2468
gen 2469
gen 2470
gen 2471
mp 294 2440 2472
intro 2473
imp 224 89
all 2475
= 220 2054
+ 1 127
+ 1 112
= 2478 2479
= 127 112
imp 2480 2481
+ 1 213
= 2483 13
= 213 5
imp 2484 2485
all 2486
spec 46 112 702
spec 2487 17 2488
spec 2482 219 2489
+ 1282 127
= 2491 1
= 350 1
+ 2002 112
+ 1282 112
= 2494 2495
= 1 17
= 8 112
imp 2498 89
all 2499
imp 2500 89
imp 2501 685
imp 121 2502
spec 202 5 702
spec 2503 1 2504
= 374 214
imp 2506 89
all 2507
imp 2508 89
= 212 432
imp 2510 89
all 2511
imp 2512 89
+ 509 112
= 2514 350
+ 2002 127
= 2516 350
imp 2517 187
imp 2515 2518
imp 2513 2519
= 1135 576
imp 2521 89
all 2522
imp 2523 89
+ 741 127
= 2525 437
* 432 1
+ 2527 213
= 2528 437
imp 2529 187
imp 2526 2530
imp 2524 2531
all 2532
= 1680 775
imp 2534 89
all 2535
imp 2536 89
+ 835 213
= 2538 489
* 576 1
+ 2540 17
= 2541 489
imp 2542 187
imp 2539 2543
imp 2537 2544
all 2545
all 2546
= 212 960
imp 2548 89
all 2549
imp 2550 89
+ 1003 112
= 2552 721
* 775 1
+ 2554 17
= 2555 721
imp 2556 187
imp 2553 2557
imp 2551 2558
all 2559
all 2560
all 2561
= 220 815
= 223 815
imp 2564 187
imp 2563 2565
imp 218 2566
all 2567
all 2568
all 2569
all 2570
spec 232 213 702
spec 2571 127 2572
spec 2562 17 2573
spec 2547 112 2574
spec 2533 1 2575
spec 2520 5 2576
mp 2509 2577 702
mp 224 2578 702
mp 221 2579 702
mp 108 2505 2580
= 1135 432
imp 2582 89
all 2583
imp 2584 89
= 2491 350
= 2494 350
imp 2587 2501
imp 2586 2588
imp 2585 2589
= 1680 576
imp 2591 89
all 2592
imp 2593 89
+ 741 213
= 2595 437
+ 2527 127
= 2597 437
imp 2598 187
imp 2596 2599
imp 2594 2600
all 2601
+ 576 1
= 2603 775
imp 2604 89
all 2605
imp 2606 89
+ 835 350
= 2608 489
imp 2609 2543
imp 2607 2610
all 2611
all 2612
spec 2562 112 2573
spec 2613 17 2614
spec 2602 5 2615
spec 2590 1 2616
mp 218 2617 702
mp 221 2618 702
mp 224 2619 702
mp 187 2581 2620
refl 5
law 2622
subst 2497 5 1 2621 2623
subst 686 1 5 2624 707
refl 2054
law 2626
subst 2496 5 1 2625 2627
= 1 2514
refl 223
law 2630
subst 2629 223 213 702 2631
subst 2493 223 2054 2628 2632
subst 2492 213 2054 2633 702
mp 2477 2490 2634
mp 1095 702 2635
intro 2636
gen 2637
mp 2476 702 2638
intro 2639
dne 2640
mp 37 702 2641
intro 2642
gen 2643
mp 243 702 2644
intro 2645
dne 2646
intro 2647
mp 256 702 702
intro 2649
intro 2650
mp 258 702 2651
intro 2652
dne 2653
mp 256 2648 2654
intro 2655
mp 258 702 2138
intro 2657
dne 2658
mp 251 2656 2659
intro 2660
mp 259 2661 702
intro 2662
mp 244 702 702
intro 2664
intro 2665
mp 246 702 2666
intro 2667
dne 2668
mp 244 2663 2669
intro 2670
mp 238 702 702
intro 2672
intro 2673
mp 246 702 2674
intro 2675
dne 2676
mp 238 2671 2677
intro 2678
mp 247 2679 702
intro 2680
intro 2681
gen 2682
gen 2683
gen 2684
gen 2685
mp 265 2474 2686
intro 2687
s 2491
+ 2689 1
= 2690 2491
imp 2691 89
all 2692
imp 2693 89
spec 172 220 702
+ 2514 1
= 2696 2491
imp 2697 89
all 2698
imp 2699 89
= 2690 2514
imp 2701 89
all 2702
imp 2703 89
+ 1685 213
s 2705
+ 2706 1
* 432 17
+ 2708 127
= 2707 2709
imp 2710 89
all 2711
imp 2712 89
+ 2709 1
= 2714 5
imp 2715 89
all 2716
imp 2717 89
= 2707 5
imp 2719 89
all 2720
imp 2721 89
imp 2718 2722
imp 2713 2723
* 576 127
+ 2725 350
s 2726
+ 2727 1
= 2728 17
imp 2729 89
all 2730
imp 2731 89
= 2728 5
imp 2733 89
all 2734
imp 2735 89
imp 108 2736
imp 2732 2737
all 2738
s 220
spec 125 2740 702
spec 2739 223 2741
spec 2724 220 2742
+ 1282 214
+ 2744 1
= 2745 2514
imp 2746 89
all 2747
imp 2748 89
= 2690 2744
imp 2750 89
all 2751
imp 2752 89
+ 1685 432
= 2707 2754
imp 2755 89
all 2756
imp 2757 89
+ 2754 1
= 2759 5
imp 2760 89
all 2761
imp 2762 89
imp 2763 2722
imp 2758 2764
spec 2739 2094 2741
spec 2765 223 2766
+ 1282 211
+ 2768 1
= 2769 2744
imp 2770 89
all 2771
imp 2772 89
= 2690 2768
imp 2774 89
all 2775
imp 2776 89
+ 1685 214
= 2707 2778
imp 2779 89
all 2780
imp 2781 89
+ 2778 1
= 2783 5
imp 2784 89
all 2785
imp 2786 89
imp 2787 2722
imp 2782 2788
+ 219 234
spec 2739 2790 2741
spec 2789 2094 2791
= 2740 2790
= 2689 1
imp 2794 2722
spec 110 2740 702
spec 2795 2790 2796
= 1 2768
addS 219 112
law 2799
refl 2790
law 2801
subst 2798 2790 2740 2800 2802
mp 2793 2797 2803
mp 2777 2792 2804
+ 1282 1
= 2806 1282
imp 2807 89
all 2808
imp 2809 89
+ 1685 1
= 2811 1685
imp 2812 89
all 2813
imp 2814 89
= 1135 5
imp 2816 89
all 2817
imp 2818 89
+ 1685 5
= 2783 2820
imp 2821 89
all 2822
imp 2823 89
imp 2819 2824
imp 2815 2825
+ 2725 1
= 2827 2725
imp 2828 89
all 2829
imp 2830 89
+ 2725 17
+ 2832 1
+ 2725 5
= 2833 2834
imp 2835 89
all 2836
imp 2837 89
imp 108 2838
imp 2831 2839
all 2840
* 775 213
+ 2842 1
= 2843 112
imp 2844 89
all 2845
imp 2846 89
+ 2842 17
+ 2848 1
= 2849 135
imp 2850 89
all 2851
imp 2852 89
imp 108 2853
imp 2847 2854
all 2855
all 2856
spec 144 219 702
spec 2857 219 2858
spec 2841 234 2859
spec 2826 211 2860
spec 92 219 702
mp 2810 2861 2862
mp 218 2863 702
mp 2773 2805 2864
mp 2753 2767 2865
+ 509 1
= 2867 2514
imp 2868 89
all 2869
imp 2870 89
= 2745 509
imp 2872 89
all 2873
imp 2874 89
= 2759 2708
imp 2876 89
all 2877
imp 2878 89
+ 2708 1
= 2880 5
imp 2881 89
all 2882
imp 2883 89
imp 2884 2763
imp 2879 2885
+ 2725 576
+ 2887 1
= 2888 17
imp 2889 89
all 2890
imp 2891 89
= 2888 5
imp 2893 89
all 2894
imp 2895 89
imp 108 2896
imp 2892 2897
all 2898
spec 125 2094 702
spec 2899 222 2900
spec 2886 223 2901
* 214 159
+ 2903 1
= 2904 509
imp 2905 89
all 2906
imp 2907 89
= 2745 2903
imp 2909 89
all 2910
imp 2911 89
* 432 234
= 2759 2913
imp 2914 89
all 2915
imp 2916 89
+ 2913 1
= 2918 5
imp 2919 89
all 2920
imp 2921 89
imp 2922 2763
imp 2917 2923
spec 2899 2090 2900
spec 2924 222 2925
= 2094 2090
= 2744 1
imp 2928 2763
spec 110 2094 702
spec 2929 2090 2930
= 1 2903
mulS 211 5
law 2933
refl 2090
law 2935
subst 2932 2090 2094 2934 2936
mp 2927 2931 2937
mp 2912 2926 2938
= 2918 741
imp 2940 89
all 2941
imp 2942 89
imp 1513 2943
imp 1684 2944
= 2603 576
imp 2946 89
all 2947
imp 2948 89
* 576 17
+ 2950 1
= 2951 835
imp 2952 89
all 2953
imp 2954 89
imp 108 2955
imp 2949 2956
all 2957
+ 775 1
= 2959 112
imp 2960 89
all 2961
imp 2962 89
* 775 17
+ 2964 1
= 2965 148
imp 2966 89
all 2967
imp 2968 89
imp 108 2969
imp 2963 2970
all 2971
all 2972
spec 157 211 702
spec 2973 211 2974
spec 2958 6 2975
spec 2945 1 2976
mp 1679 2977 1718
mp 195 2978 702
mp 2908 2939 2979
mp 2875 2902 2980
= 223 223
spec 2869 17 702
mp 2982 2983 2631
intro 2984
mp 2871 2981 2985
mp 2749 2866 2986
mp 2704 2743 2987
= 223 220
= 2514 1
imp 2990 2718
spec 110 223 702
spec 2991 220 2992
= 1 2491
refl 220
law 2995
subst 2994 220 213 702 2996
subst 2990 213 220 2997 702
mp 2989 2993 2998
mp 2700 2988 2999
mp 2694 2695 3000
intro 3001
imp 187 89
spec 209 1 702
spec 208 5 3004
mp 3003 3005 702
mp 195 3002 3006
intro 3007
dne 3008
intro 3009
intro 3010
intro 3011
gen 3012
gen 3013
gen 3014
gen 3015
gen 3016
gen 3017
mp 233 2688 3018
intro 3019
imp 686 89
spec 198 1 702
spec 197 5 3022
imp 121 89
imp 3024 2501
spec 189 5 702
spec 3025 1 3026
mp 183 3027 702
mp 187 3023 3028
imp 685 121
spec 110 5 702
spec 3030 1 3031
subst 686 1 5 702 707
mp 104 3032 3033
mp 108 702 3034
intro 3035
mp 3021 3029 3036
intro 3037
gen 3038
gen 3039
mp 210 3020 3040
intro 3041
= 160 17
imp 3043 89
all 3044
imp 3045 89
spec 172 5 702
= 374 17
imp 3048 89
all 3049
imp 3050 89
imp 108 1513
imp 3051 3052
spec 1526 1 1527
spec 3053 5 3054
imp 685 89
imp 3056 1513
imp 121 3057
spec 198 5 702
spec 3058 1 3059
mp 108 3060 702
mp 191 3061 702
mp 195 3055 3062
mp 187 3063 702
mp 3046 3047 3064
intro 3065
dne 3066
intro 3067
intro 3068
gen 3069
gen 3070
mp 203 3042 3071
intro 3072
spec 181 1 702
mp 175 3074 702
= 212 112
imp 3076 89
all 3077
imp 3078 89
spec 3077 1 702
+ 211 5
= 3081 1
= 1 133
refl 135
law 3084
subst 3083 135 17 702 3085
subst 1100 17 135 3086 1108
= 3081 128
subst 2497 5 176 702 2623
+ 51 2479
+ 112 176
+ 127 6
= 1 3092
= 3092 1
+ 112 403
+ 51 5
+ 127 3096
= 3097 1
+ 51 113
+ 127 5
+ 51 3100
= 3101 403
= 128 2478
spec 15 112 702
spec 3103 1 3104
refl 3099
law 3106
subst 3102 113 2479 3105 3107
+ 127 403
+ 51 128
= 3109 3110
+ 213 8
+ 213 1
+ 5 3113
= 3112 3114
all 3115
spec 34 112 702
spec 3116 51 3117
spec 3111 1 3118
subst 3098 3099 3090 3108 3119
= 3092 128
= 6 1
+ 1 51
spec 15 1 702
spec 14 51 3124
+ 5 51
= 1 3126
= 3126 1
+ 1 0
s 3129
+ 5 0
s 3131
= 3132 176
add0 1
law 3134
refl 3130
law 3136
subst 3133 3129 1 3135 3137
addS 1 0
law 3139
subst 3128 3130 176 3138 3140
refl 3123
law 3142
subst 3127 3123 176 3141 3143
subst 3122 3123 403 3125 3144
refl 3091
law 3146
subst 3121 176 403 3145 3147
subst 3094 3095 3090 3120 3148
subst 3093 3091 3090 3149 3147
+ 51 112
+ 3151 1
+ 51 127
+ 3153 5
= 3154 1
+ 3153 1
= 3156 3110
+ 3096 1
+ 51 8
= 3158 3159
all 3160
spec 23 51 702
spec 3161 112 3162
spec 3157 1 3163
subst 3155 3099 3090 3108 3164
= 3081 13
= 211 1
+ 112 51
spec 3103 51 3104
+ 127 51
= 1 3170
= 3170 1
+ 112 0
s 3173
+ 127 0
s 3175
= 3176 176
add0 112
law 3178
refl 3174
law 3180
subst 3177 3173 112 3179 3181
addS 112 0
law 3183
subst 3172 3174 234 3182 3184
refl 3168
law 3186
subst 3171 3168 234 3185 3187
subst 3167 3168 3151 3169 3188
refl 374
law 3190
subst 3166 234 3151 3189 3191
subst 3082 3152 3090 3165 3192
subst 3082 3090 3091 3150 3193
subst 3088 176 5 3089 3194
subst 3082 135 17 3087 3195
mp 3048 3080 3196
intro 3197
mp 3079 702 3198
intro 3199
gen 3200
mp 179 3075 3201
intro 3202
dne 3203
mp 3051 702 3204
intro 3205
= 112 113
subst 686 1 0 702 707
= 1 3173
+ 17 0
add0 17
law 3211
refl 3210
law 3213
subst 3209 3210 17 3212 3214
subst 3207 0 1 3208 3215
subst 2189 25 5 702 3216
mp 37 702 3217
intro 3218
dne 3219
mp 3051 702 3220
intro 3221
mp 175 3206 3222
intro 3223
dne 3224
mp 3051 702 3225
intro 3226
gen 3227
mp 107 702 3228
intro 3229
dne 3230
intro 3231
intro 3232
gen 3233
gen 3234
mp 199 3073 3235
intro 3236
imp 195 89
= 8 159
imp 3239 89
all 3240
imp 3241 89
imp 3238 3242
all 3243
imp 189 3244
all 3245
imp 97 89
= 8 0
imp 3248 89
all 3249
imp 3250 89
imp 3247 3251
all 3252
ind 189
mp 97 702 2158
intro 3255
dne 3256
intro 3257
gen 3258
mp 3253 3254 3259
= 25 234
imp 3261 89
all 3262
imp 3263 89
= 8 211
imp 3265 89
all 3266
imp 3267 89
spec 166 1 702
spec 165 17 3269
= 128 5
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
= 8 127
imp 3276 89
all 3277
imp 3278 89
imp 3275 3279
spec 3280 1 702
= 212 6
imp 3282 89
all 3283
imp 3284 89
imp 3274 3285
spec 166 17 702
spec 3286 1 3287
mp 121 3288 702
subst 1523 176 5 3089 3289
mp 3051 702 3290
intro 3291
mp 3024 3281 3292
mp 2501 3270 3293
subst 3268 176 5 3089 3294
mp 3264 702 3295
intro 3296
gen 3297
mp 179 3075 3298
intro 3299
dne 3300
mp 3242 702 3301
intro 3302
= 8 234
imp 3304 89
all 3305
imp 3306 89
spec 97 6 702
subst 3307 0 1 3208 3308
mp 3242 702 3309
intro 3310
mp 175 3303 3311
intro 3312
dne 3313
intro 3314
gen 3315
intro 3316
gen 3317
mp 3246 3260 3318
mp 190 3237 3319
intro 3320
= 176 0
imp 3322 89
= 6 176
imp 3324 89
all 3325
imp 3326 89
imp 3323 3327
imp 181 3328
all 3329
= 0 0
imp 3331 89
= 0 176
imp 3333 89
all 3334
imp 3335 89
imp 3332 3336
ind 181
refl 0
law 3339
mp 3331 702 3340
intro 3341
dne 3342
intro 3343
mp 3337 3338 3344
= 176 176
spec 3325 1 702
refl 176
law 3348
mp 3346 3347 3349
intro 3350
intro 3351
intro 3352
gen 3353
mp 3330 3345 3354
mp 182 3321 3355
intro 3356
nz 1
law 3358
+ 5 176
= 3360 3131
+ 1 6
= 3362 3129
= 6 0
imp 3363 3364
+ 1 159
= 3366 13
= 159 5
imp 3367 3368
all 3369
spec 46 176 702
spec 3370 0 3371
spec 3365 5 3372
+ 17 6
= 3374 1
+ 159 5
= 3376 1
= 1 3210
add0 5
law 3379
refl 3131
law 3381
subst 3378 3131 5 3380 3382
subst 3377 5 3131 3383 702
+ 51 13
= 1 3376
+ 51 17
+ 3387 5
= 3388 1
+ 51 18
= 3390 403
= 25 42
spec 15 5 702
spec 3392 1 3393
refl 3159
law 3395
subst 3391 8 13 3394 3396
+ 3387 1
+ 51 25
= 3398 3399
spec 3161 5 3162
spec 3400 1 3401
subst 3389 3159 3385 3397 3402
= 3376 13
spec 3392 51 3393
+ 17 51
= 1 3406
= 3406 1
s 3210
= 3409 176
refl 3132
law 3411
subst 3410 3131 5 3380 3412
addS 5 0
law 3414
subst 3408 3132 6 3413 3415
refl 3126
law 3417
subst 3407 3126 6 3416 3418
subst 2034 3126 3096 3405 3419
refl 7
law 3421
subst 3404 6 3096 3420 3422
subst 3377 3158 3385 3403 3423
subst 3386 7 3385 3424 3422
+ 5 403
+ 17 3096
= 3427 1
+ 17 403
= 3429 3399
+ 112 8
+ 5 113
= 3431 3432
all 3433
spec 34 5 702
spec 3434 51 3435
spec 3430 1 3436
subst 3428 3159 3385 3397 3437
= 3374 25
refl 3360
law 3440
subst 3439 176 403 3145 3441
subst 3375 3426 3385 3438 3442
subst 3375 3385 7 3425 3443
subst 3375 7 3131 3384 3444
mp 3361 3373 3445
mp 3322 3359 3446
mp 89 702 3447
intro 3448
gen 3449
mp 170 702 3450
intro 3451
dne 3452
intro 3453
gen 3454
mp 173 3357 3455
intro 3456
= 374 159
imp 3458 89
all 3459
imp 3460 89
spec 3459 1 702
+ 234 5
= 3463 176
= 1 135
refl 25
law 3466
subst 3465 25 5 702 3467
subst 2497 5 25 3468 2623
= 3463 1
+ 51 42
s 25
s 135
= 1 3473
= 3473 1
+ 42 51
+ 5 112
+ 3477 51
= 3478 1
+ 1 3387
= 3426 3159
spec 34 1 702
spec 33 51 3482
spec 3481 17 3483
+ 1 3406
+ 5 3168
= 3486 8
= 113 2479
spec 15 17 702
spec 3488 51 3489
refl 3485
law 3491
subst 3487 3406 3387 3490 3492
+ 3477 1
= 3494 3432
spec 23 1 702
spec 22 17 3496
spec 3495 51 3497
subst 3479 3485 3480 3493 3498
subst 3479 3480 3471 3484 3499
s 42
= 1 3478
+ 42 0
s 3503
+ 3477 0
s 3505
= 3506 176
add0 42
law 3508
refl 3504
law 3510
subst 3507 3503 42 3509 3511
addS 42 0
law 3513
subst 3479 3504 3501 3512 3514
refl 3476
law 3516
subst 3502 3476 3501 3515 3517
= 3473 176
spec 3488 1 3489
refl 3472
law 3521
subst 3519 25 42 3520 3522
subst 3475 3501 3476 3518 3523
subst 3475 3476 3471 3500 3524
subst 3474 3472 3471 3525 3522
+ 3151 5
= 3527 1
+ 51 135
= 3529 403
refl 3399
law 3531
subst 3530 25 42 3520 3532
= 3152 3099
spec 3161 17 3162
spec 3534 1 3535
subst 3528 3399 3471 3533 3536
= 3463 13
= 234 1
= 1 3168
= 3168 1
= 3174 176
refl 3409
law 3543
subst 3542 3210 17 3212 3544
addS 17 0
law 3546
subst 3541 3409 159 3545 3547
refl 3406
law 3549
subst 3540 3406 159 3548 3550
subst 3539 3406 3387 3490 3551
refl 160
law 3553
subst 3538 159 3387 3552 3554
subst 3470 3398 3471 3537 3555
subst 3470 3471 3472 3526 3556
subst 3464 25 5 3469 3557
mp 161 3462 3558
intro 3559
mp 3461 702 3560
intro 3561
gen 3562
mp 107 702 3563
intro 3564
dne 3565
intro 3566
gen 3567
gen 3568
mp 167 3457 3569
intro 3570
* 213 112
+ 3572 1
= 3573 146
imp 3574 89
all 3575
imp 3576 89
* 350 127
+ 3578 1
= 3579 3572
imp 3580 89
all 3581
imp 3582 89
* 5 112
* 127 1
+ 3584 3585
+ 3572 3586
= 3587 146
spec 3581 3586 702
* 17 127
+ 3590 64
+ 3578 3591
= 3592 536
+ 213 5
+ 350 17
= 1 3595
refl 3594
law 3597
subst 3596 3594 127 702 3598
subst 2453 127 3594 3599 2455
* 3595 5
+ 3590 3601
+ 3578 3602
* 3595 1
= 3603 3604
= 1 3100
refl 113
law 3607
subst 3606 113 17 702 3608
subst 1100 17 113 3609 1108
= 3603 1
* 112 213
+ 3584 3612
+ 862 3613
+ 64 3614
* 3594 113
* 3595 3100
= 1 3617
= 3617 1
+ 5 213
* 3620 2479
+ 17 350
+ 5 127
* 3622 3623
= 3624 1
+ 64 3584
+ 862 3612
+ 3626 3627
* 5 17
+ 3629 3590
* 127 350
+ 351 3631
+ 3630 3632
= 3633 1
+ 3584 3627
+ 64 3635
+ 3590 3632
+ 3629 3637
+ 3629 1
= 3638 3639
+ 351 1
+ 3590 3641
+ 3590 1
+ 351 3643
= 3642 3644
+ 3612 8
+ 3612 1
+ 5 3647
= 3646 3648
all 3649
spec 34 3584 702
spec 3650 862 3651
spec 3645 3612 3652
refl 3636
law 3654
subst 3640 3635 3614 3653 3655
+ 3630 1
+ 3629 3643
= 3657 3658
* 17 112
+ 3660 5
+ 3661 1
+ 3660 8
= 3662 3663
all 3664
spec 23 64 702
spec 3665 3584 3666
spec 3659 3627 3667
subst 3634 3636 3615 3656 3668
* 5 2479
* 213 2479
+ 3670 3671
* 17 3623
* 350 3623
+ 3673 3674
= 3675 1
+ 3626 3671
+ 3630 3674
= 3678 3657
= 3674 1
* 213 1
+ 3681 3572
* 350 5
+ 3683 3578
= 3684 1
+ 862 3572
+ 351 3578
= 3687 3641
* 350 1
= 3689 916
spec 66 213 702
spec 3690 112 3691
refl 3686
law 3693
subst 3688 3572 3612 3692 3694
+ 1 3578
= 3684 3696
spec 3690 1 3691
refl 3682
law 3699
subst 3697 3681 862 3698 3700
subst 3685 3686 3627 3695 3701
* 350 8
+ 3683 3689
= 3703 3704
* 437 8
* 437 5
* 437 1
+ 3707 3708
= 3706 3709
all 3710
spec 74 213 702
spec 3711 1 3712
spec 3705 112 3713
subst 3680 3682 3627 3702 3714
refl 3677
law 3716
subst 3679 3671 3627 3715 3717
+ 1 3674
= 3675 3719
= 3673 1
+ 59 3584
+ 69 3590
+ 1 3590
= 3723 3724
* 1 17
= 70 3726
spec 66 5 702
spec 3727 1 3728
refl 3722
law 3730
subst 3725 59 64 3729 3731
* 112 8
* 112 1
+ 148 3734
= 3733 3735
all 3736
spec 74 5 702
spec 3737 1 3738
spec 72 112 3739
subst 3721 3722 3626 3732 3740
refl 3672
law 3742
subst 3720 3670 3626 3741 3743
subst 3676 3677 3628 3718 3744
* 3622 1
+ 70 3689
= 3746 3747
* 135 1
+ 3734 59
= 3749 3750
all 3751
spec 80 5 702
spec 3752 213 3753
spec 3748 2479 3754
subst 3625 3672 3628 3745 3755
subst 3625 3628 3615 3669 3756
* 3620 113
* 3622 3100
= 3759 3746
refl 3758
law 3761
subst 3760 113 2479 3105 3762
* 1 3100
= 3617 3764
+ 350 1
+ 1 350
= 3766 3767
spec 15 213 702
spec 3768 5 3769
refl 3616
law 3771
subst 3765 3594 3620 3770 3772
subst 3619 3758 3621 3763 3773
subst 3619 3621 3615 3757 3774
subst 3618 3616 3615 3775 3772
+ 862 3584
+ 64 3777
+ 3612 3778
+ 351 3590
+ 3629 3780
+ 3631 3781
= 3782 1
+ 3612 3777
+ 64 3784
+ 3631 3780
+ 3629 3786
= 3787 3639
= 3786 1
+ 3612 3584
+ 862 3790
+ 3631 3590
+ 351 3792
= 3793 3641
+ 3631 1
+ 1 3631
= 3795 3796
spec 15 3612 702
spec 3797 3584 3798
refl 3791
law 3800
subst 3794 3790 3613 3799 3801
+ 3631 3641
+ 351 3795
= 3803 3804
* 213 437
+ 3806 8
+ 3806 1
+ 5 3808
= 3807 3809
all 3810
spec 34 3612 702
spec 3811 862 3812
spec 3805 3584 3813
subst 3789 3791 3614 3802 3814
refl 3785
law 3816
subst 3788 3784 3614 3815 3817
+ 3631 3639
+ 3629 3795
= 3819 3820
spec 3811 64 3812
spec 3821 3777 3822
subst 3783 3785 3615 3818 3823
* 3594 1
+ 3584 3825
+ 3612 3826
+ 3631 3602
= 3828 3795
= 3602 1
+ 64 862
+ 3584 3831
+ 3629 351
+ 3590 3833
= 3834 1
+ 3584 862
+ 64 3836
+ 3590 351
+ 3629 3838
= 3839 3639
= 3643 3724
spec 15 3584 702
spec 3841 862 3842
refl 3837
law 3844
subst 3840 3836 3777 3843 3845
+ 3590 3639
= 3847 3658
spec 3650 64 3651
spec 3848 862 3849
subst 3835 3837 3778 3846 3850
= 3602 3643
= 3601 1
* 3620 1
* 3622 5
= 3855 1
+ 59 3681
+ 69 3683
= 3858 1
+ 64 3681
+ 3629 3683
= 3861 3639
refl 3860
law 3863
subst 3862 3681 862 3698 3864
+ 1 3683
= 3858 3866
refl 3857
law 3868
subst 3867 59 64 3729 3869
subst 3859 3860 3831 3865 3870
spec 3748 1 3754
subst 3856 3857 3831 3871 3872
= 3601 64
refl 3825
law 3875
subst 3874 3594 3620 3770 3876
subst 3853 3854 3831 3873 3877
refl 3826
law 3879
subst 3852 3825 3831 3878 3880
subst 3830 3832 3778 3851 3881
refl 3827
law 3883
subst 3829 3826 3778 3882 3884
+ 1 3602
= 3603 3886
+ 3572 3826
refl 3888
law 3889
subst 3887 3572 3612 3692 3890
subst 3611 3827 3779 3885 3891
subst 3611 3779 3615 3824 3892
subst 3611 3615 3616 3776 3893
subst 3605 113 17 3610 3894
subst 3593 3594 127 3600 3895
mp 3588 3589 3896
intro 3897
mp 3583 702 3898
intro 3899
gen 3900
mp 116 702 3901
intro 3902
dne 3903
mp 3577 702 3904
intro 3905
gen 3906
mp 131 702 3907
intro 3908
dne 3909
intro 3910
intro 3911
gen 3912
gen 3913
gen 3914
gen 3915
mp 158 3571 3916
intro 3917
+ 213 112
+ 3919 1
= 3920 133
imp 3921 89
all 3922
imp 3923 89
+ 350 127
+ 3925 1
= 3926 3919
imp 3927 89
all 3928
imp 3929 89
+ 3919 8
= 3931 133
spec 3928 8 702
+ 3925 18
= 3934 2479
+ 3595 1
= 3934 3936
= 3934 1
+ 112 213
+ 5 3939
+ 1 3940
+ 3594 113
+ 3595 3100
= 1 3943
= 3943 1
+ 3620 2479
+ 3622 3623
= 3947 1
+ 1 3939
+ 5 3949
spec 3434 1 3435
spec 32 3939 3951
+ 213 2479
+ 5 3953
+ 350 3623
+ 17 3955
= 3956 25
= 3955 1
+ 1 3919
+ 5 3925
= 3960 8
spec 3768 112 3769
refl 3959
law 3963
subst 3961 3919 3939 3962 3964
+ 350 8
+ 5 3766
= 3966 3967
+ 437 8
+ 5 1496
= 3969 3970
all 3971
spec 34 213 702
spec 3972 1 3973
spec 3968 112 3974
subst 3958 3959 3949 3965 3975
refl 3954
law 3977
subst 3957 3953 3949 3976 3978
+ 3622 1
+ 17 3766
= 3980 3981
+ 135 1
= 3983 3431
all 3984
spec 23 5 702
spec 3985 213 3986
spec 3982 2479 3987
subst 3948 3954 3950 3979 3988
subst 3948 3950 3941 3952 3989
+ 3620 113
+ 3622 3100
= 3992 3980
refl 3991
law 3994
subst 3993 113 2479 3105 3995
+ 1 3100
= 3943 3997
refl 3942
law 3999
subst 3998 3594 3620 3770 4000
subst 3945 3991 3946 3996 4001
subst 3945 3946 3941 3990 4002
subst 3944 3942 3941 4003 4000
+ 3939 13
+ 127 350
+ 5 17
+ 4006 4007
= 4008 1
+ 1 3620
+ 112 4010
+ 5 3622
+ 127 4012
= 4013 1
+ 112 3620
+ 1 4015
+ 127 3622
+ 5 4017
= 4018 8
+ 127 25
+ 17 128
= 4020 4021
spec 3116 5 3117
spec 4022 213 4023
refl 4016
law 4025
subst 4019 4015 3940 4024 4026
+ 127 8
+ 5 128
= 4028 4029
spec 3116 1 3117
spec 4030 3620 4031
subst 4014 4016 3941 4027 4032
+ 213 13
+ 112 4034
+ 350 4007
+ 127 4036
= 4037 128
= 4036 1
+ 1 3594
+ 5 3595
= 4041 8
refl 4040
law 4043
subst 4042 3594 3620 3770 4044
spec 3968 5 3974
subst 4039 4040 4010 4045 4046
refl 4035
law 4048
subst 4038 4034 4010 4047 4049
+ 4006 1
+ 127 3766
= 4051 4052
+ 3594 1
= 4054 3112
all 4055
spec 23 112 702
spec 4056 213 4057
spec 4053 13 4058
subst 4009 4035 4011 4050 4059
subst 4009 4011 3941 4033 4060
+ 3939 8
+ 4006 18
= 4063 4051
refl 4062
law 4065
subst 4064 8 13 3394 4066
+ 1 18
= 3934 4068
refl 3931
law 4070
subst 4069 3919 3939 3962 4071
subst 3938 4062 4005 4067 4072
subst 3938 4005 3941 4061 4073
subst 3938 3941 3942 4004 4074
subst 3937 113 17 3610 4075
subst 3935 3594 127 3600 4076
mp 3932 3933 4077
intro 4078
mp 3930 702 4079
intro 4080
gen 4081
mp 116 702 4082
intro 4083
dne 4084
mp 3924 702 4085
intro 4086
gen 4087
mp 131 702 4088
intro 4089
dne 4090
intro 4091
intro 4092
gen 4093
gen 4094
gen 4095
gen 4096
mp 145 3918 4097
intro 4098
= 128 17
imp 4100 89
all 4101
imp 4102 89
= 3113 112
imp 4104 89
all 4105
imp 4106 89
= 4028 17
spec 4105 8 702
+ 213 18
= 4110 1
= 4110 13
= 1 127
+ 213 17
= 1 4114
refl 3100
law 4116
subst 4115 3100 112 702 4117
refl 112
law 4119
subst 4113 112 3100 4118 4120
+ 1 3623
+ 3100 1
+ 4114 5
= 1 4124
= 4124 1
+ 3623 1
+ 17 213
+ 4128 5
= 4129 1
+ 5 2478
spec 32 127 3951
+ 17 3594
= 4133 25
= 3113 2483
spec 15 127 702
spec 4135 1 4136
refl 4029
law 4138
subst 4134 128 2478 4137 4139
+ 4128 1
+ 17 3113
= 4141 4142
spec 3985 127 3986
spec 4143 1 4144
subst 4130 4029 4131 4140 4145
subst 4130 4131 4122 4132 4146
= 4124 13
spec 4135 5 4136
refl 4123
law 4150
subst 4148 3100 3623 4149 4151
subst 4126 4127 4122 4147 4152
subst 4125 4123 4122 4153 4151
+ 127 13
+ 213 4007
= 4156 1
+ 5 4114
= 4158 8
refl 3997
law 4160
subst 4159 3100 3623 4149 4161
all 3968
spec 34 127 702
spec 4163 1 4164
spec 3115 5 4165
subst 4157 3997 4122 4162 4166
= 4110 3113
refl 4028
law 4169
subst 4168 8 13 3394 4170
subst 4111 4155 4122 4167 4171
subst 4111 4122 4123 4154 4172
subst 4112 3100 112 4121 4173
subst 4111 113 17 3610 4174
mp 4108 4109 4175
intro 4176
mp 4107 702 4177
intro 4178
gen 4179
mp 116 702 4180
intro 4181
dne 4182
mp 4103 702 4183
intro 4184
gen 4185
mp 116 702 4186
intro 4187
dne 4188
intro 4189
intro 4190
gen 4191
gen 4192
gen 4193
mp 126 4099 4194
intro 4195
= 3131 1
spec 106 0 702
= 3210 1
subst 4199 5 1 702 3380
mp 4197 4198 4200
intro 4201
intro 4202
gen 4203
gen 4204
mp 111 4196 4205
intro 4206
= 3123 176
spec 100 51 702
= 1 6
subst 4210 176 403 3145 3349
subst 3128 403 176 4211 3125
mp 4208 4209 4212
intro 4213
gen 4214
mp 103 4207 4215
intro 4216
spec 95 1 702
spec 3 1 702
mp 3 4218 4219
intro 4220
gen 4221
mp 98 4217 4222
intro 4223
= 3129 1
spec 90 0 702
mp 4225 4226 3135
intro 4227
gen 4228
mp 93 4224 4229
intro 4230
* 69 176
* 5 176
* 17 4233
= 4232 4234
imp 84 4235
all 4236
* 59 0
* 1 0
* 5 4239
= 4238 4240
ind 84
* 69 0
= 4243 1
= 0 1
* 5 0
* 17 0
= 4247 70
= 1 4246
mul0 1
law 4250
refl 4239
law 4252
subst 4249 4239 0 4251 4253
refl 4246
law 4255
subst 4248 0 4239 4254 4256
= 1 4247
mul0 5
law 4259
subst 4258 4246 0 4260 4256
subst 4245 4246 4240 4257 4261
mul0 59
law 4263
subst 4244 0 4240 4262 4264
mp 4241 4242 4265
* 112 17
* 4267 6
= 4268 1
+ 82 69
* 4267 5
+ 4271 4267
= 4272 1
+ 83 69
* 112 69
+ 4275 4267
= 4276 1
+ 59 5
* 17 4278
+ 69 17
* 112 4280
= 4281 3734
* 17 6
= 1 4283
mulS 5 1
law 4285
refl 4233
law 4287
subst 4284 4233 4278 4286 4288
refl 4279
law 4290
subst 4282 4278 4233 4289 4291
= 1 4281
+ 69 1
* 112 4294
+ 4275 3734
= 4295 4296
* 127 8
* 127 5
+ 4299 3585
= 4298 4300
all 4301
spec 74 17 702
spec 4302 59 4303
spec 4297 5 4304
subst 4293 4279 4274 4305 4291
subst 4277 4279 4234 4292 4306
+ 1 4267
= 4272 4308
refl 4270
law 4310
subst 4309 82 83 702 4311
subst 4273 4274 4234 4307 4312
mulS 69 1
law 4314
subst 4269 4270 4234 4313 4315
intro 4316
gen 4317
mp 4237 4266 4318
gen 4319
gen 4320
mp 87 4231 4321
intro 4322
+ 112 17
* 4324 5
= 4325 1
* 1 18
* 5 4324
= 4328 1
+ 3726 64
+ 3584 3629
= 4331 1
+ 70 64
+ 148 3629
+ 148 1
= 4334 4335
spec 66 1 702
spec 65 5 4337
refl 4333
law 4339
subst 4336 64 59 4338 4340
+ 1 3629
= 4331 4342
spec 65 17 4337
refl 4330
law 4345
subst 4343 3726 70 4344 4346
subst 4332 4333 77 4341 4347
* 5 113
+ 3584 59
= 4349 4350
spec 74 1 702
spec 73 17 4352
spec 4351 5 4353
subst 4329 4330 77 4348 4354
* 4324 1
* 1 4324
= 4356 4357
spec 66 18 702
spec 4358 1 4359
subst 4326 4327 77 4355 4360
gen 4361
gen 4362
gen 4363
mp 81 4323 4364
intro 4365
* 17 3360
* 17 176
+ 69 4368
= 4367 4369
imp 72 4370
all 4371
* 5 3129
+ 59 4246
= 4373 4374
ind 72
* 17 3131
= 4377 1
= 69 1
+ 59 0
+ 69 0
= 4381 4294
refl 4380
law 4383
subst 4382 0 4246 4261 4384
= 1 4381
add0 59
law 4387
subst 4386 4380 59 4388 4384
subst 4379 4380 4374 4385 4389
= 4377 70
refl 4373
law 4392
subst 4391 3129 1 3135 4393
subst 4378 59 4374 4390 4394
mp 4375 4376 4395
* 112 3374
= 4397 1
* 17 9
s 18
* 112 4400
= 4401 1
+ 68 17
* 112 18
+ 4404 112
= 4405 1
+ 71 17
+ 4267 148
+ 4408 112
= 4409 1
+ 70 17
+ 69 4411
+ 148 112
+ 4267 4413
+ 4267 1
= 4414 4415
* 112 6
= 1 4417
mulS 17 1
law 4419
refl 4368
law 4421
subst 4418 4368 4411 4420 4422
refl 4412
law 4424
subst 4416 4411 4368 4423 4425
+ 4408 1
+ 4267 4335
= 4427 4428
* 127 112
+ 4430 5
+ 4431 1
+ 4430 8
= 4432 4433
all 4434
spec 23 69 702
spec 4435 70 4436
spec 4429 17 4437
subst 4410 4412 4369 4426 4438
= 4405 2479
refl 4403
law 4441
subst 4440 68 71 702 4442
subst 4406 4407 4369 4439 4443
mulS 17 8
law 4445
subst 4402 4403 4369 4444 4446
= 4397 3734
addS 5 1
law 4449
refl 4367
law 4451
subst 4448 3360 9 4450 4452
subst 4398 4399 4369 4447 4453
intro 4454
gen 4455
mp 4372 4396 4456
gen 4457
gen 4458
mp 75 4366 4459
intro 4460
= 4233 1798
imp 65 4462
all 4463
= 4239 48
ind 65
= 4246 1
* 0 5
= 1 4468
spec 49 1 702
refl 48
law 4471
subst 4469 48 0 4470 4472
subst 4467 0 48 4473 4251
mp 4465 4466 4474
= 4283 1
= 4280 1
+ 64 5
* 6 17
= 1 4479
spec 62 1 702
spec 61 5 4481
refl 1798
law 4483
subst 4480 1798 4478 4482 4484
= 4280 42
refl 4278
law 4487
subst 4486 59 64 702 4488
subst 4477 4478 1798 4485 4489
subst 4476 4278 1798 4490 4286
intro 4491
gen 4492
mp 4464 4475 4493
gen 4494
mp 67 4461 4495
intro 4496
* 6 176
+ 4233 176
= 4498 4499
imp 61 4500
all 4501
+ 4239 0
= 1958 4503
ind 61
= 1962 1
+ 4246 0
= 1 4507
add0 4239
law 4509
refl 4503
law 4511
subst 4508 4503 4239 4510 4512
subst 4245 4239 4503 4513 4254
subst 4506 0 4503 4514 1966
mp 4504 4505 4515
* 159 6
= 4517 1
* 159 5
+ 4519 159
= 4520 1
+ 60 6
+ 69 5
+ 4523 159
= 4524 1
+ 60 5
s 4526
+ 4523 17
s 4528
= 4529 1
+ 4278 1
s 4531
+ 4280 5
s 4533
= 4534 1
+ 4278 176
+ 4280 6
= 4537 3362
refl 4536
law 4539
subst 4538 4278 4233 4289 4540
= 1 4537
addS 4278 1
law 4543
subst 4542 4536 4532 4544 4540
subst 4535 4536 4499 4541 4545
= 4529 176
+ 4523 1
+ 4294 5
= 4548 4549
+ 4267 5
+ 4551 1
+ 4415 5
= 4552 4553
all 4554
spec 29 59 702
spec 4555 1 4556
spec 4550 5 4557
refl 4527
law 4559
subst 4547 4526 4531 4558 4560
subst 4530 4532 4499 4546 4561
addS 60 5
law 4563
subst 4525 4527 4499 4562 4564
= 4520 3366
subst 4566 58 60 702 2109
subst 4521 4522 4499 4565 4567
mulS 6 1
law 4569
subst 4518 2107 4499 4568 4570
intro 4571
gen 4572
mp 4502 4516 4573
gen 4574
mp 63 4497 4575
intro 4576
* 51 176
= 4578 176
imp 56 4579
all 4580
* 51 0
= 4582 0
ind 56
mul0 51
law 4585
mp 4583 4584 4586
* 51 6
= 4588 1
+ 55 51
+ 331 51
= 4591 1
+ 55 0
s 4593
+ 331 0
s 4595
= 4596 1
s 55
= 332 176
refl 4598
law 4600
subst 4599 55 1 702 4601
= 4596 176
add0 55
law 4604
refl 4594
law 4606
subst 4603 4593 55 4605 4607
subst 4597 4598 176 4602 4608
addS 55 0
law 4610
subst 4592 4594 176 4609 4611
mulS 51 1
law 4613
subst 4589 4590 176 4612 4614
intro 4615
gen 4616
mp 4581 4587 4617
mp 57 4577 4618
intro 4619
* 5 51
= 4621 1
+ 4239 1
+ 4246 5
= 4624 1
= 4624 13
refl 4623
law 4627
subst 4626 4239 0 4251 4628
subst 4625 2 1 4219 4629
mulS 1 0
law 4631
subst 4622 4623 1 4630 4632
gen 4633
mp 54 4620 4634
intro 4635
* 0 176
= 4637 0
imp 49 4638
all 4639
* 0 0
= 4641 0
ind 49
mul0 0
law 4644
mp 4642 4643 4645
* 0 6
= 4647 1
+ 48 0
+ 4468 0
= 4650 1
add0 48
law 4652
subst 4651 48 0 702 4653
mulS 0 1
law 4655
subst 4648 4649 0 4654 4656
intro 4657
gen 4658
mp 4640 4646 4659
mp 50 4636 4660
intro 4661
= 113 25
imp 4663 1095
= 128 8
= 127 5
imp 4665 4666
all 4667
spec 40 17 702
spec 4668 5 4669
spec 4664 1 4670
= 135 1
= 3477 1
spec 14 5 3124
subst 4673 13 8 4674 702
subst 4672 42 8 4675 3520
mp 36 4671 4676
intro 4677
gen 4678
gen 4679
gen 4680
mp 47 4662 4681
intro 4682
+ 17 176
= 4684 3360
imp 4685 37
imp 38 4686
all 4687
= 3131 3129
imp 4689 104
ind 38
subst 4199 3129 1 3135 702
subst 685 3131 1 4692 3383
intro 4693
mp 4690 4691 4694
= 3472 9
inj 25 8
law 4697
+ 112 6
= 4699 1
subst 4700 3360 9 4450 702
= 1 4699
addS 17 1
law 4703
refl 4684
law 4705
subst 4702 4684 3472 4704 4706
subst 3475 4684 9 4701 4707
mp 4696 4698 4708
mp 36 702 4709
intro 4710
intro 4711
gen 4712
mp 4688 4695 4713
gen 4714
gen 4715
mp 41 4683 4716
intro 4717
+ 112 18
= 4719 1
+ 4324 5
= 4721 1
+ 4007 1
+ 17 112
+ 4724 1
+ 17 113
= 4725 4726
spec 3985 17 3986
spec 4727 1 4728
= 4721 13
spec 3488 5 3489
refl 19
law 4732
subst 4730 18 4007 4731 4733
subst 4722 4723 31 4729 4734
= 1 4721
+ 4324 1
+ 112 25
= 4737 4738
= 4123 4028
all 4740
spec 23 17 702
spec 4741 5 4742
spec 4739 1 4743
subst 4736 19 20 4744 4733
subst 4720 19 31 4735 4745
gen 4746
gen 4747
gen 4748
mp 35 4718 4749
intro 4750
+ 17 13
+ 135 17
= 1 4753
spec 4741 1 4742
spec 3984 5 4755
refl 26
law 4757
subst 4754 26 4752 4756 4758
= 4719 113
refl 20
law 4761
subst 4760 8 13 3394 4762
subst 4720 4752 26 4759 4763
subst 4722 20 26 4764 4744
gen 4765
gen 4766
gen 4767
mp 30 4751 4768
intro 4769
+ 18 176
+ 17 3360
= 4771 4772
imp 21 4773
all 4774
+ 8 0
+ 5 3129
= 4776 4777
ind 21
+ 18 0
= 4780 1
= 18 25
= 1 3131
refl 3129
law 4784
subst 4783 3129 1 3135 4785
refl 8
law 4787
subst 4782 1 3129 4786 4788
add0 8
law 4790
subst 4781 8 4777 4789 4791
mp 4778 4779 4792
+ 4324 6
= 4794 1
s 19
s 4721
= 4797 1
s 20
s 4719
= 4800 1
+ 17 9
+ 112 4400
= 4803 113
= 1 3374
subst 4805 3360 9 4450 3441
refl 4802
law 4807
subst 4804 9 3360 4806 4808
= 1 4803
addS 17 8
law 4811
subst 4810 4802 4799 4812 4808
subst 4801 4802 4772 4809 4813
= 4797 176
refl 4796
law 4816
subst 4815 19 20 702 4817
subst 4798 4799 4772 4814 4818
addS 18 1
law 4820
subst 4795 4796 4772 4819 4821
intro 4822
gen 4823
mp 4775 4793 4824
gen 4825
gen 4826
mp 24 4770 4827
intro 4828
+ 176 5
= 3360 4830
imp 14 4831
all 4832
= 3129 2
ind 14
+ 0 5
= 1 4836
refl 2
law 4838
subst 4837 2 1 4219 4839
subst 4197 1 2 4840 3135
mp 4834 4835 4841
= 4400 1
s 13
+ 6 17
= 1 4845
spec 11 1 702
spec 10 5 4847
refl 4830
law 4849
subst 4846 4830 4844 4848 4850
= 4400 176
refl 9
law 4853
subst 4852 8 13 702 4854
subst 4843 4844 4830 4851 4855
subst 3375 9 4830 4856 4450
intro 4857
gen 4858
mp 4833 4842 4859
gen 4860
mp 16 4829 4861
intro 4862
+ 6 176
s 3360
= 4864 4865
imp 10 4866
all 4867
+ 176 0
= 4869 3130
ind 10
+ 6 0
= 4872 1
subst 3324 1 3129 4786 3349
add0 176
law 4875
subst 4873 176 3130 4874 4876
mp 4870 4871 4877
+ 159 6
= 4879 1
s 7
s 3376
= 4882 1
s 9
s 4400
= 4885 176
refl 4884
law 4887
subst 4886 9 3360 4806 4888
= 4882 176
refl 4881
law 4891
subst 4890 7 9 702 4892
subst 4883 4884 4865 4889 4893
addS 6 1
law 4895
subst 4880 4881 4865 4894 4896
intro 4897
gen 4898
mp 4868 4878 4899
gen 4900
mp 12 4863 4901
intro 4902
+ 0 176
= 4904 176
imp 3 4905
all 4906
+ 0 0
= 4908 0
ind 3
add0 0
law 4911
mp 4909 4910 4912
+ 0 6
= 4914 1
s 2
s 4836
= 4917 176
refl 4916
law 4919
subst 4918 2 1 702 4920
addS 0 1
law 4922
subst 4915 4916 176 4921 4923
intro 4924
gen 4925
mp 4907 4913 4926
mp 4 4903 4927"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n2 = n3))))))) :=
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
