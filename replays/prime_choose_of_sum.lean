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
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n6
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
v n4
s 27
+ 28 3
= 29 5
imp 30 7
all 31
imp 32 7
v n3
s 34
+ 35 3
= 36 5
imp 37 7
all 38
imp 39 7
+ 5 3
v n2
= 41 42
imp 43 7
all 44
imp 45 7
+ 34 42
= 47 11
s 42
+ 49 3
= 50 27
imp 51 7
all 52
imp 53 7
= 3 0
imp 54 55
+ 27 3
= 57 42
imp 58 7
all 59
imp 60 7
v n7
+ 62 34
= 63 5
* 1 11
s 65
= 4 66
imp 67 7
all 68
imp 69 7
* 3 66
+ 71 1
= 42 72
imp 73 7
all 74
imp 75 7
imp 76 7
imp 70 77
imp 78 7
v n10
= 50 80
imp 81 7
all 82
imp 83 7
s 11
+ 85 3
* 49 34
s 87
= 86 88
imp 89 7
all 90
imp 91 7
* 3 88
+ 93 11
= 27 94
imp 95 7
all 96
imp 97 7
imp 98 7
imp 92 99
imp 100 7
* 49 11
s 102
+ 103 3
s 49
* 105 34
s 106
= 104 107
imp 108 7
all 109
imp 110 7
* 3 107
+ 112 102
= 27 113
imp 114 7
all 115
imp 116 7
imp 117 7
imp 111 118
imp 119 7
imp 101 120
imp 84 121
all 122
all 123
s 5
+ 125 3
v n8
s 127
* 128 11
s 129
= 126 130
imp 131 7
all 132
imp 133 7
* 3 130
+ 135 5
= 42 136
imp 137 7
all 138
imp 139 7
imp 140 7
imp 134 141
imp 142 7
imp 143 7
imp 124 144
imp 145 7
imp 146 7
imp 79 147
imp 148 7
imp 149 7
all 150
imp 151 7
imp 152 7
all 153
imp 154 7
v n12
= 50 156
imp 157 7
all 158
imp 159 7
imp 160 121
all 161
all 162
s 80
* 164 11
s 165
= 29 166
imp 167 7
all 168
imp 169 7
* 3 166
+ 171 27
= 42 172
imp 173 7
all 174
imp 175 7
imp 176 7
imp 170 177
imp 178 7
imp 179 7
imp 163 180
imp 181 7
imp 182 7
imp 79 183
imp 184 7
imp 185 7
all 186
imp 187 7
imp 188 7
all 189
imp 190 7
= 50 127
imp 192 7
all 193
imp 194 7
imp 195 121
all 196
all 197
s 13
* 199 11
s 200
= 36 201
imp 202 7
all 203
imp 204 7
* 3 201
+ 206 34
= 42 207
imp 208 7
all 209
imp 210 7
imp 211 7
imp 205 212
imp 213 7
imp 214 7
imp 198 215
imp 216 7
imp 217 7
imp 79 218
imp 219 7
imp 220 7
all 221
imp 222 7
imp 223 7
all 224
imp 225 7
* 12 27
= 227 42
imp 228 7
imp 226 229
imp 230 7
imp 231 7
imp 191 232
imp 233 7
imp 234 7
imp 155 235
imp 236 7
imp 237 7
imp 64 238
imp 239 7
imp 240 7
all 241
imp 242 7
imp 243 7
all 244
imp 245 7
imp 246 7
all 247
imp 248 7
imp 249 7
all 250
imp 251 7
imp 61 252
imp 253 7
imp 56 254
imp 255 7
* 5 3
= 257 11
imp 258 7
all 259
imp 260 7
imp 256 261
imp 48 262
imp 46 263
imp 40 264
imp 33 265
imp 26 266
all 267
all 268
all 269
all 270
all 271"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
s 51
+ 246 1
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
* 183 5
s 282
+ 283 1
s 183
* 285 127
s 286
= 284 287
imp 288 89
all 289
imp 290 89
* 1 287
+ 292 282
= 142 293
imp 294 89
all 295
imp 296 89
imp 297 89
imp 291 298
imp 299 89
imp 281 300
imp 266 301
all 302
all 303
imp 262 89
imp 304 305
imp 306 89
imp 307 89
imp 262 308
imp 309 89
imp 310 89
all 311
imp 312 89
imp 313 89
all 314
imp 315 89
+ 51 1
= 317 6
imp 318 89
all 319
imp 320 89
all 321
= 317 17
imp 323 89
all 324
imp 325 89
= 317 5
imp 327 89
all 328
imp 329 89
= 317 69
imp 331 89
all 332
imp 333 89
imp 330 334
imp 326 335
all 336
all 337
* 127 1
= 339 17
imp 340 89
all 341
imp 342 89
= 339 69
imp 344 89
all 345
imp 346 89
imp 343 347
all 348
all 349
all 350
imp 188 123
all 352
all 353
= 25 69
imp 355 89
all 356
imp 357 89
imp 330 358
all 359
all 360
= 8 127
imp 362 89
all 363
imp 364 89
= 59 17
imp 366 89
all 367
imp 368 89
imp 365 369
imp 330 370
all 371
imp 136 89
imp 372 373
imp 374 89
imp 375 89
imp 330 376
imp 377 89
imp 378 89
all 379
imp 380 89
all 381
all 382
s 127
= 7 384
imp 385 89
all 386
imp 387 89
* 384 1
+ 389 5
= 390 17
imp 391 89
all 392
imp 393 89
imp 394 89
imp 388 395
imp 396 89
imp 397 89
all 398
imp 399 89
all 400
all 401
* 268 1
+ 403 5
= 404 142
imp 405 89
all 406
imp 407 89
imp 408 89
imp 272 409
imp 410 89
imp 411 281
all 412
all 413
all 414
all 415
imp 281 89
all 417
imp 418 89
all 419
all 420
all 421
imp 330 212
all 423
* 5 5
* 5 425
s 426
= 58 427
imp 428 89
all 429
imp 430 89
imp 330 431
all 432
* 127 17
* 434 59
* 163 70
= 435 436
all 437
all 438
all 439
all 440
= 317 142
imp 442 89
all 443
imp 444 89
= 8 142
imp 446 89
all 447
imp 448 89
v n5
= 59 450
imp 451 89
all 452
imp 453 89
imp 449 454
imp 330 455
all 456
= 25 127
imp 458 89
all 459
imp 460 89
= 7 17
imp 462 89
all 463
imp 464 89
* 183 450
s 466
* 467 5
* 384 450
s 469
* 470 1
s 471
= 468 472
imp 473 89
all 474
imp 475 89
imp 476 89
all 477
imp 478 89
imp 465 479
imp 461 480
imp 457 481
imp 445 482
all 483
all 484
all 485
all 486
s 70
* 5 488
+ 489 1
* 17 490
s 491
s 69
* 493 488
= 492 494
all 495
all 496
all 497
= 59 127
imp 499 89
all 500
imp 501 89
imp 219 502
imp 330 503
all 504
= 7 127
imp 506 89
all 507
imp 508 89
* 6 142
s 510
* 511 1
* 384 142
s 513
* 514 17
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 509 520
all 521
imp 522 89
all 523
imp 524 89
imp 505 525
imp 326 526
all 527
all 528
s 389
+ 434 5
* 530 531
+ 17 532
* 1 531
+ 534 17
* 535 384
+ 536 5
= 533 537
all 538
all 539
all 540
all 541
= 184 514
imp 543 89
all 544
imp 545 89
* 1 514
+ 547 17
= 450 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
* 514 1
= 556 5
imp 557 89
all 558
imp 559 89
+ 450 5
= 561 548
imp 562 89
all 563
imp 564 89
imp 565 89
imp 546 566
imp 567 89
imp 560 568
imp 555 569
all 570
all 571
all 572
all 573
all 574
= 317 127
imp 576 89
all 577
imp 578 89
= 59 142
imp 580 89
all 581
imp 582 89
imp 365 583
imp 330 584
all 585
= 5 548
imp 587 89
all 588
imp 589 89
imp 590 89
imp 546 591
imp 592 89
= 184 450
imp 594 89
all 595
imp 596 89
v n6
* 183 598
s 599
= 7 600
imp 601 89
all 602
imp 603 89
v n7
* 1 600
+ 606 5
= 605 607
imp 608 89
all 609
imp 610 89
imp 611 89
imp 604 612
imp 613 89
= 127 607
imp 615 89
all 616
imp 617 89
imp 618 89
imp 604 619
imp 620 89
imp 614 621
imp 597 622
all 623
all 624
imp 625 89
imp 593 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 365 631
imp 586 632
imp 579 633
all 634
all 635
all 636
all 637
imp 281 449
all 639
all 640
all 641
all 642
imp 215 465
all 644
all 645
s 142
+ 647 1
s 450
= 648 649
imp 650 89
all 651
imp 652 89
* 647 5
+ 654 127
= 655 450
* 647 1
+ 657 17
= 658 450
imp 659 219
imp 656 660
imp 653 661
all 662
all 663
all 664
all 665
all 666
all 667
= 184 384
imp 669 89
all 670
imp 671 89
+ 389 17
= 673 142
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
= 390 142
imp 681 89
all 682
imp 683 89
imp 684 89
imp 388 685
imp 686 89
imp 687 119
imp 680 688
all 689
all 690
all 691
all 692
imp 281 411
all 694
all 695
all 696
all 697
= 7 514
imp 699 89
all 700
imp 701 89
+ 547 5
= 450 703
imp 704 89
all 705
imp 706 89
imp 707 89
imp 702 708
imp 709 89
imp 710 119
imp 555 711
all 712
all 713
all 714
all 715
all 716
= 143 5
imp 718 89
all 719
imp 720 89
* 183 142
s 722
= 7 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 5
= 127 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
imp 614 736
imp 597 737
all 738
all 739
imp 740 89
all 741
imp 742 89
imp 721 743
imp 372 744
imp 330 745
all 746
all 747
all 748
all 749
+ 384 1
s 654
= 751 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 127
= 17 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
= 184 598
imp 766 89
all 767
imp 768 89
* 183 605
s 770
= 7 771
imp 772 89
all 773
imp 774 89
v n8
* 1 771
+ 777 5
= 776 778
imp 779 89
all 780
imp 781 89
imp 782 89
imp 775 783
imp 784 89
imp 785 281
imp 769 786
all 787
all 788
imp 789 89
imp 765 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
all 798
all 799
all 800
all 801
* 183 776
s 803
= 7 804
imp 805 89
all 806
imp 807 89
v n9
* 1 804
+ 810 5
= 809 811
imp 812 89
all 813
imp 814 89
imp 815 89
imp 808 816
imp 817 89
imp 818 614
imp 597 819
all 820
all 821
= 184 127
imp 823 89
all 824
imp 825 89
= 450 729
imp 827 89
all 828
imp 829 89
imp 830 89
imp 727 831
imp 832 89
imp 833 614
imp 826 834
imp 822 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
imp 769 301
all 844
all 845
imp 765 89
imp 846 847
imp 848 89
imp 849 89
imp 262 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
s 598
= 184 859
imp 860 89
all 861
imp 862 89
imp 863 301
all 864
all 865
* 647 127
s 867
+ 868 1
s 647
* 870 5
s 871
= 869 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 867
= 17 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
imp 885 89
imp 866 886
imp 887 89
imp 888 89
imp 262 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 858 897
all 898
all 899
imp 858 89
all 901
imp 902 89
all 903
imp 231 89
all 905
imp 906 89
imp 907 206
all 908
imp 369 369
imp 102 910
all 911
imp 912 89
imp 92 913
imp 914 89
imp 915 89
imp 102 916
imp 917 89
all 918
+ 69 1
= 920 127
imp 921 89
imp 509 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 330 930
all 931
all 932
= 17 0
= 1 127
imp 934 935
+ 339 5
= 937 142
imp 938 89
all 939
imp 940 89
imp 941 89
imp 509 942
imp 943 89
imp 579 944
imp 945 89
imp 936 946
imp 947 89
imp 924 948
all 949
all 950
all 951
all 952
= 5 0
= 1 17
imp 954 955
+ 70 5
= 957 127
imp 958 89
all 959
imp 960 89
imp 961 89
imp 465 962
imp 963 89
imp 326 964
imp 965 89
imp 956 966
imp 967 89
imp 968 89
all 969
imp 970 89
all 971
all 972
imp 502 369
imp 583 974
all 975
imp 976 89
imp 369 977
imp 978 89
imp 979 89
imp 502 980
imp 981 89
imp 583 369
imp 502 983
all 984
imp 985 89
imp 502 986
imp 987 89
imp 988 89
imp 369 989
imp 990 89
imp 982 991
all 992
all 993
all 994
= 339 18
imp 996 89
all 997
imp 998 89
= 339 5
imp 1000 89
all 1001
imp 1002 89
imp 999 1003
imp 343 1004
all 1005
all 1006
all 1007
imp 999 343
imp 1003 1009
all 1010
all 1011
all 1012
+ 17 163
+ 0 339
= 1014 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
= 70 5
imp 1023 89
all 1024
imp 1025 89
imp 1022 1026
all 1027
all 1028
* 450 5
+ 142 1030
* 450 1
+ 127 1032
= 1031 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
+ 127 1030
+ 17 1032
= 1041 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
= 1031 1042
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1049 1056
imp 1040 1057
all 1058
all 1059
all 1060
all 1061
* 142 5
+ 127 1063
* 142 1
+ 17 1065
= 1064 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
+ 17 1063
+ 127 1065
= 1074 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1073 1082
all 1083
all 1084
all 1085
= 1065 127
imp 1087 89
all 1088
imp 1089 89
imp 1073 1049
imp 1090 1091
all 1092
all 1093
all 1094
all 1095
imp 1026 1022
all 1097
all 1098
imp 454 369
imp 583 1100
all 1101
imp 1102 89
imp 583 1103
imp 1104 89
imp 1105 89
imp 502 1106
imp 1107 89
imp 502 1100
all 1109
imp 1110 89
imp 583 1111
imp 1112 89
imp 1113 89
imp 369 1114
imp 1115 89
imp 1108 1116
imp 1040 1117
all 1118
all 1119
all 1120
all 1121
imp 934 954
= 7 142
imp 1124 89
all 1125
imp 1126 89
+ 434 1
= 1128 142
imp 1129 89
imp 1127 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 579 1135
imp 1136 89
imp 1123 1137
imp 1138 89
imp 924 1139
all 1140
all 1141
all 1142
all 1143
imp 954 206
imp 326 927
imp 1146 89
imp 1145 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
all 1152
all 1153
= 751 450
imp 1155 89
all 1156
imp 1157 89
* 142 127
+ 1159 17
= 1160 450
imp 1161 89
imp 1158 1162
imp 1163 89
= 7 450
imp 1165 89
all 1166
imp 1167 89
+ 1063 1
= 1169 450
imp 1170 89
imp 1168 1171
imp 1172 89
= 127 5
= 17 1
imp 1175 89
imp 1174 1176
imp 1177 89
imp 1173 1178
imp 1164 1179
all 1180
all 1181
all 1182
all 1183
all 1184
all 1185
imp 948 924
imp 1139 1187
imp 579 1188
all 1189
all 1190
all 1191
all 1192
imp 948 921
imp 1139 1194
all 1195
all 1196
all 1197
all 1198
+ 142 339
= 1014 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 968 1207
all 1208
all 1209
all 1210
= 127 0
= 5 17
imp 1212 1213
= 184 142
imp 1215 89
all 1216
imp 1217 89
+ 1065 17
= 1219 127
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1218 1224
imp 1225 89
imp 445 1226
imp 1227 89
imp 1214 1228
imp 1229 89
imp 454 983
all 1231
imp 1232 89
imp 502 1233
imp 1234 89
imp 1235 89
imp 583 1236
imp 1237 89
imp 1116 1238
imp 1230 1239
all 1240
all 1241
all 1242
all 1243
imp 982 89
all 1245
imp 1246 89
imp 461 1247
all 1248
all 1249
all 1250
all 1247
all 1252
imp 1026 1003
imp 343 1254
all 1255
all 1256
all 1257
* 434 1
= 1259 163
imp 1260 89
all 1261
imp 1262 89
imp 1026 1263
all 1264
all 1265
all 1266
imp 934 89
imp 1263 1026
imp 1268 1269
all 1270
all 1271
all 1272
= 339 450
imp 1274 89
all 1275
imp 1276 89
= 339 142
imp 1278 89
all 1279
imp 1280 89
= 59 598
imp 1282 89
all 1283
imp 1284 89
imp 454 583
imp 1285 1286
all 1287
imp 1288 89
imp 1281 1289
imp 1290 89
imp 1291 89
imp 1277 1292
imp 1293 89
* 17 450
= 59 1295
imp 1296 89
all 1297
imp 1298 89
* 17 142
= 59 1300
imp 1301 89
all 1302
imp 1303 89
* 17 127
= 59 1305
imp 1306 89
all 1307
imp 1308 89
imp 1304 1309
imp 1299 1310
imp 1294 1311
all 1312
all 1313
all 1314
all 1315
all 1316
imp 119 1026
all 1318
all 1319
= 1 51
imp 369 1321
imp 502 1322
all 1323
= 55 17
imp 1325 89
all 1326
imp 1327 89
= 59 51
imp 1329 89
all 1330
imp 1331 89
imp 369 1332
imp 502 1333
all 1334
imp 1335 89
imp 97 1336
imp 1337 89
imp 1338 89
imp 1328 1339
imp 1340 89
imp 1324 1341
all 1342
all 1343
imp 502 1321
imp 369 1345
all 1346
= 59 434
imp 1348 89
all 1349
imp 1350 89
imp 1351 502
imp 502 1351
imp 1353 89
imp 1352 1354
imp 1355 89
imp 1347 1356
all 1357
all 1358
all 1359
imp 207 123
imp 1026 1361
all 1362
all 1363
= 48 5
imp 1365 89
all 1366
imp 1367 89
imp 1368 206
all 1369
imp 369 119
imp 1026 1371
all 1372
all 1373
imp 1332 1321
all 1375
= 247 5
imp 1377 89
all 1378
imp 1379 89
imp 1321 89
= 1 5
imp 1381 1382
imp 369 1383
all 1384
imp 1385 89
imp 1380 1386
imp 1387 89
imp 1332 89
imp 1388 1389
all 1390
= 751 249
imp 1392 89
all 1393
imp 1394 89
+ 254 127
= 17 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1395 1401
imp 1402 89
imp 1403 89
imp 304 1404
imp 1405 89
imp 1406 89
imp 262 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 1321
all 1416
= 751 872
imp 1418 89
all 1419
imp 1420 89
+ 877 127
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1421 1427
imp 1428 89
imp 1429 89
imp 866 1430
imp 1431 89
imp 1432 89
imp 262 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
= 184 605
imp 1442 89
all 1443
imp 1444 89
imp 1445 301
all 1446
all 1447
* 649 5
s 1449
= 751 1450
imp 1451 89
all 1452
imp 1453 89
* 1 1450
+ 1455 127
= 17 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1454 1461
imp 1462 89
imp 1463 89
imp 1448 1464
imp 1465 89
imp 1466 89
imp 262 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
* 183 1
= 5 1476
imp 1477 89
imp 1475 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1441 1483
all 1484
all 1485
imp 583 1321
imp 369 1487
all 1488
imp 1351 369
imp 369 1351
imp 1491 89
imp 1490 1492
imp 1493 89
imp 1489 1494
all 1495
all 1496
all 1497
imp 1003 132
imp 858 1499
all 1500
all 1501
imp 1388 1502
all 1503
= 648 1450
imp 1505 89
all 1506
imp 1507 89
+ 1455 142
= 17 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 1516 89
imp 1448 1517
imp 1518 89
imp 1519 89
imp 262 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1475 119
imp 1528 1529
all 1530
all 1531
all 1532
s 605
+ 1534 1
= 1535 598
imp 1536 89
all 1537
imp 1538 89
= 142 0
imp 1539 1540
+ 598 1
= 1542 605
imp 1543 89
all 1544
imp 1545 89
+ 809 127
v n10
= 1547 1548
v n15
= 184 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 301
all 1555
all 1556
+ 649 1
v n13
s 1559
* 1560 5
s 1561
= 1558 1562
imp 1563 89
all 1564
imp 1565 89
* 1 1562
+ 1567 450
= 17 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
imp 1575 89
imp 1557 1576
imp 1577 89
imp 1578 89
imp 262 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
v n14
= 184 1588
imp 1589 89
all 1590
imp 1591 89
imp 1592 301
all 1593
all 1594
v n12
s 1596
* 1597 5
s 1598
= 648 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 142
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1595 1613
imp 1614 89
imp 1615 89
imp 262 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
= 184 776
imp 1625 89
all 1626
imp 1627 89
imp 1628 301
all 1629
all 1630
* 859 5
s 1632
= 751 1633
imp 1634 89
all 1635
imp 1636 89
* 1 1633
+ 1638 127
= 17 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1637 1644
imp 1645 89
imp 1646 89
imp 1631 1647
imp 1648 89
imp 1649 89
imp 262 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
* 59 776
= 1659 17
imp 1660 89
imp 1658 1661
imp 1662 89
imp 1663 89
imp 1624 1664
imp 1665 89
imp 1666 89
imp 1587 1667
imp 1668 89
imp 1669 89
imp 1549 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1546 1684
imp 1685 89
imp 1541 1686
imp 1687 89
+ 450 127
= 1689 598
v n11
= 184 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 301
all 1696
all 1697
s 809
* 1699 5
s 1700
= 1558 1701
imp 1702 89
all 1703
imp 1704 89
* 1 1701
+ 1706 450
= 17 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1705 1712
imp 1713 89
imp 1714 89
imp 1698 1715
imp 1716 89
imp 1717 89
imp 262 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
= 184 1548
imp 1727 89
all 1728
imp 1729 89
imp 1730 301
all 1731
all 1732
s 776
* 1734 5
s 1735
= 648 1736
imp 1737 89
all 1738
imp 1739 89
* 1 1736
+ 1741 142
= 17 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
imp 1749 89
imp 1733 1750
imp 1751 89
imp 1752 89
imp 262 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
* 59 142
= 1762 17
imp 1658 1763
imp 1761 1764
imp 1726 1765
imp 1690 1766
imp 1688 1767
all 1768
all 1769
all 1770
all 1771
all 1772
all 1773
all 1774
imp 858 1026
imp 326 1776
all 1777
all 1778
+ 776 598
= 184 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 301
all 1785
all 1786
+ 598 142
s 1788
* 1789 5
s 1790
= 751 1791
imp 1792 89
all 1793
imp 1794 89
* 1 1791
+ 1796 127
= 17 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1795 1802
imp 1803 89
imp 1804 89
imp 1787 1805
imp 1806 89
imp 1807 89
imp 262 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 1003
all 1817
all 1818
imp 858 1819
all 1820
all 1821
= 648 1633
imp 1823 89
all 1824
imp 1825 89
+ 1638 142
= 17 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1826 1832
imp 1833 89
imp 1834 89
imp 1631 1835
imp 1836 89
imp 1837 89
imp 262 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1475 1026
imp 1846 1847
all 1848
all 1849
imp 123 1850
all 1851
all 1852
imp 858 1003
all 1854
imp 123 1855
imp 326 1856
all 1857
all 1858
imp 1475 89
all 1860
hyp
spec 903 5 1862
* 598 1
= 1864 17
imp 1865 89
all 1866
imp 1867 89
= 751 1736
imp 1869 89
all 1870
imp 1871 89
+ 1741 127
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1872 1878
imp 1879 89
imp 1880 89
imp 1733 1881
imp 1882 89
imp 1883 89
imp 262 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
spec 903 142 1862
* 605 1
= 1896 127
imp 1897 89
all 1898
imp 1899 89
* 776 1
= 1901 142
imp 1902 89
all 1903
imp 1904 89
= 1901 1063
imp 1906 89
all 1907
imp 1908 89
imp 1909 1905
imp 1905 1909
imp 1911 89
imp 1910 1912
= 59 809
imp 1914 89
all 1915
imp 1916 89
imp 1917 1322
all 1918
* 450 17
= 59 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 454
imp 454 1924
imp 1926 89
imp 1925 1927
imp 1928 89
imp 1347 1929
* 598 17
= 59 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 1285
imp 1285 1935
imp 1937 89
imp 1936 1938
imp 1939 89
imp 1347 1940
all 1941
spec 1359 127 1862
spec 1942 1 1943
spec 1930 605 1944
* 809 1
= 1946 17
imp 1947 89
all 1948
imp 1949 89
= 1535 605
imp 1951 89
all 1952
imp 1953 89
spec 196 598 1862
+ 809 1
= 1956 605
imp 1957 89
all 1958
imp 1959 89
= 1535 809
imp 1961 89
all 1962
imp 1963 89
+ 1734 1
= 1965 1548
imp 1966 89
all 1967
imp 1968 89
+ 1548 1
= 1970 5
imp 1971 89
all 1972
imp 1973 89
= 1965 5
imp 1975 89
all 1976
imp 1977 89
imp 1974 1978
imp 1969 1979
+ 1699 1
= 1981 17
imp 1982 89
all 1983
imp 1984 89
= 1981 5
imp 1986 89
all 1987
imp 1988 89
imp 123 1989
imp 1985 1990
all 1991
spec 140 859 1862
spec 1992 776 1993
spec 1980 598 1994
mp 1964 1995 1862
= 648 1701
imp 1997 89
all 1998
imp 1999 89
+ 1706 142
= 17 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 2000 2006
imp 2007 89
imp 2008 89
imp 1698 2009
imp 2010 89
imp 2011 89
imp 262 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
= 184 1596
imp 2021 89
all 2022
imp 2023 89
imp 2024 301
all 2025
all 2026
s 1548
* 2028 5
s 2029
= 751 2030
imp 2031 89
all 2032
imp 2033 89
* 1 2030
+ 2035 127
= 17 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2034 2041
imp 2042 89
imp 2043 89
imp 2027 2044
imp 2045 89
imp 2046 89
imp 262 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
* 1548 1
= 2056 5
imp 2057 89
all 2058
imp 2059 89
= 1970 776
imp 2061 89
all 2062
imp 2063 89
imp 2060 2064
imp 2055 2065
* 1691 1
= 2067 5
imp 2068 89
all 2069
imp 2070 89
+ 1691 1
= 2072 17
imp 2073 89
all 2074
imp 2075 89
imp 2071 2076
imp 858 2077
all 2078
= 247 809
imp 2080 89
all 2081
imp 2082 89
= 59 1548
imp 2084 89
all 2085
imp 2086 89
= 1 809
imp 1381 2088
imp 2087 2089
all 2090
imp 2091 89
imp 2083 2092
imp 2093 89
spec 1503 776 1862
mp 2094 2095 1862
spec 2079 598 2096
spec 2066 5 2097
mp 2020 2098 1862
mp 1950 2099 1862
mp 1960 1996 2100
mp 1954 1955 2101
intro 2102
mp 2091 1862 1862
intro 2104
intro 2105
mp 2093 1862 2106
intro 2107
dne 2108
spec 2090 1 2109
mp 1917 2110 1862
mp 1381 2111 1862
subst 502 1 776 2112 1862
mp 1950 2103 2113
intro 2114
dne 2115
intro 2116
intro 2117
gen 2118
mp 1919 1945 2119
mp 1910 1862 1862
intro 2121
intro 2122
mp 1913 2120 2123
intro 2124
dne 2125
* 1063 17
= 1901 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 1909
imp 1909 2131
imp 2133 89
imp 2132 2134
imp 1917 1345
all 2136
* 1920 127
= 59 2138
imp 2139 89
all 2140
imp 2141 89
imp 2142 1924
imp 1924 2142
imp 2144 89
imp 2143 2145
imp 2146 89
imp 1489 2147
* 598 127
* 2149 17
= 59 2150
imp 2151 89
all 2152
imp 2153 89
= 59 2149
imp 2155 89
all 2156
imp 2157 89
imp 2154 2158
imp 2158 2154
imp 2160 89
imp 2159 2161
imp 2162 89
imp 1347 2163
all 2164
spec 1359 339 1862
spec 2165 5 2166
spec 2148 605 2167
= 1946 127
imp 2169 89
all 2170
imp 2171 89
= 1965 776
imp 2173 89
all 2174
imp 2175 89
spec 196 605 1862
= 1956 776
imp 2178 89
all 2179
imp 2180 89
= 1965 809
imp 2182 89
all 2183
imp 2184 89
= 1981 1548
imp 2186 89
all 2187
imp 2188 89
imp 1974 1989
imp 2189 2190
+ 2028 1
= 2192 17
imp 2193 89
all 2194
imp 2195 89
= 2192 5
imp 2197 89
all 2198
imp 2199 89
imp 123 2200
imp 2196 2201
all 2202
spec 140 1534 1862
spec 2203 776 2204
spec 2191 605 2205
mp 2185 2206 1862
= 1558 2030
imp 2208 89
all 2209
imp 2210 89
+ 2035 450
= 17 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2211 2217
imp 2218 89
imp 2219 89
imp 2027 2220
imp 2221 89
imp 2222 89
imp 262 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
= 184 1559
imp 2232 89
all 2233
imp 2234 89
imp 2235 301
all 2236
all 2237
s 1691
* 2239 5
s 2240
= 751 2241
imp 2242 89
all 2243
imp 2244 89
* 1 2241
+ 2246 127
= 17 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2245 2252
imp 2253 89
imp 2254 89
imp 2238 2255
imp 2256 89
imp 2257 89
imp 262 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
= 1970 809
imp 2267 89
all 2268
imp 2269 89
imp 2060 2270
imp 2266 2271
spec 2079 605 2096
spec 2272 17 2273
mp 2231 2274 1862
mp 2172 2275 1862
mp 2181 2207 2276
mp 2176 2177 2277
intro 2278
subst 583 1 776 2112 1862
mp 2172 2279 2280
intro 2281
dne 2282
intro 2283
intro 2284
gen 2285
mp 2137 2168 2286
mp 2132 1862 1862
intro 2288
intro 2289
mp 2135 2287 2290
intro 2291
dne 2292
= 1946 5
imp 2294 89
all 2295
imp 2296 89
* 59 127
* 339 5
* 69 142
= 2300 1
* 5 127
* 1 2302
= 1 2127
= 2127 1
* 1 127
* 2306 5
* 5 142
* 2308 17
= 2309 1
* 1 163
* 5 161
= 2312 59
* 1 142
= 1065 2314
spec 66 127 1862
spec 2315 5 2316
refl 2311
law 2318
subst 2313 163 2302 2317 2319
* 2308 1
* 5 1065
= 2321 2322
spec 86 1 1862
spec 85 127 2324
spec 2323 5 2325
subst 2310 2311 2303 2320 2326
* 1 17
= 2127 2328
spec 2315 1 2316
refl 2299
law 2331
subst 2329 339 2306 2330 2332
subst 2305 2307 2303 2327 2333
subst 2304 2299 2303 2334 2332
* 64 127
* 5 17
* 2337 1
* 5 70
= 2338 2339
spec 85 5 2324
spec 2340 127 2341
= 2300 2314
= 70 2328
spec 66 5 1862
spec 2344 1 2345
refl 2298
law 2347
subst 2343 59 64 2346 2348
subst 2301 2336 2303 2342 2349
subst 2301 2303 2299 2335 2350
= 1 2300
= 184 809
imp 2353 89
all 2354
imp 2355 89
imp 2356 301
all 2357
all 2358
* 1534 5
s 2360
= 1558 2361
imp 2362 89
all 2363
imp 2364 89
* 1 2361
+ 2366 450
= 17 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2365 2372
imp 2373 89
imp 2374 89
imp 2359 2375
imp 2376 89
imp 2377 89
imp 262 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
+ 598 450
= 2387 142
= 1558 605
imp 2389 89
all 2390
imp 2391 89
imp 2392 1212
+ 605 1
= 2394 450
imp 2395 89
all 2396
imp 2397 89
+ 1548 127
= 2399 776
= 1558 2241
imp 2401 89
all 2402
imp 2403 89
+ 2246 450
= 17 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
imp 2404 2410
imp 2411 89
imp 2412 89
imp 2238 2413
imp 2414 89
imp 2415 89
imp 262 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
= 648 1562
imp 2425 89
all 2426
imp 2427 89
+ 1567 142
= 17 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2428 2434
imp 2435 89
imp 2436 89
imp 1557 2437
imp 2438 89
imp 2439 89
imp 262 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
* 59 605
= 2449 17
imp 2450 89
imp 1658 2451
imp 2452 89
imp 2453 89
imp 2448 2454
imp 2455 89
imp 2456 89
imp 2424 2457
imp 2458 89
imp 2459 89
imp 2400 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2398 2474
imp 2475 89
imp 2393 2476
imp 2477 89
+ 859 1
= 2479 776
imp 2480 89
all 2481
imp 2482 89
imp 2483 1540
+ 776 1
= 2485 598
imp 2486 89
all 2487
imp 2488 89
+ 1691 127
= 2490 809
= 1558 1599
imp 2492 89
all 2493
imp 2494 89
+ 1604 450
= 17 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2495 2501
imp 2502 89
imp 2503 89
imp 1595 2504
imp 2505 89
imp 2506 89
imp 262 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
v n16
= 184 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 301
all 2521
all 2522
s 1588
* 2524 5
s 2525
= 648 2526
imp 2527 89
all 2528
imp 2529 89
* 1 2526
+ 2531 142
= 17 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2530 2537
imp 2538 89
imp 2539 89
imp 2523 2540
imp 2541 89
imp 2542 89
imp 262 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 1664
imp 2552 89
imp 2553 89
imp 2515 2554
imp 2555 89
imp 2556 89
imp 2491 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2489 2571
imp 2572 89
imp 2484 2573
imp 2574 89
+ 605 598
= 2576 450
= 2479 1736
imp 2578 89
all 2579
imp 2580 89
+ 1741 598
= 17 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2581 2587
imp 2588 89
imp 2589 89
imp 1733 2590
imp 2591 89
imp 2592 89
imp 262 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
= 751 1701
imp 2602 89
all 2603
imp 2604 89
+ 1706 127
= 17 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2605 2611
imp 2612 89
imp 2613 89
imp 1698 2614
imp 2615 89
imp 2616 89
imp 262 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
* 70 142
= 2626 127
imp 2625 2627
imp 2231 2628
imp 2601 2629
imp 2577 2630
imp 2575 2631
= 450 0
imp 1964 2633
+ 1596 127
= 2635 1548
v n17
= 184 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 301
all 2642
all 2643
s 1550
* 2645 5
s 2646
= 648 2647
imp 2648 89
all 2649
imp 2650 89
* 1 2647
+ 2652 142
= 17 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2651 2658
imp 2659 89
imp 2660 89
imp 2644 2661
imp 2662 89
imp 2663 89
imp 262 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
* 59 809
= 2673 17
imp 2674 89
imp 1658 2675
imp 2676 89
imp 2677 89
imp 2672 2678
imp 2679 89
imp 2680 89
imp 1587 2681
imp 2682 89
imp 2683 89
imp 2636 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 1960 2698
imp 2699 89
imp 2634 2700
imp 2701 89
+ 776 605
= 2703 598
= 1535 1701
imp 2705 89
all 2706
imp 2707 89
+ 1706 605
= 17 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2708 2714
imp 2715 89
imp 2716 89
imp 1698 2717
imp 2718 89
imp 2719 89
imp 262 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
= 648 2241
imp 2729 89
all 2730
imp 2731 89
+ 2246 142
= 17 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2732 2738
imp 2739 89
imp 2740 89
imp 2238 2741
imp 2742 89
imp 2743 89
imp 262 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
* 59 450
= 2753 142
imp 2055 2754
imp 2752 2755
imp 2728 2756
imp 2704 2757
imp 2702 2758
all 2759
= 598 0
imp 1969 2761
+ 1559 127
= 2763 1691
= 1558 2526
imp 2765 89
all 2766
imp 2767 89
+ 2531 450
= 17 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2768 2774
imp 2775 89
imp 2776 89
imp 2523 2777
imp 2778 89
imp 2779 89
imp 262 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
v n18
= 184 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 301
all 2794
all 2795
s 2516
* 2797 5
s 2798
= 648 2799
imp 2800 89
all 2801
imp 2802 89
* 1 2799
+ 2804 142
= 17 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2803 2810
imp 2811 89
imp 2812 89
imp 2796 2813
imp 2814 89
imp 2815 89
imp 262 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
* 59 1548
= 2825 17
imp 2826 89
imp 1658 2827
imp 2828 89
imp 2829 89
imp 2824 2830
imp 2831 89
imp 2832 89
imp 2788 2833
imp 2834 89
imp 2835 89
imp 2764 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2064 2850
imp 2851 89
imp 2762 2852
imp 2853 89
+ 809 776
= 2855 605
* 59 598
= 2857 17
imp 2266 2858
imp 1624 2859
imp 2231 2860
imp 2856 2861
imp 2854 2862
all 2863
all 2864
= 1981 1691
imp 2866 89
all 2867
imp 2868 89
= 605 0
imp 2869 2870
= 2072 809
imp 2872 89
all 2873
imp 2874 89
+ 1588 127
= 2876 1596
= 1558 2647
imp 2878 89
all 2879
imp 2880 89
+ 2652 450
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2881 2887
imp 2888 89
imp 2889 89
imp 2644 2890
imp 2891 89
imp 2892 89
imp 262 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
v n19
= 184 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 301
all 2907
all 2908
s 2637
* 2910 5
s 2911
= 648 2912
imp 2913 89
all 2914
imp 2915 89
* 1 2912
+ 2917 142
= 17 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2916 2923
imp 2924 89
imp 2925 89
imp 2909 2926
imp 2927 89
imp 2928 89
imp 262 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
* 59 1691
= 2938 17
imp 2939 89
imp 1658 2940
imp 2941 89
imp 2942 89
imp 2937 2943
imp 2944 89
imp 2945 89
imp 2901 2946
imp 2947 89
imp 2948 89
imp 2877 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2875 2963
imp 2964 89
imp 2871 2965
imp 2966 89
imp 1658 2450
imp 2448 2968
imp 2424 2969
imp 2400 2970
imp 2967 2971
all 2972
all 2973
all 2974
= 2192 1596
imp 2976 89
all 2977
imp 2978 89
imp 2979 1540
+ 1596 1
= 2981 1548
imp 2982 89
all 2983
imp 2984 89
+ 1550 127
= 2986 1559
= 1558 2799
imp 2988 89
all 2989
imp 2990 89
+ 2804 450
= 17 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2991 2997
imp 2998 89
imp 2999 89
imp 2796 3000
imp 3001 89
imp 3002 89
imp 262 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
v n20
= 184 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 301
all 3017
all 3018
s 2789
* 3020 5
s 3021
= 648 3022
imp 3023 89
all 3024
imp 3025 89
* 1 3022
+ 3027 142
= 17 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 3026 3033
imp 3034 89
imp 3035 89
imp 3019 3036
imp 3037 89
imp 3038 89
imp 262 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 1664
imp 3048 89
imp 3049 89
imp 3011 3050
imp 3051 89
imp 3052 89
imp 2987 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 2985 3067
imp 3068 89
imp 2980 3069
imp 3070 89
imp 2551 1764
imp 2515 3072
imp 2491 3073
imp 3071 3074
all 3075
all 3076
all 3077
all 3078
+ 2239 1
= 3080 598
imp 3081 89
all 3082
imp 3083 89
imp 3084 1540
= 1542 1691
imp 3086 89
all 3087
imp 3088 89
= 1547 1588
= 1558 2912
imp 3091 89
all 3092
imp 3093 89
+ 2917 450
= 17 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3094 3100
imp 3101 89
imp 3102 89
imp 2909 3103
imp 3104 89
imp 3105 89
imp 262 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 1667
imp 3115 89
imp 3116 89
imp 3090 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3089 3131
imp 3132 89
imp 3085 3133
imp 3134 89
= 1689 1548
imp 1587 1765
imp 3136 3137
imp 3135 3138
all 3139
all 3140
all 3141
all 3142
all 3143
spec 1774 142 1862
spec 3144 598 3145
spec 3079 127 3146
spec 2975 450 3147
spec 2865 17 3148
spec 2760 5 3149
spec 2632 1 3150
mp 2478 3151 1862
mp 2388 3152 1862
mp 2386 3153 1862
mp 2020 3154 1862
mp 1892 3155 1862
subst 2352 2298 17 3156 2348
imp 1892 2297
= 2485 450
imp 3159 89
all 3160
imp 3161 89
= 317 776
imp 3163 89
all 3164
imp 3165 89
= 317 809
imp 3167 89
all 3168
imp 3169 89
= 1956 5
imp 3171 89
all 3172
imp 3173 89
imp 858 2060
all 3175
imp 3174 3176
imp 3170 3177
spec 1858 605 1862
spec 3178 142 3179
= 247 776
imp 3181 89
all 3182
imp 3183 89
= 317 246
imp 3185 89
all 3186
imp 3187 89
imp 1380 330
imp 3188 3189
imp 123 330
imp 326 3191
all 3192
spec 140 51 1862
spec 3193 246 3194
spec 3190 605 3195
spec 117 51 1862
mp 3188 3196 3197
= 1 776
imp 1381 3199
imp 1917 3200
all 3201
imp 3202 89
imp 3184 3203
mp 3184 1862 1862
intro 3205
intro 3206
mp 3204 1862 3207
intro 3208
dne 3209
mp 3184 3198 3210
mp 3166 3180 3211
mp 3162 3212 1862
spec 3158 17 3213
mp 2386 3214 1862
subst 2297 17 2298 3157 3215
subst 2297 2298 2299 2351 3216
mp 2131 2293 3217
mp 1909 2126 3218
mp 1905 1862 3219
intro 3220
gen 3221
mp 1894 1895 3222
intro 3223
dne 3224
mp 1900 1862 3225
intro 3226
gen 3227
mp 1894 1895 3228
intro 3229
dne 3230
mp 1868 1862 3231
intro 3232
gen 3233
mp 1861 1863 3234
intro 3235
dne 3236
intro 3237
intro 3238
intro 3239
intro 3240
intro 3241
intro 3242
gen 3243
gen 3244
gen 3245
gen 3246
gen 3247
intro 3248
imp 1658 89
all 3250
spec 903 17 1862
= 1065 17
imp 3253 89
all 3254
imp 3255 89
= 1065 5
imp 3257 89
all 3258
imp 3259 89
= 1032 17
imp 3261 89
all 3262
imp 3263 89
= 1032 5
imp 3265 89
all 3266
imp 3267 89
imp 1026 3268
imp 3264 3269
= 1864 5
imp 3271 89
all 3272
imp 3273 89
imp 1026 3274
imp 1868 3275
all 3276
spec 1257 127 1862
spec 3277 1 3278
spec 3270 5 3279
= 317 450
imp 3281 89
all 3282
imp 3283 89
= 751 2361
imp 3285 89
all 3286
imp 3287 89
+ 2366 127
= 17 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 3288 3294
imp 3295 89
imp 3296 89
imp 2359 3297
imp 3298 89
imp 3299 89
imp 262 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 3268
imp 3284 3309
spec 1778 127 1862
spec 3310 1 3311
mp 445 3312 1862
mp 1658 3313 1862
mp 3260 3280 3314
= 648 2361
imp 3316 89
all 3317
imp 3318 89
+ 2366 142
= 17 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3319 3325
imp 3326 89
imp 3327 89
imp 2359 3328
imp 3329 89
imp 3330 89
imp 262 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 1658 1026
imp 3339 3340
imp 3308 1026
imp 1761 3342
all 3343
+ 450 1
= 3345 5
imp 3346 89
all 3347
imp 3348 89
imp 2020 1847
all 3350
all 3351
imp 3349 3352
spec 1852 127 1862
spec 3353 17 3354
mp 147 3355 1862
spec 3344 1 3356
spec 3341 5 3357
mp 1658 3358 1862
mp 1528 3359 1862
mp 369 3315 3360
mp 3256 1862 3361
intro 3362
gen 3363
mp 3251 3252 3364
intro 3365
dne 3366
intro 3367
gen 3368
intro 3369
intro 3370
gen 3371
gen 3372
mp 1859 3249 3373
intro 3374
+ 809 450
= 184 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 301
all 3381
all 3382
+ 605 127
s 3384
* 3385 5
s 3386
= 648 3387
imp 3388 89
all 3389
imp 3390 89
* 1 3387
+ 3392 142
= 17 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3391 3398
imp 3399 89
imp 3400 89
imp 3383 3401
imp 3402 89
imp 3403 89
imp 262 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
+ 1548 598
= 184 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 301
all 3418
all 3419
+ 776 142
s 3421
* 3422 5
s 3423
= 751 3424
imp 3425 89
all 3426
imp 3427 89
* 1 3424
+ 3429 127
= 17 3430
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 3428 3435
imp 3436 89
imp 3437 89
imp 3420 3438
imp 3439 89
imp 3440 89
imp 262 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 3260
+ 1691 598
= 184 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 301
all 3456
all 3457
+ 809 142
s 3459
* 3460 5
s 3461
= 751 3462
imp 3463 89
all 3464
imp 3465 89
* 1 3462
+ 3467 127
= 17 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3466 3473
imp 3474 89
imp 3475 89
imp 3458 3476
imp 3477 89
imp 3478 89
imp 262 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 3268
all 3488
+ 1596 598
= 184 3490
imp 3491 89
all 3492
imp 3493 89
imp 3494 301
all 3495
all 3496
+ 1548 142
s 3498
* 3499 5
s 3500
= 751 3501
imp 3502 89
all 3503
imp 3504 89
* 1 3501
+ 3506 127
= 17 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3505 3512
imp 3513 89
imp 3514 89
imp 3497 3515
imp 3516 89
imp 3517 89
imp 262 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 1003
all 3527
all 3528
imp 1892 3529
spec 1821 142 1862
spec 3530 17 3531
mp 2386 3532 1862
spec 3489 1 3533
spec 3450 5 3534
imp 597 301
all 3536
all 3537
* 384 5
s 3539
= 1558 3540
imp 3541 89
all 3542
imp 3543 89
* 1 3540
+ 3545 450
= 17 3546
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 3544 3551
imp 3552 89
imp 3553 89
imp 3538 3554
imp 3555 89
imp 3556 89
imp 262 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
= 1 561
refl 143
law 3567
subst 3566 143 127 1862 3568
subst 3565 127 143 3569 1862
mp 3412 3535 3570
mp 343 1862 3571
intro 3572
gen 3573
mp 146 1862 3574
intro 3575
dne 3576
intro 3577
intro 3578
gen 3579
gen 3580
intro 3581
gen 3582
gen 3583
mp 1853 3375 3584
intro 3585
+ 776 859
= 184 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 301
all 3592
all 3593
+ 598 647
s 3595
* 3596 5
s 3597
= 751 3598
imp 3599 89
all 3600
imp 3601 89
* 1 3598
+ 3603 127
= 17 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3602 3609
imp 3610 89
imp 3611 89
imp 3594 3612
imp 3613 89
imp 3614 89
imp 262 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 1003
all 3624
imp 1818 3625
all 3626
+ 605 0
= 184 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 301
all 3633
all 3634
+ 450 0
s 3636
* 3637 5
s 3638
= 751 3639
imp 3640 89
all 3641
imp 3642 89
* 1 3639
+ 3644 127
= 17 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3643 3650
imp 3651 89
imp 3652 89
imp 3635 3653
imp 3654 89
imp 3655 89
imp 262 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 1026
all 3665
ind 1818
imp 1175 1003
spec 1319 5 1862
spec 3668 1 3669
= 1558 1633
imp 3671 89
all 3672
imp 3673 89
+ 1638 450
= 17 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 3674 3680
imp 3681 89
imp 3682 89
imp 1631 3683
imp 3684 89
imp 3685 89
imp 262 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 1658 1175
imp 3694 3695
imp 3308 119
imp 3339 3697
all 3698
spec 1532 17 1862
spec 3699 5 3700
spec 3696 1 3701
mp 1528 3702 1862
= 648 3540
imp 3704 89
all 3705
imp 3706 89
+ 3545 142
= 17 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3707 3713
imp 3714 89
imp 3715 89
imp 3538 3716
imp 3717 89
imp 3718 89
imp 262 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
+ 17 0
add0 17
law 3729
subst 3727 3728 17 3730 1862
mp 1475 3703 3731
mp 119 3670 3732
intro 3733
gen 3734
mp 3666 3667 3735
+ 809 605
= 184 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 301
all 3742
all 3743
+ 605 450
s 3745
* 3746 5
s 3747
= 751 3748
imp 3749 89
all 3750
imp 3751 89
* 1 3748
+ 3753 127
= 17 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3752 3759
imp 3760 89
imp 3761 89
imp 3744 3762
imp 3763 89
imp 3764 89
imp 262 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
s 148
* 3774 1
= 5 3775
imp 3776 89
imp 3773 3777
imp 3778 89
imp 3779 89
all 3780
s 1780
= 184 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 301
all 3787
all 3788
s 1789
* 3790 5
s 3791
= 751 3792
imp 3793 89
all 3794
imp 3795 89
* 1 3792
+ 3797 127
= 17 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3796 3803
imp 3804 89
imp 3805 89
imp 3789 3806
imp 3807 89
imp 3808 89
imp 262 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
s 3737
= 184 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 301
all 3823
all 3824
s 3746
* 3826 5
s 3827
= 751 3828
imp 3829 89
all 3830
imp 3831 89
* 1 3828
+ 3833 127
= 17 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 3832 3839
imp 3840 89
imp 3841 89
imp 3825 3842
imp 3843 89
imp 3844 89
imp 262 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
+ 1548 776
= 184 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 301
all 3859
all 3860
* 3782 5
s 3862
= 751 3863
imp 3864 89
all 3865
imp 3866 89
* 1 3863
+ 3868 127
= 17 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3867 3874
imp 3875 89
imp 3876 89
imp 3861 3877
imp 3878 89
imp 3879 89
imp 262 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
s 1689
* 3889 1
= 5 3890
imp 3891 89
imp 3888 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3853 3897
spec 1485 150 1862
spec 3898 1 3899
+ 127 6
s 150
+ 142 183
= 3903 1
+ 5 127
+ 51 3905
= 1 3774
= 3774 1
+ 3905 51
+ 17 142
+ 3910 51
= 3911 1
+ 51 127
+ 5 3913
+ 17 317
+ 51 25
= 3915 3916
+ 127 8
+ 5 128
= 3918 3919
all 3920
spec 34 5 1862
spec 3921 51 3922
spec 3917 127 3923
+ 127 51
+ 5 3925
+ 142 51
+ 17 3927
= 3928 25
+ 1 142
= 143 3930
spec 15 127 1862
spec 3931 51 3932
refl 3926
law 3934
subst 3929 3925 3913 3933 3935
+ 3910 1
+ 17 143
= 3937 3938
= 174 3918
all 3940
spec 23 5 1862
spec 3941 127 3942
spec 3939 51 3943
subst 3912 3926 3914 3936 3944
subst 3912 3914 3906 3924 3945
s 3905
= 1 3911
+ 3905 0
s 3949
+ 3910 0
s 3951
= 3952 208
add0 3905
law 3954
refl 3950
law 3956
subst 3953 3949 3905 3955 3957
addS 3905 0
law 3959
subst 3912 3950 3947 3958 3960
refl 3909
law 3962
subst 3948 3909 3947 3961 3963
= 3774 208
spec 3931 5 3932
refl 3902
law 3967
subst 3965 150 3905 3966 3968
subst 3908 3947 3909 3964 3969
subst 3908 3909 3906 3946 3970
subst 3907 3902 3906 3971 3968
+ 51 5
+ 127 3973
+ 51 17
+ 142 3975
= 3976 1
+ 51 150
+ 51 148
= 3979 317
refl 3978
law 3981
subst 3980 150 3905 3966 3982
+ 142 317
+ 51 143
= 3984 3985
+ 450 8
+ 5 3345
= 3987 3988
all 3989
spec 34 127 1862
spec 3990 51 3991
spec 3986 5 3992
subst 3977 3978 3906 3983 3993
= 3903 143
= 183 1
+ 5 51
= 25 42
spec 15 5 1862
spec 3998 51 3999
+ 17 51
= 1 4001
= 4001 1
+ 5 0
s 4004
s 3728
= 4006 208
add0 5
law 4008
refl 4005
law 4010
subst 4007 4004 5 4009 4011
addS 5 0
law 4013
subst 4003 4005 6 4012 4014
refl 3997
law 4016
subst 4002 3997 6 4015 4017
subst 3996 3997 3973 4000 4018
refl 3901
law 4020
subst 3995 6 3973 4019 4021
subst 3904 3974 3906 3994 4022
subst 3904 3906 3902 3972 4023
subst 3727 3901 3902 4024 1862
mp 3817 3900 4025
refl 5
law 4027
subst 955 5 3775 1862 4028
* 1 3774
* 5 3889
= 4031 1
+ 2328 2314
+ 1 4033
* 3889 5
= 1 4035
= 4035 1
+ 51 3910
* 4038 1
+ 127 450
+ 51 4040
* 4041 5
= 4042 1
* 3910 1
+ 55 4044
* 4040 5
+ 248 4046
= 4047 1
+ 1 4044
+ 5 4046
= 4050 8
= 4046 1
+ 70 1065
+ 163 1030
= 4054 1
+ 2328 1065
+ 2302 1030
+ 2302 1
= 4057 4058
* 1 450
= 1032 4060
spec 66 142 1862
spec 4061 1 4062
refl 4056
law 4064
subst 4059 1065 2314 4063 4065
+ 1 1030
= 4054 4067
= 339 2306
spec 66 17 1862
spec 4069 1 4070
refl 4053
law 4072
subst 4068 70 2328 4071 4073
subst 4055 4056 4033 4066 4074
* 4040 1
+ 339 1032
= 4076 4077
+ 142 5
* 4079 1
+ 1065 59
= 4080 4081
all 4082
spec 80 17 1862
spec 4083 142 4084
spec 4078 1 4085
subst 4052 4053 4033 4075 4086
refl 4049
law 4088
subst 4051 4044 4033 4087 4089
+ 1 4046
= 4047 4091
spec 56 1 1862
refl 4045
law 4094
subst 4092 55 1 4093 4095
subst 4048 4049 4034 4090 4096
* 4041 1
+ 55 4076
= 4098 4099
* 3973 1
+ 55 59
= 4101 4102
all 4103
spec 80 51 1862
spec 4104 3910 4105
spec 4100 1 4106
subst 4043 4045 4034 4097 4107
= 4035 64
= 3889 1
+ 4040 51
= 4111 1
+ 51 142
+ 17 4113
+ 127 317
+ 51 128
= 4115 4116
+ 142 8
+ 5 143
= 4118 4119
all 4120
spec 34 17 1862
spec 4121 51 4122
spec 4117 142 4123
+ 450 51
+ 127 4125
= 4126 128
+ 1 450
= 3345 4128
spec 15 142 1862
spec 4129 51 4130
refl 3928
law 4132
subst 4127 3927 4113 4131 4133
+ 4040 1
+ 127 3345
= 4135 4136
+ 4079 1
= 4138 4118
all 4139
spec 23 17 1862
spec 4140 142 4141
spec 4137 51 4142
subst 4112 3928 4114 4134 4143
subst 4112 4114 4038 4124 4144
s 3910
= 1 4111
+ 4040 0
s 4148
= 4149 208
add0 3910
law 4151
refl 3952
law 4153
subst 4150 3951 3910 4152 4154
addS 3910 0
law 4156
subst 4112 3952 4146 4155 4157
refl 3911
law 4159
subst 4147 3911 4146 4158 4160
= 3889 208
spec 4129 17 4130
refl 3774
law 4164
subst 4162 148 3910 4163 4165
subst 4110 4146 3911 4161 4166
subst 4110 3911 4038 4145 4167
refl 3775
law 4169
subst 4109 3774 4038 4168 4170
subst 4037 4039 4034 4108 4171
subst 4036 3775 4034 4172 4170
* 1 4038
* 5 4041
= 4175 1
* 1 3910
+ 52 4177
* 5 51
* 5 4040
+ 4179 4180
= 4181 1
+ 1 4177
+ 5 4180
= 4184 8
* 5 128
+ 2302 59
= 4186 4187
spec 74 1 1862
spec 73 17 4189
spec 4188 142 4190
refl 4183
law 4192
subst 4185 4177 4033 4191 4193
+ 1 4180
= 4181 4195
spec 53 1 1862
refl 4178
law 4198
subst 4196 52 1 4197 4199
subst 4182 4183 4034 4194 4200
* 5 317
+ 4179 59
= 4202 4203
spec 73 51 4189
spec 4204 3910 4205
subst 4176 4178 4034 4201 4206
= 4031 59
refl 4030
law 4209
subst 4208 3774 4038 4168 4210
subst 4032 4174 4034 4207 4211
subst 4032 4034 3775 4173 4212
= 1032 69
imp 4214 89
all 4215
imp 4216 89
imp 3264 4217
= 1864 69
imp 4219 89
all 4220
imp 4221 89
imp 1868 4222
all 4223
spec 350 127 1862
spec 4224 1 4225
spec 4218 3774 4226
imp 3888 3268
spec 4228 1 1862
mp 3773 4229 1862
mp 3260 4227 4230
subst 3268 4030 3775 4213 4231
subst 3268 3775 5 4029 4232
intro 4233
mp 3776 1862 1862
intro 4235
intro 4236
mp 3778 1862 4237
intro 4238
dne 4239
mp 3776 4234 4240
intro 4241
mp 3773 1862 1862
intro 4243
intro 4244
mp 3778 1862 4245
intro 4246
dne 4247
mp 3773 4242 4248
intro 4249
mp 3779 4250 1862
mp 3256 1862 4251
intro 4252
gen 4253
mp 3781 4026 4254
intro 4255
dne 4256
intro 4257
gen 4258
intro 4259
gen 4260
mp 3627 3736 4261
intro 4262
gen 4263
gen 4264
mp 1822 3586 4265
intro 4266
= 17 208
imp 4268 89
all 4269
spec 423 5 1862
mp 326 4271 1862
= 17 58
imp 4273 89
imp 858 4274
imp 4275 89
imp 4276 89
all 4277
= 184 649
imp 4279 89
all 4280
imp 4281 89
imp 4282 301
all 4283
all 4284
s 384
* 4286 5
s 4287
= 648 4288
imp 4289 89
all 4290
imp 4291 89
* 1 4288
+ 4293 142
= 17 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4292 4299
imp 4300 89
imp 4301 89
imp 4285 4302
imp 4303 89
imp 4304 89
imp 262 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
spec 1485 1 1862
spec 1484 5 4314
subst 3565 17 208 1862 1862
mp 4313 4315 4316
spec 1088 1 1862
= 1063 1
refl 17
law 4320
subst 935 17 58 1862 4321
= 1063 64
refl 339
law 4324
subst 4323 127 6 1862 4325
subst 4319 58 17 4322 4326
mp 340 4318 4327
intro 4328
intro 4329
mp 4273 1862 1862
intro 4331
intro 4332
mp 4275 1862 4333
intro 4334
dne 4335
mp 4273 4330 4336
intro 4337
mp 858 1862 1862
intro 4339
intro 4340
mp 4275 1862 4341
intro 4342
dne 4343
mp 858 4338 4344
intro 4345
mp 4276 4346 1862
mp 1090 1862 4347
intro 4348
gen 4349
mp 4278 4317 4350
intro 4351
dne 4352
mp 343 1862 4353
intro 4354
gen 4355
mp 4270 4272 4356
intro 4357
dne 4358
intro 4359
intro 4360
gen 4361
gen 4362
mp 1779 4267 4363
intro 4364
mp 1685 1862 1862
intro 4366
intro 4367
mp 1687 1862 4368
intro 4369
dne 4370
spec 1544 127 1862
mp 1690 4372 1862
intro 4373
mp 1546 4371 4374
* 69 450
= 4376 127
* 434 598
= 4378 142
* 1159 605
= 4380 450
* 450 142
* 4382 776
= 4383 598
* 598 450
* 4385 809
= 4386 1
= 1 605
= 1981 1562
imp 4389 89
all 4390
imp 4391 89
+ 1567 809
= 17 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4392 4398
imp 4399 89
imp 4400 89
imp 1557 4401
imp 4402 89
imp 4403 89
imp 262 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
= 2192 2526
imp 4413 89
all 4414
imp 4415 89
+ 2531 1548
= 17 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4416 4422
imp 4423 89
imp 4424 89
imp 2523 4425
imp 4426 89
imp 4427 89
imp 262 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
= 751 2526
imp 4437 89
all 4438
imp 4439 89
+ 2531 127
= 17 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4440 4446
imp 4447 89
imp 4448 89
imp 2523 4449
imp 4450 89
imp 4451 89
imp 262 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
= 605 1
imp 4460 4461
imp 4436 4462
= 751 2647
imp 4464 89
all 4465
imp 4466 89
+ 2652 127
= 17 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4467 4473
imp 4474 89
imp 4475 89
imp 2644 4476
imp 4477 89
imp 4478 89
imp 262 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 119
imp 2672 4488
all 4489
spec 1532 1548 1862
spec 4490 598 4491
spec 4463 17 4492
mp 4412 4493 1862
mp 1587 4494 1862
refl 598
law 4496
subst 4388 598 17 4495 4497
* 4060 809
= 4499 127
= 1 598
= 1965 1599
imp 4502 89
all 4503
imp 4504 89
+ 1604 776
= 17 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4505 4511
imp 4512 89
imp 4513 89
imp 1595 4514
imp 4515 89
imp 4516 89
imp 262 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
= 751 1562
imp 4526 89
all 4527
imp 4528 89
+ 1567 127
= 17 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4529 4535
imp 4536 89
imp 4537 89
imp 1557 4538
imp 4539 89
imp 4540 89
imp 262 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
= 598 1
imp 4549 4550
imp 4412 4551
imp 4460 119
imp 2551 4553
all 4554
spec 1532 809 1862
spec 4555 450 4556
spec 4552 5 4557
mp 4525 4558 1862
mp 1624 4559 1862
refl 450
law 4561
subst 4501 450 5 4560 4562
* 70 809
= 4564 127
= 1 450
= 1535 2030
imp 4567 89
all 4568
imp 4569 89
+ 2035 605
= 17 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4570 4576
imp 4577 89
imp 4578 89
imp 2027 4579
imp 4580 89
imp 4581 89
imp 262 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
= 1965 2241
imp 4591 89
all 4592
imp 4593 89
+ 2246 776
= 17 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4594 4600
imp 4601 89
imp 4602 89
imp 2238 4603
imp 4604 89
imp 4605 89
imp 262 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
= 450 1
imp 2266 4615
imp 4614 4616
= 751 1599
imp 4618 89
all 4619
imp 4620 89
+ 1604 127
= 17 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4621 4627
imp 4628 89
imp 4629 89
imp 1595 4630
imp 4631 89
imp 4632 89
imp 262 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 119
imp 1624 4642
all 4643
spec 1532 605 1862
spec 4644 142 4645
spec 4617 1 4646
mp 4590 4647 1862
= 1547 3737
+ 1 776
= 3930 4650
= 142 776
imp 4651 4652
= 4128 13
= 450 5
imp 4654 4655
all 4656
spec 46 127 1862
spec 4657 605 4658
spec 4653 809 4659
= 3498 1
= 1 3854
refl 3737
law 4663
subst 4662 3737 1548 1862 4664
subst 4661 1548 3737 4665 1862
mp 4649 4660 4666
subst 3727 127 605 4667 1862
mp 2055 4648 4668
refl 142
law 4670
subst 4566 142 1 4669 4671
subst 4565 1 142 4672 1862
subst 4500 5 450 4563 4673
subst 4387 17 598 4498 4674
intro 4675
mp 1660 1862 1862
intro 4677
intro 4678
mp 1662 1862 4679
intro 4680
dne 4681
mp 1660 4676 4682
intro 4683
mp 1658 1862 1862
intro 4685
intro 4686
mp 1662 1862 4687
intro 4688
dne 4689
mp 1658 4684 4690
intro 4691
mp 1663 1862 1862
intro 4693
intro 4694
mp 1665 1862 4695
intro 4696
dne 4697
mp 1663 4692 4698
intro 4699
mp 1624 1862 1862
intro 4701
intro 4702
mp 1665 1862 4703
intro 4704
dne 4705
mp 1624 4700 4706
intro 4707
mp 1666 1862 1862
intro 4709
intro 4710
mp 1668 1862 4711
intro 4712
dne 4713
mp 1666 4708 4714
intro 4715
mp 1587 1862 1862
intro 4717
intro 4718
mp 1668 1862 4719
intro 4720
dne 4721
mp 1587 4716 4722
intro 4723
mp 1669 1862 1862
intro 4725
intro 4726
mp 1671 1862 4727
intro 4728
dne 4729
mp 1669 4724 4730
intro 4731
mp 1549 1862 1862
intro 4733
intro 4734
mp 1671 1862 4735
intro 4736
dne 4737
mp 1549 4732 4738
intro 4739
mp 1672 4740 1862
mp 4384 1862 4741
intro 4742
gen 4743
mp 1674 1862 4744
intro 4745
dne 4746
mp 4381 1862 4747
intro 4748
gen 4749
mp 1677 1862 4750
intro 4751
dne 4752
mp 4379 1862 4753
intro 4754
gen 4755
mp 1680 1862 4756
intro 4757
dne 4758
mp 4377 1862 4759
intro 4760
gen 4761
mp 1683 4375 4762
intro 4763
dne 4764
intro 4765
intro 4766
intro 4767
intro 4768
intro 4769
gen 4770
gen 4771
gen 4772
gen 4773
gen 4774
gen 4775
gen 4776
mp 1775 4365 4777
intro 4778
= 184 1534
imp 4780 89
all 4781
imp 4782 89
imp 4783 301
all 4784
all 4785
s 649
* 4787 5
s 4788
= 648 4789
imp 4790 89
all 4791
imp 4792 89
* 1 4789
+ 4794 142
= 17 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
imp 4802 89
imp 4786 4803
imp 4804 89
imp 4805 89
imp 262 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
= 751 4789
imp 4815 89
all 4816
imp 4817 89
+ 4794 127
= 17 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 4818 4824
imp 4825 89
imp 4826 89
imp 4786 4827
imp 4828 89
imp 4829 89
imp 262 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 119
imp 4814 4839
all 4840
all 4841
imp 1532 4842
all 4843
= 648 249
imp 4845 89
all 4846
imp 4847 89
+ 254 142
= 17 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4848 4854
imp 4855 89
imp 4856 89
imp 304 4857
imp 4858 89
imp 4859 89
imp 262 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 1415 119
imp 4868 4869
all 4870
all 4871
ind 1532
spec 1416 1 1862
mp 1415 4874 1862
refl 1
law 4876
subst 1382 1 51 4875 4877
spec 1416 5 1862
mp 4868 4879 1862
subst 1175 51 1 4878 4880
intro 4881
intro 4882
gen 4883
gen 4884
mp 4872 4873 4885
= 17 389
imp 4887 89
imp 1658 4888
imp 4889 89
imp 4890 89
all 4891
= 184 1734
imp 4893 89
all 4894
imp 4895 89
imp 4896 301
all 4897
all 4898
s 859
* 4900 5
s 4901
= 751 4902
imp 4903 89
all 4904
imp 4905 89
* 1 4902
+ 4907 127
= 17 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4906 4913
imp 4914 89
imp 4915 89
imp 4899 4916
imp 4917 89
imp 4918 89
imp 262 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
= 5 657
imp 4928 89
imp 3308 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4927 4934
spec 1485 17 1862
spec 4935 5 4936
mp 4814 4937 1862
= 17 657
imp 4939 89
imp 3308 4940
imp 4941 89
imp 4942 89
all 4943
= 648 4902
imp 4945 89
all 4946
imp 4947 89
+ 4907 142
= 17 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 4948 4954
imp 4955 89
imp 4956 89
imp 4899 4957
imp 4958 89
imp 4959 89
imp 262 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
= 184 1699
imp 4969 89
all 4970
imp 4971 89
imp 4972 301
all 4973
all 4974
s 1534
* 4976 5
s 4977
= 751 4978
imp 4979 89
all 4980
imp 4981 89
* 1 4978
+ 4983 127
= 17 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4982 4989
imp 4990 89
imp 4991 89
imp 4975 4992
imp 4993 89
imp 4994 89
imp 262 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
* 649 1
= 5 5004
imp 5005 89
imp 1892 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5003 5011
spec 1485 127 1862
spec 5012 5 5013
mp 4968 5014 1862
= 127 17
= 142 1
* 649 17
= 5018 1
mp 4939 1862 1862
intro 5020
intro 5021
mp 4941 1862 5022
intro 5023
dne 5024
subst 935 17 657 5025 4321
= 5018 5004
= 1558 1736
imp 5028 89
all 5029
imp 5030 89
+ 1741 450
= 17 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5031 5037
imp 5038 89
imp 5039 89
imp 1733 5040
imp 5041 89
imp 5042 89
imp 262 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 1892 1175
imp 5051 5052
imp 2625 119
imp 2020 5054
all 5055
spec 5056 5 1862
spec 5053 1 5057
= 127 654
imp 5059 89
imp 3339 5060
mp 3339 1862 1862
intro 5062
intro 5063
mp 5061 1862 5064
intro 5065
dne 5066
mp 3339 5058 5067
mp 3308 1862 1862
intro 5069
intro 5070
mp 4941 1862 5071
intro 5072
dne 5073
mp 3308 5068 5074
refl 654
law 5076
subst 5027 5 1 5075 5077
subst 5019 657 17 5026 5078
mp 5059 1862 1862
intro 5080
intro 5081
mp 5061 1862 5082
intro 5083
dne 5084
subst 5017 654 17 5079 5085
mp 5016 1862 5086
intro 5087
gen 5088
mp 4944 5015 5089
intro 5090
dne 5091
mp 37 1862 5092
intro 5093
gen 5094
mp 4892 4938 5095
intro 5096
dne 5097
intro 5098
intro 5099
gen 5100
gen 5101
intro 5102
gen 5103
mp 4844 4886 5104
mp 1533 4779 5105
intro 5106
= 128 183
imp 5108 89
all 5109
imp 5110 89
imp 1003 5111
imp 1441 5112
all 5113
imp 1501 5114
all 5115
= 25 0
imp 5117 89
all 5118
imp 5119 89
imp 1026 5120
imp 1415 5121
all 5122
ind 1501
= 70 51
imp 5125 89
all 5126
imp 5127 89
= 247 17
imp 5129 89
all 5130
imp 5131 89
imp 1381 955
imp 502 5133
all 5134
imp 5135 89
imp 5132 5136
imp 5137 89
spec 1390 5 1862
mp 5138 5139 1862
subst 1003 1 51 4875 1862
mp 5128 5140 5141
intro 5142
dne 5143
intro 5144
intro 5145
gen 5146
mp 5123 5124 5147
= 5 389
imp 5149 89
imp 1658 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 4838 5155
spec 1485 5 1862
spec 5156 1 5157
mp 1441 5158 1862
= 143 384
imp 5160 89
all 5161
imp 5162 89
= 1065 384
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
= 128 384
imp 5169 89
all 5170
imp 5171 89
= 3345 142
imp 5173 89
all 5174
imp 5175 89
imp 721 3349
imp 5176 5177
= 1542 17
imp 5179 89
all 5180
imp 5181 89
= 1542 5
imp 5183 89
all 5184
imp 5185 89
imp 123 5186
imp 5182 5187
all 5188
spec 140 127 1862
spec 5189 17 5190
spec 5178 183 5191
imp 3268 5176
imp 1658 5193
spec 5194 1 1862
mp 1475 5195 1862
= 1065 3539
imp 5197 89
all 5198
imp 5199 89
imp 5200 3260
imp 3260 5200
imp 5202 89
imp 5201 5203
= 59 647
imp 5205 89
all 5206
imp 5207 89
imp 5208 1321
imp 454 5209
all 5210
= 59 649
imp 5212 89
all 5213
imp 5214 89
imp 5215 1321
imp 369 5216
all 5217
* 647 17
= 59 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 369
imp 369 5223
imp 5225 89
imp 5224 5226
imp 5227 89
imp 5218 5228
= 59 859
imp 5230 89
all 5231
imp 5232 89
imp 5233 1321
imp 369 5234
all 5235
= 59 5018
imp 5237 89
all 5238
imp 5239 89
imp 5240 369
imp 369 5240
imp 5242 89
imp 5241 5243
imp 5244 89
imp 5236 5245
all 5246
spec 1497 183 1862
spec 5247 1 5248
spec 5229 127 5249
= 1032 647
imp 5251 89
all 5252
imp 5253 89
imp 1381 4566
imp 1285 5255
= 247 450
imp 5257 89
all 5258
imp 5259 89
all 5256
imp 5261 89
imp 5260 5262
mp 5261 1862 1862
intro 5264
intro 5265
mp 5263 1862 5266
intro 5267
dne 5268
spec 5256 1 5269
mp 454 5270 1862
mp 1381 5271 1862
subst 5215 1 142 5272 1862
mp 5254 1862 5273
intro 5274
dne 5275
intro 5276
intro 5277
gen 5278
mp 5211 5250 5279
mp 5201 1862 1862
intro 5281
intro 5282
mp 5204 5280 5283
intro 5284
dne 5285
subst 3268 5 1476 1862 1862
mp 5200 5286 5287
mp 3260 5196 5288
mp 147 5192 5289
spec 117 17 1862
mp 5172 5290 5291
mp 5163 1862 5292
intro 5293
= 183 0
imp 5295 89
imp 207 3349
imp 3268 5297
spec 1363 127 1862
spec 5298 183 5299
mp 5167 5300 1862
nz 17
law 5302
mp 5296 5301 5303
mp 5163 1862 5304
intro 5305
mp 5168 5294 5306
intro 5307
dne 5308
intro 5309
mp 1477 1862 1862
intro 5311
intro 5312
mp 1479 1862 5313
intro 5314
dne 5315
mp 1477 5310 5316
intro 5317
mp 1475 1862 1862
intro 5319
intro 5320
mp 1479 1862 5321
intro 5322
dne 5323
mp 1475 5318 5324
intro 5325
mp 1480 5326 1862
mp 5163 1862 5327
intro 5328
gen 5329
mp 1482 5159 5330
intro 5331
dne 5332
intro 5333
intro 5334
gen 5335
intro 5336
gen 5337
mp 5116 5148 5338
intro 5339
gen 5340
mp 1504 5107 5341
intro 5342
imp 1309 369
imp 369 1309
imp 5345 89
imp 5344 5346
imp 454 1321
imp 369 5348
all 5349
* 127 142
= 59 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 502
imp 502 5355
imp 5357 89
imp 5356 5358
imp 5359 89
imp 5350 5360
= 59 161
imp 5362 89
all 5363
imp 5364 89
imp 5365 583
imp 583 5365
imp 5367 89
imp 5366 5368
imp 5369 89
imp 1347 5370
all 5371
spec 1359 5 1862
spec 5372 17 5373
spec 5361 1 5374
mp 1489 5375 1862
mp 5344 1862 1862
intro 5377
intro 5378
mp 5347 5376 5379
intro 5380
dne 5381
spec 4069 5 4070
subst 1026 69 2337 5383 1862
mp 1309 5382 5384
intro 5385
mp 1490 1862 5386
= 1 434
refl 69
law 5389
subst 5388 69 2337 5383 5390
= 70 127
imp 5392 89
all 5393
imp 5394 89
= 70 163
imp 5396 89
all 5397
imp 5398 89
imp 5395 5399
spec 350 1 1862
spec 349 5 5401
spec 5400 17 5402
mp 369 5403 1862
subst 1026 2337 69 5391 5404
intro 5405
mp 1491 5387 5406
intro 5407
intro 5408
gen 5409
gen 5410
gen 5411
mp 1498 5343 5412
intro 5413
imp 4892 89
= 127 657
imp 5416 89
imp 3308 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
s 5018
= 7 5423
imp 5424 89
all 5425
imp 5426 89
* 1 5423
+ 5428 5
= 127 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5427 5434
imp 5435 89
imp 5436 89
all 5437
= 450 274
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 272 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
all 5448
spec 421 5 1862
spec 5449 1 5450
spec 419 127 5451
= 142 5004
imp 5453 89
imp 1892 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
spec 5457 1 1862
= 142 255
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 253 5465
imp 5466 89
= 598 274
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 272 5472
imp 5473 89
= 598 293
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 291 5479
imp 5480 89
imp 5474 5481
imp 1628 5482
all 5483
all 5484
= 184 1633
imp 5486 89
all 5487
imp 5488 89
+ 1638 17
= 142 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5489 5495
imp 5496 89
imp 5497 89
imp 5485 5498
imp 5499 89
imp 5500 89
imp 5467 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
spec 3306 17 1862
* 51 17
s 5508
= 247 5509
imp 5510 89
all 5511
imp 5512 89
* 1 5509
+ 5514 51
= 127 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 5513 5520
imp 5521 89
* 285 142
s 5523
= 284 5524
imp 5525 89
all 5526
imp 5527 89
* 1 5524
+ 5529 282
= 450 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5528 5535
imp 5536 89
imp 833 5537
imp 1445 5538
all 5539
all 5540
imp 5541 5437
imp 5542 89
imp 5543 89
imp 5522 5544
imp 5545 89
spec 5504 5 1862
mp 5522 1862 1862
= 751 1734
imp 5549 89
all 5550
imp 5551 89
= 7 470
imp 5553 89
all 5554
imp 5555 89
* 1 470
+ 5557 5
= 598 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
imp 5556 5563
imp 5564 89
+ 3540 1
* 4286 450
s 5567
= 5566 5568
imp 5569 89
all 5570
imp 5571 89
* 1 5568
+ 5573 3539
= 598 5574
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 5572 5579
imp 5580 89
imp 5565 5581
imp 5552 5582
* 285 598
s 5584
= 284 5585
imp 5586 89
all 5587
imp 5588 89
* 1 5585
+ 5590 282
= 605 5591
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 5589 5596
imp 5597 89
imp 614 5598
imp 4972 5599
all 5600
spec 5601 5 1862
spec 5583 1 5602
= 2394 1534
imp 5604 89
all 5605
imp 5606 89
= 751 776
imp 5608 89
all 5609
imp 5610 89
= 2485 5
imp 5612 89
all 5613
imp 5614 89
= 751 5
imp 5616 89
all 5617
imp 5618 89
imp 5615 5619
imp 5611 5620
= 648 17
imp 5622 89
all 5623
imp 5624 89
= 648 5
imp 5626 89
all 5627
imp 5628 89
imp 123 5629
imp 5625 5630
all 5631
spec 140 6 1862
spec 5632 598 5633
spec 5621 859 5634
mp 1445 5635 1862
spec 117 598 1862
mp 5607 5636 5637
mp 4783 5603 5638
mp 833 5639 1862
intro 5640
intro 5641
gen 5642
gen 5643
mp 5541 1862 5644
mp 5436 5645 1862
intro 5646
mp 5543 5548 5647
intro 5648
mp 5546 5547 5649
intro 5650
mp 5506 5507 5651
intro 5652
mp 3308 1862 5653
+ 1450 1
* 4787 17
s 5656
= 5655 5657
imp 5658 89
all 5659
imp 5660 89
* 1 5657
+ 5662 1449
= 127 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 5661 5668
imp 5669 89
= 648 5657
imp 5671 89
all 5672
imp 5673 89
+ 5662 142
= 127 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5674 5680
imp 5681 89
* 4900 127
s 5683
= 1558 5684
imp 5685 89
all 5686
imp 5687 89
* 1 5684
+ 5689 450
= 142 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5688 5695
imp 5696 89
= 7 5684
imp 5698 89
all 5699
imp 5700 89
+ 5689 5
= 142 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5701 5707
imp 5708 89
imp 5709 5017
imp 5697 5710
* 4976 142
s 5712
= 184 5713
imp 5714 89
all 5715
imp 5716 89
* 1 5713
+ 5718 17
= 450 5719
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5717 5724
imp 5725 89
= 7 5713
imp 5727 89
all 5728
imp 5729 89
+ 5718 5
= 450 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 5730 5736
imp 5737 89
imp 5738 119
imp 5726 5739
all 5740
= 184 470
imp 5742 89
all 5743
imp 5744 89
+ 5557 17
= 598 5746
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
imp 5745 5751
imp 5752 89
imp 5565 119
imp 5753 5754
all 5755
all 5756
= 605 548
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 546 5762
imp 5763 89
= 605 703
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 702 5769
imp 5770 89
imp 5771 119
imp 5764 5772
all 5773
all 5774
all 5775
spec 716 17 1862
spec 5776 5 5777
spec 5757 647 5778
spec 5741 127 5779
spec 5711 657 5780
mp 5682 5781 1862
= 1558 649
imp 5783 89
all 5784
imp 5785 89
= 2479 859
imp 5787 89
all 5788
imp 5789 89
* 859 127
s 5791
= 7 5792
imp 5793 89
all 5794
imp 5795 89
* 1 5792
+ 5797 5
= 142 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5796 5803
imp 5804 89
+ 1633 1
= 5806 5684
imp 5807 89
all 5808
imp 5809 89
+ 5689 1632
= 142 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5810 5816
imp 5817 89
imp 5805 5818
imp 5790 5819
imp 4783 5538
all 5821
spec 5822 142 1862
spec 5820 1 5823
spec 107 647 1862
mp 5786 5824 5825
mp 5436 5826 1862
mp 5670 5782 5827
mp 5416 5654 5828
intro 5829
mp 5419 5460 5830
intro 5831
mp 5459 1862 5832
intro 5833
gen 5834
mp 5438 5452 5835
intro 5836
dne 5837
intro 5838
mp 1429 1862 1862
intro 5840
intro 5841
mp 1431 1862 5842
intro 5843
dne 5844
mp 1429 5839 5845
intro 5846
mp 866 1862 1862
intro 5848
intro 5849
mp 1431 1862 5850
intro 5851
dne 5852
mp 866 5847 5853
intro 5854
mp 1432 1862 1862
intro 5856
intro 5857
mp 1434 1862 5858
intro 5859
dne 5860
mp 1432 5855 5861
intro 5862
mp 262 1862 1862
intro 5864
intro 5865
mp 1434 1862 5866
intro 5867
dne 5868
mp 262 5863 5869
intro 5870
mp 1435 5871 1862
mp 5422 1862 5872
intro 5873
gen 5874
mp 1437 1862 5875
intro 5876
dne 5877
mp 5415 1862 5878
intro 5879
gen 5880
mp 1440 1862 5881
intro 5882
dne 5883
intro 5884
gen 5885
gen 5886
mp 1486 5414 5887
intro 5888
= 5 51
= 17 51
= 648 5509
imp 5892 89
all 5893
imp 5894 89
+ 5514 142
= 127 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 5895 5901
imp 5902 89
= 7 5509
imp 5904 89
all 5905
imp 5906 89
+ 5514 5
= 127 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5907 5913
imp 5914 89
= 127 1
imp 5915 5916
imp 5903 5917
* 51 127
s 5919
= 184 5920
imp 5921 89
all 5922
imp 5923 89
* 1 5920
+ 5925 17
= 142 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5924 5931
imp 5932 89
= 7 5920
imp 5934 89
all 5935
imp 5936 89
+ 5925 5
= 142 5938
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 5937 5943
imp 5944 89
imp 5945 119
imp 5933 5946
all 5947
= 598 548
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 546 5953
imp 5954 89
= 598 703
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 702 5960
imp 5961 89
imp 5962 119
imp 5955 5963
all 5964
all 5965
all 5966
spec 716 5 1862
spec 5967 1 5968
spec 714 0 5969
spec 5948 17 5970
spec 5918 51 5971
mp 1403 5972 1862
mp 262 5973 1862
intro 5974
mp 1403 1862 1862
intro 5976
intro 5977
mp 1405 1862 5978
intro 5979
dne 5980
mp 1403 5975 5981
intro 5982
mp 304 1862 1862
intro 5984
intro 5985
mp 1405 1862 5986
intro 5987
dne 5988
mp 304 5983 5989
intro 5990
mp 1406 1862 1862
intro 5992
intro 5993
mp 1408 1862 5994
intro 5995
dne 5996
mp 1406 5991 5997
intro 5998
mp 1408 1862 5866
intro 6000
dne 6001
mp 262 5999 6002
intro 6003
mp 1409 6004 1862
mp 5891 1862 6005
intro 6006
gen 6007
mp 1411 1862 6008
intro 6009
dne 6010
mp 5890 1862 6011
intro 6012
gen 6013
mp 1414 1862 6014
intro 6015
dne 6016
intro 6017
gen 6018
mp 1417 5889 6019
intro 6020
= 51 1
imp 6022 89
imp 1380 6023
spec 204 51 1862
spec 6024 1 6025
mp 1380 1862 1862
intro 6027
intro 6028
mp 1387 1862 6029
intro 6030
dne 6031
mp 1380 6026 6032
subst 1382 1 51 1862 4877
mp 6022 6033 6034
intro 6035
spec 1375 1 1862
mp 1332 6037 1862
mp 1321 6036 6038
intro 6039
intro 6040
gen 6041
mp 1391 6021 6042
intro 6043
spec 1373 1 1862
spec 1372 51 6045
mp 1332 6046 1862
spec 97 1 1862
mp 97 6047 6048
intro 6049
gen 6050
mp 1376 6044 6051
intro 6052
imp 954 89
imp 365 1175
imp 136 6055
spec 229 5 1862
spec 6056 1 6057
imp 207 136
imp 1003 6059
spec 1363 5 1862
spec 6060 1 6061
mp 1026 6062 1862
mp 207 6063 1862
mp 123 6058 6064
spec 1363 1 1862
spec 1362 5 6066
mp 369 6067 1862
mp 6054 6068 1862
mp 219 6065 6069
mp 119 1862 6070
intro 6071
subst 955 5 0 1862 4028
subst 119 0 5 6073 1862
intro 6074
= 48 17
imp 6076 89
all 6077
imp 6078 89
spec 1369 5 1862
subst 502 1 0 1862 1862
mp 6079 6080 6081
mp 954 6075 6082
subst 1382 1 5 6083 4877
mp 119 1862 6084
intro 6085
mp 207 6072 6086
intro 6087
dne 6088
mp 119 1862 6089
intro 6090
subst 1382 1 0 1862 4877
subst 1175 0 1 6092 1862
intro 6093
spec 1369 1 1862
subst 369 5 0 1862 1862
mp 1368 6095 6096
mp 206 6094 6097
mp 119 1862 6098
intro 6099
mp 6054 6091 6100
intro 6101
dne 6102
intro 6103
intro 6104
gen 6105
gen 6106
mp 1374 6053 6107
intro 6108
spec 49 1 1862
* 0 5
= 1 6111
refl 48
law 6113
subst 6112 48 5 1862 6114
subst 1175 48 0 6110 6115
mp 954 1862 6116
intro 6117
gen 6118
mp 1367 1862 6119
intro 6120
dne 6121
intro 6122
gen 6123
mp 1370 6109 6124
intro 6125
+ 163 1
= 6127 17
imp 6128 89
all 6129
imp 6130 89
= 128 163
imp 6132 89
all 6133
imp 6134 89
= 143 161
imp 6136 89
all 6137
imp 6138 89
= 162 5
imp 6140 89
all 6141
imp 6142 89
imp 6143 721
imp 6139 6144
= 3345 17
imp 6146 89
all 6147
imp 6148 89
imp 123 3349
imp 6149 6150
all 6151
spec 140 17 1862
spec 6152 70 6153
spec 6145 5 6154
= 143 1063
imp 6156 89
all 6157
imp 6158 89
imp 330 6159
spec 360 17 1862
spec 6160 1 6161
= 0 1
imp 6163 89
imp 6164 330
imp 112 6165
spec 225 0 1862
spec 6166 1 6167
spec 112 1 1862
mp 112 6168 6169
refl 0
law 6171
subst 206 0 1 1862 6172
mp 206 1862 6173
intro 6174
mp 6164 6170 6175
mp 330 6162 6176
mp 6135 6155 6177
= 163 1
imp 6179 6143
spec 125 70 1862
spec 6180 5 6181
mp 1023 6182 1862
mp 6131 6178 6183
intro 6184
* 17 0
mul0 17
law 6187
= 163 339
refl 70
law 6190
subst 6189 1 0 1862 6191
subst 6179 6186 0 6188 6192
= 1 163
subst 6194 70 5 1862 6191
subst 1175 70 0 6193 6195
mp 954 1862 6196
intro 6197
mp 207 6185 6198
mp 132 1862 6199
intro 6200
gen 6201
mp 1025 1862 6202
intro 6203
dne 6204
intro 6205
intro 6206
gen 6207
gen 6208
mp 1364 6126 6209
intro 6210
* 17 51
spec 53 17 1862
= 59 163
imp 6214 89
all 6215
imp 6216 89
imp 502 1332
imp 369 6218
all 6219
imp 6220 89
imp 1328 6221
imp 6222 89
imp 6223 89
imp 97 6224
imp 6225 89
= 55 127
imp 6227 89
all 6228
imp 6229 89
imp 583 1332
imp 502 6231
all 6232
imp 6233 89
imp 6230 6234
imp 6235 89
imp 6236 89
imp 1328 6237
imp 6238 89
= 59 1159
imp 6240 89
all 6241
imp 6242 89
* 142 51
= 59 6244
imp 6245 89
all 6246
imp 6247 89
imp 6243 6248
imp 5365 6249
imp 6239 6250
= 55 142
imp 6252 89
all 6253
imp 6254 89
imp 454 1332
imp 583 6256
all 6257
imp 6258 89
imp 6255 6259
imp 6260 89
imp 6261 89
imp 6230 6262
imp 6263 89
= 59 6212
imp 6265 89
all 6266
imp 6267 89
imp 1304 6268
imp 1309 6269
imp 6264 6270
all 6271
imp 1285 583
imp 454 6273
all 6274
imp 6275 89
imp 1277 6276
imp 6277 89
imp 6278 89
imp 1281 6279
imp 6280 89
imp 1299 1309
imp 1304 6282
imp 6281 6283
all 6284
all 6285
spec 1316 1 1862
spec 1315 5 6287
spec 6286 51 6288
spec 6272 17 6289
spec 6251 1 6290
spec 1343 1 1862
spec 1342 5 6292
mp 1347 6293 1862
mp 6226 6291 6294
= 2328 70
spec 6215 17 1862
subst 6194 70 2328 4071 6191
mp 6296 6297 6298
intro 6299
mp 6217 6295 6300
mp 1351 6301 1862
subst 1026 6212 17 6213 6302
intro 6303
mp 1352 1862 6304
= 70 142
imp 6306 89
all 6307
imp 6308 89
= 70 1063
imp 6310 89
all 6311
imp 6312 89
imp 6309 6313
spec 349 17 5401
spec 6314 5 6315
mp 502 6316 1862
intro 6317
mp 1353 6305 6318
intro 6319
intro 6320
gen 6321
gen 6322
gen 6323
mp 1360 6211 6324
intro 6325
spec 97 5 1862
mp 1328 1862 6327
mp 97 1862 6048
spec 1319 1 1862
spec 1318 51 6330
imp 583 1345
spec 6332 1 1862
mp 502 6333 1862
mp 369 6334 1862
mp 1321 6331 6335
intro 6336
intro 6337
gen 6338
mp 1335 6329 6339
intro 6340
mp 1338 6328 6341
intro 6342
intro 6343
gen 6344
gen 6345
mp 1344 6326 6346
intro 6347
spec 92 5 1862
subst 1003 5 1 1862 6349
intro 6350
gen 6351
gen 6352
mp 1320 6348 6353
intro 6354
* 127 598
= 59 6356
imp 6357 89
all 6358
imp 6359 89
* 127 450
= 59 6361
imp 6362 89
all 6363
imp 6364 89
* 142 605
= 59 6366
imp 6367 89
all 6368
imp 6369 89
* 142 598
= 59 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 369
imp 6370 6376
all 6377
imp 6378 89
imp 6365 6379
imp 6380 89
imp 6381 89
imp 6360 6382
imp 6383 89
imp 6384 89
all 6385
* 450 776
= 59 6387
imp 6388 89
all 6389
imp 6390 89
imp 6391 974
all 6392
imp 6393 89
imp 369 6394
imp 6395 89
imp 6396 89
imp 6370 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
spec 1252 2308 1862
spec 6402 2302 6403
= 70 5351
imp 6405 89
all 6406
imp 6407 89
= 339 6361
imp 6409 89
all 6410
imp 6411 89
= 339 6356
imp 6413 89
all 6414
imp 6415 89
mp 6381 1862 1862
intro 6417
intro 6418
mp 6383 1862 6419
intro 6420
dne 6421
mp 6378 1862 1862
intro 6423
intro 6424
mp 6380 6422 6425
intro 6426
dne 6427
spec 6377 17 6428
= 1295 1295
spec 6414 450 1862
refl 1295
law 6432
mp 6430 6431 6433
intro 6434
mp 6416 6429 6435
= 1300 1300
spec 6410 142 1862
refl 1300
law 6439
mp 6437 6438 6440
intro 6441
mp 6412 6436 6442
* 142 450
= 339 6444
imp 6445 89
all 6446
imp 6447 89
= 70 6444
imp 6449 89
all 6450
imp 6451 89
imp 1003 3260
imp 1090 6453
all 3270
spec 1257 17 1862
spec 6455 5 6456
spec 6454 5351 6457
= 339 6371
imp 6459 89
all 6460
imp 6461 89
= 339 6366
imp 6463 89
all 6464
imp 6465 89
* 450 605
= 59 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 502
imp 6391 6472
= 70 6371
imp 6474 89
all 6475
imp 6476 89
all 6473
imp 6478 89
imp 6477 6479
= 70 6366
imp 6481 89
all 6482
imp 6483 89
imp 6480 89
imp 6485 89
imp 6484 6486
mp 6485 1862 1862
intro 6488
intro 6489
mp 6487 1862 6490
intro 6491
dne 6492
mp 6478 1862 1862
intro 6494
intro 6495
mp 6480 6493 6496
intro 6497
dne 6498
spec 6473 17 6499
mp 6466 6500 1862
mp 6462 6501 1862
mp 343 6458 6502
* 450 598
= 59 6504
imp 6505 89
all 6506
imp 6507 89
* 1920 1
= 6509 1030
imp 6510 89
all 6511
imp 6512 89
imp 1026 6513
* 1931 1
* 598 5
= 6515 6516
imp 6517 89
all 6518
imp 6519 89
imp 1026 6520
all 6521
spec 1266 127 1862
spec 6522 1 6523
spec 6514 142 6524
= 59 605
imp 6526 89
all 6527
imp 6528 89
= 59 776
imp 6530 89
all 6531
imp 6532 89
imp 6529 1285
imp 6533 6534
= 1032 598
imp 6536 89
all 6537
imp 6538 89
all 6535
imp 6540 89
imp 6539 6541
= 1032 605
imp 6543 89
all 6544
imp 6545 89
imp 6542 89
imp 6547 89
imp 6546 6548
mp 6547 1862 1862
intro 6550
intro 6551
mp 6549 1862 6552
intro 6553
dne 6554
mp 6540 1862 1862
intro 6556
intro 6557
mp 6542 6555 6558
intro 6559
dne 6560
spec 6535 1 6561
* 1063 1
= 6563 6366
imp 6564 89
all 6565
imp 6566 89
imp 1212 89
imp 1540 89
imp 6513 1026
imp 6569 6570
imp 2633 89
imp 6520 1026
imp 6572 6573
all 6574
spec 1272 127 1862
spec 6575 1 6576
spec 6571 598 6577
mp 6568 6578 1862
= 1 1063
subst 6580 339 5 1862 4325
mp 6484 1862 1862
intro 6582
intro 6583
mp 6487 1862 6584
intro 6585
dne 6586
subst 6391 5 339 6581 6587
mp 6567 6579 6588
mp 6529 6562 6589
= 6563 6371
imp 6591 89
all 6592
imp 6593 89
spec 6571 450 6577
mp 6568 6595 1862
mp 6477 1862 1862
intro 6597
intro 6598
mp 6480 6493 6599
intro 6600
dne 6601
subst 6471 5 339 6581 6602
mp 6594 6596 6603
mp 1285 6590 6604
mp 454 6525 6605
subst 6508 339 5 1862 6606
mp 6452 6503 6607
mp 6448 1862 6608
intro 6609
gen 6610
mp 1002 6443 6611
intro 6612
dne 6613
mp 6408 1862 6614
intro 6615
gen 6616
mp 6386 6404 6617
intro 6618
dne 6619
mp 1309 1862 6620
intro 6621
= 1 1305
= 2306 0
spec 49 17 1862
subst 6624 0 5 6073 6625
refl 2337
law 6627
subst 6623 2337 0 6626 6628
spec 102 1 1862
subst 1026 0 2337 6629 6630
mp 1309 1862 6631
intro 6632
mp 6054 6622 6633
intro 6634
dne 6635
intro 6636
intro 6637
intro 6638
gen 6639
gen 6640
gen 6641
gen 6642
gen 6643
mp 1317 6355 6644
intro 6645
spec 341 1 1862
= 142 208
imp 6648 89
all 6649
spec 213 127 1862
mp 6568 6651 1862
= 163 17
* 163 208
= 6654 235
* 161 208
* 127 208
= 6656 6657
= 161 127
imp 6658 6659
* 450 127
* 6661 208
= 6662 236
= 6661 5
imp 6663 6664
all 6665
spec 244 163 1862
spec 6666 17 6667
spec 6660 1 6668
* 161 1
= 6670 339
* 161 450
= 6672 1
* 1159 5
* 4382 17
= 6675 1
spec 4061 17 4062
subst 6676 161 1300 6677 1862
* 5 5351
= 1 6675
* 5351 5
* 6444 17
= 6682 1
* 127 2308
* 142 1295
= 6685 1
* 2302 142
* 1300 1
* 17 1065
= 6688 6689
* 163 1
* 127 59
= 6691 6692
all 6693
spec 86 5 1862
spec 6694 127 6695
spec 6690 142 6696
* 163 142
= 6672 4060
refl 6698
law 6700
subst 6699 163 2302 2317 6701
= 1 6672
* 142 70
= 6670 6704
* 1030 1
* 450 59
= 6706 6707
all 6708
spec 86 127 1862
spec 6709 5 6710
spec 6705 142 6711
subst 6703 6698 6684 6712 6701
subst 6686 6698 6687 6702 6713
subst 6686 6687 6679 6697 6714
* 127 1063
* 142 1920
= 6717 1065
spec 4061 5 4062
refl 6716
law 6720
subst 6718 1063 2308 6719 6721
* 6444 1
* 142 1032
= 6723 6724
spec 6709 142 6710
spec 6725 5 6726
subst 6683 6716 6684 6722 6727
subst 6683 6684 6679 6715 6728
= 6675 2328
spec 4061 127 4062
refl 6674
law 6732
subst 6730 1159 5351 6731 6733
subst 6676 6681 6679 6729 6734
subst 6680 6674 6679 6735 6733
subst 6673 6687 6679 6697 6702
subst 6673 6679 6674 6736 6737
subst 6673 6674 1300 6678 6738
subst 6671 142 208 1862 6739
mp 6655 6669 6740
mp 6653 1862 6741
intro 6742
gen 6743
mp 6650 6652 6744
intro 6745
dne 6746
mp 1023 6647 6747
intro 6748
mp 343 1862 6749
intro 6750
gen 6751
mp 1262 1862 6752
intro 6753
dne 6754
intro 6755
intro 6756
gen 6757
gen 6758
gen 6759
mp 1273 6646 6760
intro 6761
* 1159 1
= 6763 161
imp 6764 89
all 6765
imp 6766 89
spec 6765 1 1862
= 6674 1
* 127 70
* 142 163
= 6771 1065
refl 6770
law 6773
subst 6772 70 5 1862 6774
* 1 1305
= 1 6771
= 6771 1
* 127 2328
* 142 2302
= 6780 1
* 1 434
* 5 1159
= 6783 59
spec 2315 17 2316
refl 6782
law 6786
subst 6784 434 1305 6785 6787
* 2306 17
spec 2323 17 2325
* 339 17
* 1063 127
= 6792 2306
refl 6791
law 6794
subst 6793 339 2306 2330 6795
= 1 6792
* 142 59
= 6563 6798
spec 6709 1 6710
spec 6799 17 6800
subst 6797 6791 6779 6801 6795
subst 6781 6791 6789 6796 6802
subst 6781 6789 6782 6790 6803
subst 6781 6782 6776 6788 6804
subst 6772 70 2328 4071 6774
subst 6778 6779 6776 6805 6806
subst 6777 6770 6776 6807 6774
* 1305 1
= 6681 1
* 17 2306
= 6684 1
* 2328 127
* 2302 1
* 5 339
= 6814 6815
spec 85 17 2324
spec 6816 127 6817
* 70 127
= 6698 2314
refl 6819
law 6821
subst 6820 70 2328 4071 6822
= 1 6698
all 6799
spec 86 17 1862
spec 6825 1 6826
spec 6693 127 6827
subst 6824 6819 6811 6828 6822
subst 6812 6819 6813 6823 6829
subst 6812 6813 6776 6818 6830
* 17 339
= 6716 339
refl 6832
law 6834
subst 6833 339 2306 2330 6835
* 5351 1
* 127 1065
= 6837 6838
spec 6825 127 6826
spec 6839 1 6840
subst 6810 6832 6811 6836 6841
subst 6810 6811 6776 6831 6842
= 6674 64
refl 1259
law 6845
subst 6844 434 1305 6785 6846
subst 6769 6809 6776 6843 6847
subst 6769 6776 6770 6808 6848
subst 6769 6770 163 6775 6849
mp 1260 6768 6850
intro 6851
mp 6767 1862 6852
intro 6853
gen 6854
mp 1025 1862 6855
intro 6856
dne 6857
intro 6858
gen 6859
gen 6860
gen 6861
mp 1267 6762 6862
intro 6863
= 1032 127
imp 6865 89
all 6866
imp 6867 89
= 6798 17
spec 6866 59 1862
* 450 69
= 6871 1
* 1920 5
= 6873 1
= 6873 64
refl 6563
law 6876
subst 6875 1063 127 1862 6877
subst 6874 339 17 1862 6878
= 1 6873
* 450 70
= 6509 6881
* 6516 1
* 598 59
= 6883 6884
all 6885
spec 86 142 1862
spec 6886 5 6887
spec 6882 1 6888
subst 6880 6563 6798 6889 6877
subst 6872 6563 17 6879 6890
mp 6869 6870 6891
intro 6892
mp 6868 1862 6893
intro 6894
gen 6895
mp 342 1862 6896
intro 6897
dne 6898
mp 3256 1862 6899
intro 6900
gen 6901
mp 342 1862 6902
intro 6903
dne 6904
intro 6905
intro 6906
gen 6907
gen 6908
gen 6909
mp 1258 6864 6910
intro 6911
= 25 17
imp 6913 89
all 6914
imp 6915 89
= 128 127
imp 6917 89
all 6918
imp 6919 89
imp 454 974
all 6921
imp 6922 89
imp 369 6923
imp 6924 89
imp 6925 89
imp 583 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6920 6931
= 25 142
imp 6933 89
all 6934
imp 6935 89
imp 6936 1247
all 6937
spec 1250 5 1862
spec 6938 5 6939
spec 6932 1 6940
spec 107 5 1862
mp 6916 6941 6942
gen 6943
gen 6944
mp 1253 6912 6945
intro 6946
= 25 384
imp 6948 89
all 6949
imp 6950 89
imp 6951 1247
all 6952
all 6953
imp 1250 6954
all 6955
imp 5120 1247
all 6957
all 6958
ind 1250
imp 502 910
all 6961
imp 6962 89
imp 92 6963
imp 6964 89
imp 6965 89
imp 369 6966
imp 6967 89
spec 1245 1 1862
= 70 17
imp 6970 89
all 6971
imp 6972 89
imp 502 502
imp 369 6974
all 6975
imp 6976 89
imp 6973 6977
imp 6978 89
imp 6979 89
imp 1026 6980
imp 6981 89
spec 908 5 1862
mp 5120 6983 1862
subst 955 5 0 6984 4028
spec 918 1 1862
subst 6982 0 5 6985 6986
mp 6968 6969 6987
intro 6988
intro 6989
gen 6990
gen 6991
mp 6959 6960 6992
imp 934 1382
= 937 17
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 509 6999
imp 7000 89
imp 579 7001
imp 7002 89
imp 6994 7003
imp 7004 89
imp 7005 89
all 7006
spec 972 1 1862
spec 971 5 7008
imp 1238 89
all 7010
imp 7011 89
imp 1116 89
all 7013
= 25 450
imp 7015 89
all 7016
imp 7017 89
imp 7018 1247
= 25 598
imp 7020 89
all 7021
imp 7022 89
imp 7023 1247
all 7024
spec 7025 1 1862
spec 7019 17 7026
= 7 647
imp 7028 89
all 7029
imp 7030 89
spec 353 1 1862
spec 352 127 7032
= 128 647
imp 7034 89
all 7035
imp 7036 89
imp 721 201
imp 1218 7038
= 751 17
imp 7040 89
all 7041
imp 7042 89
imp 123 5619
imp 7043 7044
all 7045
spec 140 208 1862
spec 7046 17 7047
spec 7039 384 7048
mp 7002 1862 1862
intro 7050
intro 7051
mp 7004 1862 7052
intro 7053
dne 7054
= 0 17
imp 7056 89
= 2 127
imp 7058 89
all 7059
imp 7060 89
spec 6166 17 6167
spec 112 17 1862
mp 7061 7062 7063
subst 206 0 17 1862 6172
mp 934 1862 7065
intro 7066
mp 7057 7064 7067
mp 579 7055 7068
mp 509 1862 1862
intro 7070
intro 7071
mp 7000 7069 7072
intro 7073
dne 7074
mp 509 7049 7075
mp 7037 7076 1862
mp 7031 7033 7077
mp 449 7027 7078
imp 1285 1100
all 7080
imp 7081 89
imp 583 7082
imp 7083 89
imp 7084 89
imp 454 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
spec 7088 1 1862
= 17 127
imp 1540 7092
+ 1032 127
= 7094 142
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 1158 7099
imp 7100 89
imp 3284 7101
imp 7102 89
imp 7093 7103
imp 7104 89
imp 1285 369
imp 583 7106
all 7107
imp 7108 89
imp 454 7109
imp 7110 89
imp 7111 89
imp 502 7112
imp 7113 89
imp 7114 7087
imp 7105 7115
= 5 142
imp 2633 7117
= 317 598
imp 7119 89
all 7120
imp 7121 89
+ 1864 17
= 7123 450
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 769 7128
imp 7129 89
imp 7122 7130
imp 7131 89
imp 7118 7132
imp 7133 89
imp 6529 369
imp 502 7135
all 7136
imp 7137 89
imp 1285 7138
imp 7139 89
imp 7140 89
imp 369 7141
imp 7142 89
imp 6529 7106
all 7144
imp 7145 89
imp 454 7146
imp 7147 89
imp 7148 89
imp 1285 7149
imp 7150 89
imp 7143 7151
imp 7134 7152
all 7153
imp 2761 1213
= 317 605
imp 7156 89
all 7157
imp 7158 89
+ 1896 17
= 7160 127
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 1445 7165
imp 7166 89
imp 7159 7167
imp 7168 89
imp 7155 7169
imp 7170 89
imp 6533 369
imp 502 7172
all 7173
imp 7174 89
imp 6529 7175
imp 7176 89
imp 7177 89
imp 369 7178
imp 7179 89
imp 6533 983
all 7181
imp 7182 89
imp 502 7183
imp 7184 89
imp 7185 89
imp 6529 7186
imp 7187 89
imp 7180 7188
imp 7171 7189
all 7190
all 7191
spec 1243 127 1862
spec 7192 17 7193
spec 7154 5 7194
spec 7116 1 7195
mp 1230 7196 1862
mp 1116 7197 1862
mp 1238 7091 7198
intro 7199
mp 7090 1862 7200
intro 7201
gen 7202
mp 7014 7079 7203
intro 7204
dne 7205
mp 7012 1862 7206
intro 7207
gen 7208
mp 7007 7009 7209
intro 7210
dne 7211
mp 1247 1862 7212
intro 7213
subst 6982 0 5 6073 6986
mp 6968 6969 7215
intro 7216
mp 1247 1862 7217
intro 7218
mp 6054 7214 7219
intro 7220
dne 7221
intro 7222
gen 7223
gen 7224
intro 7225
gen 7226
mp 6956 6993 7227
mp 1251 6947 7228
intro 7229
imp 454 7106
all 7231
imp 7232 89
imp 454 7233
imp 7234 89
imp 7235 89
imp 583 7236
imp 7237 89
imp 7238 7087
imp 1285 974
all 7240
imp 7241 89
imp 369 7242
imp 7243 89
imp 7244 89
imp 454 7245
imp 7246 89
imp 502 7106
all 7248
imp 7249 89
imp 454 7250
imp 7251 89
imp 7252 89
imp 369 7253
imp 7254 89
imp 7247 7255
all 7256
spec 994 17 1862
spec 7257 127 7258
spec 7239 1 7259
+ 142 1032
= 1041 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
+ 142 6516
+ 450 1864
= 7269 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7114 7238
imp 7277 7278
* 605 5
+ 450 7280
+ 127 1896
= 7281 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 454 7135
all 7290
imp 7291 89
imp 1285 7292
imp 7293 89
imp 7294 89
imp 583 7295
imp 7296 89
imp 7297 7143
imp 7289 7298
all 7299
* 776 5
+ 142 7301
+ 127 1901
= 7302 7303
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 583 7172
all 7311
imp 7312 89
imp 6529 7313
imp 7314 89
imp 7315 89
imp 502 7316
imp 7317 89
imp 7318 7180
imp 7310 7319
all 7320
all 7321
spec 1121 127 1862
spec 7322 5 7323
spec 7300 17 7324
spec 7279 1 7325
imp 1540 935
+ 1032 5
= 7328 142
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
imp 1168 7333
imp 7334 89
imp 3284 7335
imp 7336 89
imp 7327 7337
imp 7338 89
+ 17 6516
= 7340 7270
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7339 7347
= 1 142
imp 954 7349
= 957 450
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 465 7355
imp 7356 89
imp 326 7357
imp 7358 89
imp 7350 7359
imp 7360 89
+ 598 339
= 1014 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7361 7369
all 7370
spec 1210 17 1862
spec 7371 127 7372
spec 7348 5 7373
mp 1230 7374 1862
mp 7268 7326 7375
mp 1116 7376 1862
mp 1108 7260 7377
intro 7378
intro 7379
gen 7380
gen 7381
gen 7382
gen 7383
mp 1244 7230 7384
intro 7385
imp 934 206
= 6127 142
imp 7388 89
imp 1127 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 579 7394
imp 7395 89
imp 7387 7396
imp 7397 89
imp 7398 89
all 7399
= 920 450
imp 7401 89
imp 509 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 326 7407
imp 7408 89
imp 1145 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
spec 1153 17 1862
spec 7414 5 7415
+ 450 1065
= 1064 7417
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
spec 7422 1 1862
+ 5 70
+ 127 6186
= 7426 7427
spec 1202 0 1862
= 1014 1
+ 163 17
= 7431 1
* 127 0
+ 142 7433
= 1 7434
= 7434 1
+ 127 0
add0 127
law 7438
= 7434 143
refl 7427
law 7441
subst 7440 6186 0 6188 7442
subst 7436 7437 127 7439 7443
subst 7435 7427 127 7444 7442
= 5 127
imp 934 7446
+ 339 17
= 7448 142
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 826 7453
imp 7454 89
imp 579 7455
imp 7456 89
imp 7447 7457
imp 7458 89
imp 1212 954
= 162 450
imp 7461 89
imp 1168 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 445 7467
imp 7468 89
imp 7460 7469
imp 7470 89
imp 1212 7349
+ 1065 5
= 7473 450
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 1127 7478
imp 7479 89
imp 445 7480
imp 7481 89
imp 7472 7482
imp 7483 89
imp 7484 7388
imp 7471 7485
imp 1540 954
= 7 598
imp 7488 89
all 7489
imp 7490 89
+ 1920 1
= 7492 598
imp 7493 89
imp 7491 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 3284 7499
imp 7500 89
imp 7487 7501
imp 7502 89
imp 1540 4566
= 7328 598
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 1168 7509
imp 7510 89
imp 3284 7511
imp 7512 89
imp 7504 7513
imp 7514 89
imp 7515 1170
imp 7503 7516
all 7517
= 1128 605
imp 7519 89
imp 1127 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 579 7525
imp 7526 89
imp 1123 7527
imp 7528 89
imp 934 4501
= 937 605
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 509 7535
imp 7536 89
imp 579 7537
imp 7538 89
imp 7530 7539
imp 7540 89
= 920 598
imp 7541 7542
imp 7529 7543
all 7544
all 7545
spec 1198 127 1862
spec 7546 17 7547
spec 7518 1 7548
spec 7486 5 7549
mp 7398 7550 1862
mp 7459 7551 1862
subst 7432 127 7427 7445 7552
+ 2328 5
= 1 7431
= 7431 42
refl 957
law 7557
subst 7556 70 2328 4071 7558
subst 7555 957 7554 7559 7558
+ 5 2328
spec 3998 2328 3999
= 1014 25
refl 7426
law 7564
subst 7563 70 2328 4071 7565
subst 7430 7561 7554 7562 7566
subst 7430 7554 957 7560 7567
subst 7430 957 7427 7553 7568
mp 7428 7429 7569
intro 7570
mp 1204 7425 7571
intro 7572
mp 7424 1862 7573
intro 7574
gen 7575
mp 7400 7416 7576
intro 7577
dne 7578
intro 7579
gen 7580
gen 7581
gen 7582
mp 1211 7386 7583
intro 7584
imp 1212 934
+ 1159 1
= 7587 450
imp 7588 89
imp 1168 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 445 7594
imp 7595 89
imp 7586 7596
imp 7597 89
imp 7484 1132
imp 7598 7599
imp 445 7600
imp 7515 1173
imp 7503 7602
imp 3284 7603
all 7604
imp 7542 89
imp 509 7606
imp 7607 89
imp 7541 7608
imp 7529 7609
imp 579 7610
all 7611
all 7612
spec 1192 127 1862
spec 7613 17 7614
spec 7605 5 7615
spec 7601 1 7616
mp 579 7617 7068
mp 1139 7618 1862
mp 948 7619 1862
mp 921 1862 1862
intro 7621
intro 7622
mp 923 7620 7623
intro 7624
dne 7625
mp 921 1862 7626
intro 7627
= 531 1
mp 936 1862 1862
intro 7630
intro 7631
mp 947 1862 7632
intro 7633
dne 7634
mp 934 7635 1862
spec 3 1 1862
= 531 13
= 434 1
spec 49 5 1862
= 434 2328
subst 7641 17 0 1862 5390
subst 7639 6111 0 7640 7642
refl 920
law 7644
subst 7638 69 0 7643 7645
subst 7629 2 1 7637 7646
subst 7629 1 127 7636 7647
mp 921 1862 7648
intro 7649
mp 1268 7628 7650
intro 7651
dne 7652
intro 7653
intro 7654
gen 7655
gen 7656
gen 7657
gen 7658
mp 1199 7585 7659
intro 7660
mp 1136 1862 1862
intro 7662
intro 7663
mp 1138 1862 7664
intro 7665
dne 7666
mp 579 7667 1862
= 531 142
imp 7669 89
imp 1218 7670
imp 7671 89
= 1219 450
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 1218 7677
imp 7678 89
imp 1158 7674
imp 7680 89
+ 4382 1
= 7682 598
imp 7683 89
imp 7491 7684
imp 7685 89
imp 1213 89
imp 5916 7687
+ 1159 5
= 7689 450
imp 7690 89
imp 597 7691
imp 7692 89
= 751 598
imp 7694 89
all 7695
imp 7696 89
+ 4382 17
= 7698 598
imp 7699 89
imp 7697 7700
imp 7701 89
+ 1030 1
= 7703 598
imp 7704 89
imp 7491 7705
imp 7706 89
= 142 5
imp 7708 1176
imp 7709 89
imp 7707 7710
imp 7702 7711
= 648 605
imp 7713 89
all 7714
imp 7715 89
+ 4385 127
= 7717 605
imp 7718 89
imp 7716 7719
imp 7720 89
= 7 605
imp 7722 89
all 7723
imp 7724 89
+ 6516 1
= 7726 605
imp 7727 89
imp 7725 7728
imp 7729 89
imp 5916 89
imp 4655 7731
imp 7732 89
imp 7730 7733
imp 7721 7734
all 7735
* 605 598
+ 7737 17
= 7738 776
imp 7739 89
imp 5611 7740
imp 7741 89
= 7 776
imp 7743 89
all 7744
imp 7745 89
+ 7280 1
= 7747 776
imp 7748 89
imp 7746 7749
imp 7750 89
= 598 5
imp 7752 1176
imp 7753 89
imp 7751 7754
imp 7742 7755
all 7756
all 7757
= 751 809
imp 7759 89
all 7760
imp 7761 89
* 776 127
+ 7763 17
= 7764 809
imp 7765 89
imp 7762 7766
imp 7767 89
= 7 809
imp 7769 89
all 7770
imp 7771 89
+ 7301 1
= 7773 809
imp 7774 89
imp 7772 7775
imp 7776 89
imp 7777 1178
imp 7768 7778
all 7779
all 7780
all 7781
= 1160 1548
imp 7783 89
imp 1158 7784
imp 7785 89
= 1169 1548
imp 7787 89
imp 1168 7788
imp 7789 89
imp 7790 1178
imp 7786 7791
all 7792
all 7793
all 7794
all 7795
spec 1185 450 1862
spec 7796 142 7797
spec 7782 127 7798
spec 7758 5 7799
spec 7736 1 7800
spec 7712 17 7801
mp 7693 7802 1862
mp 7681 7803 1862
mp 1213 1862 1862
intro 7805
intro 7806
mp 7688 7804 7807
intro 7808
dne 7809
subst 7686 5 17 7810 1862
intro 7811
mp 1158 1862 1862
mp 7673 7813 1862
intro 7814
mp 7681 7812 7815
mp 1164 1862 7816
intro 7817
gen 7818
mp 7675 1862 7819
intro 7820
dne 7821
intro 7822
mp 7676 1862 1862
intro 7824
intro 7825
mp 7678 1862 7826
intro 7827
dne 7828
mp 7676 7823 7829
intro 7830
mp 1218 1862 1862
intro 7832
intro 7833
mp 7678 1862 7834
intro 7835
dne 7836
mp 1218 7831 7837
intro 7838
imp 1212 7117
imp 445 7679
imp 7841 89
imp 7840 7842
mp 7841 1862 1862
intro 7844
intro 7845
mp 7843 1862 7846
intro 7847
dne 7848
mp 445 7849 1862
mp 7679 7839 7850
intro 7851
mp 1129 1862 1862
intro 7853
intro 7854
mp 1131 1862 7855
intro 7856
dne 7857
mp 1129 7852 7858
intro 7859
mp 1127 1862 1862
intro 7861
intro 7862
mp 1131 1862 7863
intro 7864
dne 7865
mp 1127 7860 7866
intro 7867
mp 1132 7868 1862
mp 7672 1862 7869
intro 7870
gen 7871
mp 1134 7668 7872
intro 7873
dne 7874
intro 7875
intro 7876
intro 7877
gen 7878
gen 7879
gen 7880
gen 7881
mp 1193 7661 7882
intro 7883
= 450 208
imp 7885 89
all 7886
spec 423 142 1862
= 317 384
imp 7889 89
all 7890
imp 7891 89
= 317 647
imp 7893 89
all 7894
imp 7895 89
imp 5629 330
imp 7896 7897
spec 3193 183 3194
spec 7898 142 7899
imp 112 321
spec 190 0 1862
spec 7901 17 7902
mp 7061 7903 7063
mp 7892 7900 7904
intro 7813
intro 7906
mp 1163 1862 7907
intro 7908
dne 7909
mp 1158 7905 7910
mp 3284 7888 7911
= 142 17
imp 1174 89
imp 7913 7914
imp 7915 89
= 648 6
imp 7917 89
all 7918
imp 7919 89
* 208 142
+ 7921 127
= 7922 598
imp 7923 89
imp 7920 7924
imp 7925 89
* 208 17
+ 7927 5
= 7928 598
imp 7929 89
imp 188 7930
imp 7931 89
= 128 450
imp 7933 89
all 7934
imp 7935 89
= 3345 127
imp 7937 89
all 7938
imp 7939 89
= 8 598
imp 7941 89
all 7942
imp 7943 89
imp 7944 4615
imp 5186 7945
spec 229 142 1862
spec 7946 17 7947
= 751 183
imp 7949 89
all 7950
imp 7951 89
* 6 127
+ 7953 17
= 7954 605
+ 58 142
= 7956 605
imp 7957 449
imp 7955 7958
imp 7952 7959
= 648 384
imp 7961 89
all 7962
imp 7963 89
+ 282 127
= 7965 776
+ 1476 450
= 7967 776
imp 7968 219
imp 7966 7969
imp 7964 7970
all 7971
= 1558 647
imp 7973 89
all 7974
imp 7975 89
+ 3539 142
= 7977 809
= 673 809
imp 7979 219
imp 7978 7980
imp 7976 7981
all 7982
all 7983
= 655 1548
= 658 1548
imp 7986 219
imp 7985 7987
imp 653 7988
all 7989
all 7990
all 7991
= 655 1691
= 658 1691
imp 7994 219
imp 7993 7995
imp 653 7996
all 7997
all 7998
all 7999
all 8000
spec 667 598 1862
spec 8001 1 8002
spec 7992 5 8003
spec 7984 127 8004
spec 7972 17 8005
spec 7960 142 8006
mp 188 8007 1862
mp 7929 8008 1862
mp 7923 8009 1862
mp 7940 7948 8010
= 1558 183
imp 8012 89
all 8013
imp 8014 89
* 6 450
+ 8016 142
= 8017 605
+ 58 17
= 8019 605
imp 8020 7944
imp 8018 8021
imp 8015 8022
= 2479 384
imp 8024 89
all 8025
imp 8026 89
+ 282 450
= 8028 776
+ 1476 127
= 8030 776
imp 8031 219
imp 8029 8032
imp 8027 8033
all 8034
= 1535 647
imp 8036 89
all 8037
imp 8038 89
+ 3539 598
= 8040 809
imp 8041 7980
imp 8039 8042
all 8043
all 8044
spec 7992 127 8003
spec 8045 5 8046
spec 8035 142 8047
spec 8023 17 8048
mp 7920 8049 1862
mp 7923 8050 1862
mp 7929 8051 1862
mp 7936 8011 8052
mp 7913 1862 8053
+ 7921 5
= 7922 8055
= 3930 42
imp 8057 7913
spec 4657 5 4658
spec 8058 7921 8059
= 8017 1
= 7954 8019
subst 4566 142 17 8053 4671
refl 7928
law 8064
subst 8062 17 142 8063 8065
= 1 7954
subst 8067 7928 598 1862 8065
subst 4461 7928 8055 8066 8068
subst 8061 598 8055 8069 1862
mp 8056 8060 8070
mp 1174 8054 8071
intro 8072
intro 8073
mp 7929 1862 1862
intro 8075
intro 8076
mp 7931 1862 8077
intro 8078
dne 8079
mp 7929 8074 8080
intro 8081
mp 188 1862 1862
intro 8083
intro 8084
mp 7931 1862 8085
intro 8086
dne 8087
mp 188 8082 8088
intro 8089
+ 2306 17
= 8091 605
imp 8092 89
imp 5619 8093
imp 8094 89
subst 8095 450 208 1862 1862
mp 7932 8090 8096
intro 8097
mp 7923 1862 1862
intro 8099
intro 8100
mp 7925 1862 8101
intro 8102
dne 8103
mp 7923 8098 8104
intro 8105
mp 7920 1862 1862
intro 8107
intro 8108
mp 7925 1862 8109
intro 8110
dne 8111
mp 7920 8106 8112
intro 8113
= 1558 5
imp 8115 89
all 8116
imp 8117 89
+ 4060 142
= 8119 605
imp 8120 89
imp 8118 8121
imp 8122 89
subst 8123 450 208 1862 1862
mp 7926 8114 8124
mp 7916 1862 8125
intro 8126
gen 8127
mp 7887 7912 8128
intro 8129
dne 8130
intro 8131
intro 8132
gen 8133
gen 8134
gen 8135
gen 8136
gen 8137
gen 8138
mp 1186 7884 8139
intro 8140
= 920 142
imp 8142 89
imp 509 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
imp 330 8151
spec 932 5 1862
spec 8152 1 8153
mp 330 8154 6176
imp 7400 89
imp 1212 206
imp 1173 89
all 8158
imp 8159 89
imp 445 8160
imp 8161 89
imp 8157 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
spec 8165 5 1862
imp 1132 7598
imp 1173 7503
all 8170
imp 7608 7529
all 8172
all 8173
spec 1143 127 1862
spec 8174 17 8175
spec 8171 5 8176
spec 8169 1 8177
mp 924 8178 1862
mp 1139 8168 8179
intro 8180
mp 8167 1862 8181
intro 8182
gen 8183
mp 926 1862 8184
intro 8185
dne 8186
mp 8156 1862 8187
intro 8188
gen 8189
mp 929 8155 8190
intro 8191
dne 8192
mp 1152 1862 8193
intro 8194
= 0 0
imp 206 8196
* 5 0
+ 8198 1
= 8199 17
imp 8200 89
imp 465 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 330 8206
imp 8207 89
imp 8197 8208
imp 8209 89
spec 1150 0 1862
intro 6172
mp 8197 1862 8212
imp 330 6164
spec 204 0 1862
spec 8214 1 8215
mp 330 8216 1862
mp 6163 8217 6092
intro 8218
dne 8219
intro 8220
mp 8207 8213 8221
intro 8222
mp 8210 8211 8223
intro 8224
mp 1152 1862 8225
intro 8226
mp 207 8195 8227
intro 8228
dne 8229
gen 8230
gen 8231
mp 1154 8141 8232
intro 8233
spec 8214 17 8215
= 317 183
imp 8236 89
all 8237
imp 8238 89
imp 201 330
imp 8239 8240
spec 3193 208 3194
spec 8241 17 8242
spec 7901 1 7902
mp 112 8244 6169
mp 321 8243 8245
mp 923 1862 7072
intro 8247
dne 8248
mp 509 8246 8249
mp 579 8235 8250
subst 935 17 0 1862 4321
mp 7056 8251 8252
intro 8253
dne 8254
intro 8255
mp 1123 1862 8256
spec 1133 1 1862
mp 924 8258 1862
intro 8259
intro 8260
mp 1136 8257 8261
intro 8262
intro 8263
gen 8264
gen 8265
gen 8266
gen 8267
mp 1144 8234 8268
intro 8269
+ 127 69
+ 0 70
= 8271 8272
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
spec 1028 1 1862
spec 1027 5 8280
+ 142 69
= 8282 8272
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
+ 142 70
= 8271 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
+ 142 163
+ 450 339
= 8298 8299
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
+ 450 163
+ 17 339
= 8307 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
= 8298 8308
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 8315 8322
imp 8306 8323
+ 450 1063
= 8325 1075
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
= 8325 1066
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 1073 8339
imp 8332 8340
all 8341
spec 1061 1 1862
spec 1060 5 8343
spec 8342 17 8344
spec 8324 0 8345
+ 127 70
= 8282 8347
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
= 1014 8299
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8315 8361
spec 1085 1 1862
spec 1084 17 8363
spec 8362 5 8364
= 70 450
imp 8366 89
all 8367
imp 8368 89
+ 450 6516
+ 17 1864
= 8370 8371
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8378 8315
imp 8369 8379
= 339 598
imp 8381 89
all 8382
imp 8383 89
+ 127 7280
+ 17 1896
= 8385 8386
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8393 1073
imp 8384 8394
all 8395
spec 1095 1 1862
spec 1094 127 8397
spec 8396 17 8398
spec 8380 5 8399
mp 1105 1862 1862
intro 8401
intro 8402
mp 1107 1862 8403
intro 8404
dne 8405
mp 583 1862 1862
intro 8407
intro 8408
mp 1104 8406 8409
intro 8410
dne 8411
mp 583 8400 8412
mp 1040 8413 1862
mp 8354 8365 8414
mp 8297 8346 8415
spec 1098 1 1862
spec 1097 17 8417
mp 502 1862 1862
intro 8419
intro 8420
mp 1107 1862 8421
intro 8422
dne 8423
mp 502 8418 8424
mp 8289 8416 8425
mp 8279 8281 8426
mp 369 1862 8427
mp 583 1862 8412
imp 1285 502
imp 454 8430
all 8431
imp 8432 89
imp 8369 8433
imp 8434 89
imp 8435 89
imp 6309 8436
mp 8435 1862 1862
intro 8438
intro 8439
mp 8437 1862 8440
intro 8441
dne 8442
mp 8432 1862 1862
intro 8444
intro 8445
mp 8434 8443 8446
intro 8447
dne 8448
spec 8431 1 8449
+ 450 69
= 8451 8272
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
spec 1027 127 8280
= 8451 8290
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
+ 598 163
= 8467 8299
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
= 8467 8308
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8315 8481
imp 8474 8482
+ 605 1063
= 8484 1075
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
= 8484 1066
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 1073 8498
imp 8491 8499
all 8500
spec 1060 127 8343
spec 8501 17 8502
spec 8483 0 8503
+ 450 70
= 8282 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
spec 8362 127 8364
= 70 598
imp 8514 89
all 8515
imp 8516 89
= 7281 8386
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 8315
imp 8517 8525
= 339 605
imp 8527 89
all 8528
imp 8529 89
+ 127 7301
+ 17 1901
= 8531 8532
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 8539 1073
imp 8530 8540
all 8541
spec 1094 142 8397
spec 8542 17 8543
spec 8526 127 8544
mp 454 8545 1862
+ 142 1864
= 8370 8547
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
+ 598 7280
= 8555 8386
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
+ 17 7280
+ 598 1896
= 8563 8564
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8562 8571
+ 17 7301
= 8573 7303
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8539 8580
all 8581
spec 1085 142 1862
spec 8582 127 8583
spec 8572 17 8584
mp 8554 8585 1862
mp 7277 8546 8586
mp 8512 8513 8587
mp 8466 8504 8588
mp 502 8418 1862
mp 8289 8589 8590
mp 8458 8459 8591
mp 583 8450 8592
mp 454 8593 1862
intro 8594
intro 8595
gen 8596
mp 1110 8429 8597
intro 8598
mp 1113 8428 8599
intro 8600
intro 8601
intro 8602
gen 8603
gen 8604
gen 8605
gen 8606
mp 1122 8270 8607
intro 8608
+ 0 1065
= 1064 8610
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
+ 17 7433
= 8618 1015
imp 8619 89
all 8620
imp 8621 89
spec 8615 0 1862
+ 5 6186
= 8624 8272
spec 8620 1 1862
= 8618 1
+ 0 163
= 1 8628
= 8628 1
+ 0 2328
spec 3 2328 1862
= 8628 2
refl 8272
law 8634
subst 8633 70 2328 4071 8635
subst 8630 8631 2328 8632 8636
subst 8629 8272 2328 8637 8635
subst 6179 2328 8272 8638 4071
subst 1175 70 8272 8639 6195
= 8618 25
refl 8624
law 8642
subst 8641 6186 0 6188 8643
subst 8627 4004 5 4009 8644
subst 8627 5 8272 8640 8645
mp 8625 8626 8646
intro 8647
mp 8622 8623 8648
intro 8649
mp 8617 1862 8650
intro 8651
gen 8652
mp 1025 1862 8653
intro 8654
dne 8655
intro 8656
gen 8657
gen 8658
mp 1099 8609 8659
intro 8660
+ 127 1864
= 7269 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
+ 142 1896
= 7281 8670
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
+ 598 7301
+ 450 1901
= 8678 8679
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
* 605 434
+ 450 8687
= 8688 8670
imp 8689 89
all 8690
imp 8691 89
spec 8684 69 1862
* 598 69
+ 142 8694
* 598 70
+ 127 8696
= 8695 8697
spec 8690 70 1862
= 8688 1
* 1931 5
+ 142 8701
* 605 127
* 8703 17
+ 450 8704
= 8705 1
+ 450 1931
= 8707 1
= 7269 1
+ 127 6515
* 8703 5
+ 142 8711
= 8712 1
* 17 598
* 1 8714
+ 8715 127
* 605 163
+ 142 8717
= 1 8718
= 8718 1
+ 127 8715
spec 3931 8715 3932
= 8718 143
= 8717 1
* 598 2328
* 605 2302
= 8726 1
* 1 1931
* 5 8703
= 8729 59
* 1 605
= 1896 8731
spec 66 598 1862
spec 8732 17 8733
refl 8728
law 8735
subst 8730 1931 8714 8734 8736
* 1 598
* 8738 17
* 5 605
* 8740 1
* 5 1896
= 8741 8742
spec 85 598 2324
spec 8743 17 8744
* 1864 17
* 7280 127
= 8747 2306
spec 8732 1 8733
refl 8746
law 8750
subst 8748 1864 8738 8749 8751
= 1 8747
* 7280 1
* 605 59
= 8754 8755
* 7301 1
* 776 59
= 8757 8758
all 8759
spec 86 598 1862
spec 8760 1 8761
spec 8756 17 8762
subst 8753 8746 8725 8763 8751
subst 8727 8746 8739 8752 8764
subst 8727 8739 8728 8745 8765
subst 8727 8728 8715 8737 8766
= 8717 1896
refl 8696
law 8769
subst 8768 70 2328 4071 8770
subst 8724 8725 8715 8767 8771
refl 8697
law 8773
subst 8723 8696 8715 8772 8774
subst 8720 8721 8716 8722 8775
subst 8719 8697 8716 8776 8774
= 8712 143
= 8711 1
* 8714 1
* 127 605
* 8781 5
= 8782 1
* 17 8738
* 127 8740
= 8785 1
* 2328 598
spec 6816 598 6817
* 70 598
* 163 605
= 8790 8731
refl 8789
law 8792
subst 8791 70 2328 4071 8793
= 1 8790
spec 6693 598 6827
subst 8795 8789 8784 8796 8793
subst 8786 8789 8787 8794 8797
subst 8786 8787 8715 8788 8798
* 17 1864
* 127 7280
= 8801 339
refl 8800
law 8803
subst 8802 1864 8738 8749 8804
* 8781 1
* 127 1896
= 8806 8807
spec 6825 598 6826
spec 8808 1 8809
subst 8783 8800 8784 8805 8810
subst 8783 8784 8715 8799 8811
= 8711 64
refl 6515
law 8814
subst 8813 1931 8714 8734 8815
subst 8779 8780 8715 8812 8816
refl 8710
law 8818
subst 8778 6515 8715 8817 8819
subst 8713 8721 8716 8722 8820
subst 8713 8716 8697 8777 8821
+ 142 64
= 7269 8823
= 1 8703
refl 1931
law 8826
subst 8825 1931 450 1862 8827
refl 1033
law 8829
subst 8824 450 1931 8828 8830
subst 8709 8710 8697 8822 8831
subst 8708 1033 8697 8832 1862
+ 450 2328
= 8705 8834
refl 8702
law 8836
subst 8835 1931 450 1862 8837
subst 8706 1031 8697 8833 8838
* 5 8714
+ 8840 142
= 1 8705
+ 142 8840
spec 4129 8840 4130
= 8705 3345
= 8704 1
* 8714 5
* 8781 17
= 8848 1
* 5 598
* 17 8850
* 17 605
* 127 8852
= 8853 1
* 2337 598
= 6809 6832
spec 6694 17 6695
spec 8856 598 8857
* 69 598
* 434 605
= 8860 8731
refl 8859
law 8862
subst 8861 69 2337 5383 8863
= 1 8860
= 1259 6770
spec 6825 5 6826
spec 8866 598 8867
subst 8865 8859 8851 8868 8863
subst 8854 8859 8855 8864 8869
subst 8854 8855 8840 8858 8870
* 17 6516
* 605 17
* 127 8873
= 8874 339
spec 8732 5 8733
refl 8872
law 8877
subst 8875 6516 8850 8876 8878
spec 8808 5 8809
subst 8849 8872 8851 8879 8880
subst 8849 8851 8840 8871 8881
= 8704 2328
refl 8701
law 8884
subst 8883 1931 8714 8734 8885
subst 8846 8847 8840 8882 8886
subst 8845 8701 8840 8887 8837
subst 8706 8843 8841 8844 8888
subst 8842 8702 8841 8889 8837
= 8688 3345
= 8687 1
* 598 2337
* 605 1305
= 8894 1
* 5 1931
* 17 8703
= 8897 70
refl 8896
law 8899
subst 8898 1931 8714 8734 8900
* 8850 17
* 8852 1
* 17 1896
= 8903 8904
spec 6694 598 6695
spec 8905 17 8906
* 6516 17
* 8873 127
= 8909 2306
refl 8908
law 8911
subst 8910 6516 8850 8876 8912
= 1 8909
* 8873 1
* 605 70
= 8915 8916
spec 8760 5 8761
spec 8917 17 8918
subst 8914 8908 8893 8919 8912
subst 8895 8908 8902 8913 8920
subst 8895 8902 8896 8907 8921
subst 8895 8896 8840 8901 8922
= 8687 1896
refl 8694
law 8925
subst 8924 69 2337 5383 8926
subst 8892 8893 8840 8923 8927
refl 8695
law 8929
subst 8891 8694 8840 8928 8930
subst 8700 8843 8841 8844 8931
subst 8700 8841 8702 8890 8932
subst 8700 8702 8697 8839 8933
mp 8698 8699 8934
intro 8935
mp 8692 8693 8936
intro 8937
mp 8686 1862 8938
intro 8939
gen 8940
mp 1036 1862 8941
intro 8942
dne 8943
mp 8677 1862 8944
intro 8945
gen 8946
mp 1039 1862 8947
intro 8948
dne 8949
mp 8669 1862 8950
intro 8951
gen 8952
mp 1089 1862 8953
intro 8954
dne 8955
intro 8956
intro 8957
gen 8958
gen 8959
gen 8960
gen 8961
mp 1096 8661 8962
intro 8963
spec 7275 1 1862
= 1066 1064
spec 7263 5 1862
+ 142 1920
= 1 8968
refl 1064
law 8970
subst 8969 1064 1066 1862 8971
mp 8966 8967 8972
intro 8973
mp 7265 8965 8974
intro 8975
mp 7277 1862 8976
intro 8977
gen 8978
mp 1069 1862 8979
intro 8980
dne 8981
mp 7268 1862 8982
intro 8983
gen 8984
mp 1072 1862 8985
intro 8986
dne 8987
intro 8988
gen 8989
gen 8990
gen 8991
mp 1086 8964 8992
intro 8993
= 8370 8662
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
= 8555 8670
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
+ 605 7301
= 9009 8679
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
* 809 5
+ 776 9017
+ 598 1946
= 9018 9019
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
* 776 148
+ 605 9027
= 9028 8679
imp 9029 89
all 9030
imp 9031 89
spec 9024 150 1862
* 605 150
+ 598 9034
* 605 25
+ 142 9036
= 9035 9037
spec 9030 25 1862
= 9028 1
+ 598 8703
+ 9041 7280
* 776 142
+ 605 9043
* 776 17
+ 9044 9045
= 9046 1
+ 450 8873
+ 9048 7280
+ 598 7763
+ 9050 9045
= 9051 1
+ 7281 8873
+ 598 9045
+ 9054 7763
= 9055 1
+ 8670 8873
+ 450 7301
+ 9058 7763
= 9059 1
+ 8852 142
+ 8731 9061
* 776 150
+ 450 9063
= 1 9064
= 9064 1
+ 8731 8852
+ 142 9067
* 5 776
* 127 776
+ 9069 9070
+ 450 9071
= 9072 1
+ 142 8852
+ 8731 9074
+ 450 9070
+ 9069 9076
+ 9069 1
= 9077 9078
spec 4129 8852 4130
refl 9075
law 9081
subst 9079 9074 9061 9080 9082
+ 450 9078
+ 9069 3345
= 9084 9085
+ 598 8
+ 5 1542
= 9087 9088
all 9089
spec 34 142 1862
spec 9090 8731 9091
spec 9086 8852 9092
subst 9073 9075 9062 9083 9093
= 9064 3345
= 9063 1
* 605 42
* 776 3905
= 9098 1
+ 1896 8873
+ 7301 7763
= 9101 1
+ 8731 8873
+ 9069 7763
= 9104 9078
* 1 776
= 1901 9106
spec 66 605 1862
spec 9107 17 9108
refl 9103
law 9110
subst 9105 8873 8852 9109 9111
+ 1 7763
= 9101 9113
spec 9107 1 9108
refl 9100
law 9116
subst 9114 1896 8731 9115 9117
subst 9102 9103 9067 9112 9118
* 776 8
+ 7301 1901
= 9120 9121
* 809 8
+ 9017 1946
= 9123 9124
all 9125
spec 74 605 1862
spec 9126 1 9127
spec 9122 17 9128
subst 9099 9100 9067 9119 9129
= 9063 1901
+ 1 127
= 128 9132
spec 15 17 1862
spec 9133 1 9134
refl 9036
law 9136
subst 9131 25 42 9135 9137
subst 9096 9097 9067 9130 9138
refl 9037
law 9140
subst 9095 9036 9067 9139 9141
subst 9066 9068 9062 9094 9142
subst 9065 9037 9062 9143 9141
+ 8731 142
+ 9145 8852
+ 9069 450
+ 9147 9070
= 9148 1
+ 9147 1
= 9150 9085
* 17 809
+ 9152 5
+ 9153 1
+ 9152 8
= 9154 9155
all 9156
spec 23 8731 1862
spec 9157 142 9158
spec 9151 8852 9159
subst 9149 9075 9062 9083 9160
+ 9145 8873
+ 9147 7763
= 9163 9150
refl 9162
law 9165
subst 9164 8873 8852 9109 9166
= 9059 9113
= 9058 1
+ 142 8731
spec 4129 8731 4130
= 9058 3345
refl 8670
law 9173
subst 9172 1896 8731 9115 9174
subst 9169 9170 9145 9171 9175
refl 9057
law 9177
subst 9168 8670 9145 9176 9178
subst 9060 9162 9146 9167 9179
subst 9060 9146 9062 9161 9180
subst 9060 9062 9037 9144 9181
= 9055 9113
refl 9053
law 9184
subst 9183 7281 8670 1862 9185
subst 9056 9057 9037 9182 9186
+ 8852 450
+ 8740 9188
= 1 9055
+ 8740 450
+ 9191 8852
* 17 776
+ 9193 598
+ 9194 9070
= 9195 1
+ 450 8852
+ 8740 9197
+ 598 9070
+ 9193 9199
+ 9193 1
= 9200 9201
+ 1 598
= 1542 9203
spec 15 450 1862
spec 9204 8852 9205
refl 9198
law 9207
subst 9202 9197 9188 9206 9208
+ 9194 1
+ 9193 1542
= 9210 9211
* 127 809
+ 9213 5
+ 9214 1
+ 9213 8
= 9215 9216
all 9217
spec 23 8740 1862
spec 9218 450 9219
spec 9212 8852 9220
subst 9196 9198 9189 9209 9221
+ 9191 8873
+ 9194 7763
= 9224 9210
refl 9223
law 9226
subst 9225 8873 8852 9109 9227
= 9054 1
+ 450 8740
spec 9204 8740 9205
= 9054 1542
spec 9107 5 9108
refl 7281
law 9234
subst 9232 7280 8740 9233 9235
subst 9229 9230 9191 9231 9236
subst 9183 7281 9191 9237 9185
subst 9056 9223 9192 9228 9238
subst 9056 9192 9189 9222 9239
subst 9190 9053 9189 9240 9185
+ 9188 8740
+ 9070 598
+ 9243 9193
= 9244 1
+ 8852 9191
+ 9070 9201
+ 9070 1
+ 9193 9248
= 9247 9249
* 142 809
+ 9251 8
+ 9251 1
+ 5 9253
= 9252 9254
all 9255
spec 34 8852 1862
spec 9256 8740 9257
spec 9250 450 9258
+ 8852 9230
+ 598 9193
+ 9070 9261
= 9262 9248
refl 9260
law 9264
subst 9263 9230 9191 9231 9265
+ 9243 1
+ 9070 1542
= 9267 9268
+ 9251 5
+ 9270 1
= 9271 9252
all 9272
spec 23 8852 1862
spec 9273 450 9274
spec 9269 8740 9275
subst 9245 9260 9246 9266 9276
subst 9245 9246 9189 9259 9277
+ 9188 7280
+ 9243 9045
= 9280 9267
refl 9279
law 9282
subst 9281 7280 8740 9233 9283
+ 1 9045
= 9051 9285
= 9050 1
= 9050 1542
refl 9048
law 9289
subst 9288 8873 8852 9109 9290
subst 9287 9197 9188 9206 9291
refl 9049
law 9293
subst 9286 9048 9188 9292 9294
subst 9052 9279 9242 9284 9295
subst 9052 9242 9189 9278 9296
subst 9052 9189 9053 9241 9297
subst 9052 9053 9037 9187 9298
= 9046 9285
refl 9042
law 9301
subst 9300 9041 9048 1862 9302
subst 9047 9049 9037 9299 9303
+ 8781 598
+ 8740 9305
= 1 9046
+ 9305 8740
* 142 776
+ 9309 605
+ 9310 9193
= 9311 1
+ 8740 598
+ 8781 9313
+ 9309 9201
+ 9309 1
+ 9193 9316
= 9315 9317
* 450 809
+ 9319 8
+ 9319 1
+ 5 9321
= 9320 9322
all 9323
spec 34 8781 1862
spec 9324 8740 9325
spec 9318 598 9326
+ 598 8740
+ 8781 9328
+ 605 9193
+ 9309 9330
= 9331 9316
+ 1 605
= 2394 9333
spec 15 598 1862
spec 9334 8740 9335
refl 9329
law 9337
subst 9332 9328 9313 9336 9338
+ 9310 1
+ 9309 2394
= 9340 9341
+ 9319 5
+ 9343 1
= 9344 9320
all 9345
spec 23 8781 1862
spec 9346 598 9347
spec 9342 8740 9348
subst 9312 9329 9314 9339 9349
subst 9312 9314 9306 9327 9350
+ 9305 7280
+ 9310 9045
= 9353 9340
refl 9352
law 9355
subst 9354 7280 8740 9233 9356
= 9044 1
+ 598 8781
spec 9334 8781 9335
= 9044 2394
spec 9107 127 9108
refl 9041
law 9363
subst 9361 8703 8781 9362 9364
subst 9358 9359 9305 9360 9365
subst 9300 9041 9305 9366 9302
subst 9047 9352 9308 9357 9367
subst 9047 9308 9306 9351 9368
subst 9307 9042 9306 9369 9302
+ 8740 8781
+ 598 9371
+ 9193 9309
+ 605 9373
= 9374 1
+ 8740 9359
+ 605 9309
+ 9193 9377
= 9378 9201
refl 9376
law 9380
subst 9379 9359 9305 9360 9381
+ 605 9201
+ 9193 2394
= 9383 9384
+ 776 8
+ 5 2485
= 9386 9387
all 9388
spec 34 598 1862
spec 9389 8740 9390
spec 9385 8781 9391
subst 9375 9376 9306 9382 9392
= 9028 2394
= 9027 1
* 605 3905
* 776 3910
= 9397 1
+ 7280 8703
+ 9045 9043
= 9400 1
+ 8740 8703
+ 9193 9043
= 9403 9201
refl 9402
law 9405
subst 9404 8703 8781 9362 9406
+ 1 9043
= 9400 9408
refl 9399
law 9410
subst 9409 7280 8740 9233 9411
subst 9401 9402 9371 9407 9412
* 776 25
+ 9045 1901
= 9414 9415
spec 9126 5 9127
spec 9416 127 9417
subst 9398 9399 9371 9413 9418
= 9027 1901
refl 9034
law 9421
subst 9420 150 3905 3966 9422
subst 9395 9396 9371 9419 9423
refl 9035
law 9425
subst 9394 9034 9371 9424 9426
subst 9040 9372 9306 9393 9427
subst 9040 9306 9042 9370 9428
subst 9040 9042 9037 9304 9429
mp 9038 9039 9430
intro 9431
mp 9032 9033 9432
intro 9433
mp 9026 1862 9434
intro 9435
gen 9436
mp 8673 1862 9437
intro 9438
dne 9439
mp 9016 1862 9440
intro 9441
gen 9442
mp 8676 1862 9443
intro 9444
dne 9445
mp 9008 1862 9446
intro 9447
gen 9448
mp 1036 1862 9449
intro 9450
dne 9451
mp 9001 1862 9452
intro 9453
gen 9454
mp 1039 1862 9455
intro 9456
dne 9457
intro 9458
intro 9459
gen 9460
gen 9461
gen 9462
gen 9463
mp 1062 8994 9464
intro 9465
+ 127 161
= 1065 9467
imp 9468 89
all 9469
imp 9470 89
= 1065 161
imp 9472 89
all 9473
imp 9474 89
= 1032 4079
imp 9476 89
all 9477
imp 9478 89
= 1032 142
imp 9480 89
all 9481
imp 9482 89
imp 9479 9483
imp 3268 9484
= 1864 18
imp 9486 89
all 9487
imp 9488 89
imp 9489 1868
imp 3274 9490
all 9491
spec 1012 127 1862
spec 9492 17 9493
spec 9485 163 9494
= 163 163
spec 9473 5 1862
refl 163
law 9498
mp 9496 9497 9499
intro 9500
mp 9475 9495 9501
= 339 1014
spec 9469 1 1862
= 1 9467
refl 1014
law 9506
subst 9505 1014 1015 1862 9507
+ 0 1063
= 1 9509
= 9509 1
+ 0 2306
spec 3 2306 1862
= 9509 2
refl 1015
law 9515
subst 9514 339 2306 2330 9516
subst 9511 9512 2306 9513 9517
subst 9510 1015 2306 9518 9516
subst 4319 2306 1015 9519 2330
subst 4319 1015 1014 9508 9520
mp 9503 9504 9521
intro 9522
mp 9471 9502 9523
mp 1090 1862 9524
intro 9525
gen 9526
mp 1018 1862 9527
intro 9528
dne 9529
mp 343 1862 9530
intro 9531
gen 9532
mp 1021 1862 9533
intro 9534
dne 9535
intro 9536
gen 9537
gen 9538
mp 1029 9466 9539
intro 9540
+ 5 17
= 339 9542
imp 9543 89
all 9544
imp 9545 89
= 1065 18
imp 9547 89
all 9548
imp 9549 89
imp 9550 3260
imp 3256 9551
= 1032 18
imp 9553 89
all 9554
imp 9555 89
imp 9556 3268
imp 3264 9557
all 9558
spec 1007 17 1862
spec 9559 1 9560
spec 9552 5 9561
mp 1003 9562 1862
spec 3998 1 3999
subst 3260 8 13 9564 1862
mp 9546 9563 9565
intro 9566
intro 9567
gen 9568
gen 9569
gen 9570
mp 1013 9541 9571
intro 9572
+ 127 17
= 1065 9574
imp 9575 89
all 9576
+ 142 127
+ 9578 1
= 9579 142
imp 9580 89
all 9581
imp 9582 89
spec 102 142 1862
subst 3274 0 17 8252 9584
intro 9585
= 128 0
imp 9587 89
all 9588
imp 9589 89
spec 908 17 1862
+ 127 142
+ 9592 1
+ 0 142
= 9593 9594
imp 9595 89
all 9596
imp 9597 89
+ 0 5
= 4138 9599
imp 9600 89
all 9601
imp 9602 89
= 143 0
imp 9604 89
all 9605
imp 9606 89
imp 9603 9607
+ 561 1
= 9609 18
imp 9610 89
all 9611
imp 9612 89
imp 9613 6149
all 9614
spec 181 17 1862
spec 9615 0 9616
spec 9608 127 9617
= 9579 9594
imp 9619 89
all 9620
imp 9621 89
= 9593 9578
imp 9623 89
all 9624
imp 9625 89
+ 142 450
+ 9627 1
+ 450 142
= 9628 9629
imp 9630 89
all 9631
imp 9632 89
+ 9629 1
= 9634 5
imp 9635 89
all 9636
imp 9637 89
= 9628 5
imp 9639 89
all 9640
imp 9641 89
imp 9638 9642
imp 9633 9643
+ 0 127
+ 450 598
+ 9646 1
= 9647 17
imp 9648 89
all 9649
imp 9650 89
= 9647 5
imp 9652 89
all 9653
imp 9654 89
imp 123 9655
imp 9651 9656
all 9657
+ 17 127
spec 140 9659 1862
spec 9658 9574 9660
spec 9644 9645 9661
= 9659 9574
= 9592 1
imp 9664 9642
spec 125 9659 1862
spec 9665 9574 9666
= 1 9578
spec 3931 17 3932
refl 9574
law 9670
subst 9668 9574 9659 9669 9671
mp 9663 9667 9672
mp 9626 9662 9673
= 143 9594
imp 9675 89
all 9676
imp 9677 89
= 9634 450
imp 9679 89
all 9680
imp 9681 89
imp 3349 9638
imp 9682 9683
+ 2387 1
= 9685 17
imp 9686 89
all 9687
imp 9688 89
= 9685 5
imp 9690 89
all 9691
imp 9692 89
imp 123 9693
imp 9689 9694
all 9695
spec 140 9574 1862
spec 9696 127 9697
spec 9684 9645 9698
mp 9583 9699 1862
= 127 9645
imp 5017 3349
spec 125 127 1862
spec 9702 9645 9703
= 1 9594
spec 3 127 1862
refl 9645
law 9707
subst 9705 9645 127 9706 9708
mp 9701 9704 9709
mp 9678 9700 9710
mp 9622 9674 9711
mp 9598 9618 9712
mp 9590 9591 9713
mp 934 9586 9714
intro 9715
= 7703 142
imp 9717 89
all 9718
imp 9719 89
= 9579 1030
imp 9721 89
all 9722
imp 9723 89
= 9634 1931
imp 9725 89
all 9726
imp 9727 89
+ 1931 1
= 9729 5
imp 9730 89
all 9731
imp 9732 89
imp 9733 9638
imp 9728 9734
spec 9696 1065 9697
spec 9735 127 9736
= 9574 1065
= 9578 1
imp 9739 9638
spec 125 9574 1862
spec 9740 1065 9741
= 1 1030
refl 1065
law 9744
subst 9743 1065 9574 1862 9745
mp 9738 9742 9746
mp 9724 9737 9747
= 7492 142
imp 9749 89
all 9750
imp 9751 89
= 7703 1920
imp 9753 89
all 9754
imp 9755 89
= 9729 2149
imp 9757 89
all 9758
imp 9759 89
+ 2149 1
= 9761 5
imp 9762 89
all 9763
imp 9764 89
imp 9765 9733
imp 9760 9766
+ 8703 1
= 9768 17
imp 9769 89
all 9770
imp 9771 89
= 9768 5
imp 9773 89
all 9774
imp 9775 89
imp 123 9776
imp 9772 9777
all 9778
spec 140 1065 1862
spec 9779 1063 9780
spec 9767 127 9781
= 3345 450
imp 9783 89
all 9784
imp 9785 89
= 1542 598
imp 9787 89
all 9788
imp 9789 89
= 9729 6516
imp 9791 89
all 9792
imp 9793 89
imp 123 9794
imp 9790 9795
= 2394 605
imp 9797 89
all 9798
imp 9799 89
+ 8873 1
= 9801 7280
imp 9802 89
all 9803
imp 9804 89
imp 123 9805
imp 9800 9806
all 9807
= 2485 127
imp 9809 89
all 9810
imp 9811 89
+ 9045 1
= 9813 163
imp 9814 89
all 9815
imp 9816 89
imp 123 9817
imp 9812 9818
all 9819
all 9820
spec 172 142 1862
spec 9821 142 9822
spec 9808 1 9823
spec 9796 5 9824
spec 107 142 1862
mp 9786 9825 9826
imp 373 365
spec 221 5 1862
spec 9828 1 9829
mp 215 9830 1862
mp 219 9827 9831
mp 9756 9782 9832
= 1063 127
= 1920 1
imp 9835 9765
spec 125 1063 1862
spec 9836 127 9837
mp 9834 9838 1862
mp 9752 9833 9839
mp 9720 9748 9840
mp 9583 9716 9841
mp 6868 1862 9842
intro 9843
= 1864 142
imp 9845 89
all 9846
imp 9847 89
spec 9846 1 1862
= 7261 9578
+ 1 6516
= 9851 3930
= 6516 142
imp 9852 9853
+ 1 8873
= 9855 13
= 8873 5
imp 9856 9857
all 9858
spec 46 1032 1862
spec 9859 127 9860
spec 9854 142 9861
= 8370 1
+ 1920 1032
+ 2149 6516
= 9865 1
* 450 25
* 598 150
= 9868 1
= 9868 1864
refl 9867
law 9871
subst 9870 25 5 1862 9872
subst 9869 1030 9578 1862 9873
= 1 9868
* 598 128
+ 2149 1864
= 9876 9877
* 605 8
+ 7280 1896
= 9879 9880
all 9881
spec 74 450 1862
spec 9882 17 9883
spec 9878 1 9884
subst 9875 9867 9864 9885 9872
subst 9866 9867 9578 9874 9886
= 8370 9851
= 1 2149
refl 1920
law 9890
subst 9889 1920 142 1862 9891
refl 7261
law 9893
subst 9888 142 1920 9892 9894
subst 9863 9864 9578 9887 9895
mp 9850 9862 9896
mp 6865 9849 9897
intro 9898
mp 9848 1862 9899
intro 9900
gen 9901
mp 122 1862 9902
intro 9903
dne 9904
mp 6868 1862 9905
intro 9906
mp 215 9844 9907
intro 9908
dne 9909
mp 6868 1862 9910
intro 9911
gen 9912
mp 9577 1862 9913
intro 9914
dne 9915
mp 3256 1862 9916
intro 9917
gen 9918
mp 342 1862 9919
intro 9920
dne 9921
intro 9922
intro 9923
gen 9924
gen 9925
gen 9926
mp 1008 9573 9927
intro 9928
mp 979 1862 1862
intro 9930
intro 9931
mp 981 1862 9932
intro 9933
dne 9934
mp 369 1862 1862
intro 9936
intro 9937
mp 978 9935 9938
intro 9939
dne 9940
mp 369 1862 9941
mp 981 1862 8421
intro 9943
dne 9944
mp 502 1862 9945
imp 583 502
imp 454 9947
all 9948
imp 9949 89
imp 5395 9950
imp 9951 89
imp 9952 89
imp 6309 9953
mp 9952 1862 1862
intro 9955
intro 9956
mp 9954 1862 9957
intro 9958
dne 9959
mp 9949 1862 1862
intro 9961
intro 9962
mp 9951 9960 9963
intro 9964
dne 9965
spec 9948 1 9966
mp 583 9967 1862
mp 502 9968 1862
intro 9969
intro 9970
gen 9971
mp 985 9946 9972
intro 9973
mp 988 9942 9974
intro 9975
intro 9976
gen 9977
gen 9978
gen 9979
mp 995 9929 9980
intro 9981
imp 948 89
all 9983
imp 9984 89
imp 7484 89
all 9986
imp 9987 89
spec 9986 1 1862
imp 1132 7484
imp 1173 7515
all 9991
imp 7608 7541
all 9993
all 9994
spec 952 127 1862
spec 9995 17 9996
spec 9992 5 9997
spec 9990 1 9998
mp 924 9999 1862
mp 948 9989 10000
intro 10001
mp 9988 1862 10002
intro 10003
gen 10004
mp 926 1862 10005
intro 10006
dne 10007
mp 9985 1862 10008
intro 10009
gen 10010
mp 929 8155 10011
intro 10012
dne 10013
mp 971 1862 10014
intro 10015
= 5 5
imp 206 10017
+ 59 17
= 10019 17
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
imp 201 10024
imp 10025 89
imp 330 10026
imp 10027 89
imp 10018 10028
imp 10029 89
spec 969 5 1862
intro 4028
mp 10018 1862 10032
mp 10027 10033 8221
intro 10034
mp 10030 10031 10035
intro 10036
mp 971 1862 10037
intro 10038
mp 207 10016 10039
intro 10040
dne 10041
gen 10042
gen 10043
mp 973 9982 10044
intro 10045
mp 936 1862 8256
mp 509 1862 8249
spec 939 5 1862
mp 923 1862 7623
intro 10050
dne 10051
mp 921 10049 10052
intro 10053
mp 941 10048 10054
intro 10055
intro 10056
mp 945 10047 10057
intro 10058
intro 10059
gen 10060
gen 10061
gen 10062
gen 10063
mp 953 10046 10064
intro 10065
spec 423 1 1862
mp 330 10067 1862
imp 7394 89
all 10069
imp 10070 89
imp 7407 89
all 10072
imp 10073 89
subst 955 5 208 1862 4028
= 7 183
imp 10076 89
all 10077
imp 10078 89
+ 1476 5
= 10080 142
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
imp 10079 10085
imp 10086 89
imp 10087 89
all 10088
spec 401 1 1862
spec 400 17 10090
+ 3539 1
= 10092 450
imp 10093 89
imp 7031 10094
imp 10095 89
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
= 7 649
imp 10103 89
all 10104
imp 10105 89
+ 654 1
= 10107 598
imp 10108 89
imp 10106 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
spec 10115 1 1862
imp 672 10082
imp 10119 89
spec 10097 5 1862
mp 672 1862 1862
mp 10081 10122 1862
intro 10123
mp 10120 10121 10124
intro 10125
mp 10099 10118 10126
intro 10127
mp 10117 1862 10128
intro 10129
gen 10130
mp 10083 1862 10131
intro 10132
dne 10133
intro 10134
mp 10084 1862 1862
intro 10136
intro 10137
mp 10086 1862 10138
intro 10139
dne 10140
mp 10084 10135 10141
intro 10142
mp 10079 1862 1862
intro 10144
intro 10145
mp 10086 1862 10146
intro 10147
dne 10148
mp 10079 10143 10149
intro 10150
mp 10087 10151 1862
mp 10102 1862 10152
intro 10153
gen 10154
mp 10089 10091 10155
intro 10156
dne 10157
subst 10074 208 5 10075 10158
mp 10071 1862 10159
intro 10160
gen 10161
mp 211 10068 10162
intro 10163
dne 10164
intro 10165
gen 10166
gen 10167
mp 933 10066 10168
intro 10169
mp 102 1862 6630
spec 92 1 1862
mp 92 1862 10172
intro 1862
intro 10174
gen 10175
mp 912 10173 10176
intro 10177
mp 915 10171 10178
intro 10179
gen 10180
mp 919 10170 10181
intro 10182
spec 229 1 1862
spec 228 0 10184
mp 907 10185 1862
mp 112 10186 6169
intro 10187
gen 10188
mp 909 10183 10189
intro 10190
imp 1441 89
all 10192
imp 10193 89
imp 903 10194
all 10195
imp 1415 89
all 10197
imp 10198 89
ind 903
spec 10197 51 1862
mp 316 10201 1862
intro 10202
mp 10199 10200 10203
imp 4838 89
all 10205
imp 10206 89
spec 10205 58 1862
* 649 127
s 10209
+ 10210 1
= 10211 4789
imp 10212 89
all 10213
imp 10214 89
+ 4794 10209
= 17 10216
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 10215 10221
imp 10222 89
imp 10223 89
imp 4786 10224
imp 10225 89
imp 10226 89
imp 262 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 1475 10235
spec 899 5 1862
spec 10236 1 10237
mp 858 10238 1862
mp 897 10208 10239
intro 10240
mp 10207 1862 10241
intro 10242
gen 10243
mp 902 1862 10244
intro 10245
dne 10246
intro 10247
gen 10248
mp 10196 10204 10249
mp 904 10191 10250
intro 10251
* 649 142
s 10253
+ 10254 1
= 10255 4789
imp 10256 89
all 10257
imp 10258 89
+ 4794 10253
= 17 10260
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
imp 10259 10265
imp 10266 89
imp 10267 89
imp 4786 10268
imp 10269 89
imp 10270 89
imp 262 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
* 859 450
s 10280
+ 10281 1
= 10282 4902
imp 10283 89
all 10284
imp 10285 89
+ 4907 10280
= 17 10287
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
imp 10286 10292
imp 10293 89
imp 10294 89
imp 4899 10295
imp 10296 89
imp 10297 89
imp 262 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
= 7 467
imp 10307 89
all 10308
imp 10309 89
* 1 467
+ 10311 5
= 598 10312
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 10310 10317
imp 10318 89
imp 10319 281
imp 4896 10320
all 10321
all 10322
imp 10323 89
imp 10294 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 614 281
imp 4972 10332
all 10333
all 10334
imp 10335 89
imp 4991 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
* 384 17
= 809 778
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
imp 775 10350
imp 10351 89
imp 10352 281
imp 769 10353
all 10354
all 10355
imp 10356 89
imp 765 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
all 10365
all 10366
spec 801 5 1862
spec 10367 1 10368
spec 799 384 10369
spec 10344 10345 10370
* 1534 598
s 10372
+ 10373 1
= 10374 4978
imp 10375 89
all 10376
imp 10377 89
+ 4983 10372
= 17 10379
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
imp 10378 10384
imp 10385 89
imp 10386 89
imp 4975 10387
imp 10388 89
imp 10389 89
imp 262 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
= 184 2028
imp 10399 89
all 10400
imp 10401 89
imp 10402 301
all 10403
all 10404
* 1734 605
s 10406
+ 10407 1
s 1734
* 10409 5
s 10410
= 10408 10411
imp 10412 89
all 10413
imp 10414 89
* 1 10411
+ 10416 10406
= 17 10417
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 10415 10422
imp 10423 89
imp 10424 89
imp 10405 10425
imp 10426 89
imp 10427 89
imp 262 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
= 127 255
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
imp 253 10441
imp 10442 89
= 450 293
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
imp 291 10448
imp 10449 89
imp 5445 10450
imp 4972 10451
all 10452
all 10453
= 127 10379
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
imp 10378 10459
imp 10460 89
imp 10461 89
imp 10454 10462
imp 10463 89
imp 10464 89
imp 10443 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
spec 10434 5 1862
spec 10468 1 1862
= 247 5920
imp 10473 89
all 10474
imp 10475 89
+ 5925 51
= 142 10477
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
imp 10476 10482
imp 10483 89
= 317 859
imp 10485 89
all 10486
imp 10487 89
= 317 1534
imp 10489 89
all 10490
imp 10491 89
* 51 142
s 10493
= 7 10494
imp 10495 89
all 10496
imp 10497 89
* 1 10494
+ 10499 5
= 450 10500
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
imp 10498 10505
imp 10506 89
imp 10507 5915
imp 10492 10508
spec 10322 0 1862
spec 10509 51 10510
spec 321 450 1862
mp 10488 10511 10512
mp 10484 10513 1862
mp 262 1862 10514
= 5 605
imp 10516 89
* 285 450
s 10518
= 284 10519
imp 10520 89
all 10521
imp 10522 89
* 1 10519
+ 10524 282
= 598 10525
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 10523 10530
imp 10531 89
+ 285 1
= 10533 1734
imp 10534 89
all 10535
imp 10536 89
+ 4286 1
= 10538 1699
imp 10539 89
all 10540
imp 10541 89
* 4286 598
s 10543
= 7 10544
imp 10545 89
all 10546
imp 10547 89
* 1 10544
+ 10549 5
= 605 10550
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
imp 10548 10555
imp 10556 89
* 4286 142
s 10558
= 7 10559
imp 10560 89
all 10561
imp 10562 89
* 1 10559
+ 10564 5
= 450 10565
imp 10566 89
all 10567
imp 10568 89
imp 10569 89
imp 10563 10570
imp 10571 89
imp 10557 10572
imp 10542 10573
imp 785 10319
imp 10402 10575
all 10576
spec 10577 6 1862
spec 10574 58 10578
= 10538 6
imp 10580 89
all 10581
imp 10582 89
imp 5619 10583
spec 190 6 1862
spec 10584 605 10585
mp 1628 10586 1862
mp 10537 10579 10587
* 384 598
s 10589
= 7 10590
imp 10591 89
all 10592
imp 10593 89
* 1 10590
+ 10595 5
= 605 10596
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
imp 10594 10601
imp 10602 89
= 5566 10544
imp 10604 89
all 10605
imp 10606 89
+ 10549 3539
= 605 10608
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 10607 10613
imp 10614 89
imp 10603 10615
imp 7762 10616
* 285 605
s 10618
= 284 10619
imp 10620 89
all 10621
imp 10622 89
* 1 10619
+ 10624 282
= 776 10625
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 10623 10630
imp 10631 89
imp 785 10632
imp 1730 10633
all 10634
spec 10635 5 1862
spec 10617 1 10636
mp 1628 10637 1862
all 10577
= 184 2239
imp 10640 89
all 10641
imp 10642 89
imp 10643 819
all 10644
all 10645
= 751 1699
imp 10647 89
all 10648
imp 10649 89
imp 710 10603
imp 10650 10651
imp 10646 10652
= 184 1597
imp 10654 89
all 10655
imp 10656 89
* 183 809
s 10658
= 7 10659
imp 10660 89
all 10661
imp 10662 89
* 1 10659
+ 10664 5
= 1548 10665
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 10663 10670
imp 10671 89
imp 10672 785
imp 10657 10673
all 10674
all 10675
imp 10319 785
imp 10402 10677
imp 10676 10678
all 10679
* 183 1548
s 10681
= 7 10682
imp 10683 89
all 10684
imp 10685 89
* 1 10682
+ 10687 5
= 1691 10688
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 10686 10693
imp 10694 89
imp 10695 818
imp 597 10696
all 10697
all 10698
imp 614 818
imp 826 10700
imp 10699 10701
all 10702
all 10703
* 183 1691
s 10705
= 7 10706
imp 10707 89
all 10708
imp 10709 89
* 1 10706
+ 10711 5
= 1596 10712
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
imp 10710 10717
imp 10718 89
= 1548 607
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 604 10724
imp 10725 89
imp 10719 10726
imp 597 10727
all 10728
all 10729
= 776 729
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
imp 727 10735
imp 10736 89
imp 10737 10672
imp 826 10738
imp 10730 10739
all 10740
all 10741
all 10742
* 183 1596
s 10744
= 7 10745
imp 10746 89
all 10747
imp 10748 89
* 1 10745
+ 10750 5
= 1559 10751
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
imp 10749 10756
imp 10757 89
imp 10758 614
imp 597 10759
all 10760
all 10761
imp 833 10695
imp 826 10763
imp 10762 10764
all 10765
all 10766
all 10767
all 10768
= 1588 811
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
imp 808 10774
imp 10775 89
imp 10776 614
imp 597 10777
all 10778
all 10779
= 1596 607
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
imp 604 10785
imp 10786 89
imp 833 10787
imp 826 10788
imp 10780 10789
all 10790
all 10791
all 10792
all 10793
all 10794
spec 842 450 1862
spec 10795 142 10796
spec 10769 127 10797
spec 10743 17 10798
spec 10704 1534 10799
spec 10680 5 10800
spec 10653 1 10801
mp 10639 10802 1862
mp 4896 10803 1862
mp 281 10804 1862
mp 10319 10638 10805
mp 10532 10588 10806
intro 10807
= 25 776
imp 10809 89
all 10810
imp 10811 89
imp 1176 5619
imp 136 10813
spec 225 5 1862
spec 10814 605 10815
= 751 6
imp 10817 89
all 10818
imp 10819 89
imp 10820 136
spec 353 5 1862
spec 10821 605 10822
mp 4896 10823 1862
mp 10812 10816 10824
mp 10517 10825 1862
mp 1628 10808 10826
mp 300 1862 10827
intro 10828
* 6 17
s 10830
+ 10831 1
s 6
* 10833 142
s 10834
= 10832 10835
imp 10836 89
all 10837
imp 10838 89
* 1 10835
+ 10840 10830
= 450 10841
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
imp 10839 10846
imp 10847 89
subst 955 5 605 1862 4028
+ 1701 1
s 1699
* 10851 142
s 10852
= 10850 10853
imp 10854 89
all 10855
imp 10856 89
* 1 10853
+ 10858 1700
= 450 10859
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
imp 10857 10864
imp 10865 89
* 1734 127
s 10867
= 7 10868
imp 10869 89
all 10870
imp 10871 89
* 1 10868
+ 10873 5
= 142 10874
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
imp 10872 10879
imp 10880 89
= 1535 10868
imp 10882 89
all 10883
imp 10884 89
+ 10873 605
= 142 10886
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
imp 10885 10891
imp 10892 89
* 1699 142
s 10894
= 1965 10895
imp 10896 89
all 10897
imp 10898 89
* 1 10895
+ 10900 776
= 450 10901
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
imp 10899 10906
imp 10907 89
= 7 10895
imp 10909 89
all 10910
imp 10911 89
+ 10900 5
= 450 10913
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
imp 10912 10918
imp 10919 89
imp 10920 4461
imp 10908 10921
* 2028 450
s 10923
= 184 10924
imp 10925 89
all 10926
imp 10927 89
* 1 10924
+ 10929 17
= 598 10930
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
imp 10928 10935
imp 10936 89
= 7 10924
imp 10938 89
all 10939
imp 10940 89
+ 10929 5
= 598 10942
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 10941 10947
imp 10948 89
imp 10949 119
imp 10937 10950
all 10951
= 184 10590
imp 10953 89
all 10954
imp 10955 89
+ 10595 17
= 605 10957
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 10956 10962
imp 10963 89
imp 10603 119
imp 10964 10965
all 10966
all 10967
= 776 548
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
imp 546 10973
imp 10974 89
= 776 703
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
imp 702 10980
imp 10981 89
imp 10982 119
imp 10975 10983
all 10984
all 10985
all 10986
spec 716 127 1862
spec 10987 17 10988
spec 10968 605 10989
spec 10952 598 10990
spec 10922 1 10991
* 1734 450
s 10993
= 1535 10994
imp 10995 89
all 10996
imp 10997 89
* 1 10994
+ 10999 605
= 598 11000
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
imp 10998 11005
imp 11006 89
= 1965 1734
imp 11008 89
all 11009
imp 11010 89
= 1981 1699
imp 11012 89
all 11013
imp 11014 89
* 1699 598
s 11016
= 7 11017
imp 11018 89
all 11019
imp 11020 89
* 1 11017
+ 11022 5
= 605 11023
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
imp 11021 11028
imp 11029 89
imp 11030 10920
imp 11015 11031
spec 10577 605 1862
spec 11032 598 11033
spec 107 1534 1862
mp 11011 11034 11035
mp 11007 11036 1862
mp 10893 10992 11037
= 184 511
imp 11039 89
all 11040
imp 11041 89
* 1 511
+ 11043 17
= 450 11044
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 11042 11049
imp 11050 89
subst 11051 5 605 1862 1862
mp 10881 11038 11052
subst 10866 598 1 11053 1862
subst 10848 605 5 10849 11054
mp 300 1862 11055
intro 11056
mp 10517 10829 11057
intro 11058
dne 11059
intro 11060
intro 11061
gen 11062
gen 11063
mp 4899 1862 11064
mp 10294 11065 1862
intro 11066
mp 10297 10515 11067
intro 11068
mp 10300 10472 11069
intro 11070
mp 10470 10471 11071
intro 11072
intro 11073
mp 10323 1862 1862
intro 11075
intro 11076
mp 10325 1862 11077
intro 11078
dne 11079
mp 10323 11074 11080
intro 11081
mp 10294 1862 1862
intro 11083
intro 11084
mp 10325 1862 11085
intro 11086
dne 11087
mp 10294 11082 11088
intro 11089
mp 10326 11090 1862
mp 10436 1862 11091
intro 11092
gen 11093
mp 10328 1862 11094
intro 11095
dne 11096
mp 10398 1862 11097
intro 11098
gen 11099
mp 10331 10371 11100
intro 11101
dne 11102
intro 11103
mp 765 1862 1862
intro 11105
intro 11106
mp 848 1862 11107
intro 11108
dne 11109
mp 765 11104 11110
intro 11111
mp 846 1862 1862
intro 11113
intro 11114
mp 848 1862 11115
intro 11116
dne 11117
mp 846 11112 11118
intro 11119
mp 849 1862 1862
intro 11121
intro 11122
mp 851 1862 11123
intro 11124
dne 11125
mp 849 11120 11126
intro 11127
mp 851 1862 5866
intro 11129
dne 11130
mp 262 11128 11131
intro 11132
mp 852 11133 1862
mp 10306 1862 11134
intro 11135
gen 11136
mp 854 1862 11137
intro 11138
dne 11139
mp 10279 1862 11140
intro 11141
gen 11142
mp 857 1862 11143
intro 11144
dne 11145
intro 11146
gen 11147
gen 11148
mp 900 10252 11149
intro 11150
* 384 605
s 11152
= 7 11153
imp 11154 89
all 11155
imp 11156 89
* 1 11153
+ 11158 5
= 776 11159
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
imp 11157 11164
imp 11165 89
imp 11166 89
all 11167
imp 818 89
all 11169
imp 11170 89
= 1548 274
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
imp 272 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
all 11181
spec 421 598 1862
spec 11182 450 11183
spec 11171 5 11184
= 184 11153
imp 11186 89
all 11187
imp 11188 89
+ 11158 17
= 776 11190
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
imp 11189 11195
imp 11196 89
* 647 776
s 11198
= 7 11199
imp 11200 89
all 11201
imp 11202 89
* 1 11199
+ 11204 5
= 809 11205
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
imp 11203 11210
imp 11211 89
* 647 598
s 11213
= 184 11214
imp 11215 89
all 11216
imp 11217 89
* 1 11214
+ 11219 17
= 605 11220
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
imp 11218 11225
imp 11226 89
= 7 11214
imp 11228 89
all 11229
imp 11230 89
+ 11219 5
= 605 11232
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
imp 11231 11237
imp 11238 89
imp 11239 119
imp 11227 11240
* 649 605
s 11242
= 184 11243
imp 11244 89
all 11245
imp 11246 89
* 1 11243
+ 11248 17
= 776 11249
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
imp 11247 11254
imp 11255 89
= 7 11243
imp 11257 89
all 11258
imp 11259 89
+ 11248 5
= 776 11261
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
imp 11260 11266
imp 11267 89
imp 11268 119
imp 11256 11269
all 11270
* 384 776
s 11272
= 184 11273
imp 11274 89
all 11275
imp 11276 89
* 1 11273
+ 11278 17
= 809 11279
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
imp 11277 11284
imp 11285 89
= 7 11273
imp 11287 89
all 11288
imp 11289 89
+ 11278 5
= 809 11291
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
imp 11290 11296
imp 11297 89
imp 11298 119
imp 11286 11299
all 11300
all 11301
= 1548 548
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 546 11307
imp 11308 89
= 1548 703
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
imp 702 11314
imp 11315 89
imp 11316 119
imp 11309 11317
all 11318
all 11319
all 11320
spec 716 450 1862
spec 11321 142 11322
spec 11302 17 11323
spec 11271 1 11324
spec 11241 5 11325
= 751 142
imp 11327 89
all 11328
imp 11329 89
= 648 450
imp 11331 89
all 11332
imp 11333 89
imp 11212 11239
imp 11334 11335
imp 769 10673
all 11337
spec 11338 17 1862
spec 11336 1 11339
mp 11330 11340 1862
mp 11166 11341 1862
mp 5565 11326 11342
mp 5753 11343 1862
subst 11212 1 5 11344 1862
mp 11197 1862 11345
intro 11346
gen 11347
mp 11168 11185 11348
intro 11349
dne 11350
intro 11351
intro 11352
intro 11353
gen 11354
gen 11355
gen 11356
gen 11357
gen 11358
gen 11359
gen 11360
mp 843 11151 11361
intro 11362
imp 449 369
imp 330 11364
all 11365
+ 450 17
+ 11367 1
= 11368 5
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
imp 11366 11373
imp 11374 89
imp 11375 89
imp 330 11376
imp 11377 89
imp 11378 89
all 11379
+ 598 127
+ 11381 1
= 11382 5
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
imp 372 11387
imp 11388 89
imp 11389 89
imp 330 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
spec 382 128 1862
spec 11395 5 11396
imp 818 281
imp 1445 11398
all 11399
all 11400
imp 11401 89
imp 1516 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 785 736
imp 769 11411
all 11412
all 11413
imp 11414 89
all 11415
= 8 450
imp 11417 89
all 11418
imp 11419 89
imp 11420 369
imp 330 11421
all 11422
imp 818 736
imp 1445 11424
all 11425
all 11426
imp 11427 89
all 11428
imp 11429 89
imp 5186 11430
imp 11423 11431
imp 330 11432
= 2394 5
imp 11434 89
all 11435
imp 11436 89
imp 10672 736
imp 597 11438
all 11439
all 11440
imp 11441 89
all 11442
imp 11443 89
imp 11437 11444
imp 372 11445
imp 330 11446
all 11447
= 1691 607
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
imp 604 11453
imp 11454 89
imp 11455 736
imp 597 11456
all 11457
all 11458
imp 11459 89
all 11460
imp 11461 89
imp 5615 11462
imp 372 11463
imp 330 11464
all 11465
all 11466
spec 749 142 1862
spec 11467 127 11468
spec 11448 17 11469
spec 11433 1 11470
mp 330 11471 1862
mp 11366 11472 1862
= 3345 11367
imp 11474 89
all 11475
imp 11476 89
= 1542 11381
imp 11478 89
all 11479
imp 11480 89
imp 11386 5186
imp 11481 11482
= 2394 17
imp 11484 89
all 11485
imp 11486 89
imp 123 11437
imp 11487 11488
all 11489
spec 140 142 1862
spec 11490 4079 11491
spec 11483 1 11492
= 4079 4079
spec 11475 5 1862
refl 4079
law 11496
mp 11494 11495 11497
intro 11498
mp 11477 11493 11499
mp 11372 11500 1862
mp 3349 11473 11501
imp 10672 281
imp 1628 11503
all 11504
all 11505
imp 11506 89
imp 3682 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
= 648 10210
imp 11516 89
all 11517
imp 11518 89
* 1 10210
+ 11520 142
= 5 11521
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
imp 11519 11526
imp 11527 89
= 142 10312
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
imp 10310 11533
imp 11534 89
= 127 10312
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
imp 10310 11540
imp 11541 89
imp 11535 11542
imp 1445 11543
all 11544
all 11545
imp 11546 89
imp 11528 11547
imp 11548 89
imp 11549 89
all 11550
imp 11420 502
imp 330 11552
all 11553
imp 7944 583
imp 330 11555
all 11556
* 859 142
s 11558
= 184 11559
imp 11560 89
all 11561
imp 11562 89
* 1 11559
+ 11564 17
= 5 11565
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 11563 11570
imp 11571 89
= 450 607
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
imp 604 11577
imp 11578 89
imp 11579 621
imp 1628 11580
all 11581
all 11582
imp 11583 89
imp 11572 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
imp 365 11589
imp 11557 11590
imp 579 11591
imp 365 454
imp 330 11593
all 11594
= 5 5746
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
imp 5745 11600
imp 11601 89
= 598 778
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
imp 775 11607
imp 11608 89
= 127 778
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
imp 775 11614
imp 11615 89
imp 11609 11616
imp 597 11617
all 11618
all 11619
imp 11620 89
imp 11602 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 449 11626
imp 11595 11627
imp 445 11628
all 11629
spec 637 1 1862
spec 636 5 11631
spec 11630 127 11632
spec 11592 17 11633
mp 326 11634 1862
mp 11554 11635 1862
= 11382 17
imp 11637 89
all 11638
imp 11639 89
= 128 11381
imp 11641 89
all 11642
imp 11643 89
+ 605 142
= 143 11645
imp 11646 89
all 11647
imp 11648 89
+ 11645 1
= 11650 5
imp 11651 89
all 11652
imp 11653 89
imp 11654 721
imp 11649 11655
spec 6152 11367 6153
spec 11656 5 11657
+ 17 450
= 11659 11367
spec 11642 450 1862
spec 9133 450 9134
mp 11660 11661 11662
intro 11663
mp 11644 11658 11664
mp 11640 11665 1862
mp 132 11636 11666
= 2479 2361
imp 11668 89
all 11669
imp 11670 89
+ 2366 598
= 17 11672
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
imp 11671 11677
imp 11678 89
imp 10695 281
imp 2356 11680
all 11681
all 11682
imp 11683 89
imp 11679 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
spec 11690 1 1862
imp 818 11542
imp 1445 11694
all 11695
all 11696
imp 11697 89
imp 11528 11698
imp 11699 89
spec 11510 17 1862
mp 11528 1862 1862
= 450 10596
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
imp 10594 11707
imp 11708 89
= 142 10596
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
imp 10594 11714
imp 11715 89
imp 11709 11716
imp 5611 11717
= 450 778
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
imp 775 11723
imp 11724 89
imp 11609 11725
imp 2356 11726
all 11727
spec 11728 5 1862
spec 11718 1 11729
mp 1445 11730 1862
* 384 809
s 11732
= 7 11733
imp 11734 89
all 11735
imp 11736 89
* 1 11733
+ 11738 5
= 1548 11739
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
imp 11737 11744
imp 11745 89
imp 11746 11709
imp 5611 11747
imp 10695 11609
imp 2356 11749
all 11750
spec 11751 5 1862
spec 11748 1 11752
mp 1445 11753 1862
mp 818 11754 1862
mp 11535 11731 11755
intro 11756
intro 11757
gen 11758
gen 11759
mp 11697 11702 11760
intro 11761
mp 11700 11701 11762
intro 11763
mp 11512 11693 11764
intro 11765
intro 11766
mp 11546 1862 1862
intro 11768
intro 11769
mp 11548 1862 11770
intro 11771
dne 11772
mp 11546 11767 11773
intro 11774
intro 11702
intro 11776
mp 11548 1862 11777
intro 11778
dne 11779
mp 11528 11775 11780
intro 11781
mp 11549 11782 1862
mp 11692 1862 11783
intro 11784
gen 11785
mp 11551 11667 11786
intro 11787
dne 11788
mp 11515 1862 11789
intro 11790
gen 11791
mp 11416 11502 11792
intro 11793
dne 11794
intro 11795
mp 11372 1862 1862
intro 11797
intro 11798
mp 11374 1862 11799
intro 11800
dne 11801
mp 11372 11796 11802
intro 11803
mp 11366 1862 1862
intro 11805
intro 11806
mp 11374 1862 11807
intro 11808
dne 11809
mp 11366 11804 11810
intro 11811
mp 11375 1862 1862
intro 11813
intro 11814
mp 11377 1862 11815
intro 11816
dne 11817
mp 11375 11812 11818
intro 11819
mp 330 1862 1862
intro 11821
intro 11822
mp 11377 1862 11823
intro 11824
dne 11825
mp 330 11820 11826
intro 11827
mp 11378 11828 1862
mp 11410 1862 11829
intro 11830
gen 11831
mp 11380 11397 11832
intro 11833
dne 11834
gen 11835
gen 11836
gen 11837
gen 11838
mp 802 11363 11839
intro 11840
imp 785 11542
imp 1218 11842
all 11843
all 11844
imp 11845 89
all 11846
imp 11847 89
imp 365 11848
all 11849
spec 11849 5 1862
mp 6916 11851 6942
intro 11852
= 184 647
imp 11854 89
all 11855
imp 11856 89
imp 11857 11842
all 11858
all 11859
imp 11860 89
all 11861
imp 11862 89
imp 509 11863
imp 11849 11864
all 11865
= 2 17
imp 11867 89
all 11868
imp 11869 89
imp 266 737
all 11871
all 11872
imp 11873 89
all 11874
imp 11875 89
imp 11870 11876
ind 11849
= 0 274
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
imp 272 11883
imp 11884 89
imp 10319 11885
imp 266 11886
all 11887
all 11888
spec 11874 0 1862
= 184 17
imp 11891 89
all 11892
imp 11893 89
spec 196 5 1862
= 751 0
imp 11896 89
all 11897
imp 11898 89
imp 112 5619
imp 11899 11900
spec 5632 0 5633
spec 11901 5 11902
mp 266 11903 1862
spec 112 5 1862
mp 11870 11904 11905
mp 11894 11895 11906
intro 11907
dne 11908
intro 11909
intro 11910
gen 11911
gen 11912
mp 11889 11890 11913
intro 11914
intro 11915
mp 11877 11878 11916
mp 365 1862 1862
imp 818 621
imp 4282 11919
all 11920
all 11921
imp 11922 89
all 11923
imp 11924 89
imp 10603 89
all 11926
imp 785 89
all 11928
imp 11929 89
= 809 274
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
imp 272 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
all 11940
spec 421 450 1862
spec 11941 142 11942
spec 11930 5 11943
imp 10672 11616
imp 863 11945
all 11946
all 11947
imp 11948 89
all 11949
imp 11950 89
* 647 450
s 11952
= 184 11953
imp 11954 89
all 11955
imp 11956 89
* 1 11953
+ 11958 17
= 5 11959
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
imp 11957 11964
imp 11965 89
imp 11725 11616
imp 769 11967
all 11968
all 11969
imp 11970 89
imp 11966 11971
imp 11972 89
imp 11973 89
all 11974
imp 11420 1285
imp 330 11976
all 11977
* 649 598
s 11979
= 184 11980
imp 11981 89
all 11982
imp 11983 89
* 1 11980
+ 11985 17
= 5 11986
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
imp 11984 11991
imp 11992 89
= 598 811
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
imp 808 11998
imp 11999 89
= 127 811
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 808 12005
imp 12006 89
imp 12000 12007
imp 1445 12008
all 12009
all 12010
imp 12011 89
imp 11993 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
imp 11420 12017
imp 11978 12018
imp 3284 12019
imp 365 6529
imp 330 12021
all 12022
= 5 11190
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
imp 11189 12028
imp 12029 89
= 605 10665
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
imp 10663 12035
imp 12036 89
= 127 10665
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
imp 10663 12042
imp 12043 89
imp 12037 12044
imp 597 12045
all 12046
all 12047
imp 12048 89
imp 12030 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
imp 7944 12054
imp 12023 12055
imp 7122 12056
all 12057
= 776 607
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
imp 604 12063
imp 12064 89
imp 12065 621
imp 597 12066
all 12067
all 12068
imp 12069 89
imp 593 12070
imp 12071 89
imp 12072 89
all 12073
imp 12074 89
imp 365 12075
imp 586 12076
imp 579 12077
all 12078
all 12079
spec 637 5 1862
spec 12080 127 12081
spec 12058 17 12082
spec 12020 1 12083
mp 445 12084 1862
= 8 605
imp 12086 89
all 12087
imp 12088 89
imp 12089 1285
imp 330 12090
spec 12091 1 1862
mp 330 12092 1862
= 143 598
imp 12094 89
all 12095
imp 12096 89
imp 3349 123
imp 7018 12098
spec 140 1 1862
spec 139 127 12100
spec 12099 450 12101
mp 449 12102 1862
mp 12097 12103 1862
mp 7944 12093 12104
intro 12105
intro 12106
gen 12107
mp 457 12085 12108
= 2394 142
imp 12110 89
all 12111
imp 12112 89
imp 5615 123
imp 10812 12114
spec 139 598 12100
spec 12115 127 12116
* 647 605
s 12118
= 7 12119
imp 12120 89
all 12121
imp 12122 89
* 1 12119
+ 12124 5
= 776 12125
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
imp 12123 12130
imp 12131 89
= 8 776
imp 12133 89
all 12134
imp 12135 89
imp 12132 12136
= 8 809
imp 12138 89
all 12139
imp 12140 89
imp 818 12141
all 12142
= 8 1548
imp 12144 89
all 12145
imp 12146 89
imp 11178 12147
all 12148
all 12149
spec 642 598 1862
spec 12150 450 12151
spec 12143 17 12152
spec 12137 1 12153
mp 10603 12154 1862
mp 12089 12117 12155
mp 12113 12156 1862
mp 449 12109 12157
imp 10695 12007
imp 4783 12159
all 12160
all 12161
imp 12162 89
all 12163
imp 12164 89
spec 12163 1 1862
= 5 450
imp 12167 89
= 751 605
imp 12169 89
all 12170
imp 12171 89
= 598 11291
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
imp 11290 12177
imp 12178 89
= 142 11291
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
imp 11290 12184
imp 12185 89
imp 12179 12186
imp 12172 12187
= 450 10665
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
imp 10663 12193
imp 12194 89
imp 12037 12195
imp 1628 12196
all 12197
spec 12198 5 1862
spec 12188 1 12199
mp 769 12200 1862
* 384 1548
s 12202
= 7 12203
imp 12204 89
all 12205
imp 12206 89
* 1 12203
+ 12208 5
= 1691 12209
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
imp 12207 12214
imp 12215 89
imp 12216 12179
imp 12172 12217
imp 10719 12037
imp 1628 12219
all 12220
spec 12221 5 1862
spec 12218 1 12222
mp 769 12223 1862
mp 10672 12224 1862
mp 11725 12201 12225
intro 12226
spec 10814 450 10815
spec 10821 450 10822
mp 863 12229 1862
mp 7023 12228 12230
mp 12168 12231 1862
mp 769 12227 12232
mp 11616 1862 12233
intro 12234
* 6 776
s 12236
= 184 12237
imp 12238 89
all 12239
imp 12240 89
* 1 12237
+ 12242 17
= 142 12243
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 12241 12248
imp 12249 89
subst 955 5 450 1862 4028
* 859 809
s 12252
= 7 12253
imp 12254 89
all 12255
imp 12256 89
* 1 12253
+ 12258 5
= 1548 12259
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
imp 12257 12264
imp 12265 89
* 1534 776
s 12267
= 7 12268
imp 12269 89
all 12270
imp 12271 89
* 1 12268
+ 12273 5
= 142 12274
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
imp 12272 12279
imp 12280 89
= 648 12253
imp 12282 89
all 12283
imp 12284 89
+ 12258 142
= 1548 12286
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 12285 12291
imp 12292 89
* 1534 1548
s 12294
= 1558 12295
imp 12296 89
all 12297
imp 12298 89
* 1 12295
+ 12300 450
= 1691 12301
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 12299 12306
imp 12307 89
= 7 12295
imp 12309 89
all 12310
imp 12311 89
+ 12300 5
= 1691 12313
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
imp 12312 12318
imp 12319 89
imp 12320 5017
imp 12308 12321
* 1734 1691
s 12323
= 184 12324
imp 12325 89
all 12326
imp 12327 89
* 1 12324
+ 12329 17
= 1596 12330
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
imp 12328 12335
imp 12336 89
= 7 12324
imp 12338 89
all 12339
imp 12340 89
+ 12329 5
= 1596 12342
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
imp 12341 12347
imp 12348 89
imp 12349 119
imp 12337 12350
all 12351
* 384 1596
s 12353
= 184 12354
imp 12355 89
all 12356
imp 12357 89
* 1 12354
+ 12359 17
= 1559 12360
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
imp 12358 12365
imp 12366 89
= 7 12354
imp 12368 89
all 12369
imp 12370 89
+ 12359 5
= 1559 12372
imp 12373 89
all 12374
imp 12375 89
imp 12376 89
imp 12371 12377
imp 12378 89
imp 12379 119
imp 12367 12380
all 12381
all 12382
= 1588 548
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
imp 546 12388
imp 12389 89
= 1588 703
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 702 12395
imp 12396 89
imp 12397 119
imp 12390 12398
all 12399
all 12400
all 12401
spec 716 809 1862
spec 12402 776 12403
spec 12383 450 12404
spec 12352 127 12405
spec 12322 1 12406
mp 12293 12407 1862
mp 12266 12408 1862
subst 12281 127 1 12409 1862
intro 12410
* 6 1548
s 12412
= 184 12413
imp 12414 89
all 12415
imp 12416 89
* 1 12413
+ 12418 17
= 1691 12419
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
imp 12417 12424
imp 12425 89
subst 4501 450 5 12251 4562
subst 12426 5 450 12427 1862
mp 12266 12411 12428
subst 12250 450 5 12251 12429
mp 11616 1862 12430
intro 12431
mp 12168 12235 12432
intro 12433
dne 12434
intro 12435
intro 12436
gen 12437
gen 12438
mp 11948 12166 12439
intro 12440
intro 12441
mp 11970 1862 1862
intro 12443
intro 12444
mp 11972 1862 12445
intro 12446
dne 12447
mp 11970 12442 12448
intro 12449
mp 11966 1862 1862
intro 12451
intro 12452
mp 11972 1862 12453
intro 12454
dne 12455
mp 11966 12450 12456
intro 12457
mp 11973 12458 1862
mp 12165 1862 12459
intro 12460
gen 12461
mp 11975 12158 12462
intro 12463
dne 12464
mp 11951 1862 12465
intro 12466
gen 12467
mp 11927 11944 12468
intro 12469
dne 12470
mp 11925 1862 12471
intro 12472
gen 12473
mp 11847 11918 12474
intro 12475
dne 12476
intro 12477
= 25 183
imp 12479 89
all 12480
imp 12481 89
imp 201 123
imp 12482 12483
spec 139 208 12100
spec 12484 17 12485
spec 117 1 1862
mp 117 12486 12487
mp 509 12488 1862
mp 365 12478 12489
intro 12490
intro 12491
gen 12492
mp 11866 11917 12493
mp 11850 11853 12494
intro 12495
intro 12496
intro 12497
gen 12498
gen 12499
gen 12500
gen 12501
mp 750 11841 12502
intro 12503
+ 556 5
= 12505 450
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 702 12510
imp 12511 89
+ 556 17
= 12513 450
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
imp 546 12518
imp 12519 89
= 751 11953
imp 12521 89
all 12522
imp 12523 89
* 11953 1
+ 12525 127
= 12526 598
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
imp 12524 12531
imp 12532 89
= 7 11953
imp 12534 89
all 12535
imp 12536 89
+ 12525 5
= 12538 598
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
imp 12537 12543
imp 12544 89
imp 12545 1175
imp 12533 12546
* 11980 1
+ 12548 17
= 12549 605
imp 12550 89
all 12551
imp 12552 89
imp 12553 89
imp 11984 12554
imp 12555 89
= 7 11980
imp 12557 89
all 12558
imp 12559 89
+ 12548 5
= 12561 605
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
imp 12560 12566
imp 12567 89
imp 12568 119
imp 12556 12569
all 12570
= 673 776
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
imp 672 12576
imp 12577 89
= 390 776
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
imp 388 12583
imp 12584 89
imp 12585 119
imp 12578 12586
all 12587
all 12588
spec 692 142 1862
spec 12589 267 12590
spec 12571 5 12591
spec 12547 1 12592
+ 11958 5
= 598 12594
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
imp 12537 12599
imp 12600 89
imp 12601 12545
* 600 1
+ 12603 5
= 12604 605
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
imp 604 12609
imp 12610 89
imp 614 12611
all 12612
= 776 274
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 272 12618
imp 12619 89
= 404 776
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
imp 272 12625
imp 12626 89
imp 12620 12627
all 12628
all 12629
spec 697 142 1862
spec 12630 127 12631
spec 12613 17 12632
spec 12602 5 12633
mp 555 12634 1862
mp 12520 12593 12635
spec 12602 1 12633
mp 710 12637 1862
mp 12512 12636 12638
intro 12639
intro 12640
gen 12641
gen 12642
gen 12643
gen 12644
gen 12645
mp 717 12504 12646
intro 12647
mp 272 1862 1862
intro 12649
intro 12650
mp 280 1862 12651
intro 12652
dne 12653
mp 272 1862 12654
mp 278 1862 1862
intro 12656
intro 12657
mp 280 1862 12658
intro 12659
dne 12660
spec 12515 1 1862
* 514 5
+ 12663 17
= 12664 1
subst 4566 142 274 1862 4671
= 12664 42
= 556 547
spec 66 268 1862
spec 12668 1 12669
refl 404
law 12671
subst 12667 403 273 12670 12672
subst 12665 274 142 12666 12673
mp 405 12662 12674
intro 12675
mp 12517 1862 12676
intro 12677
gen 12678
mp 277 12661 12679
intro 12680
dne 12681
mp 408 12655 12682
intro 12683
intro 12684
gen 12685
gen 12686
gen 12687
gen 12688
mp 698 12648 12689
intro 12690
imp 659 89
all 12692
+ 654 17
= 655 12694
= 3930 9132
= 142 127
imp 12696 12697
spec 4657 17 4658
spec 12698 654 12699
+ 5018 142
= 12701 1
+ 5004 127
+ 5018 127
= 12703 12704
= 751 649
imp 12706 89
all 12707
imp 12708 89
= 648 859
imp 12710 89
all 12711
imp 12712 89
+ 1449 127
= 12714 598
+ 5004 142
= 12716 598
imp 12717 219
imp 12715 12718
imp 12713 12719
= 1558 1534
imp 12721 89
all 12722
imp 12723 89
+ 1632 142
= 12725 605
* 859 1
+ 12727 450
= 12728 605
imp 12729 219
imp 12726 12730
imp 12724 12731
all 12732
= 2479 1734
imp 12734 89
all 12735
imp 12736 89
+ 2360 450
= 12738 776
* 1534 1
+ 12740 17
= 12741 776
imp 12742 219
imp 12739 12743
imp 12737 12744
all 12745
all 12746
= 648 1699
imp 12748 89
all 12749
imp 12750 89
+ 1735 127
= 12752 809
* 1734 1
+ 12754 17
= 12755 809
imp 12756 219
imp 12753 12757
imp 12751 12758
all 12759
all 12760
all 12761
all 7992
spec 667 450 1862
spec 12763 142 12764
spec 12762 17 12765
spec 12747 127 12766
spec 12733 1 12767
spec 12720 5 12768
mp 12709 12769 1862
mp 659 12770 1862
mp 656 12771 1862
mp 123 6058 12772
= 1558 859
imp 12774 89
all 12775
imp 12776 89
= 12701 598
= 12703 598
imp 12779 365
imp 12778 12780
imp 12777 12781
= 2479 1534
imp 12783 89
all 12784
imp 12785 89
+ 1632 450
= 12787 605
+ 12727 142
= 12789 605
imp 12790 219
imp 12788 12791
imp 12786 12792
all 12793
= 1535 1734
imp 12795 89
all 12796
imp 12797 89
+ 2360 598
= 12799 776
imp 12800 12743
imp 12798 12801
all 12802
all 12803
spec 12762 127 12765
spec 12804 17 12805
spec 12794 5 12806
spec 12782 1 12807
mp 653 12808 1862
mp 656 12809 1862
mp 659 12810 1862
mp 219 12773 12811
subst 955 5 1 12812 4028
subst 1382 1 5 12813 4877
refl 12694
law 12815
subst 12705 5 1 12814 12816
= 1 12714
refl 658
law 12819
subst 12818 658 450 1862 12820
subst 4550 658 12694 12817 12821
subst 12702 450 12694 12822 1862
mp 12695 12700 12823
mp 5016 1862 12824
intro 12825
gen 12826
mp 12693 1862 12827
intro 12828
dne 12829
mp 37 1862 12830
intro 12831
gen 12832
mp 676 1862 12833
intro 12834
dne 12835
intro 12836
mp 684 1862 1862
intro 12838
intro 12839
mp 686 1862 12840
intro 12841
dne 12842
mp 684 12837 12843
intro 12844
mp 388 1862 1862
intro 12846
intro 12847
mp 686 1862 12848
intro 12849
dne 12850
mp 388 12845 12851
intro 12852
mp 687 12853 1862
intro 12854
mp 677 1862 1862
intro 12856
intro 12857
mp 679 1862 12858
intro 12859
dne 12860
mp 677 12855 12861
intro 12862
intro 10122
intro 12864
mp 679 1862 12865
intro 12866
dne 12867
mp 672 12863 12868
intro 12869
mp 680 12870 1862
intro 12871
intro 12872
gen 12873
gen 12874
gen 12875
gen 12876
mp 693 12691 12877
intro 12878
s 12701
+ 12880 1
= 12881 12701
imp 12882 89
all 12883
imp 12884 89
spec 196 655 1862
+ 12714 1
= 12887 12701
imp 12888 89
all 12889
imp 12890 89
= 12881 12714
imp 12892 89
all 12893
imp 12894 89
+ 5791 450
s 12896
+ 12897 1
* 859 17
+ 12899 142
= 12898 12900
imp 12901 89
all 12902
imp 12903 89
+ 12900 1
= 12905 5
imp 12906 89
all 12907
imp 12908 89
= 12898 5
imp 12910 89
all 12911
imp 12912 89
imp 12909 12913
imp 12904 12914
* 1534 142
+ 12916 598
s 12917
+ 12918 1
= 12919 17
imp 12920 89
all 12921
imp 12922 89
= 12919 5
imp 12924 89
all 12925
imp 12926 89
imp 123 12927
imp 12923 12928
all 12929
s 655
spec 140 12931 1862
spec 12930 658 12932
spec 12915 655 12933
+ 5018 649
+ 12935 1
= 12936 12714
imp 12937 89
all 12938
imp 12939 89
= 12881 12935
imp 12941 89
all 12942
imp 12943 89
+ 5791 859
= 12898 12945
imp 12946 89
all 12947
imp 12948 89
+ 12945 1
= 12950 5
imp 12951 89
all 12952
imp 12953 89
imp 12954 12913
imp 12949 12955
+ 654 647
spec 12930 12957 12932
spec 12956 658 12958
+ 5018 647
+ 12960 1
= 12961 12935
imp 12962 89
all 12963
imp 12964 89
= 12881 12960
imp 12966 89
all 12967
imp 12968 89
+ 5791 649
= 12898 12970
imp 12971 89
all 12972
imp 12973 89
+ 12970 1
= 12975 5
imp 12976 89
all 12977
imp 12978 89
imp 12979 12913
imp 12974 12980
+ 654 384
spec 12930 12982 12932
spec 12981 12957 12983
= 12931 12982
= 12880 1
imp 12986 12913
spec 125 12931 1862
spec 12987 12982 12988
= 1 12960
addS 654 127
law 12991
refl 12982
law 12993
subst 12990 12982 12931 12992 12994
mp 12985 12989 12995
mp 12969 12984 12996
+ 5018 1
= 12998 5018
imp 12999 89
all 13000
imp 13001 89
+ 5791 1
= 13003 5791
imp 13004 89
all 13005
imp 13006 89
+ 5791 5
= 12975 13008
imp 13009 89
all 13010
imp 13011 89
imp 8118 13012
imp 13007 13013
+ 12916 1
= 13015 12916
imp 13016 89
all 13017
imp 13018 89
+ 12916 17
+ 13020 1
+ 12916 5
= 13021 13022
imp 13023 89
all 13024
imp 13025 89
imp 123 13026
imp 13019 13027
all 13028
+ 10993 1
= 13030 127
imp 13031 89
all 13032
imp 13033 89
+ 10993 17
+ 13035 1
= 13036 150
imp 13037 89
all 13038
imp 13039 89
imp 123 13040
imp 13034 13041
all 13042
all 13043
spec 159 654 1862
spec 13044 654 13045
spec 13029 384 13046
spec 13014 647 13047
spec 107 654 1862
mp 13002 13048 13049
mp 653 13050 1862
mp 12965 12997 13051
mp 12944 12959 13052
+ 1449 1
= 13054 12714
imp 13055 89
all 13056
imp 13057 89
= 12936 1449
imp 13059 89
all 13060
imp 13061 89
= 12950 12899
imp 13063 89
all 13064
imp 13065 89
+ 12899 1
= 13067 5
imp 13068 89
all 13069
imp 13070 89
imp 13071 12954
imp 13066 13072
+ 12916 1534
+ 13074 1
= 13075 17
imp 13076 89
all 13077
imp 13078 89
= 13075 5
imp 13080 89
all 13081
imp 13082 89
imp 123 13083
imp 13079 13084
all 13085
spec 140 12957 1862
spec 13086 657 13087
spec 13073 658 13088
* 649 183
+ 13090 1
= 13091 1449
imp 13092 89
all 13093
imp 13094 89
= 12936 13090
imp 13096 89
all 13097
imp 13098 89
* 859 384
= 12950 13100
imp 13101 89
all 13102
imp 13103 89
+ 13100 1
= 13105 5
imp 13106 89
all 13107
imp 13108 89
imp 13109 12954
imp 13104 13110
* 647 6
spec 13086 13112 13087
spec 13111 657 13113
= 12957 13112
= 12935 1
imp 13116 12954
spec 125 12957 1862
spec 13117 13112 13118
= 1 13090
mulS 647 5
law 13121
refl 13112
law 13123
subst 13120 13112 12957 13122 13124
mp 13115 13119 13125
mp 13099 13114 13126
= 13105 1632
imp 13128 89
all 13129
imp 13130 89
imp 5619 13131
imp 5790 13132
= 1535 1534
imp 13134 89
all 13135
imp 13136 89
* 1534 17
+ 13138 1
= 13139 2360
imp 13140 89
all 13141
imp 13142 89
imp 123 13143
imp 13137 13144
all 13145
= 1965 127
imp 13147 89
all 13148
imp 13149 89
* 1734 17
+ 13151 1
= 13152 163
imp 13153 89
all 13154
imp 13155 89
imp 123 13156
imp 13150 13157
all 13158
all 13159
spec 172 647 1862
spec 13160 647 13161
spec 13146 6 13162
spec 13133 1 13163
mp 5786 13164 5825
mp 201 13165 1862
mp 13095 13127 13166
mp 13062 13089 13167
= 658 658
spec 13056 17 1862
mp 13169 13170 12820
intro 13171
mp 13058 13168 13172
mp 12940 13053 13173
mp 12895 12934 13174
= 658 655
= 12714 1
imp 13177 12909
spec 125 658 1862
spec 13178 655 13179
= 1 12701
refl 655
law 13182
subst 13181 655 450 1862 13183
subst 13177 450 655 13184 1862
mp 13176 13180 13185
mp 12891 13175 13186
mp 12885 12886 13187
intro 13188
imp 219 89
spec 645 1 1862
spec 644 5 13191
mp 13190 13192 1862
mp 201 13189 13193
intro 13194
dne 13195
intro 13196
intro 13197
intro 13198
gen 13199
gen 13200
gen 13201
gen 13202
gen 13203
gen 13204
mp 668 12879 13205
intro 13206
imp 1382 89
spec 225 1 1862
spec 224 5 13209
mp 219 13210 9831
imp 1175 136
spec 125 5 1862
spec 13212 1 13213
subst 1382 1 5 1862 4877
mp 119 13214 13215
mp 123 1862 13216
intro 13217
mp 13208 13211 13218
intro 13219
gen 13220
gen 13221
mp 646 13207 13222
intro 13223
+ 5 273
= 13225 142
spec 7016 273 1862
* 5 514
+ 17 13228
= 13229 1
spec 3998 273 3999
subst 13230 274 142 12666 13231
mp 13226 13227 13232
intro 13233
mp 7018 1862 13234
intro 13235
gen 13236
mp 277 12661 13237
intro 13238
dne 13239
intro 13240
gen 13241
gen 13242
gen 13243
gen 13244
mp 643 13224 13245
intro 13246
s 8016
* 13248 1
* 11953 17
s 13250
= 13249 13251
imp 13252 89
all 13253
imp 13254 89
imp 1127 13255
all 13256
imp 13257 89
all 13258
imp 219 454
imp 330 13260
all 13261
* 6 598
s 13263
* 13264 1
* 10590 17
s 13266
= 13265 13267
imp 13268 89
all 13269
imp 13270 89
imp 509 13271
all 13272
imp 13273 89
all 13274
imp 13275 89
imp 13262 13276
imp 445 13277
spec 528 17 1862
spec 13278 5 13279
mp 579 13280 1862
mp 586 13281 1862
+ 11958 127
= 5 13283
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
imp 12524 13288
imp 13289 89
imp 785 11616
imp 769 13291
all 13292
all 13293
imp 13294 89
imp 13290 13295
imp 13296 89
imp 13297 89
all 13298
imp 13299 89
s 12663
* 513 450
+ 13302 17
* 13301 13303
+ 450 13304
= 13305 548
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
imp 546 13310
imp 13311 89
* 11980 127
s 13313
* 11979 605
+ 13315 142
* 13314 13316
+ 605 13317
= 13318 607
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 604 13323
imp 13324 89
imp 614 13325
imp 597 13326
all 13327
all 13328
imp 13329 89
imp 13312 13330
imp 13331 89
s 403
* 267 142
+ 13334 5
* 13333 13335
+ 142 13336
spec 13298 13337 1862
= 25 513
imp 13339 89
all 13340
imp 13341 89
imp 136 10820
spec 190 5 1862
spec 13343 267 13344
= 143 513
imp 13346 89
all 13347
imp 13348 89
imp 3349 136
imp 7936 13350
= 143 17
imp 13352 89
all 13353
imp 13354 89
imp 123 721
imp 13355 13356
all 13357
spec 140 5 1862
spec 13358 127 13359
spec 13351 267 13360
mp 6936 13361 1862
+ 10493 1
= 13363 513
imp 13364 89
all 13365
imp 13366 89
= 143 10493
imp 13368 89
all 13369
imp 13370 89
* 51 450
= 3345 13372
imp 13373 89
all 13374
imp 13375 89
+ 13372 1
= 13377 5
imp 13378 89
all 13379
imp 13380 89
imp 13381 3349
imp 13376 13382
spec 5189 5919 5190
spec 13383 267 13384
= 127 5919
spec 9702 5919 9703
= 1 10493
spec 56 127 1862
refl 5919
law 13390
subst 13388 5919 127 13389 13391
mp 13386 13387 13392
mp 13371 13385 13393
= 143 142
imp 13395 89
all 13396
imp 13397 89
= 13377 654
imp 13399 89
all 13400
imp 13401 89
imp 3349 13402
imp 7896 13403
= 317 649
imp 13405 89
all 13406
imp 13407 89
+ 5508 1
= 13409 1449
imp 13410 89
all 13411
imp 13412 89
imp 123 13413
imp 13408 13414
all 13415
= 13409 163
imp 13417 89
all 13418
imp 13419 89
imp 123 13420
imp 579 13421
all 13422
all 13423
spec 172 51 1862
spec 13424 183 13425
spec 13416 127 13426
spec 13404 127 13427
spec 321 17 1862
mp 7892 13428 13429
spec 107 127 1862
mp 13398 13430 13431
mp 13367 13394 13432
mp 13349 13362 13433
mp 13342 13345 13434
mp 546 1862 13435
* 1 13335
+ 13437 142
* 13438 268
+ 13439 5
= 13337 13440
spec 13307 13438 1862
s 556
* 13443 13303
+ 450 13444
* 1 13303
+ 13446 450
* 13447 514
+ 13448 17
= 13445 13449
s 12525
* 11952 598
+ 13452 5
* 13451 13453
+ 598 13454
* 1 13453
+ 13456 598
* 13457 11953
+ 13458 5
= 13455 13459
all 13460
s 12548
* 11979 17
+ 13463 5
* 13462 13464
+ 17 13465
* 1 13464
+ 13467 17
* 13468 11980
+ 13469 5
= 13466 13470
all 13471
all 13472
spec 541 267 1862
spec 13473 142 13474
spec 13461 5 13475
spec 13450 1 13476
mp 13441 13442 13477
intro 13478
mp 13309 13436 13479
intro 13480
mp 13312 1862 13481
= 12603 13317
imp 13483 89
all 13484
imp 13485 89
* 11153 1
= 13487 5
imp 13488 89
all 13489
imp 13490 89
+ 776 5
= 13492 11190
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
imp 11189 13497
imp 13498 89
imp 13491 13499
imp 11197 13500
+ 13452 127
* 13251 13502
= 184 11199
imp 13504 89
all 13505
imp 13506 89
+ 11204 17
= 809 13508
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
imp 13507 13513
imp 13514 89
* 11199 1
= 13516 5
imp 13517 89
all 13518
imp 13519 89
+ 809 5
= 13521 13508
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
imp 13507 13526
imp 13527 89
imp 13520 13528
imp 13515 13529
all 13530
= 184 11733
imp 13532 89
all 13533
imp 13534 89
+ 11738 17
= 1548 13536
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
imp 13535 13541
imp 13542 89
* 11733 1
= 13544 5
imp 13545 89
all 13546
imp 13547 89
+ 1548 5
= 13549 13536
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
imp 13535 13554
imp 13555 89
imp 13548 13556
imp 13543 13557
all 13558
all 13559
= 1691 548
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 546 13565
imp 13566 89
+ 1691 5
= 13568 548
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 546 13573
imp 13574 89
imp 560 13575
imp 13567 13576
all 13577
all 13578
all 13579
spec 574 598 1862
spec 13580 450 13581
spec 13560 5 13582
spec 13531 1 13583
spec 13501 13503 13584
mp 614 13585 1862
= 12603 13314
imp 13587 89
all 13588
imp 13589 89
* 859 605
s 13591
* 13592 142
s 13593
= 13487 13594
imp 13595 89
all 13596
imp 13597 89
* 13594 5
= 13487 13599
imp 13600 89
all 13601
imp 13602 89
imp 13598 13603
= 13516 17
imp 13605 89
all 13606
imp 13607 89
= 13516 69
imp 13609 89
all 13610
imp 13611 89
imp 13608 13612
all 13613
spec 350 13248 1862
spec 13614 13251 13615
spec 13604 13502 13616
* 6 605
s 13618
* 13619 1
= 13620 13594
imp 13621 89
all 13622
imp 13623 89
imp 7491 13624
spec 13625 5 1862
mp 597 13626 1862
mp 13590 13617 13627
mp 13486 13586 13628
intro 13629
intro 13630
gen 13631
gen 13632
mp 13329 13482 13633
intro 13634
mp 13332 13338 13635
intro 13636
mp 13300 1862 13637
intro 13638
gen 13639
mp 13259 13282 13640
intro 13641
dne 13642
intro 13643
intro 13644
intro 13645
gen 13646
gen 13647
gen 13648
gen 13649
mp 638 13247 13650
intro 13651
mp 546 1862 1862
intro 13653
intro 13654
mp 554 1862 13655
intro 13656
dne 13657
mp 546 1862 13658
mp 552 1862 1862
intro 13660
intro 13661
mp 554 1862 13662
intro 13663
dne 13664
+ 598 17
= 13666 13283
imp 13667 89
all 13668
imp 13669 89
= 12525 17
imp 13671 89
all 13672
+ 11985 142
= 3384 13674
imp 13675 89
all 13676
imp 13677 89
* 8 11953
+ 13679 127
= 13666 13680
spec 13676 8 1862
* 18 11980
+ 13683 142
= 9132 13684
* 5 11953
+ 13686 127
subst 4388 598 13687 1862 4497
* 17 11980
+ 13689 142
+ 13690 1
= 13691 13684
* 11980 5
= 1 13693
refl 12525
law 13695
subst 13694 12525 17 1862 13696
subst 935 17 12525 13697 4321
+ 13690 13693
= 13699 1
* 1 6444
* 5 6444
* 5 450
+ 13703 127
+ 13702 13704
+ 5 13705
+ 4060 13706
+ 13701 13707
+ 1 13708
= 1 13684
= 13684 1
+ 13702 13703
+ 5 13712
+ 4060 13713
+ 13701 13714
+ 1 13715
+ 13716 127
* 5 6504
* 17 6504
+ 13719 8714
+ 17 13720
+ 8850 13721
+ 13718 13722
+ 5 13723
+ 13724 142
= 13725 1
+ 13715 127
+ 1 13727
+ 13723 142
+ 5 13729
= 13730 8
= 13729 1
+ 13714 127
+ 13701 13733
+ 13722 142
+ 13718 13735
+ 13718 1
= 13736 13737
= 13735 1
+ 13713 127
+ 4060 13740
+ 13721 142
+ 8850 13742
+ 8850 1
= 13743 13744
= 13742 1
+ 13712 127
+ 5 13747
+ 13720 142
+ 17 13749
= 13750 25
+ 13720 1
+ 8714 1
+ 13719 13753
= 13752 13754
* 598 605
* 127 13756
+ 13757 5
+ 13758 1
+ 13757 8
= 13759 13760
all 13761
spec 23 13702 1862
spec 13762 13703 13763
spec 13755 127 13764
refl 13748
law 13766
subst 13751 13747 13705 13765 13767
+ 13721 1
+ 17 13752
= 13769 13770
spec 3941 13712 3942
spec 13771 127 13772
subst 13746 13748 13706 13768 13773
refl 13741
law 13775
subst 13745 13740 13706 13774 13776
+ 13722 1
+ 8850 13769
= 13778 13779
+ 8852 5
+ 13781 1
+ 8852 8
= 13782 13783
all 13784
spec 23 4060 1862
spec 13785 13713 13786
spec 13780 127 13787
subst 13739 13741 13707 13777 13788
refl 13734
law 13790
subst 13738 13733 13707 13789 13791
+ 13723 1
+ 13718 13778
= 13793 13794
* 17 13756
+ 13796 5
+ 13797 1
+ 13796 8
= 13798 13799
all 13800
spec 23 13701 1862
spec 13801 13714 13802
spec 13795 127 13803
subst 13732 13734 13708 13792 13804
refl 13728
law 13806
subst 13731 13727 13708 13805 13807
+ 13724 1
+ 5 13793
= 13809 13810
spec 23 1 1862
spec 22 13715 13812
spec 13811 127 13813
subst 13726 13728 13709 13808 13814
= 13684 3930
= 13683 1
+ 6444 450
+ 51 13818
* 13 13819
+ 6504 598
+ 51 13821
* 9542 13822
= 13823 1
+ 13701 4060
+ 1 13825
+ 13826 13713
+ 13718 8850
+ 5 13828
+ 13829 13721
= 13830 1
+ 13825 13713
+ 1 13832
+ 13828 13721
+ 5 13834
= 13835 8
+ 13828 1
+ 13718 13744
= 13837 13838
spec 13801 4060 13802
spec 13839 13713 13840
refl 13833
law 13842
subst 13836 13832 13715 13841 13843
+ 13829 1
+ 5 13837
= 13845 13846
spec 22 13825 13812
spec 13847 13713 13848
subst 13831 13833 13716 13844 13849
* 1 13819
* 5 13819
+ 13851 13852
* 5 13822
* 17 13822
+ 13854 13855
= 13856 1
+ 13826 13852
+ 13829 13855
= 13859 13845
= 13855 1
* 5 13818
+ 4179 13862
* 17 13821
+ 6212 13864
= 13865 1
+ 5 13862
+ 17 13864
= 13868 25
+ 6504 1
* 17 13870
+ 13719 70
= 13871 13872
* 127 8
+ 163 339
= 13874 13875
all 13876
spec 74 5 1862
spec 13877 6444 13878
spec 13873 450 13879
refl 13867
law 13881
subst 13869 13862 13712 13880 13882
+ 1 13864
= 13865 13884
spec 53 5 1862
refl 13863
law 13887
subst 13885 4179 5 13886 13888
subst 13866 13867 13713 13883 13889
* 17 317
+ 6212 70
= 13891 13892
spec 13877 51 13878
spec 13893 13818 13894
subst 13861 13863 13713 13890 13895
refl 13858
law 13897
subst 13860 13852 13713 13896 13898
+ 1 13855
= 13856 13900
= 13854 1
* 1 13818
+ 52 13903
* 5 13821
+ 4179 13905
= 13906 1
+ 1 13903
+ 5 13905
= 13909 8
* 5 13870
+ 13718 59
= 13911 13912
spec 73 6444 4189
spec 13913 450 13914
refl 13908
law 13916
subst 13910 13903 13825 13915 13917
+ 1 13905
= 13906 13919
refl 13904
law 13921
subst 13920 52 1 4197 13922
subst 13907 13908 13826 13918 13923
spec 4204 13818 4205
subst 13902 13904 13826 13924 13925
refl 13853
law 13927
subst 13901 13851 13826 13926 13928
subst 13857 13858 13827 13899 13929
* 9542 1
+ 59 70
= 13931 13932
spec 80 1 1862
spec 79 5 13934
spec 13933 13819 13935
subst 13824 13853 13827 13930 13936
subst 13824 13827 13716 13850 13937
* 13 11953
* 9542 11980
= 13940 13931
= 11980 1
+ 13818 51
+ 13821 51
= 13944 1
+ 51 450
+ 6444 13946
+ 6504 317
+ 51 13870
= 13948 13949
+ 13756 8
+ 13756 1
+ 5 13952
= 13951 13953
all 13954
spec 34 6444 1862
spec 13955 51 13956
spec 13950 450 13957
+ 6444 4125
+ 598 51
+ 6504 13960
= 13961 13870
spec 9204 51 9205
refl 13959
law 13964
subst 13962 4125 13946 13963 13965
+ 13821 1
+ 6504 1542
= 13967 13968
+ 13756 5
+ 13970 1
= 13971 13951
all 13972
spec 23 6444 1862
spec 13973 450 13974
spec 13969 51 13975
subst 13945 13959 13947 13966 13976
subst 13945 13947 13819 13958 13977
s 13818
= 1 13944
+ 13818 0
s 13981
+ 13821 0
s 13983
= 13984 208
add0 13818
law 13986
refl 13982
law 13988
subst 13985 13981 13818 13987 13989
addS 13818 0
law 13991
subst 13945 13982 13979 13990 13992
refl 13943
law 13994
subst 13980 13943 13979 13993 13995
= 11980 208
= 11979 1
* 4113 450
* 13946 598
= 14000 1
+ 450 6444
spec 9204 6444 9205
+ 13372 6444
* 51 598
+ 14005 6504
+ 1 6504
= 14006 14007
spec 56 450 1862
refl 14004
law 14010
subst 14008 13372 450 14009 14011
* 13946 1
+ 55 1032
= 14013 14014
spec 4104 142 4105
spec 14015 450 14016
subst 14001 14004 14002 14012 14017
subst 14001 14002 13818 14003 14018
= 11979 8738
= 649 1
= 1 4125
= 4125 1
+ 142 0
s 14024
= 3637 208
add0 142
law 14027
refl 14025
law 14029
subst 14026 14024 142 14028 14030
addS 142 0
law 14032
subst 14023 14025 647 14031 14033
refl 3927
law 14035
subst 14022 3927 647 14034 14036
subst 14021 3927 4113 4131 14037
refl 11952
law 14039
subst 14020 647 4113 14038 14040
subst 13998 13999 13818 14019 14041
refl 11953
law 14043
subst 13997 11952 13818 14042 14044
subst 13942 13979 13943 13996 14045
subst 13942 13943 13819 13978 14046
refl 13939
law 14048
subst 13941 11953 13819 14047 14049
= 13683 11985
refl 13679
law 14052
subst 14051 8 13 9564 14053
subst 13817 13939 13820 14050 14054
subst 13817 13820 13716 13938 14055
refl 13680
law 14057
subst 13816 13679 13716 14056 14058
subst 13711 13717 13709 13815 14059
subst 13710 13680 13709 14060 14058
+ 13706 13826
+ 8714 142
+ 13719 14063
+ 17 14064
+ 14065 13829
= 14066 1
+ 4060 13705
+ 13701 14068
+ 1 14069
+ 5 14070
+ 8850 14064
+ 13718 14072
+ 5 14073
+ 17 14074
= 14075 1
+ 5 14069
+ 1 14077
+ 17 14073
+ 5 14079
= 14080 8
= 14079 1
+ 5 14068
+ 13701 14083
+ 17 14072
+ 13718 14085
= 14086 13737
+ 17 13744
+ 8850 25
= 14088 14089
spec 3921 4060 3922
spec 14090 13705 14091
refl 14084
law 14093
subst 14087 14083 13707 14092 14094
+ 17 13737
+ 13718 25
= 14096 14097
spec 3921 13701 3922
spec 14098 14068 14099
subst 14082 14084 13708 14095 14100
refl 14078
law 14102
subst 14081 14077 13708 14101 14103
spec 3921 1 3922
spec 32 14069 14105
subst 14076 14078 13709 14104 14106
+ 13705 13826
+ 5 14108
+ 14064 13829
+ 17 14110
= 14111 25
= 14110 1
+ 4060 13704
+ 13701 14114
+ 1 14115
+ 13702 14116
+ 8850 14063
+ 13718 14118
+ 5 14119
+ 13719 14120
= 14121 1
+ 13702 14115
+ 1 14123
+ 13719 14119
+ 5 14125
= 14126 8
= 14125 1
+ 13702 14114
+ 13701 14129
+ 13719 14118
+ 13718 14131
= 14132 13737
+ 13719 13744
+ 13719 1
+ 8850 14135
= 14134 14136
+ 13757 1
+ 5 14138
= 13760 14139
all 14140
spec 34 13702 1862
spec 14141 4060 14142
spec 14137 13704 14143
refl 14130
law 14145
subst 14133 14129 14068 14144 14146
+ 13719 13737
+ 13718 14135
= 14148 14149
spec 14141 13701 14142
spec 14150 14114 14151
subst 14128 14130 14069 14147 14152
refl 14124
law 14154
subst 14127 14123 14069 14153 14155
+ 13719 8
+ 5 14135
= 14157 14158
spec 14141 1 14142
spec 14159 14115 14160
subst 14122 14124 14070 14156 14161
+ 13704 13826
+ 13702 14163
+ 14063 13829
+ 13719 14165
= 14166 14135
= 14165 1
+ 4060 127
+ 13701 14169
+ 1 14170
+ 13703 14171
+ 8850 142
+ 13718 14173
+ 5 14174
+ 8714 14175
= 14176 1
+ 13703 14170
+ 1 14178
+ 8714 14174
+ 5 14180
= 14181 8
= 14180 1
+ 13703 14169
+ 13701 14184
+ 8714 14173
+ 13718 14186
= 14187 13737
+ 8714 13744
+ 8850 13753
= 14189 14190
+ 8781 8
+ 8781 1
+ 5 14193
= 14192 14194
all 14195
spec 34 13703 1862
spec 14196 4060 14197
spec 14191 127 14198
refl 14185
law 14200
subst 14188 14184 14114 14199 14201
+ 8714 13737
+ 13718 13753
= 14203 14204
spec 14196 13701 14197
spec 14205 14169 14206
subst 14183 14185 14115 14202 14207
refl 14179
law 14209
subst 14182 14178 14115 14208 14210
+ 8714 8
+ 5 13753
= 14212 14213
spec 14196 1 14197
spec 14214 14170 14215
subst 14177 14179 14116 14211 14216
+ 127 13826
+ 13703 14218
+ 142 13829
+ 8714 14220
= 14221 13753
= 14220 1
+ 127 13825
+ 1 14224
+ 142 13828
+ 5 14226
= 14227 8
= 14226 1
+ 127 4060
+ 13701 14230
+ 142 8850
+ 13718 14232
= 14233 13737
spec 3931 4060 3932
refl 14231
law 14236
subst 14234 14230 14169 14235 14237
+ 142 13737
+ 13718 143
= 14239 14240
spec 3990 13701 3991
spec 14241 4060 14242
subst 14229 14231 14170 14238 14243
refl 14225
law 14245
subst 14228 14224 14170 14244 14246
spec 3990 1 3991
spec 4120 13825 14248
subst 14223 14225 14171 14247 14249
refl 14219
law 14251
subst 14222 14218 14171 14250 14252
+ 14063 1
+ 8714 143
= 14254 14255
+ 8781 5
+ 14257 1
= 14258 14192
all 14259
spec 23 13703 1862
spec 14260 127 14261
spec 14256 13826 14262
subst 14168 14219 14172 14253 14263
subst 14168 14172 14116 14217 14264
refl 14164
law 14266
subst 14167 14163 14116 14265 14267
+ 14064 1
+ 13719 14254
= 14269 14270
spec 13762 13704 13763
spec 14271 13826 14272
subst 14113 14164 14117 14268 14273
subst 14113 14117 14070 14162 14274
refl 14109
law 14276
subst 14112 14108 14070 14275 14277
+ 14065 1
+ 17 14269
= 14279 14280
spec 3941 13705 3942
spec 14281 13826 14282
subst 14067 14109 14071 14278 14283
subst 14067 14071 13709 14107 14284
+ 13706 12525
+ 14065 13693
= 14287 14279
= 13693 1
* 13819 1
* 13822 5
= 14291 1
* 13818 1
+ 55 14293
* 13821 5
+ 248 14295
= 14296 1
+ 1 14293
+ 5 14295
= 14299 8
= 14295 1
+ 6723 1032
* 6504 5
+ 14303 6516
= 14304 1
+ 13701 1032
+ 13718 6516
= 14307 13737
= 1864 8738
spec 66 450 1862
spec 14309 1 14310
refl 14306
law 14312
subst 14308 1032 4060 14311 14313
= 14304 9851
= 14303 1
* 142 4060
* 450 8850
= 14318 1
* 2314 450
* 13703 1
* 5 1032
= 14321 14322
spec 85 142 2324
spec 14323 450 14324
* 1065 450
* 1030 598
= 14327 8738
refl 14326
law 14329
subst 14328 1065 2314 4063 14330
= 1 14327
spec 6886 1 6887
spec 6708 450 14333
subst 14332 14326 14317 14334 14330
subst 14319 14326 14320 14331 14335
subst 14319 14320 13701 14325 14336
* 450 6516
= 14338 1032
refl 6724
law 14340
subst 14339 1032 4060 14311 14341
* 6504 1
* 450 1864
= 14343 14344
spec 6886 450 6887
spec 14345 1 14346
subst 14316 6724 14317 14342 14347
subst 14316 14317 13701 14337 14348
refl 14302
law 14350
subst 14315 6723 13701 14349 14351
subst 14305 14306 13825 14314 14352
* 13821 1
+ 14343 1864
= 14354 14355
* 13970 1
* 13756 1
+ 14358 59
= 14357 14359
all 14360
spec 80 6444 1862
spec 14361 450 14362
spec 14356 1 14363
subst 14301 14302 13825 14353 14364
refl 14298
law 14366
subst 14300 14293 13825 14365 14367
+ 1 14295
= 14296 14369
refl 14294
law 14371
subst 14370 55 1 4093 14372
subst 14297 14298 13826 14368 14373
* 13822 1
+ 55 14354
= 14375 14376
spec 4104 13818 4105
spec 14377 1 14378
subst 14292 14294 13826 14374 14379
= 13693 64
subst 14381 11953 13819 14047 13696
subst 14289 14290 13826 14380 14382
refl 14286
law 14384
subst 14288 12525 13826 14383 14385
+ 1 13693
= 13699 14387
= 13690 1
= 13690 3930
= 13689 1
= 13689 70
refl 13686
law 14393
subst 14392 11953 13819 14047 14394
subst 14391 13852 13713 13896 14395
refl 13687
law 14397
subst 14390 13686 13713 14396 14398
subst 14389 13740 13706 13774 14399
+ 13687 12525
refl 14401
law 14402
subst 14388 13687 13706 14400 14403
subst 13700 14286 14062 14386 14404
subst 13700 14062 13709 14285 14405
subst 13700 13709 13680 14061 14406
subst 13692 12525 17 13698 14407
subst 13685 13687 598 13688 14408
mp 13681 13682 14409
intro 14410
mp 13678 1862 14411
intro 14412
gen 14413
mp 13673 1862 14414
intro 14415
dne 14416
mp 13670 1862 14417
intro 14418
gen 14419
mp 551 13665 14420
intro 14421
dne 14422
mp 565 13659 14423
intro 14424
intro 14425
intro 14426
gen 14427
gen 14428
gen 14429
gen 14430
gen 14431
mp 575 13652 14432
intro 14433
* 752 1160
+ 127 14435
= 14436 1
* 127 127
* 17 14438
* 1 14439
+ 17 1305
+ 5 14441
+ 14440 14442
+ 6776 14443
+ 2303 14444
+ 64 14445
* 5 1160
+ 14447 127
* 14448 647
+ 14449 17
= 1 14450
= 14450 1
+ 14440 14441
+ 6776 14453
+ 2303 14454
+ 64 14455
+ 14456 5
* 5 1300
* 142 142
* 127 14459
* 5 14460
+ 127 5351
+ 14461 14462
+ 6679 14463
+ 14458 14464
+ 2337 14465
+ 14466 17
= 14467 1
+ 14455 5
+ 64 14469
+ 14465 17
+ 2337 14471
+ 2337 1
= 14472 14473
= 14471 1
+ 14454 5
+ 2303 14476
+ 14464 17
+ 14458 14478
+ 14458 1
= 14479 14480
= 14478 1
+ 14453 5
+ 6776 14483
+ 14463 17
+ 6679 14485
+ 6679 1
= 14486 14487
= 14485 1
+ 14441 5
+ 14440 14490
+ 14462 17
+ 14461 14492
+ 14461 1
= 14493 14494
= 14492 1
+ 5 1305
+ 17 14497
+ 127 25
+ 17 128
= 14499 14500
spec 4121 5 4122
spec 14501 1305 14502
+ 1305 5
+ 17 14504
+ 5351 17
+ 127 14506
= 14507 128
+ 5351 1
+ 1 5351
= 14509 14510
spec 15 1305 1862
spec 14511 5 14512
refl 14505
law 14514
subst 14508 14504 14497 14513 14515
+ 14462 1
+ 127 14509
= 14517 14518
spec 4140 1305 4141
spec 14519 5 14520
subst 14496 14505 14498 14516 14521
subst 14496 14498 14442 14503 14522
refl 14491
law 14524
subst 14495 14490 14442 14523 14525
+ 14463 1
+ 14461 14517
= 14527 14528
* 450 450
* 142 14530
* 17 14531
+ 14532 5
+ 14533 1
+ 14532 8
= 14534 14535
all 14536
spec 23 14440 1862
spec 14537 14441 14538
spec 14529 5 14539
subst 14489 14491 14443 14526 14540
refl 14484
law 14542
subst 14488 14483 14443 14541 14543
+ 14464 1
+ 6679 14527
= 14545 14546
* 17 6444
+ 14548 5
+ 14549 1
+ 14548 8
= 14550 14551
all 14552
spec 23 6776 1862
spec 14553 14453 14554
spec 14547 5 14555
subst 14482 14484 14444 14544 14556
refl 14477
law 14558
subst 14481 14476 14444 14557 14559
+ 14465 1
+ 14458 14545
= 14561 14562
* 17 6361
+ 14564 5
+ 14565 1
+ 14564 8
= 14566 14567
all 14568
spec 23 2303 1862
spec 14569 14454 14570
spec 14563 5 14571
subst 14475 14477 14445 14560 14572
refl 14470
law 14574
subst 14474 14469 14445 14573 14575
+ 14466 1
+ 2337 14561
= 14577 14578
+ 14504 1
+ 1305 8
= 14580 14581
all 14582
spec 23 64 1862
spec 14583 14455 14584
spec 14579 5 14585
subst 14468 14470 14446 14576 14586
= 14450 42
= 14449 1
+ 6776 17
+ 64 14590
* 14591 3913
+ 6679 127
+ 2337 14593
* 14594 4113
= 14595 1
+ 64 2303
+ 14597 14454
+ 2337 14458
+ 14599 1
+ 2337 14480
= 14600 14601
spec 14583 2303 14584
spec 14602 14454 14603
* 64 3913
* 14590 3913
+ 14605 14606
* 2337 4113
* 14593 4113
+ 14608 14609
= 14610 1
+ 14597 14606
+ 14599 14609
= 14613 14600
= 14609 1
+ 6776 14440
+ 14616 14441
+ 6679 14461
+ 14618 1
+ 6679 14494
= 14619 14620
spec 14553 14440 14554
spec 14621 14441 14622
* 6776 3913
* 17 3913
+ 14624 14625
* 6679 4113
* 127 4113
+ 14627 14628
= 14629 1
+ 14616 14625
+ 14618 14628
= 14632 14619
= 14628 1
+ 6212 1305
* 127 51
+ 14636 5351
= 14637 14510
refl 14635
law 14639
subst 14638 6212 17 6213 14640
* 127 317
+ 14636 339
= 14642 14643
* 142 8
+ 1063 1065
= 14645 14646
all 14647
spec 74 17 1862
spec 14648 51 14649
spec 14644 127 14650
subst 14634 14635 14441 14641 14651
refl 14631
law 14653
subst 14633 14625 14441 14652 14654
+ 1 14628
= 14629 14656
= 14627 1
* 6776 51
* 6776 127
+ 14659 14660
* 6679 51
* 6679 142
+ 14662 14663
= 14664 1
+ 6776 14660
+ 6679 14663
= 14667 14487
= 14663 1
* 1305 127
* 1 14670
* 5351 142
* 5 14672
= 14673 59
spec 6839 127 6840
refl 14671
law 14676
subst 14674 14670 14439 14675 14677
* 6679 1
* 5 6837
= 14679 14680
spec 85 1305 2324
spec 14681 127 14682
subst 14669 14671 14440 14678 14683
refl 14666
law 14685
subst 14668 14660 14440 14684 14686
+ 1 14663
= 14664 14688
spec 53 6776 1862
refl 14661
law 14691
subst 14689 14659 6776 14690 14692
subst 14665 14666 14616 14687 14693
* 6679 317
+ 14662 14679
= 14695 14696
* 14548 8
* 14548 5
* 14548 1
+ 14699 14700
= 14698 14701
all 14702
spec 74 6776 1862
spec 14703 51 14704
spec 14697 127 14705
subst 14658 14661 14616 14694 14706
refl 14626
law 14708
subst 14657 14624 14616 14707 14709
subst 14630 14631 14617 14655 14710
* 14593 1
+ 14679 339
= 14712 14713
* 14549 1
+ 14700 59
= 14715 14716
all 14717
spec 80 6776 1862
spec 14718 17 14719
spec 14714 3913 14720
subst 14615 14626 14617 14711 14721
subst 14615 14617 14454 14623 14722
refl 14612
law 14724
subst 14614 14606 14454 14723 14725
+ 1 14609
= 14610 14727
= 14608 1
* 64 51
+ 14730 2336
* 2337 51
* 2337 142
+ 14732 14733
= 14734 1
+ 64 2336
+ 2337 14733
= 14737 14473
refl 14736
law 14739
subst 14738 2336 2303 2342 14740
+ 1 14733
= 14734 14742
spec 53 64 1862
refl 14731
law 14745
subst 14743 14730 64 14744 14746
subst 14735 14736 14597 14741 14747
* 2337 317
+ 14732 2338
= 14749 14750
* 1305 8
* 1305 5
+ 14753 6809
= 14752 14754
all 14755
spec 74 64 1862
spec 14756 51 14757
spec 14751 127 14758
subst 14729 14731 14597 14748 14759
refl 14607
law 14761
subst 14728 14605 14597 14760 14762
subst 14611 14612 14598 14726 14763
* 14594 1
+ 2338 14712
= 14765 14766
* 14504 1
+ 6809 59
= 14768 14769
all 14770
spec 80 64 1862
spec 14771 14590 14772
spec 14767 3913 14773
subst 14596 14607 14598 14764 14774
subst 14596 14598 14456 14604 14775
* 14591 384
* 14594 647
= 14778 14765
= 647 1
= 1 3927
= 3927 1
s 7437
= 14025 208
refl 14783
law 14785
subst 14784 7437 127 7439 14786
addS 127 0
law 14788
subst 14782 14783 384 14787 14789
refl 3925
law 14791
subst 14781 3925 384 14790 14792
subst 14780 3925 3913 3933 14793
refl 14777
law 14795
subst 14779 384 3913 14794 14796
* 1 647
= 14449 14798
= 14448 1
+ 64 6776
+ 14801 17
+ 2337 6679
+ 14803 1
+ 2337 14487
= 14804 14805
spec 14583 6776 14584
spec 14806 17 14807
= 14448 9132
= 14447 1
* 1 14497
* 5 25
+ 2337 59
= 14812 14813
spec 73 5 4189
spec 14814 1305 14815
= 14447 59
= 1160 1
= 1160 42
refl 531
law 14820
subst 14819 434 1305 6785 14821
subst 14818 14504 14497 14513 14822
refl 534
law 14824
subst 14817 531 14497 14823 14825
subst 14810 14811 14801 14816 14826
refl 535
law 14828
subst 14809 534 14801 14827 14829
subst 14800 14802 14591 14808 14830
refl 536
law 14832
subst 14799 535 14591 14831 14833
subst 14589 14777 14592 14797 14834
subst 14589 14592 14456 14776 14835
refl 537
law 14837
subst 14588 536 14456 14836 14838
subst 14452 14457 14446 14587 14839
subst 14451 537 14446 14840 14838
+ 14440 14497
+ 6776 14842
+ 2303 14843
+ 64 14844
+ 17 14845
+ 17 5351
+ 14461 14847
+ 6679 14848
+ 14458 14849
+ 2337 14850
+ 127 14851
= 14852 1
+ 17 14844
+ 64 14854
+ 127 14850
+ 2337 14856
= 14857 14473
= 14856 1
+ 17 14843
+ 2303 14860
+ 127 14849
+ 14458 14862
= 14863 14480
= 14862 1
+ 17 14842
+ 6776 14866
+ 127 14848
+ 6679 14868
= 14869 14487
= 14868 1
+ 14440 14498
+ 127 14847
+ 14461 14873
= 14874 14494
refl 14872
law 14876
subst 14875 14498 14442 14503 14877
+ 127 14494
+ 14461 128
= 14879 14880
spec 4121 14440 4122
spec 14881 14497 14882
subst 14871 14872 14443 14878 14883
refl 14867
law 14885
subst 14870 14866 14443 14884 14886
+ 127 14487
+ 6679 128
= 14888 14889
spec 4121 6776 4122
spec 14890 14842 14891
subst 14865 14867 14444 14887 14892
refl 14861
law 14894
subst 14864 14860 14444 14893 14895
+ 127 14480
+ 14458 128
= 14897 14898
spec 4121 2303 4122
spec 14899 14843 14900
subst 14859 14861 14445 14896 14901
refl 14855
law 14903
subst 14858 14854 14445 14902 14904
+ 127 14473
+ 2337 128
= 14906 14907
spec 4121 64 4122
spec 14908 14844 14909
subst 14853 14855 14446 14905 14910
= 14436 128
= 14435 1
+ 1 2306
+ 51 14914
* 14915 14497
+ 5 2308
+ 51 14917
* 14918 14847
= 14919 1
+ 2303 14616
+ 64 14921
+ 14497 14922
+ 14458 14618
+ 2337 14924
+ 14847 14925
= 14926 1
+ 14440 1305
+ 6776 14928
+ 2303 14929
+ 64 14930
+ 5 14931
+ 14461 5351
+ 6679 14933
+ 14458 14934
+ 2337 14935
+ 17 14936
= 14937 1
+ 5 14930
+ 64 14939
+ 17 14935
+ 2337 14941
= 14942 14473
= 14941 1
+ 5 14929
+ 2303 14945
+ 17 14934
+ 14458 14947
= 14948 14480
= 14947 1
+ 5 14928
+ 6776 14951
+ 17 14933
+ 6679 14953
= 14954 14487
+ 17 14494
+ 14461 25
= 14956 14957
spec 3921 14440 3922
spec 14958 1305 14959
refl 14952
law 14961
subst 14955 14951 14842 14960 14962
+ 17 14487
+ 6679 25
= 14964 14965
spec 3921 6776 3922
spec 14966 14928 14967
subst 14950 14952 14843 14963 14968
refl 14946
law 14970
subst 14949 14945 14843 14969 14971
+ 17 14480
+ 14458 25
= 14973 14974
spec 3921 2303 3922
spec 14975 14929 14976
subst 14944 14946 14844 14972 14977
refl 14940
law 14979
subst 14943 14939 14844 14978 14980
+ 17 14473
+ 2337 25
= 14982 14983
spec 3921 64 3922
spec 14984 14930 14985
subst 14938 14940 14845 14981 14986
+ 1305 14922
+ 5 14988
+ 5351 14925
+ 17 14990
= 14991 25
= 14990 1
+ 1305 14921
+ 64 14994
+ 5351 14924
+ 2337 14996
= 14997 14473
= 14996 1
+ 1305 14616
+ 2303 15000
+ 5351 14618
+ 14458 15002
= 15003 14480
= 15002 1
+ 1305 14440
+ 6776 15006
+ 5351 14461
+ 6679 15008
= 15009 14487
spec 14511 14440 14512
refl 15007
law 15012
subst 15010 15006 14928 15011 15013
+ 5351 14487
+ 6679 14509
= 15015 15016
+ 6444 8
+ 6444 1
+ 5 15019
= 15018 15020
all 15021
spec 34 1305 1862
spec 15022 6776 15023
spec 15017 14440 15024
subst 15005 15007 14929 15014 15025
refl 15001
law 15027
subst 15004 15000 14929 15026 15028
+ 5351 14480
+ 14458 14509
= 15030 15031
spec 15022 2303 15023
spec 15032 14616 15033
subst 14999 15001 14930 15029 15034
refl 14995
law 15036
subst 14998 14994 14930 15035 15037
+ 5351 14473
+ 2337 14509
= 15039 15040
spec 15022 64 15023
spec 15041 14921 15042
subst 14993 14995 14931 15038 15043
refl 14989
law 15045
subst 14992 14988 14931 15044 15046
+ 14847 1
+ 17 14509
= 15048 15049
spec 3941 1305 3942
spec 15050 14922 15051
subst 14927 14989 14932 15047 15052
subst 14927 14932 14845 14987 15053
* 51 14497
* 14914 14497
+ 15055 15056
* 51 14847
* 14917 14847
+ 15058 15059
= 15060 1
+ 14497 15056
+ 14847 15059
= 15063 15048
= 15059 1
+ 2303 14440
+ 14801 15066
+ 14458 14461
+ 14803 15068
= 15069 1
+ 6776 15066
+ 64 15071
+ 6679 15068
+ 2337 15073
= 15074 14473
+ 6679 14480
+ 14458 14487
= 15076 15077
+ 14548 1
+ 5 15079
= 14551 15080
all 15081
spec 34 6776 1862
spec 15082 2303 15083
spec 15078 14440 15084
refl 15072
law 15086
subst 15075 15071 14921 15085 15087
spec 14806 15066 14807
subst 15070 15072 14922 15088 15089
* 2306 14497
+ 14811 15091
* 5 14847
* 2308 14847
+ 15093 15094
= 15095 1
+ 14801 15091
+ 14803 15094
= 15098 14804
= 15094 1
* 2306 1305
+ 2307 15101
* 2308 5351
+ 2309 15103
= 15104 1
+ 2303 15101
+ 14458 15103
= 15107 14480
= 15103 1
* 127 1305
* 1 15110
* 142 5351
* 5 15112
= 15113 59
= 15112 1
* 434 127
* 1159 142
= 15117 2314
refl 15116
law 15119
subst 15118 434 1305 6785 15120
= 1 15117
* 142 339
= 6763 15123
spec 6709 17 6710
spec 15124 127 15125
subst 15122 15116 15110 15126 15120
subst 15115 15116 14670 15121 15127
subst 15115 14670 14439 14675 15128
refl 15111
law 15130
subst 15114 15110 14439 15129 15131
spec 2323 1305 2325
subst 15109 15111 14440 15132 15133
refl 15106
law 15135
subst 15108 15101 14440 15134 15136
+ 1 15103
= 15104 15138
refl 15102
law 15140
subst 15139 2307 2303 2327 15141
subst 15105 15106 15066 15137 15142
* 2308 25
+ 2309 2321
= 15144 15145
* 1295 8
* 1295 5
* 1295 1
+ 15148 15149
= 15147 15150
all 15151
spec 74 2306 1862
spec 15152 5 15153
spec 15146 1305 15154
subst 15100 15102 15066 15143 15155
refl 15097
law 15157
subst 15099 15091 15066 15156 15158
+ 1 15094
= 15095 15160
refl 15092
law 15162
subst 15161 14811 14801 14816 15163
subst 15096 15097 15067 15159 15164
* 14917 1
+ 59 2321
= 15166 15167
spec 79 2306 13934
spec 15168 14497 15169
subst 15065 15092 15067 15165 15170
subst 15065 15067 14922 15090 15171
refl 15062
law 15173
subst 15064 15056 14922 15172 15174
+ 1 15059
= 15060 15176
= 15058 1
* 51 1305
+ 248 15179
* 51 5351
+ 5508 15181
= 15182 1
+ 5 15179
+ 17 15181
= 15185 25
spec 56 1305 1862
refl 15184
law 15188
subst 15186 15179 1305 15187 15189
+ 1 15181
= 15182 15191
spec 56 5 1862
refl 15180
law 15194
subst 15192 248 5 15193 15195
subst 15183 15184 14497 15190 15196
* 51 25
+ 5508 55
= 15198 15199
* 51 8
+ 248 55
= 15201 15202
all 15203
spec 74 51 1862
spec 15204 5 15205
spec 15200 1305 15206
subst 15178 15180 14497 15197 15207
refl 15057
law 15209
subst 15177 15055 14497 15208 15210
subst 15061 15062 14923 15175 15211
* 14918 1
+ 55 15166
= 15213 15214
spec 4104 14914 4105
spec 15215 14497 15216
subst 14920 15057 14923 15212 15217
subst 14920 14923 14845 15054 15218
* 14915 531
* 14918 1160
= 15221 15213
refl 15220
law 15223
subst 15222 531 14497 14823 15224
* 1 1160
= 14435 15226
= 752 1
+ 14914 51
+ 14917 51
= 15230 1
+ 51 2306
+ 1 15232
+ 5 317
+ 51 8
= 15234 15235
spec 34 1 1862
spec 33 51 15237
spec 15236 2306 15238
+ 2306 51
+ 1 15240
+ 2308 51
+ 5 15242
= 15243 8
+ 2308 1
+ 1 2308
= 15245 15246
spec 15 2306 1862
spec 15247 51 15248
refl 15241
law 15250
subst 15244 15240 15232 15249 15251
+ 14917 1
+ 5 15245
= 15253 15254
spec 22 2306 13812
spec 15255 51 15256
subst 15231 15241 15233 15252 15257
subst 15231 15233 14915 15239 15258
s 14914
= 1 15230
+ 14914 0
s 15262
+ 14917 0
s 15264
= 15265 208
add0 14914
law 15267
refl 15263
law 15269
subst 15266 15262 14914 15268 15270
addS 14914 0
law 15272
subst 15231 15263 15260 15271 15273
refl 15229
law 15275
subst 15261 15229 15260 15274 15276
= 752 208
= 654 1
* 3913 1
* 4113 5
= 15281 1
+ 55 339
+ 248 1063
= 15284 1
+ 1 339
+ 5 1063
= 15287 8
refl 15286
law 15289
subst 15288 339 2306 2330 15290
+ 1 1063
= 15284 15292
refl 15283
law 15294
subst 15293 55 1 4093 15295
subst 15285 15286 14914 15291 15296
* 4113 1
+ 55 1065
= 15298 15299
spec 4104 127 4105
spec 15300 1 15301
subst 15282 15283 14914 15297 15302
= 654 64
refl 389
law 15305
subst 15304 384 3913 14794 15306
subst 15279 15280 14914 15303 15307
refl 530
law 15309
subst 15278 389 14914 15308 15310
subst 15228 15260 15229 15277 15311
subst 15228 15229 14915 15259 15312
refl 532
law 15314
subst 15227 530 14915 15313 15315
subst 14913 15220 14916 15225 15316
subst 14913 14916 14845 15219 15317
refl 533
law 15319
subst 14912 532 14845 15318 15320
subst 14437 14846 14446 14911 15321
subst 14437 14446 537 14841 15322
gen 15323
gen 15324
gen 15325
gen 15326
mp 542 14434 15327
intro 15328
imp 509 13255
all 15330
imp 15331 89
all 15332
imp 15333 89
imp 219 15334
all 15335
spec 15335 1 1862
spec 107 1 1862
mp 107 15337 15338
intro 15339
imp 388 13255
all 15341
imp 15342 89
all 15343
imp 15344 89
imp 465 15345
imp 15335 15346
all 15347
= 7 0
imp 15349 89
all 15350
imp 15351 89
imp 15352 520
all 15353
imp 15354 89
all 15355
imp 15356 89
imp 112 15357
ind 15335
s 7953
* 15360 1
* 268 0
s 15362
= 15361 15363
imp 15364 89
all 15365
imp 15366 89
imp 15352 15367
all 15368
spec 15355 0 1862
spec 196 1 1862
imp 112 201
imp 266 15372
spec 7046 0 7047
spec 15373 1 15374
mp 15352 15375 1862
mp 112 15376 6169
mp 195 15371 15377
intro 15378
dne 15379
intro 15380
gen 15381
mp 15369 15370 15382
intro 15383
intro 15384
mp 15358 15359 15385
spec 12484 5 12485
mp 117 15387 12487
mp 465 15388 1862
mp 219 1862 15389
* 11980 17
s 15391
= 13265 15392
imp 15393 89
all 15394
imp 15395 89
imp 7031 15396
all 15397
imp 15398 89
all 15399
imp 15400 89
* 470 5
= 15402 13451
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
all 15407
* 600 5
= 15409 13462
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
imp 1127 15416
imp 13398 15417
imp 11978 15418
imp 3284 15419
imp 7944 6529
imp 330 15421
all 15422
* 771 5
s 13487
= 15424 15425
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 465 15432
imp 7018 15433
imp 15423 15434
imp 7122 15435
all 15436
imp 449 6533
imp 330 15438
all 15439
* 804 5
* 11273 1
s 15442
= 15441 15443
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
all 15448
imp 15449 89
imp 465 15450
imp 461 15451
imp 15440 15452
imp 7159 15453
all 15454
all 15455
spec 486 127 1862
spec 15456 17 15457
spec 15437 17 15458
spec 15420 5 15459
mp 445 15460 1862
mp 457 15461 1862
spec 107 17 1862
mp 6920 15462 15463
mp 826 15464 1862
* 13592 17
s 15466
= 13620 15467
imp 15468 89
all 15469
imp 15470 89
imp 10106 15471
all 15472
imp 15473 89
all 15474
imp 15475 89
= 7 859
imp 15477 89
all 15478
imp 15479 89
* 12237 1
* 12268 17
s 15482
= 15481 15483
imp 15484 89
all 15485
imp 15486 89
imp 15480 15487
all 15488
imp 15489 89
all 15490
imp 15491 89
* 142 15467
+ 15493 17
* 13592 15494
s 15495
= 13620 15496
imp 15497 89
all 15498
imp 15499 89
imp 10106 15500
all 15501
* 17 13451
+ 15503 1
spec 15490 15504 1862
* 804 1
= 15506 5
imp 15507 89
all 15508
imp 15509 89
s 13693
* 13314 15511
* 127 15511
+ 15513 5
* 11980 15514
s 15515
= 1 15496
* 13592 1
s 15518
* 142 15519
+ 15520 1
* 13592 15521
s 15522
* 13594 15519
= 15523 15524
* 12268 1
s 15526
* 5 15527
+ 15528 1
* 12268 15529
s 15530
* 12268 5
s 15532
* 15533 15527
= 15531 15534
all 15535
spec 497 11980 1862
spec 15536 127 15537
spec 15525 5 15538
refl 15516
law 15540
subst 15517 15516 15512 15539 15541
imp 7349 89
* 13594 15467
= 13620 15544
imp 15545 89
all 15546
imp 15547 89
* 12268 450
s 15549
= 15506 15550
imp 15551 89
all 15552
imp 15553 89
* 15550 5
= 15506 15555
imp 15556 89
all 15557
imp 15558 89
imp 15554 15559
= 13544 17
imp 15561 89
all 15562
imp 15563 89
= 13544 69
imp 15565 89
all 15566
imp 15567 89
imp 15564 15568
all 15569
* 208 598
s 15571
spec 350 15572 1862
spec 15570 13314 15573
spec 15560 15511 15574
= 15481 15550
imp 15576 89
all 15577
imp 15578 89
imp 7491 15579
spec 15580 1 1862
spec 224 142 13209
spec 352 142 7032
mp 10106 15583 1862
mp 11420 15582 15584
mp 15543 15585 1862
mp 1168 15581 15586
mp 13624 15575 15587
mp 15548 1862 15588
intro 15589
* 12268 127
s 15591
* 15550 15592
= 15481 15593
imp 15594 89
all 15595
imp 15596 89
subst 1382 1 142 1862 4877
* 859 776
s 15599
* 15600 1
= 15601 5
imp 15602 89
all 15603
imp 15604 89
* 15511 13314
= 1 15544
* 13594 1
* 1 13594
= 15608 15609
spec 66 13314 1862
spec 15610 15511 15611
refl 15512
law 15613
subst 15607 15512 15606 15612 15614
* 11243 1
= 15616 15467
imp 15617 89
all 15618
imp 15619 89
= 15601 15592
imp 15621 89
all 15622
imp 15623 89
* 15592 5
= 15601 15625
imp 15626 89
all 15627
imp 15628 89
imp 15624 15629
* 1534 809
s 15631
* 15632 1
= 15633 17
imp 15634 89
all 15635
imp 15636 89
= 15633 69
imp 15638 89
all 15639
imp 15640 89
imp 15637 15641
all 15642
spec 350 11214 1862
spec 15643 15511 15644
spec 15630 13314 15645
* 11214 17
= 15647 15511
spec 15618 17 1862
mp 15648 15649 1862
intro 15650
mp 15620 15646 15651
subst 15605 15606 15512 15615 15652
subst 15597 142 1 15598 15653
mp 15548 1862 15654
intro 15655
mp 15543 15590 15656
intro 15657
dne 15658
subst 15510 15512 15516 15542 15659
intro 15660
gen 15661
mp 15502 15505 15662
intro 15663
mp 15492 1862 15664
intro 15665
gen 15666
mp 15405 1862 15667
intro 15668
dne 15669
mp 15476 1862 15670
intro 15671
gen 15672
mp 15408 15465 15673
intro 15674
dne 15675
mp 15401 1862 15676
intro 15677
gen 15678
mp 15333 15390 15679
intro 15680
dne 15681
intro 15682
intro 15683
gen 15684
mp 15348 15386 15685
mp 15336 15340 15686
intro 15687
intro 15688
gen 15689
gen 15690
mp 529 15329 15691
intro 15692
s 163
* 17 15694
+ 15695 5
* 127 15696
s 15697
= 15698 1
* 17 17
* 5 15700
* 1 15701
+ 2328 2337
+ 15702 15703
+ 51 15704
s 434
* 15706 15694
= 1 15707
= 15707 1
+ 51 2337
+ 51 2328
* 15710 15711
+ 51 1305
+ 51 2302
* 15713 15714
= 15715 1
+ 15702 2337
+ 15711 15717
* 5 14439
+ 15719 1305
+ 15714 15720
= 15721 1
+ 2328 15717
+ 51 15723
+ 2302 15720
+ 51 15725
= 15726 317
+ 15719 1
+ 2302 15728
+ 15719 4058
= 15729 15730
+ 1300 8
+ 1300 1
+ 5 15733
= 15732 15734
all 15735
spec 34 2328 1862
spec 15736 15702 15737
spec 15731 2337 15738
refl 15724
law 15740
subst 15727 15723 15704 15739 15741
+ 15714 1
+ 51 4058
= 15743 15744
+ 3973 1
= 15746 15235
all 15747
spec 23 51 1862
spec 15748 2328 15749
spec 15745 15717 15750
subst 15722 15724 15705 15742 15751
* 51 15711
* 2337 15711
+ 15753 15754
* 51 15714
* 1305 15714
+ 15756 15757
= 15758 1
+ 15711 15754
+ 15714 15757
= 15761 15743
= 15757 1
+ 2337 15702
+ 1305 1
+ 1 1305
= 15765 15766
spec 15 2337 1862
spec 15767 15702 15768
* 2337 2328
+ 14732 15770
* 1305 51
* 1305 2302
+ 15772 15773
= 15774 1
+ 2337 15770
+ 1305 15773
= 15777 15765
= 15773 1
* 1 15700
* 5 15780
* 5 14438
* 17 15782
= 15783 1
* 64 15700
spec 2340 15700 2341
* 59 15700
* 69 14438
* 1 14438
= 15788 15789
refl 15787
law 15791
subst 15790 59 64 2346 15792
= 1 15788
spec 6694 1 6695
spec 84 15700 15795
subst 15794 15787 15781 15796 15792
subst 15784 15787 15785 15793 15797
subst 15784 15785 15702 15786 15798
* 17 2328
* 5 15800
* 127 2302
* 17 15802
= 15803 70
= 15802 1
* 2328 17
spec 6816 17 6817
* 70 17
* 163 127
= 15809 2306
refl 15808
law 15811
subst 15810 70 2328 4071 15812
= 1 15809
spec 6693 17 6827
subst 15814 15808 15800 15815 15812
subst 15805 15808 15806 15813 15816
subst 15805 15806 15780 15807 15817
refl 15801
law 15819
subst 15804 15800 15780 15818 15820
spec 8856 2328 8857
subst 15779 15801 15781 15821 15822
subst 15779 15781 15702 15799 15823
refl 15776
law 15825
subst 15778 15770 15702 15824 15826
+ 1 15773
= 15774 15828
spec 53 2337 1862
refl 15771
law 15831
subst 15829 14732 2337 15830 15832
subst 15775 15776 15764 15827 15833
* 1305 317
+ 15772 6809
= 15835 15836
* 5351 8
+ 6681 6837
= 15838 15839
all 15840
spec 74 2337 1862
spec 15841 51 15842
spec 15837 2328 15843
subst 15763 15771 15764 15834 15844
subst 15763 15764 15717 15769 15845
refl 15760
law 15847
subst 15762 15754 15717 15846 15848
+ 1 15757
= 15758 15850
= 15756 1
* 51 51
* 51 2328
+ 15853 15854
* 51 2302
+ 15853 15856
= 15857 1
+ 51 15854
+ 51 15856
= 15860 317
spec 56 2328 1862
refl 15859
law 15863
subst 15861 15854 2328 15862 15864
+ 1 15856
= 15857 15866
spec 56 51 1862
refl 15855
law 15869
subst 15867 15853 51 15868 15870
subst 15858 15859 15711 15865 15871
* 51 317
+ 15853 55
= 15873 15874
spec 15204 51 15205
spec 15875 2328 15876
subst 15852 15855 15711 15872 15877
refl 15755
law 15879
subst 15851 15753 15711 15878 15880
subst 15759 15760 15718 15849 15881
* 15713 1
+ 55 6809
= 15883 15884
spec 4104 2337 4105
spec 15885 15711 15886
subst 15716 15755 15718 15882 15887
subst 15716 15718 15705 15752 15888
* 15710 488
* 15713 15694
= 15891 15883
= 15694 1
+ 2328 51
+ 1 2302
= 4058 15895
spec 15 2328 1862
spec 15896 51 15897
s 2328
+ 2302 51
= 1 15900
= 15900 1
+ 2328 0
s 15903
+ 2302 0
s 15905
= 15906 208
add0 2328
law 15908
refl 15904
law 15910
subst 15907 15903 2328 15909 15911
addS 2328 0
law 15913
subst 15902 15904 15899 15912 15914
refl 15894
law 15916
subst 15901 15894 15899 15915 15917
= 15694 208
refl 488
law 15920
subst 15919 70 2328 4071 15921
subst 15893 15899 15894 15918 15922
subst 15893 15894 15711 15898 15923
refl 15890
law 15925
subst 15892 488 15711 15924 15926
* 1 15694
= 15707 15928
= 15706 1
+ 2337 51
spec 15767 51 15768
s 2337
+ 1305 51
= 1 15934
= 15934 1
+ 2337 0
s 15937
+ 1305 0
s 15939
= 15940 208
add0 2337
law 15942
refl 15938
law 15944
subst 15941 15937 2337 15943 15945
addS 2337 0
law 15947
subst 15936 15938 15933 15946 15948
refl 15931
law 15950
subst 15935 15931 15933 15949 15951
= 15706 208
refl 493
law 15954
subst 15953 69 2337 5383 15955
subst 15930 15933 15931 15952 15956
subst 15930 15931 15710 15932 15957
refl 494
law 15959
subst 15929 493 15710 15958 15960
subst 15709 15890 15712 15927 15961
subst 15709 15712 15705 15889 15962
subst 15708 494 15705 15963 15960
+ 15704 51
+ 2302 1305
+ 15719 15966
+ 15967 51
= 15968 1
+ 51 15703
+ 15702 15970
+ 15719 317
+ 51 15728
= 15972 15973
* 17 14460
+ 15975 8
+ 15975 1
+ 5 15977
= 15976 15978
all 15979
spec 34 15702 1862
spec 15980 51 15981
spec 15974 15703 15982
+ 15703 51
+ 15702 15984
+ 15966 51
+ 15719 15986
= 15987 15728
= 15986 1
+ 2328 15710
+ 2302 317
= 15991 15744
spec 15736 51 15737
spec 15992 2337 15993
+ 2328 15931
+ 2302 15934
= 15996 4058
refl 15995
law 15998
subst 15997 15931 15710 15932 15999
+ 15966 1
+ 2302 15765
= 16001 16002
+ 1300 5
+ 16004 1
= 16005 15732
all 16006
spec 23 2328 1862
spec 16007 2337 16008
spec 16003 51 16009
subst 15989 15995 15990 16000 16010
subst 15989 15990 15970 15994 16011
refl 15985
law 16013
subst 15988 15984 15970 16012 16014
+ 15967 1
+ 15719 16001
= 16016 16017
+ 15975 5
+ 16019 1
= 16020 15976
all 16021
spec 23 15702 1862
spec 16022 15703 16023
spec 16018 51 16024
subst 15969 15985 15971 16015 16025
subst 15969 15971 15705 15983 16026
s 15704
= 1 15968
+ 15704 0
s 16030
+ 15967 0
s 16032
= 16033 208
add0 15704
law 16035
refl 16031
law 16037
subst 16034 16030 15704 16036 16038
addS 15704 0
law 16040
subst 15969 16031 16028 16039 16041
refl 15965
law 16043
subst 16029 15965 16028 16042 16044
= 15698 208
= 15697 1
* 1 2337
+ 16048 5
+ 1 16049
* 17 16050
* 5 1305
+ 16052 17
+ 5 16053
* 127 16054
= 16055 1
* 17 16049
+ 70 16057
* 127 16053
+ 163 16059
= 16060 1
+ 2328 16057
+ 2302 16059
= 16063 4058
= 16059 1
* 17 16048
+ 16066 69
* 127 16052
+ 16068 434
= 16069 1
+ 15702 69
+ 15719 434
= 16072 15728
refl 16071
law 16074
subst 16073 69 2337 5383 16075
+ 1 434
= 16069 16077
= 16068 1
* 17 2337
* 1 16080
* 5 15110
= 16082 59
= 15110 1
* 2337 17
spec 8856 17 8857
* 69 17
= 15116 2306
refl 16087
law 16089
subst 16088 69 2337 5383 16090
= 1 15116
spec 8866 17 8867
subst 16092 16087 16080 16093 16090
subst 16084 16087 16085 16091 16094
subst 16084 16085 15701 16086 16095
refl 16081
law 16097
subst 16083 16080 15701 16096 16098
* 2328 2337
spec 6816 2337 6817
* 70 2337
* 163 1305
= 16103 6776
refl 16102
law 16105
subst 16104 70 2328 4071 16106
= 1 16103
spec 6693 2337 6827
subst 16108 16102 16066 16109 16106
subst 16079 16102 16100 16107 16110
subst 16079 16100 16081 16101 16111
subst 16079 16081 15702 16099 16112
refl 16067
law 16114
subst 16078 16066 15702 16113 16115
subst 16070 16071 15717 16076 16116
+ 16052 1
* 127 16118
+ 16068 339
= 16119 16120
spec 14648 16048 14649
spec 16121 5 16122
subst 16065 16067 15717 16117 16123
refl 16062
law 16125
subst 16064 16057 15717 16124 16126
+ 1 16059
= 16060 16128
refl 16058
law 16130
subst 16129 70 2328 4071 16131
subst 16061 16062 15723 16127 16132
spec 14648 1 14649
spec 13876 16049 16134
subst 16056 16058 15723 16133 16135
subst 16056 15723 15704 15739 16136
= 15697 339
= 15696 1
+ 16049 1
+ 16053 5
= 16141 1
+ 16048 13
+ 16052 8
+ 5 16118
= 16144 16145
* 17 5351
+ 16147 8
+ 16147 1
+ 5 16149
= 16148 16150
all 16151
spec 34 16048 1862
spec 16152 1 16153
spec 16146 5 16154
+ 16048 8
+ 16052 18
= 16157 16118
refl 16156
law 16159
subst 16158 8 13 9564 16160
+ 16053 1
+ 16052 25
= 16162 16163
+ 16147 5
+ 16165 1
= 16166 16148
all 16167
spec 23 16048 1862
spec 16168 5 16169
spec 16164 1 16170
subst 16142 16156 16143 16161 16171
subst 16142 16143 16050 16155 16172
= 15696 13
= 15695 1
* 5 15711
* 17 15714
= 16177 1
+ 5 16048
spec 3998 16048 3999
* 5 2328
+ 4179 16181
* 17 2302
+ 6212 16183
= 16184 1
+ 5 16181
+ 17 16183
= 16187 25
= 16183 1
* 64 17
spec 2340 17 2341
* 59 17
* 69 127
= 16193 2306
refl 16192
law 16195
subst 16194 59 64 2346 16196
= 1 16193
spec 84 17 15795
subst 16198 16192 16181 16199 16196
subst 16189 16192 16190 16197 16200
subst 16189 16190 16048 16191 16201
refl 16186
law 16203
subst 16188 16181 16048 16202 16204
+ 1 16183
= 16184 16206
refl 16182
law 16208
subst 16207 4179 5 13886 16209
subst 16185 16186 16179 16205 16210
spec 13893 2328 13894
subst 16178 16182 16179 16211 16212
subst 16178 16179 16049 16180 16213
= 15695 70
refl 489
law 16216
subst 16215 488 15711 15924 16217
subst 16175 16176 16049 16214 16218
refl 490
law 16220
subst 16174 489 16049 16219 16221
subst 16139 16140 16050 16173 16222
refl 491
law 16224
subst 16138 490 16050 16223 16225
subst 16047 16051 15704 16137 16226
refl 492
law 16228
subst 16046 491 15704 16227 16229
subst 15699 16028 15965 16045 16230
subst 15699 15965 15705 16027 16231
subst 15699 15705 494 15964 16232
gen 16233
gen 16234
gen 16235
mp 498 15693 16236
intro 16237
* 10590 5
* 11214 1
s 16240
= 16239 16241
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
all 16246
imp 16247 89
= 58 450
imp 16249 89
all 16250
spec 11977 208 1862
spec 321 1 1862
mp 321 16252 16253
= 128 142
imp 16255 89
all 16256
imp 16257 89
spec 7039 127 7048
+ 208 5
= 16260 17
spec 507 5 1862
+ 6 17
= 16263 1
+ 51 13
+ 183 5
= 1 16266
= 16266 1
+ 3975 5
= 16269 1
+ 51 18
= 16271 317
refl 15235
law 16273
subst 16272 8 13 9564 16274
+ 3975 1
= 16276 3916
spec 15748 5 15749
spec 16277 1 16278
subst 16270 15235 16265 16275 16279
= 16266 13
refl 7
law 16282
subst 16281 6 3973 4019 16283
subst 16268 15746 16265 16280 16284
subst 16267 7 16265 16285 16283
+ 317 5
spec 15748 1 15749
spec 15747 5 16288
= 16263 42
= 6 1
+ 1 51
spec 15 1 1862
spec 14 51 16293
= 1 3997
= 3997 1
+ 1 0
s 16297
= 4005 208
add0 1
law 16300
refl 16298
law 16302
subst 16299 16297 1 16301 16303
addS 1 0
law 16305
subst 16296 16298 208 16304 16306
refl 16292
law 16308
subst 16295 16292 208 16307 16309
subst 16291 16292 317 16294 16310
refl 16260
law 16312
subst 16290 208 317 16311 16313
subst 16264 16287 16265 16289 16314
subst 16264 16265 7 16286 16315
subst 16264 7 17 1862 16316
mp 16261 16262 16317
intro 16318
mp 509 16259 16319
mp 16258 16320 1862
mp 1127 16254 16321
* 12119 5
s 15616
= 16323 16324
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
all 16329
imp 16330 89
* 10590 1
* 10589 10589
* 10589 16333
s 16334
= 16332 16335
imp 16336 89
all 16337
= 317 10589
imp 16339 89
all 16340
imp 16341 89
spec 432 466 1862
= 317 654
imp 16344 89
all 16345
imp 16346 89
imp 330 16347
imp 7896 16348
spec 337 183 1862
spec 16349 450 16350
mp 7892 16351 13429
mp 7122 16352 1862
mp 16342 16343 16353
* 649 776
s 16355
* 16356 5
s 15601
= 16357 16358
imp 16359 89
all 16360
imp 16361 89
imp 16362 89
all 16363
imp 16364 89
* 647 12118
* 5219 16366
+ 16367 5
* 12119 16368
= 16369 16324
imp 16370 89
all 16371
imp 16372 89
* 384 10589
* 3539 16374
+ 16375 1
spec 16363 16376 1862
* 10590 16376
* 11214 16375
s 16379
= 16378 16380
spec 16371 16375 1862
= 16369 1
* 10590 16375
+ 16384 16332
* 12119 16367
+ 16386 16323
= 16387 1
+ 16384 16335
* 12118 12118
* 12118 16390
s 16391
+ 16386 16392
= 16393 1
* 599 16375
s 16395
+ 16384 16396
* 11152 16367
s 16398
+ 16386 16399
= 16400 1
+ 10590 599
* 16402 16375
s 16403
+ 12119 11152
* 16405 16367
s 16406
* 1 16367
s 16408
= 16407 16409
= 1 11243
= 11243 1
+ 384 183
* 16413 598
s 16414
+ 647 384
* 16416 605
s 16417
= 16418 1
+ 10589 599
s 16420
= 1 16405
+ 12119 1
+ 12118 1
s 16424
= 16423 16425
spec 11 10589 1862
spec 16426 599 16427
refl 16402
law 16429
subst 16422 16402 16421 16428 16430
= 16418 208
* 16416 1
+ 657 389
= 16433 16434
+ 649 5
* 16436 1
+ 5004 59
= 16437 16438
all 16439
spec 80 384 1862
spec 16440 183 16441
spec 16435 598 16442
refl 16415
law 16444
subst 16432 16414 16420 16443 16445
subst 16419 16421 16402 16431 16446
s 8731
= 11243 16448
+ 384 17
s 16450
= 1 16416
addS 384 17
law 16453
refl 16413
law 16455
subst 16452 16413 16451 16454 16456
= 649 208
+ 647 127
= 1 16459
refl 16450
law 16461
subst 16460 16450 142 1862 16462
refl 647
law 16464
subst 16458 142 16450 16463 16465
subst 14021 16451 16413 16457 16466
refl 11214
law 16468
subst 16449 647 16413 16467 16469
subst 16412 16415 16402 16447 16470
subst 16411 11214 16402 16471 16469
refl 16404
law 16473
subst 16410 16402 11214 16472 16474
+ 16384 16395
s 16476
+ 16386 16398
s 16478
= 16479 208
= 1 16406
* 16405 1
* 12119 1
* 11152 1
+ 16483 16484
= 16482 16485
+ 16356 5
* 16487 1
* 16356 1
+ 16489 59
= 16488 16490
all 16491
spec 80 10590 1862
spec 16492 599 16493
spec 16486 16375 16494
refl 16403
law 16496
subst 16481 16403 16476 16495 16497
refl 16477
law 16499
subst 16480 16476 16403 16498 16500
addS 16384 16395
law 16502
subst 16401 16477 16404 16501 16503
subst 16401 16404 16380 16475 16504
+ 16386 208
= 16393 16506
= 1 16398
= 16398 1
* 183 3539
* 598 16374
* 16510 16511
* 605 16366
* 1 16513
= 16514 16391
* 384 5219
= 1 16516
= 16516 1
* 384 282
* 647 10345
= 16520 657
refl 16519
law 16522
subst 16521 282 598 1862 16523
+ 16052 2302
+ 2337 16525
+ 5 16526
= 1 16520
= 16520 1
+ 5 2337
* 3913 16530
* 4113 14441
= 16532 1
+ 16530 16525
+ 14441 1
+ 17 15765
= 16535 16536
spec 3941 2337 3942
spec 16537 16525 16538
* 51 16530
* 127 16530
+ 16540 16541
* 51 14441
* 142 14441
+ 16543 16544
= 16545 1
+ 16530 16541
+ 14441 16544
= 16548 16535
= 16544 1
+ 2302 16052
+ 1 1300
= 15733 16552
spec 15 2302 1862
spec 16553 16052 16554
* 127 2337
+ 163 16556
* 142 1305
+ 161 16558
= 16559 1
+ 2302 16556
+ 1300 16558
= 16562 15733
= 16558 1
* 5 434
* 17 1159
= 16566 70
refl 16565
law 16568
subst 16567 434 1305 6785 16569
* 2302 17
spec 6690 17 6696
* 163 17
* 161 127
= 16574 2306
refl 16573
law 16576
subst 16575 163 2302 2317 16577
= 1 16574
spec 6705 17 6711
subst 16579 16573 16556 16580 16577
subst 16564 16573 16571 16578 16581
subst 16564 16571 16565 16572 16582
subst 16564 16565 16052 16570 16583
refl 16561
law 16585
subst 16563 16556 16052 16584 16586
+ 1 16558
= 16559 16588
refl 16557
law 16590
subst 16589 163 2302 2317 16591
subst 16560 16561 16551 16587 16592
* 142 25
+ 161 1065
= 16594 16595
* 450 8
+ 1030 1032
= 16597 16598
all 16599
spec 74 127 1862
spec 16600 5 16601
spec 16596 2337 16602
subst 16550 16557 16551 16593 16603
subst 16550 16551 16525 16555 16604
refl 16547
law 16606
subst 16549 16541 16525 16605 16607
+ 1 16544
= 16545 16609
= 16543 1
* 51 2337
+ 248 16612
+ 5508 15179
= 16614 1
+ 5 16612
+ 17 15179
= 16617 25
spec 56 2337 1862
refl 16616
law 16620
subst 16618 16612 2337 16619 16621
+ 1 15179
= 16614 16623
refl 16613
law 16625
subst 16624 248 5 15193 16626
subst 16615 16616 16530 16622 16627
spec 15200 2337 15206
subst 16611 16613 16530 16628 16629
refl 16542
law 16631
subst 16610 16540 16530 16630 16632
subst 16546 16547 16534 16608 16633
spec 15300 16530 15301
subst 16533 16542 16534 16634 16635
subst 16533 16534 16527 16539 16636
* 3913 282
* 4113 10345
= 16639 15298
= 10345 1
* 3975 5
* 3913 17
= 16643 1
+ 248 69
+ 5508 434
= 16646 1
+ 5 69
+ 17 434
= 16649 25
refl 16648
law 16651
subst 16650 69 2337 5383 16652
= 16646 16077
refl 16645
law 16655
subst 16654 248 5 15193 16656
subst 16647 16648 16530 16653 16657
= 15280 15283
spec 4104 17 4105
spec 16659 5 16660
subst 16644 16645 16530 16658 16661
= 10345 2328
= 384 1
spec 9133 51 9134
= 1 3925
= 3925 1
= 14783 208
refl 4006
law 16669
subst 16668 3728 17 3730 16670
addS 17 0
law 16672
subst 16667 4006 183 16671 16673
refl 4001
law 16675
subst 16666 4001 183 16674 16676
subst 16664 4001 3975 16665 16677
refl 282
law 16679
subst 16663 183 3975 16678 16680
subst 16641 16642 16530 16662 16681
refl 16638
law 16683
subst 16640 282 16530 16682 16684
* 1 10345
= 16520 16686
subst 16687 384 3913 14794 16523
subst 16529 16638 16531 16685 16688
subst 16529 16531 16527 16637 16689
subst 16528 16519 16527 16690 16523
+ 5 2302
* 3975 16692
+ 17 1300
* 3913 16694
= 16695 1
+ 2337 16052
+ 16692 16697
+ 1305 16147
+ 16694 16699
= 16700 1
+ 2302 16697
+ 5 16702
+ 1300 16699
+ 17 16704
= 16705 25
= 16704 1
+ 2337 16551
+ 1300 16147
+ 1305 16709
= 16710 15765
refl 16708
law 16712
subst 16711 16551 16525 16555 16713
+ 1300 15765
+ 1305 15733
= 16715 16716
+ 6361 8
+ 6361 1
+ 5 16719
= 16718 16720
all 16721
spec 34 2302 1862
spec 16722 2337 16723
spec 16717 16052 16724
subst 16707 16708 16526 16714 16725
refl 16703
law 16727
subst 16706 16702 16526 16726 16728
+ 16694 1
+ 17 15733
= 16730 16731
spec 3941 2302 3942
spec 16732 16697 16733
subst 16701 16703 16527 16729 16734
* 51 16692
* 17 16692
+ 16736 16737
* 51 16694
* 127 16694
+ 16739 16740
= 16741 1
+ 16692 16737
+ 16694 16740
= 16744 16730
= 16740 1
+ 69 16183
* 127 1300
+ 434 16748
= 16749 1
+ 2337 16183
+ 1305 16748
= 16752 15765
= 16748 1
* 2337 127
spec 8856 127 8857
* 434 142
= 16757 2314
refl 16193
law 16759
subst 16758 69 2337 5383 16760
= 1 16757
spec 8866 127 8867
subst 16762 16193 16183 16763 16760
subst 16754 16193 16755 16761 16764
subst 16754 16755 16052 16756 16765
refl 16751
law 16767
subst 16753 16183 16052 16766 16768
+ 1 16748
= 16749 16770
refl 16747
law 16772
subst 16771 69 2337 5383 16773
subst 16750 16751 16697 16769 16774
* 127 25
+ 434 339
= 16776 16777
spec 14648 5 14649
spec 16778 2302 16779
subst 16746 16747 16697 16775 16780
refl 16743
law 16782
subst 16745 16737 16697 16781 16783
+ 1 16740
= 16741 16785
= 16739 1
+ 248 15856
* 51 1300
+ 5508 16789
= 16790 1
+ 5 15856
+ 17 16789
= 16793 25
spec 56 2302 1862
refl 16792
law 16796
subst 16794 15856 2302 16795 16797
+ 1 16789
= 16790 16799
refl 16788
law 16801
subst 16800 248 5 15193 16802
subst 16791 16792 16692 16798 16803
spec 15200 2302 15206
subst 16787 16788 16692 16804 16805
refl 16738
law 16807
subst 16786 16736 16692 16806 16808
subst 16742 16743 16698 16784 16809
spec 16659 16692 16660
subst 16696 16738 16698 16810 16811
subst 16696 16698 16527 16735 16812
* 3975 3539
* 3913 5219
= 16815 15280
= 5219 1
* 3913 5
* 4113 17
= 16819 1
+ 248 163
+ 5508 161
= 16822 1
+ 5 163
+ 17 161
= 16825 25
refl 16824
law 16827
subst 16826 163 2302 2317 16828
+ 1 161
= 16822 16830
refl 16821
law 16832
subst 16831 248 5 15193 16833
subst 16823 16824 16692 16829 16834
spec 15300 5 15301
subst 16820 16821 16692 16835 16836
= 5219 2328
refl 3539
law 16839
subst 16838 384 3913 14794 16840
subst 16817 16818 16692 16837 16841
refl 16814
law 16843
subst 16816 3539 16692 16842 16844
* 1 5219
= 16516 16846
refl 16510
law 16848
subst 16847 183 3975 16678 16849
subst 16518 16814 16693 16845 16850
subst 16518 16693 16527 16813 16851
subst 16518 16527 16519 16691 16852
subst 16518 16519 10589 16524 16853
subst 16517 16510 10589 16854 16849
* 12118 1
= 16856 16391
= 1 16513
= 16513 1
* 598 384
* 16860 10589
* 605 647
* 16862 12118
* 1 12118
= 16863 16864
spec 8732 384 8733
refl 16861
law 16867
subst 16865 16860 10589 16866 16868
= 1 16863
* 16862 1
* 605 657
= 16871 16872
spec 8760 384 8761
spec 16873 10589 16874
subst 16870 16861 16511 16875 16868
subst 16859 16861 16333 16869 16876
refl 16511
law 16878
subst 16858 16511 16333 16877 16879
refl 16334
law 16881
subst 16857 16333 16511 16880 16882
subst 16515 10589 16510 16855 16883
* 5219 1
* 11152 16885
* 16516 1896
= 16886 16887
* 11198 59
* 654 1901
= 16889 16890
all 16891
* 5018 59
* 1449 70
= 16893 16894
all 16895
all 16896
spec 440 183 1862
spec 16897 598 16898
spec 16892 3539 16899
spec 16888 16374 16900
subst 16509 16512 16334 16884 16901
refl 16395
law 16903
subst 16508 16395 16334 16902 16904
refl 16389
law 16906
subst 16507 16334 16395 16905 16907
subst 16394 16397 16380 16505 16908
+ 16386 1
= 16387 16910
refl 16385
law 16912
subst 16911 16332 16335 1862 16913
subst 16388 16389 16380 16909 16914
+ 16367 1
* 12119 16916
+ 16386 16483
= 16917 16918
* 16356 8
+ 16357 16489
= 16920 16921
all 16922
spec 74 10590 1862
spec 16923 16375 16924
spec 16919 1 16925
subst 16383 16385 16380 16915 16926
mp 16381 16382 16927
intro 16928
mp 16373 16377 16929
intro 16930
mp 16365 1862 16931
intro 16932
gen 16933
mp 16338 16354 16934
intro 16935
dne 16936
mp 16331 1862 16937
intro 16938
gen 16939
mp 16251 16322 16940
intro 16941
dne 16942
mp 16248 1862 16943
intro 16944
gen 16945
mp 464 1862 16946
intro 16947
dne 16948
intro 16949
intro 16950
intro 16951
intro 16952
gen 16953
gen 16954
gen 16955
gen 16956
mp 487 16238 16957
intro 16958
* 1159 69
= 16960 1
* 127 83
* 127 69
* 142 16963
= 16964 1
* 127 2339
* 161 163
= 1 16967
spec 6705 70 6711
refl 436
law 16970
subst 16968 436 16966 16969 16971
= 16964 1065
= 16963 1
* 17 163
= 1 16975
= 16975 1
= 16975 70
refl 2339
law 16979
subst 16978 70 2328 4071 16980
subst 16977 16181 16048 16202 16981
subst 16976 2339 16048 16982 16980
* 17 64
= 16556 1
* 1 69
= 16565 59
refl 16986
law 16988
subst 16987 69 2337 5383 16989
* 2328 5
spec 6816 5 6817
* 70 5
= 16573 2328
refl 16993
law 16995
subst 16994 70 2328 4071 16996
= 1 16573
spec 6693 5 6827
subst 16998 16993 16984 16999 16996
subst 16985 16993 16991 16997 17000
subst 16985 16991 16986 16992 17001
subst 16985 16986 16048 16990 17002
= 16963 339
refl 83
law 17005
subst 17004 59 64 2346 17006
subst 16974 16984 16048 17003 17007
subst 16974 16048 2339 16983 17008
refl 16962
law 17010
subst 16973 83 2339 17009 17011
subst 16965 16966 436 16972 17012
spec 15124 59 15125
subst 16961 16962 436 17013 17014
gen 17015
gen 17016
gen 17017
gen 17018
mp 441 16959 17019
intro 17020
* 17 15700
s 17022
= 1476 17023
imp 17024 89
all 17025
imp 17026 89
s 59
* 6 17028
= 17029 427
spec 17025 17028 1862
s 64
* 208 17032
* 1 1
* 1 17034
s 17035
= 17033 17036
* 6 5
s 17038
* 10833 17039
= 17040 1
+ 17034 17035
+ 17034 17042
+ 17034 17043
+ 1 17044
+ 1 17045
+ 1 17046
+ 51 17047
+ 51 17048
* 208 208
* 208 17050
s 17051
* 6 6
* 6 17053
s 17054
= 1 17055
= 17055 1
+ 17048 51
+ 425 426
+ 425 17059
+ 425 17060
+ 5 17061
+ 5 17062
+ 5 17063
+ 51 17064
+ 17065 51
= 17066 1
+ 17047 51
+ 51 17068
+ 17064 51
+ 51 17070
= 17071 317
= 17070 1
+ 51 17046
+ 1 17074
spec 15236 17046 15238
+ 17046 51
+ 1 17077
+ 17063 51
+ 5 17079
= 17080 8
= 17079 1
+ 51 17045
+ 1 17083
spec 15236 17045 15238
+ 17045 51
+ 1 17086
+ 17062 51
+ 5 17088
= 17089 8
= 17088 1
+ 51 17044
+ 1 17092
spec 15236 17044 15238
+ 17044 51
+ 1 17095
+ 17061 51
+ 5 17097
= 17098 8
= 17097 1
+ 51 17043
+ 17034 17101
+ 425 317
+ 425 1
+ 51 17104
= 17103 17105
+ 15700 8
+ 15700 1
+ 5 17108
= 17107 17109
all 17110
spec 34 17034 1862
spec 17111 51 17112
spec 17106 17043 17113
+ 17043 51
+ 17034 17115
+ 17060 51
+ 425 17117
= 17118 17104
= 17117 1
+ 51 17042
+ 17034 17121
spec 17106 17042 17113
+ 17042 51
+ 17034 17124
+ 17059 51
+ 425 17126
= 17127 17104
= 17126 1
+ 51 17035
+ 17034 17130
spec 17106 17035 17113
+ 17035 51
+ 17034 17133
+ 426 51
+ 425 17135
= 17136 17104
+ 426 1
+ 1 426
= 17138 17139
spec 15 17035 1862
spec 17140 51 17141
refl 17134
law 17143
subst 17137 17133 17130 17142 17144
+ 17059 1
+ 425 17138
= 17146 17147
+ 15700 5
+ 17149 1
= 17150 17107
all 17151
spec 23 17034 1862
spec 17152 17035 17153
spec 17148 51 17154
subst 17129 17134 17131 17145 17155
subst 17129 17131 17121 17132 17156
refl 17125
law 17158
subst 17128 17124 17121 17157 17159
+ 17060 1
+ 425 17146
= 17161 17162
spec 17152 17042 17153
spec 17163 51 17164
subst 17120 17125 17122 17160 17165
subst 17120 17122 17101 17123 17166
refl 17116
law 17168
subst 17119 17115 17101 17167 17169
+ 17061 1
+ 425 17161
= 17171 17172
spec 17152 17043 17153
spec 17173 51 17174
subst 17100 17116 17102 17170 17175
subst 17100 17102 17092 17114 17176
refl 17096
law 17178
subst 17099 17095 17092 17177 17179
+ 17062 1
+ 5 17171
= 17181 17182
spec 22 17044 13812
spec 17183 51 17184
subst 17091 17096 17093 17180 17185
subst 17091 17093 17083 17094 17186
refl 17087
law 17188
subst 17090 17086 17083 17187 17189
+ 17063 1
+ 5 17181
= 17191 17192
spec 22 17045 13812
spec 17193 51 17194
subst 17082 17087 17084 17190 17195
subst 17082 17084 17074 17085 17196
refl 17078
law 17198
subst 17081 17077 17074 17197 17199
+ 17064 1
+ 5 17191
= 17201 17202
spec 22 17046 13812
spec 17203 51 17204
subst 17073 17078 17075 17200 17205
subst 17073 17075 17048 17076 17206
refl 17069
law 17208
subst 17072 17068 17048 17207 17209
+ 17065 1
+ 51 17201
= 17211 17212
spec 15748 17047 15749
spec 17213 51 17214
subst 17067 17069 17049 17210 17215
s 17048
= 1 17066
+ 17048 0
s 17219
+ 17065 0
s 17221
= 17222 208
add0 17048
law 17224
refl 17220
law 17226
subst 17223 17219 17048 17225 17227
addS 17048 0
law 17229
subst 17067 17220 17217 17228 17230
refl 17058
law 17232
subst 17218 17058 17217 17231 17233
= 17055 208
= 17054 1
+ 1 17034
+ 1 17237
+ 51 17238
* 317 17239
+ 5 425
+ 5 17241
+ 51 17242
* 3973 17243
= 17244 1
+ 1 17043
+ 17239 17246
+ 5 17060
+ 17243 17248
= 17249 1
+ 17238 17246
+ 51 17251
+ 17242 17248
+ 51 17253
= 17254 317
= 17253 1
+ 17237 17246
+ 1 17257
+ 17241 17248
+ 5 17259
= 17260 8
= 17259 1
+ 17034 17246
+ 1 17263
+ 425 17248
+ 5 17265
= 17266 8
+ 425 8
+ 5 17104
= 17268 17269
spec 17111 1 17112
spec 17270 17043 17271
refl 17264
law 17273
subst 17267 17263 17045 17272 17274
+ 17241 1
= 17276 17269
spec 22 17034 13812
spec 17277 17246 17278
subst 17262 17264 17046 17275 17279
refl 17258
law 17281
subst 17261 17257 17046 17280 17282
+ 17242 1
+ 5 17276
= 17284 17285
spec 22 17237 13812
spec 17286 17246 17287
subst 17256 17258 17047 17283 17288
refl 17252
law 17290
subst 17255 17251 17047 17289 17291
+ 17243 1
+ 51 17284
= 17293 17294
spec 15748 17238 15749
spec 17295 17246 17296
subst 17250 17252 17048 17292 17297
* 51 17239
* 1 17239
+ 17299 17300
* 51 17243
* 5 17243
+ 17302 17303
= 17304 1
+ 17239 17300
+ 17243 17303
= 17307 17293
= 17303 1
* 1 17238
+ 52 17310
* 5 17242
+ 4179 17312
= 17313 1
+ 1 17310
+ 5 17312
= 17316 8
= 17312 1
* 1 17237
+ 17034 17319
* 5 17241
+ 425 17321
= 17322 17104
* 5 8
+ 425 59
= 17324 17325
spec 73 1 4189
spec 17326 17034 17327
refl 17320
law 17329
subst 17323 17319 17042 17328 17330
spec 17326 17237 17327
subst 17318 17320 17043 17331 17332
refl 17315
law 17334
subst 17317 17310 17043 17333 17335
+ 1 17312
= 17313 17337
refl 17311
law 17339
subst 17338 52 1 4197 17340
subst 17314 17315 17246 17336 17341
spec 4204 17238 4205
subst 17309 17311 17246 17342 17343
refl 17306
law 17345
subst 17308 17300 17246 17344 17346
+ 1 17303
= 17304 17348
= 17302 1
* 51 17238
+ 15853 17351
* 51 17242
+ 15853 17353
= 17354 1
+ 51 17351
+ 51 17353
= 17357 317
= 17353 1
* 51 17237
+ 55 17360
* 51 17241
+ 248 17362
= 17363 1
+ 1 17360
+ 5 17362
= 17366 8
= 17362 1
* 51 17034
+ 55 17369
* 51 425
+ 248 17371
= 17372 1
+ 1 17369
+ 5 17371
= 17375 8
spec 56 17034 1862
refl 17374
law 17378
subst 17376 17369 17034 17377 17379
+ 1 17371
= 17372 17381
refl 17370
law 17383
subst 17382 55 1 4093 17384
subst 17373 17374 17237 17380 17385
spec 15204 1 15205
spec 15203 17034 17387
subst 17368 17370 17237 17386 17388
refl 17365
law 17390
subst 17367 17360 17237 17389 17391
+ 1 17362
= 17363 17393
refl 17361
law 17395
subst 17394 55 1 4093 17396
subst 17364 17365 17238 17392 17397
spec 15203 17237 17387
subst 17359 17361 17238 17398 17399
refl 17356
law 17401
subst 17358 17351 17238 17400 17402
+ 1 17353
= 17354 17404
refl 17352
law 17406
subst 17405 15853 51 15868 17407
subst 17355 17356 17239 17403 17408
spec 15875 17238 15876
subst 17350 17352 17239 17409 17410
refl 17301
law 17412
subst 17349 17299 17239 17411 17413
subst 17305 17306 17247 17347 17414
spec 4104 1 4105
spec 4103 17239 17416
subst 17245 17301 17247 17415 17417
subst 17245 17247 17048 17298 17418
* 317 17050
* 3973 17053
= 17421 4101
= 17053 1
* 317 317
* 3973 3973
= 17425 1
+ 317 17237
spec 15747 17237 16288
* 1 317
+ 15873 17429
* 51 3973
* 5 3973
+ 17431 17432
= 17433 1
+ 317 17429
+ 3973 17432
= 17436 15746
= 17432 1
+ 52 17034
+ 4179 425
+ 1 425
= 17440 17441
refl 17439
law 17443
subst 17442 52 1 4197 17444
spec 4204 1 4205
subst 17438 17439 17237 17445 17446
refl 17435
law 17448
subst 17437 17429 17237 17447 17449
+ 1 17432
= 17433 17451
= 17431 1
+ 15853 248
= 17454 1
+ 51 55
+ 51 248
= 17457 317
refl 17456
law 17459
subst 17458 55 1 4093 17460
+ 1 248
= 17454 17462
refl 15874
law 17464
subst 17463 15853 51 15868 17465
subst 17455 17456 317 17461 17466
spec 15875 1 15876
subst 17453 15874 317 17467 17468
refl 17430
law 17470
subst 17452 15873 317 17469 17471
subst 17434 17435 17427 17450 17472
spec 4103 317 17416
subst 17426 17430 17427 17473 17474
subst 17426 17427 17239 17428 17475
* 317 208
* 3973 6
= 17478 4101
refl 17477
law 17480
subst 17479 208 317 16311 17481
* 1 6
= 17053 17483
refl 17050
law 17485
subst 17484 208 317 16311 17486
subst 17423 17477 17424 17482 17487
subst 17423 17424 17239 17476 17488
refl 17420
law 17490
subst 17422 17050 17239 17489 17491
* 1 17053
= 17054 17493
refl 17051
law 17495
subst 17494 208 317 16311 17496
subst 17236 17420 17240 17492 17497
subst 17236 17240 17048 17419 17498
refl 17052
law 17500
subst 17235 17051 17048 17499 17501
subst 17057 17217 17058 17234 17502
subst 17057 17058 17049 17216 17503
subst 17056 17052 17049 17504 17501
+ 51 317
+ 51 17237
* 17506 17507
+ 51 3973
+ 51 17241
* 17509 17510
= 17511 1
+ 1 17246
+ 51 17513
+ 17507 17514
+ 5 17248
+ 51 17516
+ 17510 17517
= 17518 1
+ 17237 17514
+ 51 17520
+ 17241 17517
+ 51 17522
= 17523 317
= 17522 1
+ 17034 17514
+ 1 17526
+ 425 17517
+ 5 17528
= 17529 8
= 17528 1
+ 17034 17513
+ 51 17532
+ 425 17516
+ 51 17534
= 17535 317
= 17534 1
spec 17270 17246 17271
subst 17537 17264 17046 17275 17538
refl 17533
law 17540
subst 17536 17532 17046 17539 17541
spec 17106 17513 17113
subst 17531 17533 17074 17542 17543
refl 17527
law 17545
subst 17530 17526 17074 17544 17546
spec 17277 17514 17278
subst 17525 17527 17075 17547 17548
subst 17525 17075 17048 17076 17549
refl 17521
law 17551
subst 17524 17520 17048 17550 17552
+ 17510 1
+ 51 17276
= 17554 17555
spec 15748 17237 15749
spec 17556 17514 17557
subst 17519 17521 17049 17553 17558
* 51 17507
* 317 17507
+ 17560 17561
* 51 17510
* 3973 17510
+ 17563 17564
= 17565 1
+ 17507 17561
+ 17510 17564
= 17568 17554
= 17564 1
+ 1 17042
+ 17507 17571
+ 5 17059
+ 17510 17573
= 17574 1
+ 17237 17571
+ 51 17576
+ 17241 17573
+ 51 17578
= 17579 317
= 17578 1
+ 17034 17571
+ 1 17582
+ 425 17573
+ 5 17584
= 17585 8
spec 17270 17042 17271
refl 17583
law 17588
subst 17586 17582 17246 17587 17589
spec 17277 17571 17278
subst 17581 17583 17513 17590 17591
refl 17577
law 17593
subst 17580 17576 17513 17592 17594
spec 17556 17571 17557
subst 17575 17577 17514 17595 17596
* 1 17507
+ 17560 17598
* 5 17510
+ 17563 17600
= 17601 1
+ 17507 17598
+ 17510 17600
= 17604 17554
= 17600 1
+ 52 17319
+ 4179 17321
= 17608 1
+ 1 17319
+ 5 17321
= 17611 8
refl 17610
law 17613
subst 17612 17319 17042 17328 17614
+ 1 17321
= 17608 17616
refl 17607
law 17618
subst 17617 52 1 4197 17619
subst 17609 17610 17571 17615 17620
spec 4204 17237 4205
subst 17606 17607 17571 17621 17622
refl 17603
law 17624
subst 17605 17598 17571 17623 17625
+ 1 17600
= 17601 17627
= 17563 1
+ 15853 17360
+ 15853 17362
= 17631 1
+ 51 17360
+ 51 17362
= 17634 317
refl 17633
law 17636
subst 17635 17360 17237 17389 17637
= 17631 17393
refl 17630
law 17640
subst 17639 15853 51 15868 17641
subst 17632 17633 17507 17638 17642
spec 15875 17237 15876
subst 17629 17630 17507 17643 17644
refl 17599
law 17646
subst 17628 17560 17507 17645 17647
subst 17602 17603 17572 17626 17648
spec 4103 17507 17416
subst 17570 17599 17572 17649 17650
subst 17570 17572 17514 17597 17651
refl 17567
law 17653
subst 17569 17561 17514 17652 17654
+ 1 17564
= 17565 17656
refl 17562
law 17658
subst 17657 17560 17507 17645 17659
subst 17566 17567 17515 17655 17660
* 17509 1
+ 55 4101
= 17662 17663
spec 4104 317 4105
spec 17664 17507 17665
subst 17512 17562 17515 17661 17666
subst 17512 17515 17049 17559 17667
* 208 1
s 17669
* 17506 17670
* 17509 17039
= 17672 17662
= 17039 1
+ 17237 51
+ 17241 51
= 17676 1
+ 51 17034
+ 1 17678
spec 15236 17034 15238
+ 17034 51
+ 1 17681
+ 425 51
+ 5 17683
= 17684 8
= 17104 17441
spec 15 17034 1862
spec 17686 51 17687
refl 17682
law 17689
subst 17685 17681 17678 17688 17690
spec 17277 51 17278
subst 17677 17682 17679 17691 17692
subst 17677 17679 17507 17680 17693
s 17237
= 1 17676
+ 17237 0
s 17697
+ 17241 0
s 17699
= 17700 208
add0 17237
law 17702
refl 17698
law 17704
subst 17701 17697 17237 17703 17705
addS 17237 0
law 17707
subst 17677 17698 17695 17706 17708
refl 17675
law 17710
subst 17696 17675 17695 17709 17711
= 17039 208
= 17038 1
* 317 1
* 3973 5
= 17716 1
+ 55 17034
+ 248 425
= 17719 17441
refl 17718
law 17721
subst 17720 55 1 4093 17722
spec 4103 1 17416
subst 17717 17718 17237 17723 17724
= 17038 64
refl 17669
law 17727
subst 17726 208 317 16311 17728
subst 17714 17715 17237 17725 17729
refl 17670
law 17731
subst 17713 17669 17237 17730 17732
subst 17674 17695 17675 17712 17733
subst 17674 17675 17507 17694 17734
refl 17671
law 17736
subst 17673 17670 17507 17735 17737
* 1 17039
= 17040 17739
s 208
= 10833 1
+ 317 51
+ 3973 51
= 17744 1
+ 51 16292
+ 51 3997
= 17747 317
refl 17746
law 17749
subst 17748 16292 317 16294 17750
spec 15747 51 16288
subst 17745 17746 17506 17751 17752
s 317
= 1 17744
+ 317 0
s 17756
+ 3973 0
s 17758
= 17759 208
add0 317
law 17761
refl 17757
law 17763
subst 17760 17756 317 17762 17764
addS 317 0
law 17766
subst 17745 17757 17754 17765 17767
refl 17743
law 17769
subst 17755 17743 17754 17768 17770
= 10833 208
refl 17741
law 17773
subst 17772 208 317 16311 17774
subst 17742 17754 17743 17771 17775
subst 17742 17743 17506 17753 17776
* 17741 17670
refl 17778
law 17779
subst 17740 17741 17506 17777 17780
subst 17041 17671 17508 17738 17781
subst 17041 17508 17049 17668 17782
subst 17041 17049 17052 17505 17783
subst 17037 208 5 10075 17784
mp 17030 17031 17785
intro 17786
mp 17027 1862 17787
intro 17788
gen 17789
mp 211 10068 17790
intro 17791
dne 17792
intro 17793
gen 17794
mp 433 17021 17795
intro 17796
spec 213 1 1862
mp 207 17798 8219
intro 17799
gen 17800
mp 424 17797 17801
intro 17802
imp 411 89
all 17804
= 12505 17
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
imp 702 17810
imp 17811 89
imp 17812 89
all 17813
imp 17814 89
* 208 5
spec 401 17816 1862
spec 17815 17 17817
imp 710 89
all 17819
imp 17820 89
spec 17819 1 1862
imp 12512 710
* 467 1
+ 17824 5
= 17825 598
imp 17826 89
all 17827
imp 17828 89
imp 17829 89
imp 10310 17830
imp 17831 89
imp 17832 10319
all 17833
= 404 605
imp 17835 89
all 17836
imp 17837 89
imp 17838 89
imp 272 17839
imp 17840 89
= 605 274
imp 17842 89
all 17843
imp 17844 89
imp 17845 89
imp 272 17846
imp 17847 89
imp 17841 17848
all 17849
all 17850
spec 415 127 1862
spec 17851 17 17852
spec 17834 5 17853
spec 17823 1 17854
mp 411 17855 1862
mp 281 17822 17856
intro 17857
mp 17821 1862 17858
intro 17859
gen 17860
mp 17805 17818 17861
intro 17862
dne 17863
gen 17864
gen 17865
gen 17866
mp 422 17803 17867
intro 17868
mp 410 1862 12651
intro 17870
dne 17871
mp 272 1862 17872
mp 408 1862 1862
intro 17874
intro 17875
mp 410 1862 17876
intro 17877
dne 17878
spec 550 1 1862
= 1 12664
subst 17881 404 142 1862 12672
subst 4615 404 274 12673 17882
mp 275 17880 17883
intro 17884
mp 552 1862 17885
intro 17886
gen 17887
mp 407 17879 17888
intro 17889
dne 17890
mp 278 17873 17891
intro 17892
intro 17893
gen 17894
gen 17895
gen 17896
gen 17897
mp 416 17869 17898
intro 17899
= 390 183
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
imp 388 17905
imp 17906 89
imp 17907 89
all 17908
imp 17909 89
imp 400 17910
all 17911
= 10080 0
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
imp 10079 17917
imp 17918 89
imp 17919 89
all 17920
imp 17921 89
ind 400
+ 58 0
= 17924 0
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
imp 321 17929
imp 17930 89
spec 17920 0 1862
mp 321 1862 16253
* 208 0
+ 17934 0
= 17935 0
spec 17926 0 1862
* 6 0
+ 17938 0
= 17939 1
mul0 208
law 17941
add0 17934
law 17943
subst 17940 17934 0 17942 17944
mp 17936 17937 17945
intro 17946
mp 17928 17933 17947
intro 17948
mp 17931 17932 17949
intro 17950
mp 17922 17923 17951
+ 657 5
= 17953 384
imp 17954 89
all 17955
imp 17956 89
imp 17957 89
imp 7031 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
mp 394 1862 1862
intro 17964
intro 17965
mp 396 1862 17966
intro 17967
dne 17968
+ 5004 5
= 17970 647
imp 17971 89
all 17972
imp 17973 89
imp 17974 89
imp 10106 17975
imp 17976 89
imp 17977 89
all 17978
imp 17979 89
= 6 384
imp 17981 89
= 10533 647
imp 17983 89
all 17984
imp 17985 89
+ 657 183
= 17987 384
imp 17988 89
all 17989
imp 17990 89
imp 17991 89
imp 17986 17992
imp 17993 89
spec 17978 6 1862
imp 3996 89
= 10538 5
imp 17997 89
all 17998
imp 17999 89
imp 17996 18000
imp 5619 18001
spec 225 6 1862
spec 18002 384 18003
mp 11857 18004 1862
mp 17982 18005 1862
mp 17986 1862 18006
+ 389 6
= 18008 183
spec 17989 1 1862
+ 654 183
= 18011 1
s 390
s 12694
= 18014 208
refl 18013
law 18016
subst 18015 390 17 1862 18017
addS 389 5
law 18019
subst 18012 18013 183 18018 18020
mp 18009 18010 18021
intro 18022
mp 17991 18007 18023
intro 18024
mp 17994 17995 18025
intro 18026
mp 17980 1862 18027
intro 18028
+ 657 0
= 18030 384
imp 18031 89
all 18032
imp 18033 89
imp 18034 89
imp 7896 18035
imp 18036 89
spec 17978 0 1862
spec 321 127 1862
mp 7896 1862 18039
* 384 208
+ 18041 0
= 18042 183
spec 18032 208 1862
+ 13112 0
= 18045 1
+ 389 384
= 12957 1
+ 64 1
+ 64 183
= 18049 18050
= 1 647
= 1 183
refl 6
law 18054
subst 18053 6 384 1862 18055
refl 384
law 18057
subst 18052 384 6 18056 18058
+ 58 6
refl 18060
law 18061
subst 18051 6 384 18059 18062
subst 18048 18008 183 18021 18063
mulS 384 1
law 18065
add0 18041
law 18067
subst 18046 18041 18047 18066 18068
subst 18046 18047 183 18064 18069
mp 18043 18044 18070
intro 18071
mp 18034 18040 18072
intro 18073
mp 18037 18038 18074
intro 18075
mp 17980 1862 18076
intro 18077
mp 17982 18029 18078
intro 18079
dne 18080
mp 17980 1862 18081
intro 18082
gen 18083
mp 393 17969 18084
intro 18085
dne 18086
intro 18087
mp 396 1862 12848
intro 18089
dne 18090
mp 388 18088 18091
mp 17963 1862 18092
intro 18093
gen 18094
mp 399 1862 18095
intro 18096
dne 18097
intro 18098
gen 18099
mp 17912 17952 18100
gen 18101
mp 402 17900 18102
intro 18103
= 8 384
imp 18105 89
all 18106
imp 18107 89
imp 18108 369
imp 330 18109
all 18110
imp 18111 373
imp 18112 89
imp 18113 89
imp 330 18114
imp 18115 89
imp 18116 89
all 18117
imp 18118 89
imp 381 18119
all 18120
imp 907 369
imp 330 18122
all 18123
imp 18124 215
imp 18125 89
imp 18126 89
imp 330 18127
imp 18128 89
imp 18129 89
all 18130
imp 18131 89
ind 381
= 59 183
imp 18134 89
all 18135
imp 18136 89
imp 907 18137
imp 330 18138
all 18139
imp 117 89
imp 18140 18141
imp 18142 89
imp 18143 89
imp 321 18144
imp 18145 89
spec 18130 208 1862
= 317 0
imp 18148 89
all 18149
imp 18150 89
spec 196 0 1862
spec 3193 1 3194
spec 3192 0 18153
mp 330 18154 1862
mp 907 18155 1862
mp 18151 18152 18156
intro 18157
dne 18158
intro 18159
intro 18160
gen 18161
mp 18140 1862 18162
mp 117 18163 12487
intro 18164
mp 18143 17933 18165
intro 18166
mp 18146 18147 18167
intro 18168
mp 18132 18133 18169
= 8 647
imp 18171 89
all 18172
imp 18173 89
imp 18174 369
imp 330 18175
all 18176
imp 721 89
imp 18177 18178
imp 18179 89
imp 18180 89
imp 330 18181
imp 18182 89
imp 18183 89
all 18184
imp 18185 89
* 5 183
= 317 18187
imp 18188 89
all 18189
imp 18190 89
* 17 384
= 59 18192
imp 18193 89
all 18194
imp 18195 89
imp 18108 18196
imp 330 18197
all 18198
= 128 18187
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
imp 18199 18204
imp 18205 89
imp 18206 89
imp 18191 18207
imp 18208 89
spec 18184 17483 1862
spec 337 1 1862
spec 336 6 18211
mp 330 18212 1862
spec 321 5 1862
mp 8239 18213 18214
mp 18191 1862 18215
imp 18053 89
spec 5400 183 5402
imp 449 502
imp 330 18219
spec 18220 1 1862
mp 330 18221 1862
spec 352 17 7032
spec 224 183 13209
mp 18108 18224 1862
mp 18217 18225 1862
mp 388 18223 18226
mp 365 18222 18227
mp 369 18218 18228
mp 18196 1862 18229
intro 18230
= 64 18187
spec 18194 5 1862
= 2328 18192
subst 1382 1 183 1862 4877
* 1 384
= 389 18236
spec 66 183 1862
spec 18237 5 18238
subst 18234 183 1 18235 18239
mp 18232 18233 18240
intro 18241
mp 18196 1862 18242
intro 18243
mp 18217 18231 18244
intro 18245
dne 18246
intro 18247
intro 18248
gen 18249
mp 18199 1862 18250
= 8 18187
imp 18252 89
all 18253
imp 18254 89
spec 6152 1 6153
spec 13357 17483 18256
mp 136 18257 1862
spec 360 1 1862
spec 359 6 18259
mp 8239 18260 18214
mp 18255 18258 18261
mp 18203 18251 18262
intro 18263
mp 18206 18216 18264
intro 18265
mp 18209 18210 18266
intro 18267
intro 18268
mp 136 1862 1862
intro 18270
intro 18271
mp 374 1862 18272
intro 18273
dne 18274
mp 136 18269 18275
intro 18276
mp 372 1862 1862
intro 18278
intro 18279
mp 374 1862 18280
intro 18281
dne 18282
mp 372 18277 18283
intro 18284
mp 375 1862 1862
intro 18286
intro 18287
mp 377 1862 18288
intro 18289
dne 18290
mp 375 18285 18291
intro 18292
mp 377 1862 11823
intro 18294
dne 18295
mp 330 18293 18296
intro 18297
mp 378 18298 1862
mp 18186 1862 18299
intro 18300
gen 18301
mp 380 1862 18302
intro 18303
dne 18304
intro 18305
gen 18306
mp 18121 18170 18307
gen 18308
mp 383 18104 18309
intro 18310
+ 6212 1
= 18312 69
imp 18313 89
all 18314
imp 18315 89
= 25 6212
imp 18317 89
all 18318
imp 18319 89
= 128 14636
imp 18321 89
all 18322
imp 18323 89
+ 14636 1
= 18325 5
imp 18326 89
all 18327
imp 18328 89
imp 18329 136
imp 18324 18330
spec 13358 4179 13359
spec 18331 59 18332
= 5 4179
spec 13212 4179 13213
= 1 6212
refl 4179
law 18337
subst 18336 4179 5 13886 18338
mp 18334 18335 18339
mp 18320 18333 18340
= 18325 163
imp 18342 89
all 18343
imp 18344 89
imp 330 18345
imp 6920 18346
= 162 1063
imp 18348 89
all 18349
imp 18350 89
imp 123 18351
imp 13398 18352
all 18353
= 7492 163
imp 18355 89
all 18356
imp 18357 89
imp 123 18358
imp 7940 18359
all 18360
all 18361
spec 172 5 1862
spec 18362 5 18363
spec 18354 51 18364
spec 18347 1 18365
mp 6916 18366 6942
mp 330 18367 1862
mp 18316 18341 18368
intro 18369
gen 18370
gen 18371
mp 361 18311 18372
intro 18373
+ 4001 1
= 18375 3997
imp 18376 89
all 18377
imp 18378 89
= 4138 18
imp 18380 89
all 18381
imp 18382 89
imp 18383 13355
all 18384
spec 181 5 1862
spec 18385 1 18386
spec 179 51 18387
= 184 3997
imp 18389 89
all 18390
imp 18391 89
= 18375 183
imp 18393 89
all 18394
imp 18395 89
+ 3925 1
= 18397 384
imp 18398 89
all 18399
imp 18400 89
= 18397 5
imp 18402 89
all 18403
imp 18404 89
imp 5619 18405
imp 18401 18406
+ 3927 1
= 18408 17
imp 18409 89
all 18410
imp 18411 89
= 18408 5
imp 18413 89
all 18414
imp 18415 89
imp 123 18416
imp 18412 18417
all 18418
spec 140 3997 1862
spec 18419 6 18420
spec 18407 16292 18421
= 3997 6
imp 4003 18405
spec 125 3997 1862
spec 18424 6 18425
subst 18053 6 3973 4019 18055
subst 4003 3973 6 18427 4000
mp 18423 18426 18428
mp 18396 18422 18429
= 7 3997
imp 18431 89
all 18432
imp 18433 89
imp 201 5619
imp 7952 18435
spec 5632 208 5633
spec 18436 16292 18437
mp 188 18438 1862
= 208 16292
imp 16291 201
spec 125 208 1862
spec 18441 16292 18442
subst 16295 16292 317 16294 16309
subst 16291 317 16292 18444 16311
mp 18440 18443 18445
mp 18434 18439 18446
mp 18392 18430 18447
mp 18379 18388 18448
intro 18449
gen 18450
gen 18451
mp 354 18374 18452
intro 18453
= 1065 434
imp 18455 89
all 18456
imp 18457 89
* 127 64
= 18459 69
spec 18456 64 1862
* 142 2337
= 18462 1
subst 2329 339 17 1862 2332
spec 6799 5 6800
subst 2304 2299 18459 18465 2332
subst 18463 2299 69 18464 18466
mp 18460 18461 18467
intro 18468
mp 18458 1862 18469
intro 18470
gen 18471
mp 342 1862 18472
intro 18473
dne 18474
intro 18475
gen 18476
gen 18477
gen 18478
mp 351 18454 18479
intro 18480
+ 15853 1
= 18482 69
imp 18483 89
all 18484
imp 18485 89
= 317 15853
imp 18487 89
all 18488
imp 18489 89
= 18482 5
imp 18491 89
all 18492
imp 18493 89
imp 18494 330
imp 18490 18495
spec 3193 15853 3194
spec 18496 59 18497
= 51 15853
imp 6022 330
spec 125 51 1862
spec 18500 15853 18501
= 1 15853
refl 15853
law 18504
subst 18503 15853 51 15868 18505
mp 18499 18502 18506
mp 18490 18498 18507
= 18482 163
imp 18509 89
all 18510
imp 18511 89
imp 330 18512
imp 579 18513
= 13409 1063
imp 18515 89
all 18516
imp 18517 89
imp 123 18518
imp 445 18519
all 18520
spec 13424 5 13425
spec 18521 51 18522
spec 18514 1 18523
mp 326 18524 1862
mp 330 18525 1862
mp 18486 18508 18526
intro 18527
intro 18528
gen 18529
gen 18530
mp 338 18481 18531
intro 18532
gen 8245
mp 322 18533 18534
intro 18535
= 51 255
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
imp 253 18541
imp 18542 89
= 51 274
imp 18544 89
all 18545
imp 18546 89
imp 18547 89
imp 272 18548
imp 18549 89
= 51 293
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
imp 291 18555
imp 18556 89
imp 18550 18557
imp 266 18558
all 18559
all 18560
imp 18543 89
imp 18561 18562
imp 18563 89
imp 18564 89
imp 18543 18565
imp 18566 89
imp 18567 89
all 18568
imp 18569 89
spec 314 51 1862
s 15853
= 247 18572
imp 18573 89
all 18574
imp 18575 89
* 1 18572
+ 18577 51
= 51 18578
imp 18579 89
all 18580
imp 18581 89
imp 18582 89
imp 18576 18583
imp 18584 89
* 183 51
s 18586
= 7 18587
imp 18588 89
all 18589
imp 18590 89
* 1 18587
+ 18592 5
= 51 18593
imp 18594 89
all 18595
imp 18596 89
imp 18597 89
imp 18591 18598
imp 18599 89
* 285 51
s 18601
= 284 18602
imp 18603 89
all 18604
imp 18605 89
* 1 18602
+ 18607 282
= 51 18608
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
imp 18606 18613
imp 18614 89
imp 18600 18615
imp 266 18616
all 18617
all 18618
imp 18585 89
imp 18619 18620
imp 18621 89
imp 18622 89
imp 18585 18623
imp 18624 89
spec 18568 51 1862
+ 246 0
= 18627 18572
spec 18574 0 1862
= 18627 1
+ 51 51
= 1 18572
= 18572 1
= 1 18631
= 18631 1
+ 51 0
s 18636
= 18637 208
add0 51
law 18639
refl 18637
law 18641
subst 18638 18636 51 18640 18642
addS 51 0
law 18644
subst 18635 18637 246 18643 18645
refl 18631
law 18647
subst 18634 18631 246 18646 18648
= 18572 208
refl 18572
law 18651
subst 18650 15853 51 15868 18652
subst 18633 246 18631 18649 18653
subst 18632 18572 18631 18654 18652
+ 18631 0
add0 18631
law 18657
= 18627 16297
refl 18627
law 18660
subst 18659 246 18631 18649 18661
subst 18630 18656 18631 18658 18662
subst 18630 18631 18572 18655 18663
mp 18628 18629 18664
intro 18665
mp 18576 1862 18666
* 0 18572
+ 18668 51
= 51 18669
spec 18580 0 1862
= 1 18669
= 18669 1
+ 0 51
spec 3 51 1862
= 18669 16292
= 18668 1
* 0 18631
spec 49 18631 1862
= 18668 48
refl 18668
law 18681
subst 18680 18572 18631 18654 18682
subst 18677 18678 0 18679 18683
refl 18669
law 18685
subst 18676 18668 0 18684 18686
subst 18673 18674 51 18675 18687
subst 18672 18669 51 18688 18686
mp 18670 18671 18689
intro 18690
mp 18582 18667 18691
intro 18692
mp 18585 1862 18693
mp 18619 1862 11913
mp 18585 18695 18693
intro 18696
mp 18622 18694 18697
intro 18698
mp 18625 18626 18699
intro 18700
mp 18570 18571 18701
intro 18702
mp 316 18536 18703
intro 18704
imp 132 89
= 236 235
= 235 6657
imp 18708 7092
imp 16258 18709
= 6657 236
imp 18711 1174
imp 13355 18712
all 18713
spec 241 5 1862
spec 18714 17 18715
spec 18710 1 18716
imp 18178 449
spec 221 17 1862
spec 18718 5 18719
mp 18706 18720 1862
mp 461 18717 18721
* 127 6
= 1 18723
refl 235
law 18725
subst 18724 235 236 1862 18726
mp 18707 18722 18727
subst 955 5 17 18728 4028
mp 37 1862 18729
intro 18730
= 6657 235
imp 18732 5016
imp 147 18733
* 142 208
= 18735 236
imp 18736 7708
imp 6149 18737
all 18738
spec 241 17 1862
spec 18739 5 18740
spec 18734 1 18741
mp 132 18742 1862
mp 237 18743 1862
mp 37 1862 18744
intro 18745
mp 18706 18731 18746
intro 18747
dne 18748
intro 18749
gen 18750
gen 18751
gen 18752
mp 245 18705 18753
intro 18754
= 17483 0
= 142 143
= 1 14024
refl 7437
law 18759
subst 18758 7437 127 7439 18760
subst 18757 0 1 6092 18761
subst 5017 128 17 1862 18762
intro 18763
= 18049 0
= 14473 0
imp 18766 206
spec 233 64 1862
spec 18767 1 18768
+ 2337 5
= 18770 1
= 1 18187
mulS 1 5
law 18773
refl 17483
law 18775
subst 18772 17483 18049 18774 18776
subst 18771 17483 0 1862 18777
mp 18765 18769 18778
mp 206 18764 18779
intro 18780
+ 18723 17483
+ 18723 0
= 18782 18783
+ 1 18187
= 18785 16297
= 18187 0
imp 18786 18787
+ 1 18192
= 18789 13
= 18192 5
imp 18790 18791
all 18792
spec 46 17483 1862
spec 18793 0 18794
spec 18788 18723 18795
* 142 183
+ 18797 18187
= 18798 1
* 128 6
* 4079 183
= 18801 1
* 17 6
* 127 183
= 18804 1
+ 18797 0
= 1 18806
add0 18723
law 18808
refl 18783
law 18810
subst 18807 18783 18723 18809 18811
= 1 18797
refl 18723
law 18814
subst 18813 18723 18803 1862 18815
subst 18805 18723 18783 18812 18816
* 1 183
= 18801 18818
refl 18800
law 18820
subst 18819 128 17 1862 18821
subst 18802 18803 18783 18817 18822
+ 2302 127
+ 64 18824
+ 1 18825
= 1 18801
* 9132 3973
+ 5 142
* 18829 3975
= 18830 1
+ 1 64
+ 18832 18824
+ 16530 1
+ 5 14473
= 18834 18835
spec 22 64 13812
spec 18836 18824 18837
* 1 3973
* 127 3973
+ 18839 18840
* 5 3975
* 142 3975
+ 18842 18843
= 18844 1
+ 18832 18840
+ 16530 18843
= 18847 18834
= 18843 1
+ 127 2302
spec 3931 2302 3932
+ 14636 163
+ 6244 161
= 18853 1
+ 127 163
+ 142 161
= 18856 143
refl 18855
law 18858
subst 18857 163 2302 2317 18859
= 18853 16830
spec 53 127 1862
refl 18852
law 18863
subst 18861 14636 127 18862 18864
subst 18854 18855 18850 18860 18865
* 142 317
+ 6244 1065
= 18867 18868
spec 16600 51 16601
spec 18869 5 18870
subst 18849 18852 18850 18866 18871
subst 18849 18850 18824 18851 18872
refl 18846
law 18874
subst 18848 18840 18824 18873 18875
+ 1 18843
= 18844 18877
= 18842 1
+ 52 64
+ 4179 2337
+ 1 2337
= 18881 18882
refl 18880
law 18884
subst 18883 52 1 4197 18885
spec 4204 5 4205
subst 18879 18880 18832 18886 18887
refl 18841
law 18889
subst 18878 18839 18832 18888 18890
subst 18845 18846 18833 18876 18891
* 18829 1
+ 59 1065
= 18893 18894
spec 79 127 13934
spec 18895 3973 18896
subst 18831 18841 18833 18892 18897
subst 18831 18833 18826 18838 18898
* 9132 6
* 18829 183
= 18901 18893
refl 18900
law 18903
subst 18902 6 3973 4019 18904
spec 3931 1 3932
subst 18819 128 9132 18906 18821
subst 18802 18900 18828 18905 18907
subst 18802 18828 18826 18899 18908
subst 18827 18800 18826 18909 18821
+ 18824 18832
+ 1300 142
+ 18912 16530
= 18913 1
+ 64 127
+ 1 18915
+ 2302 18916
+ 2337 142
+ 5 18918
+ 1300 18919
= 18920 1
+ 2302 18915
+ 1 18922
+ 1300 18918
+ 5 18924
= 18925 8
+ 1300 14473
+ 2337 15733
= 18927 18928
spec 16722 64 16723
spec 18929 127 18930
refl 18923
law 18932
subst 18926 18922 18825 18931 18933
spec 16722 1 16723
spec 15735 18915 18935
subst 18921 18923 18826 18934 18936
+ 127 18832
+ 2302 18938
+ 142 16530
+ 1300 18940
= 18941 15733
= 18940 1
+ 127 64
+ 1 18944
+ 142 2337
+ 5 18946
= 18947 8
spec 3931 64 3932
refl 18945
law 18950
subst 18948 18944 18915 18949 18951
spec 4120 64 14248
subst 18943 18945 18916 18952 18953
refl 18939
law 18955
subst 18942 18938 18916 18954 18956
+ 18912 1
+ 1300 143
= 18958 18959
+ 6361 5
+ 18961 1
= 18962 16718
all 18963
spec 23 2302 1862
spec 18964 127 18965
spec 18960 18832 18966
subst 18914 18939 18917 18957 18967
subst 18914 18917 18826 18937 18968
+ 18824 17483
+ 18912 18187
= 18971 18958
= 18187 1
= 18187 59
subst 18974 6 3973 4019 18776
subst 18973 18839 18832 18888 18975
refl 18970
law 18977
subst 18972 17483 18832 18976 18978
= 18798 18785
= 18797 1
= 18797 1065
subst 18982 6 3973 4019 18815
subst 18981 18840 18824 18873 18983
refl 18782
law 18985
subst 18980 18723 18824 18984 18986
subst 18799 18970 18911 18979 18987
subst 18799 18911 18826 18969 18988
subst 18799 18826 18800 18910 18989
subst 18799 18800 18783 18823 18990
mp 18784 18796 18991
mp 18756 18781 18992
mp 5016 1862 18993
intro 18994
gen 18995
mp 131 1862 18996
intro 18997
dne 18998
intro 18999
intro 19000
gen 19001
gen 19002
gen 19003
mp 242 18755 19004
intro 19005
+ 5 208
= 19007 0
= 208 0
imp 19008 19009
imp 232 19010
all 19011
= 16297 0
imp 19013 8196
ind 232
mp 19014 19015 8212
= 9 0
nz 8
law 19018
s 18
= 19020 1
+ 17 6
= 1 19022
addS 5 1
law 19024
refl 19007
law 19026
subst 19023 19007 9 19025 19027
subst 19021 19007 0 1862 19028
mp 19017 19019 19029
intro 19030
dne 19031
intro 19032
intro 19033
gen 19034
mp 19012 19016 19035
gen 19036
mp 234 19006 19037
intro 19038
spec 5632 1 5633
spec 7045 5 19040
spec 10814 1 10815
mp 123 19042 1862
mp 202 19043 1862
mp 201 19041 19044
mp 219 19045 1862
mp 11894 11895 19046
intro 19047
dne 19048
intro 19049
intro 19050
gen 19051
gen 19052
mp 230 19039 19053
intro 19054
mp 207 17798 1862
= 648 127
imp 19057 89
all 19058
imp 19059 89
spec 19058 1 1862
+ 647 5
= 19062 1
= 1 148
refl 150
law 19065
subst 19064 150 17 1862 19066
subst 935 17 150 19067 4321
= 19062 143
+ 51 9132
+ 127 208
+ 142 6
= 1 19072
= 19072 1
+ 142 3973
= 19075 1
+ 51 4079
= 19077 317
refl 4116
law 19079
subst 19078 128 9132 18906 19080
spec 3986 1 3992
subst 19076 4116 19070 19081 19082
= 19072 143
refl 19071
law 19085
subst 19084 208 317 16311 19086
subst 19074 4115 19070 19083 19087
subst 19073 19071 19070 19088 19086
+ 3913 1
+ 4113 5
= 19091 1
+ 4113 1
= 19093 3985
spec 15748 127 15749
spec 19094 1 19095
subst 19092 4116 19070 19081 19096
= 19062 13
refl 751
law 19099
subst 19098 384 3913 14794 19100
subst 19063 19090 19070 19097 19101
subst 19063 19070 19071 19089 19102
subst 19069 208 5 10075 19103
subst 19063 150 17 19068 19104
mp 7040 19061 19105
intro 19106
mp 19060 1862 19107
intro 19108
gen 19109
mp 211 19056 19110
intro 19111
dne 19112
mp 7043 1862 19113
intro 19114
= 127 128
= 1 7437
refl 3728
law 19118
subst 19117 3728 17 3730 19119
subst 19116 0 1 6092 19120
subst 5916 25 5 1862 19121
mp 37 1862 19122
intro 19123
dne 19124
mp 7043 1862 19125
intro 19126
mp 207 19115 19127
intro 19128
dne 19129
mp 7043 1862 19130
intro 19131
gen 19132
mp 122 1862 19133
intro 19134
dne 19135
intro 19136
intro 19137
gen 19138
gen 19139
mp 226 19055 19140
intro 19141
imp 201 89
= 8 183
imp 19144 89
all 19145
imp 19146 89
imp 19143 19147
all 19148
imp 221 19149
all 19150
imp 112 89
imp 19152 907
all 19153
ind 221
mp 112 1862 6169
intro 19156
dne 19157
intro 19158
gen 19159
mp 19154 19155 19160
spec 190 1 1862
spec 189 17 19162
spec 18718 1 1862
imp 721 7920
spec 190 17 1862
spec 19165 1 19166
mp 136 19167 1862
subst 5629 208 5 10075 19168
mp 7043 1862 19169
intro 19170
mp 373 19164 19171
mp 365 19163 19172
subst 18174 208 5 10075 19173
mp 6951 1862 19174
intro 19175
gen 19176
mp 211 19056 19177
intro 19178
dne 19179
mp 19147 1862 19180
intro 19181
spec 112 6 1862
subst 18108 0 1 6092 19183
mp 19147 1862 19184
intro 19185
mp 207 19182 19186
intro 19187
dne 19188
intro 19189
gen 19190
intro 19191
gen 19192
mp 19151 19161 19193
mp 222 19142 19194
intro 19195
imp 19009 89
= 6 208
imp 19198 89
all 19199
imp 19200 89
imp 19197 19201
imp 213 19202
all 19203
imp 8196 89
= 0 208
imp 19206 89
all 19207
imp 19208 89
imp 19205 19209
ind 213
mp 8196 1862 6172
intro 19212
dne 19213
intro 19214
mp 19210 19211 19215
= 208 208
spec 19199 1 1862
refl 208
law 19219
mp 19217 19218 19220
intro 19221
intro 19222
intro 19223
gen 19224
mp 19204 19216 19225
mp 214 19196 19226
intro 19227
mp 201 19041 1862
spec 125 1 1862
spec 124 5 19230
subst 955 5 1 1862 4028
mp 1382 19231 19232
mp 219 19229 19233
mp 11894 11895 19234
intro 19235
intro 19236
gen 19237
gen 19238
mp 205 19228 19239
intro 19240
nz 1
law 19242
= 19007 4004
+ 1 6
= 19245 16297
= 6 0
imp 19246 19247
+ 1 183
= 19249 13
= 183 5
imp 19250 19251
all 19252
spec 46 208 1862
spec 19253 0 19254
spec 19248 5 19255
= 19022 1
= 1 3728
refl 4004
law 19259
subst 19258 4004 5 4009 19260
subst 16268 5 4004 19261 1862
+ 17 3973
= 19263 1
spec 3917 1 3923
subst 19264 15235 16265 16275 19265
= 19022 25
subst 19267 208 317 16311 19027
subst 19257 15234 16265 19266 19268
subst 19257 16265 7 16286 19269
subst 19257 7 4004 19262 19270
mp 19244 19256 19271
mp 19009 19243 19272
mp 89 1862 19273
intro 19274
gen 19275
mp 194 1862 19276
intro 19277
dne 19278
intro 19279
gen 19280
mp 197 19241 19281
intro 19282
spec 7950 1 1862
+ 384 5
= 19285 208
= 1 150
refl 25
law 19288
subst 19287 25 5 1862 19289
subst 955 5 25 19290 4028
= 19285 1
+ 51 42
s 25
= 1 3902
= 3902 1
+ 42 51
= 3909 1
+ 1 3975
spec 15236 17 15238
+ 1 4001
= 3926 8
refl 19301
law 19303
subst 19302 4001 3975 16665 19304
+ 3905 1
= 19306 3919
spec 22 17 13812
spec 19307 51 19308
subst 19298 19301 19299 19305 19309
subst 19298 19299 19293 19300 19310
s 42
= 1 3909
+ 42 0
s 19314
= 3950 208
add0 42
law 19317
refl 19315
law 19319
subst 19316 19314 42 19318 19320
addS 42 0
law 19322
subst 19298 19315 19312 19321 19323
refl 19297
law 19325
subst 19313 19297 19312 19324 19326
= 3902 208
refl 19294
law 19329
subst 19328 25 42 9135 19330
subst 19296 19312 19297 19327 19331
subst 19296 19297 19293 19311 19332
subst 19295 19294 19293 19333 19330
+ 3913 5
= 19335 1
= 3978 317
refl 3916
law 19338
subst 19337 25 42 9135 19339
= 19090 4116
spec 15748 17 15749
spec 19341 1 19342
subst 19336 3916 19293 19340 19343
= 19285 13
refl 184
law 19346
subst 19345 183 3975 16678 19347
subst 19292 16276 19293 19344 19348
subst 19292 19293 19294 19334 19349
subst 19286 25 5 19291 19350
mp 185 19284 19351
intro 19352
mp 7952 1862 19353
intro 19354
gen 19355
mp 122 1862 19356
intro 19357
dne 19358
intro 19359
gen 19360
gen 19361
mp 191 19283 19362
intro 19363
spec 145 1 1862
+ 128 5
= 19366 18
= 4138 128
= 4079 127
imp 19368 19369
= 11368 8
= 11367 5
imp 19371 19372
all 19373
spec 40 128 1862
spec 19374 17 19375
spec 19370 5 19376
+ 4079 17
= 19378 1
+ 1 3905
+ 148 5
= 1 19381
= 19381 1
+ 3910 5
= 19384 1
+ 5 9132
spec 32 127 14105
+ 17 4079
= 19388 25
refl 3919
law 19390
subst 19389 128 9132 18906 19391
spec 3939 1 3943
subst 19385 3919 19386 19392 19393
subst 19385 19386 19380 19387 19394
= 19381 13
refl 174
law 19397
subst 19396 150 3905 3966 19398
subst 19383 19306 19380 19395 19399
subst 19382 174 19380 19400 19398
+ 9132 5
+ 18829 17
= 19403 1
+ 1 150
+ 5 148
= 19406 8
refl 19405
law 19408
subst 19407 150 3905 3966 19409
+ 18829 1
= 19411 4119
spec 22 127 13812
spec 19412 5 19413
subst 19404 19405 19380 19410 19414
= 19378 42
refl 19366
law 19417
subst 19416 128 9132 18906 19418
subst 19379 19402 19380 19415 19419
subst 19379 19380 174 19401 19420
subst 19379 174 18 1862 19421
mp 19367 19377 19422
mp 129 19365 19423
intro 19424
mp 147 1862 19425
intro 19426
gen 19427
mp 177 1862 19428
intro 19429
dne 19430
intro 19431
gen 19432
gen 19433
gen 19434
mp 182 19364 19435
intro 19436
+ 6661 1
= 19438 161
imp 19439 89
all 19440
imp 19441 89
* 598 142
+ 19443 1
= 19444 6661
imp 19445 89
all 19446
imp 19447 89
+ 2302 1065
+ 6661 19449
= 19450 161
spec 19446 19449 1862
+ 1300 64
+ 19443 19453
= 19454 2306
= 1 13666
refl 561
law 19457
subst 19456 561 142 1862 19458
subst 4566 142 561 19459 4671
* 13666 5
+ 1300 19461
+ 19443 19462
* 13666 1
= 19463 19464
= 1 4079
refl 128
law 19467
subst 19466 128 17 1862 19468
subst 935 17 128 19469 4321
= 19463 1
+ 2302 6361
+ 4060 19472
+ 64 19473
* 561 128
* 13666 4079
= 1 19476
= 19476 1
+ 5 450
* 19479 9132
+ 17 598
* 19481 18829
= 19482 1
+ 64 2302
+ 4060 6361
+ 19484 19485
+ 2337 1300
+ 8850 6371
+ 19487 19488
= 19489 1
+ 2302 19485
+ 64 19491
+ 1300 19488
+ 2337 19493
= 19494 14473
+ 1300 13744
+ 8850 15733
= 19496 19497
spec 16722 4060 16723
spec 19498 6361 19499
refl 19492
law 19501
subst 19495 19491 19473 19500 19502
+ 19487 1
= 19504 18928
spec 14583 2302 14584
spec 19505 19485 19506
subst 19490 19492 19474 19503 19507
* 5 9132
* 450 9132
+ 19509 19510
* 17 18829
* 598 18829
+ 19512 19513
= 19514 1
+ 19484 19510
+ 19487 19513
= 19517 19504
= 19513 1
+ 1032 6661
+ 6516 19443
= 19521 1
+ 4060 6661
+ 8850 19443
= 19524 13744
spec 14309 127 14310
refl 19523
law 19527
subst 19525 6661 6361 19526 19528
+ 1 19443
= 19521 19530
refl 19520
law 19532
subst 19531 1032 4060 14311 19533
subst 19522 19523 19485 19529 19534
* 598 8
+ 6516 1864
= 19536 19537
spec 9882 1 9883
spec 19538 127 19539
subst 19519 19520 19485 19535 19540
refl 19516
law 19542
subst 19518 19510 19485 19541 19543
+ 1 19513
= 19514 19545
= 19512 1
+ 59 2302
+ 69 1300
= 19549 16552
refl 19548
law 19551
subst 19550 59 64 2346 19552
spec 13877 1 13878
spec 72 127 19554
subst 19547 19548 19484 19553 19555
refl 19511
law 19557
subst 19546 19509 19484 19556 19558
subst 19515 19516 19486 19544 19559
* 19481 1
+ 70 1864
= 19561 19562
* 150 1
+ 339 59
= 19564 19565
all 19566
spec 80 5 1862
spec 19567 450 19568
spec 19563 9132 19569
subst 19483 19511 19486 19560 19570
subst 19483 19486 19474 19508 19571
* 19479 128
* 19481 4079
= 19574 19561
refl 19573
law 19576
subst 19575 128 9132 18906 19577
* 1 4079
= 19476 19579
spec 9204 5 9205
refl 19475
law 19582
subst 19580 561 19479 19581 19583
subst 19478 19573 19480 19578 19584
subst 19478 19480 19474 19572 19585
subst 19477 19475 19474 19586 19583
+ 4060 2302
+ 64 19588
+ 6361 19589
+ 8850 1300
+ 2337 19591
+ 6371 19592
= 19593 1
+ 6361 19588
+ 64 19595
+ 6371 19591
+ 2337 19597
= 19598 14473
= 19597 1
+ 6361 2302
+ 4060 19601
+ 6371 1300
+ 8850 19603
= 19604 13744
+ 6371 1
+ 1 6371
= 19606 19607
spec 15 6361 1862
spec 19608 2302 19609
refl 19602
law 19611
subst 19605 19601 19472 19610 19612
+ 6371 13744
+ 8850 19606
= 19614 19615
+ 6467 8
+ 6467 1
+ 5 19618
= 19617 19619
all 19620
spec 34 6361 1862
spec 19621 4060 19622
spec 19616 2302 19623
subst 19600 19602 19473 19613 19624
refl 19596
law 19626
subst 19599 19595 19473 19625 19627
+ 6371 14473
+ 2337 19606
= 19629 19630
spec 19621 64 19622
spec 19631 19588 19632
subst 19594 19596 19474 19628 19633
* 561 1
+ 2302 19635
+ 6361 19636
+ 6371 19462
= 19638 19606
= 19462 1
+ 64 4060
+ 2302 19641
+ 2337 8850
+ 1300 19643
= 19644 1
+ 2302 4060
+ 64 19646
+ 1300 8850
+ 2337 19648
= 19649 14473
spec 16553 4060 16554
refl 19647
law 19652
subst 19650 19646 19588 19651 19653
spec 18929 4060 18930
subst 19645 19647 19589 19654 19655
= 19462 15733
= 19461 1
* 19479 1
* 19481 5
= 19660 1
+ 59 1032
+ 69 6516
= 19663 1
+ 64 1032
+ 2337 6516
= 19666 14473
refl 19665
law 19668
subst 19667 1032 4060 14311 19669
= 19663 9851
refl 19662
law 19672
subst 19671 59 64 2346 19673
subst 19664 19665 19641 19670 19674
spec 19563 1 19569
subst 19661 19662 19641 19675 19676
= 19461 64
refl 19635
law 19679
subst 19678 561 19479 19581 19680
subst 19658 19659 19641 19677 19681
refl 19636
law 19683
subst 19657 19635 19641 19682 19684
subst 19640 19642 19589 19656 19685
refl 19637
law 19687
subst 19639 19636 19589 19686 19688
+ 1 19462
= 19463 19690
+ 6661 19636
refl 19692
law 19693
subst 19691 6661 6361 19526 19694
subst 19471 19637 19590 19689 19695
subst 19471 19590 19474 19634 19696
subst 19471 19474 19475 19587 19697
subst 19465 128 17 19470 19698
subst 19455 561 142 19460 19699
mp 19451 19452 19700
intro 19701
mp 19448 1862 19702
intro 19703
gen 19704
mp 131 1862 19705
intro 19706
dne 19707
mp 19442 1862 19708
intro 19709
gen 19710
mp 146 1862 19711
intro 19712
dne 19713
intro 19714
intro 19715
gen 19716
gen 19717
gen 19718
gen 19719
mp 173 19437 19720
intro 19721
+ 1689 1
= 19723 148
imp 19724 89
all 19725
imp 19726 89
+ 1788 1
= 19728 1689
imp 19729 89
all 19730
imp 19731 89
+ 1689 8
= 19733 148
spec 19730 8 1862
+ 1788 18
= 19736 9132
+ 13666 1
= 19736 19738
= 19736 1
+ 5 4040
+ 1 19741
+ 561 128
+ 13666 4079
= 1 19744
= 19744 1
+ 19479 9132
+ 19481 18829
= 19748 1
+ 1 4040
+ 5 19750
spec 32 4040 14105
+ 450 9132
+ 5 19753
+ 598 18829
+ 17 19755
= 19756 25
= 19755 1
+ 1 1689
+ 5 1788
= 19760 8
spec 9204 127 9205
refl 19759
law 19763
subst 19761 1689 4040 19762 19764
+ 605 8
+ 5 2394
= 19766 19767
all 19768
spec 34 450 1862
spec 19769 1 19770
spec 9089 127 19771
subst 19758 19759 19750 19765 19772
refl 19754
law 19774
subst 19757 19753 19750 19773 19775
+ 19481 1
+ 17 1542
= 19777 19778
spec 3941 450 3942
spec 19779 9132 19780
subst 19749 19754 19751 19776 19781
subst 19749 19751 19742 19752 19782
+ 19479 128
+ 19481 4079
= 19785 19777
refl 19784
law 19787
subst 19786 128 9132 18906 19788
+ 1 4079
= 19744 19790
refl 19743
law 19792
subst 19791 561 19479 19581 19793
subst 19746 19784 19747 19789 19794
subst 19746 19747 19742 19783 19795
subst 19745 19743 19742 19796 19793
+ 4040 13
+ 142 598
+ 19799 9542
= 19800 1
+ 1 19479
+ 127 19802
+ 5 19481
+ 142 19804
= 19805 1
+ 127 19479
+ 1 19807
+ 142 19481
+ 5 19809
= 19810 8
+ 142 25
= 19812 3938
spec 3990 5 3991
spec 19813 450 19814
refl 19808
law 19816
subst 19811 19807 19741 19815 19817
spec 4120 19479 14248
subst 19806 19808 19742 19818 19819
+ 450 13
+ 127 19821
+ 598 9542
+ 142 19823
= 19824 143
= 19823 1
+ 1 561
+ 5 13666
= 19828 8
refl 19827
law 19830
subst 19829 561 19479 19581 19831
spec 9089 5 19771
subst 19826 19827 19802 19832 19833
refl 19822
law 19835
subst 19825 19821 19802 19834 19836
+ 19799 1
+ 142 1542
= 19838 19839
= 9609 3987
all 19841
spec 23 127 1862
spec 19842 450 19843
spec 19840 13 19844
subst 19801 19822 19803 19837 19845
subst 19801 19803 19742 19820 19846
+ 4040 8
+ 19799 18
= 19849 19838
refl 19848
law 19851
subst 19850 8 13 9564 19852
+ 1 18
= 19736 19854
refl 19733
law 19856
subst 19855 1689 4040 19762 19857
subst 19740 19848 19798 19853 19858
subst 19740 19798 19742 19847 19859
subst 19740 19742 19743 19797 19860
subst 19739 128 17 19470 19861
subst 19737 561 142 19460 19862
mp 19734 19735 19863
intro 19864
mp 19732 1862 19865
intro 19866
gen 19867
mp 131 1862 19868
intro 19869
dne 19870
mp 19727 1862 19871
intro 19872
gen 19873
mp 146 1862 19874
intro 19875
dne 19876
intro 19877
intro 19878
gen 19879
gen 19880
gen 19881
gen 19882
mp 160 19722 19883
intro 19884
= 4118 17
spec 7938 8 1862
+ 450 18
= 19888 1
= 19888 13
= 1 11367
subst 19891 4079 127 1862 11497
refl 127
law 19893
subst 7349 127 4079 19892 19894
+ 1 18829
+ 11367 5
= 1 19897
= 19897 1
+ 11659 5
= 19900 1
+ 5 3930
spec 32 142 14105
+ 17 561
= 19904 25
spec 4129 1 4130
refl 4119
law 19907
subst 19905 143 3930 19906 19908
+ 11659 1
+ 17 3345
= 19910 19911
spec 3941 142 3942
spec 19912 1 19913
subst 19901 4119 19902 19909 19914
subst 19901 19902 19896 19903 19915
= 19897 13
spec 4129 5 4130
refl 4138
law 19919
subst 19917 4079 18829 19918 19920
subst 19899 19411 19896 19916 19921
subst 19898 4138 19896 19922 19920
+ 142 13
+ 450 9542
= 19925 1
+ 5 11367
= 19927 8
refl 19790
law 19929
subst 19928 4079 18829 19918 19930
spec 9090 1 9091
spec 3989 5 19932
subst 19926 19790 19896 19931 19933
= 19888 3345
refl 4118
law 19936
subst 19935 8 13 9564 19937
subst 19889 19924 19896 19934 19938
subst 19889 19896 4138 19923 19939
subst 19890 4079 127 19895 19940
subst 19889 128 17 19470 19941
mp 19886 19887 19942
intro 19943
mp 7940 1862 19944
intro 19945
gen 19946
mp 131 1862 19947
intro 19948
dne 19949
mp 13355 1862 19950
intro 19951
gen 19952
mp 131 1862 19953
intro 19954
dne 19955
intro 19956
intro 19957
gen 19958
gen 19959
gen 19960
mp 141 19885 19961
intro 19962
= 4004 1
spec 121 0 1862
= 3728 1
subst 19966 5 1 1862 4009
mp 19964 19965 19967
intro 19968
intro 19969
gen 19970
gen 19971
mp 126 19963 19972
intro 19973
= 16292 208
spec 115 51 1862
= 1 6
subst 19977 208 317 16311 19220
subst 16296 317 208 19978 16294
mp 19975 19976 19979
intro 19980
gen 19981
mp 118 19974 19982
intro 19983
spec 110 1 1862
mp 3 19985 7637
intro 19986
gen 19987
mp 113 19984 19988
intro 19989
= 16297 1
spec 105 0 1862
mp 19991 19992 16301
intro 19993
gen 19994
mp 108 19990 19995
intro 19996
* 1 0
= 19998 0
spec 100 0 1862
mul0 1
law 20001
mp 19999 20000 20002
intro 20003
gen 20004
mp 103 19997 20005
intro 20006
spec 95 1 1862
mp 56 20008 4093
intro 20009
gen 20010
mp 98 20007 20011
intro 20012
spec 90 51 1862
mp 53 20014 4197
intro 20015
gen 20016
mp 93 20013 20017
intro 20018
* 69 208
* 17 236
= 20020 20021
imp 84 20022
all 20023
* 59 0
* 5 19998
= 20025 20026
ind 84
* 69 0
= 20029 1
= 6186 70
= 1 8198
refl 19998
law 20033
subst 20032 19998 0 20002 20034
refl 8198
law 20036
subst 20031 0 19998 20035 20037
= 1 6186
mul0 5
law 20040
subst 20039 8198 0 20041 20037
subst 6163 8198 20026 20038 20042
mul0 59
law 20044
subst 20030 0 20026 20043 20045
mp 20027 20028 20046
* 434 6
= 20048 1
+ 82 69
* 434 5
+ 20051 434
= 20052 1
+ 83 69
+ 16963 434
= 20055 1
+ 59 5
* 17 20057
+ 69 17
* 127 20059
= 20060 339
= 1 18803
mulS 5 1
law 20063
refl 236
law 20065
subst 20062 236 20057 20064 20066
refl 20058
law 20068
subst 20061 20057 236 20067 20069
= 1 20060
* 127 920
+ 16963 339
= 20072 20073
spec 14648 59 14649
spec 20074 5 20075
subst 20071 20058 20054 20076 20069
subst 20056 20058 20021 20070 20077
= 20052 16077
refl 20050
law 20080
subst 20079 82 83 1862 20081
subst 20053 20054 20021 20078 20082
mulS 69 1
law 20084
subst 20049 20050 20021 20083 20085
intro 20086
gen 20087
mp 20024 20047 20088
gen 20089
gen 20090
mp 87 20019 20091
intro 20092
* 9574 5
= 20094 1
* 1 18
* 5 9574
= 20097 1
+ 2328 64
+ 2302 2337
= 20100 1
+ 70 64
+ 163 2337
= 20103 6127
spec 66 1 1862
spec 65 5 20105
refl 20102
law 20107
subst 20104 64 59 20106 20108
= 20100 18882
spec 65 17 20105
refl 20099
law 20112
subst 20110 2328 70 20111 20113
subst 20101 20102 77 20109 20114
spec 4188 5 4190
subst 20098 20099 77 20115 20116
* 9574 1
* 1 9574
= 20118 20119
spec 66 18 1862
spec 20120 1 20121
subst 20095 20096 77 20117 20122
gen 20123
gen 20124
gen 20125
mp 81 20093 20126
intro 20127
* 17 19007
+ 69 235
= 20129 20130
imp 72 20131
all 20132
* 5 16297
+ 59 8198
= 20134 20135
ind 72
* 17 4004
= 20138 1
= 69 1
+ 59 0
+ 69 0
= 20142 920
refl 20141
law 20144
subst 20143 0 8198 20042 20145
= 1 20142
add0 59
law 20148
subst 20147 20141 59 20149 20145
subst 20140 20141 20135 20146 20150
= 20138 70
refl 20134
law 20153
subst 20152 16297 1 16301 20154
subst 20139 59 20135 20151 20155
mp 20136 20137 20156
* 127 19022
= 20158 1
* 17 9
* 127 19020
= 20161 1
+ 68 17
* 127 18
+ 20164 127
= 20165 1
+ 71 17
+ 434 163
+ 20168 127
= 20169 1
+ 70 17
+ 69 20171
+ 163 127
+ 434 20173
= 20174 1128
mulS 17 1
law 20176
subst 18724 235 20171 20177 18726
refl 20172
law 20179
subst 20175 20171 235 20178 20180
+ 20168 1
+ 434 6127
= 20182 20183
+ 7689 1
+ 1159 8
= 20185 20186
all 20187
spec 23 69 1862
spec 20188 70 20189
spec 20184 17 20190
subst 20170 20172 20130 20181 20191
= 20165 9132
refl 20163
law 20194
subst 20193 68 71 1862 20195
subst 20166 20167 20130 20192 20196
mulS 17 8
law 20198
subst 20162 20163 20130 20197 20199
= 20158 339
refl 20129
law 20202
subst 20201 19007 9 19025 20203
subst 20159 20160 20130 20200 20204
intro 20205
gen 20206
mp 20133 20157 20207
gen 20208
gen 20209
mp 75 20128 20210
intro 20211
= 236 17816
imp 65 20213
all 20214
= 19998 48
ind 65
= 8198 1
subst 6112 48 0 6110 6114
subst 20218 0 48 20219 20002
mp 20216 20217 20220
= 18803 1
= 20059 1
+ 64 5
= 1 10830
spec 62 1 1862
spec 61 5 20226
refl 17816
law 20228
subst 20225 17816 20224 20227 20229
= 20059 42
refl 20057
law 20232
subst 20231 59 64 1862 20233
subst 20223 20224 17816 20230 20234
subst 20222 20057 17816 20235 20064
intro 20236
gen 20237
mp 20215 20221 20238
gen 20239
mp 67 20212 20240
intro 20241
* 6 208
+ 236 208
= 20243 20244
imp 61 20245
all 20246
+ 19998 0
= 17934 20248
ind 61
= 17938 1
+ 8198 0
= 1 20252
add0 19998
law 20254
refl 20248
law 20256
subst 20253 20248 19998 20255 20257
subst 6163 19998 20248 20258 20035
subst 20251 0 20248 20259 17942
mp 20249 20250 20260
* 183 6
= 20262 1
+ 282 183
= 20264 1
+ 60 6
+ 69 5
+ 20267 183
= 20268 1
+ 60 5
s 20270
+ 20267 17
s 20272
= 20273 1
+ 20057 1
s 20275
+ 20059 5
s 20277
= 20278 1
+ 20057 208
+ 20059 6
= 20281 19245
refl 20280
law 20283
subst 20282 20057 236 20067 20284
= 1 20281
addS 20057 1
law 20287
subst 20286 20280 20276 20288 20284
subst 20279 20280 20244 20285 20289
= 20273 208
+ 20267 1
+ 920 5
= 20292 20293
+ 531 1
+ 1128 5
= 20295 20296
all 20297
spec 29 59 1862
spec 20298 1 20299
spec 20294 5 20300
refl 20271
law 20302
subst 20291 20270 20275 20301 20303
subst 20274 20276 20244 20290 20304
addS 60 5
law 20306
subst 20269 20271 20244 20305 20307
= 20264 19249
subst 20309 58 60 1862 18062
subst 20265 20266 20244 20308 20310
mulS 6 1
law 20312
subst 20263 18060 20244 20311 20313
intro 20314
gen 20315
mp 20247 20261 20316
gen 20317
mp 63 20242 20318
intro 20319
* 51 208
= 20321 208
imp 56 20322
all 20323
* 51 0
= 20325 0
ind 56
mul0 51
law 20328
mp 20326 20327 20329
* 51 6
= 20331 1
+ 55 51
+ 248 51
= 20334 1
+ 55 0
s 20336
+ 248 0
s 20338
= 20339 1
s 55
= 249 208
refl 20341
law 20343
subst 20342 55 1 1862 20344
= 20339 208
add0 55
law 20347
refl 20337
law 20349
subst 20346 20336 55 20348 20350
subst 20340 20341 208 20345 20351
addS 55 0
law 20353
subst 20335 20337 208 20352 20354
mulS 51 1
law 20356
subst 20332 20333 208 20355 20357
intro 20358
gen 20359
mp 20324 20330 20360
mp 57 20320 20361
intro 20362
= 4179 1
+ 19998 1
+ 8198 5
= 20366 1
= 20366 13
refl 20365
law 20369
subst 20368 19998 0 20002 20370
subst 20367 2 1 7637 20371
mulS 1 0
law 20373
subst 20364 20365 1 20372 20374
gen 20375
mp 54 20363 20376
intro 20377
* 0 208
= 20379 0
imp 49 20380
all 20381
* 0 0
= 20383 0
ind 49
mul0 0
law 20386
mp 20384 20385 20387
* 0 6
= 20389 1
+ 48 0
+ 6111 0
= 20392 1
add0 48
law 20394
subst 20393 48 0 1862 20395
mulS 0 1
law 20397
subst 20390 20391 0 20396 20398
intro 20399
gen 20400
mp 20382 20388 20401
mp 50 20378 20402
intro 20403
= 128 25
imp 20405 5016
= 143 8
imp 20407 7708
all 20408
spec 40 17 1862
spec 20409 5 20410
spec 20406 1 20411
= 150 1
= 3905 1
spec 14 5 16293
subst 20414 13 8 20415 1862
subst 20413 42 8 20416 9135
mp 36 20412 20417
intro 20418
gen 20419
gen 20420
gen 20421
mp 47 20404 20422
intro 20423
+ 17 208
= 20425 19007
imp 20426 37
imp 38 20427
all 20428
= 4004 16297
imp 20430 119
ind 38
subst 19966 16297 1 16301 1862
subst 1175 4004 1 20433 19261
intro 20434
mp 20431 20432 20435
= 19294 9
inj 25 8
law 20438
= 3901 1
subst 20440 19007 9 19025 1862
= 1 3901
addS 17 1
law 20443
refl 20425
law 20445
subst 20442 20425 19294 20444 20446
subst 19296 20425 9 20441 20447
mp 20437 20439 20448
mp 36 1862 20449
intro 20450
intro 20451
gen 20452
mp 20429 20436 20453
gen 20454
gen 20455
mp 41 20424 20456
intro 20457
+ 127 18
= 20459 1
+ 9574 5
= 20461 1
+ 9542 1
+ 9659 1
= 20464 14500
spec 3941 17 3942
spec 20465 1 20466
= 20461 13
spec 9133 5 9134
refl 19
law 20470
subst 20468 18 9542 20469 20471
subst 20462 20463 31 20467 20472
= 1 20461
+ 9574 1
= 20475 14499
spec 4140 5 4141
spec 20476 1 20477
subst 20474 19 20 20478 20471
subst 20460 19 31 20473 20479
gen 20480
gen 20481
gen 20482
mp 35 20458 20483
intro 20484
+ 17 13
+ 150 17
= 1 20487
spec 4140 1 4141
spec 3940 5 20489
refl 26
law 20491
subst 20488 26 20486 20490 20492
= 20459 128
refl 20
law 20495
subst 20494 8 13 9564 20496
subst 20460 20486 26 20493 20497
subst 20462 20 26 20498 20478
gen 20499
gen 20500
gen 20501
mp 30 20485 20502
intro 20503
+ 18 208
+ 17 19007
= 20505 20506
imp 21 20507
all 20508
+ 8 0
+ 5 16297
= 20510 20511
ind 21
+ 18 0
= 20514 1
= 18 25
= 1 4004
refl 16297
law 20518
subst 20517 16297 1 16301 20519
refl 8
law 20521
subst 20516 1 16297 20520 20522
add0 8
law 20524
subst 20515 8 20511 20523 20525
mp 20512 20513 20526
+ 9574 6
= 20528 1
s 19
s 20461
= 20531 1
s 20
s 20459
= 20534 1
+ 17 9
+ 127 19020
= 20537 128
refl 20536
law 20539
subst 20538 9 19007 19028 20540
= 1 20537
addS 17 8
law 20543
subst 20542 20536 20533 20544 20540
subst 20535 20536 20506 20541 20545
= 20531 208
refl 20530
law 20548
subst 20547 19 20 1862 20549
subst 20532 20533 20506 20546 20550
addS 18 1
law 20552
subst 20529 20530 20506 20551 20553
intro 20554
gen 20555
mp 20509 20527 20556
gen 20557
gen 20558
mp 24 20504 20559
intro 20560
= 19007 16260
imp 14 20562
all 20563
= 16297 2
ind 14
= 1 9599
refl 2
law 20568
subst 20567 2 1 7637 20569
subst 19964 1 2 20570 16301
mp 20565 20566 20571
s 13
= 1 16263
spec 11 1 1862
spec 10 5 20575
subst 20574 16260 20573 20576 16313
= 19020 208
refl 9
law 20579
subst 20578 8 13 1862 20580
subst 19021 20573 16260 20577 20581
subst 19257 9 16260 20582 19025
intro 20583
gen 20584
mp 20564 20572 20585
gen 20586
mp 16 20561 20587
intro 20588
+ 6 208
s 19007
= 20590 20591
imp 10 20592
all 20593
+ 208 0
= 20595 16298
ind 10
+ 6 0
= 20598 1
subst 19198 1 16297 20520 19220
add0 208
law 20601
subst 20599 208 16298 20600 20602
mp 20596 20597 20603
+ 183 6
= 20605 1
s 7
s 16266
= 20608 1
s 9
s 19020
= 20611 208
refl 20610
law 20613
subst 20612 9 19007 19028 20614
= 20608 208
refl 20607
law 20617
subst 20616 7 9 1862 20618
subst 20609 20610 20591 20615 20619
addS 6 1
law 20621
subst 20606 20607 20591 20620 20622
intro 20623
gen 20624
mp 20594 20604 20625
gen 20626
mp 12 20589 20627
intro 20628
+ 0 208
= 20630 208
imp 3 20631
all 20632
+ 0 0
= 20634 0
ind 3
add0 0
law 20637
mp 20635 20636 20638
+ 0 6
= 20640 1
s 2
s 9599
= 20643 208
refl 20642
law 20645
subst 20644 2 1 1862 20646
addS 0 1
law 20648
subst 20641 20642 208 20647 20649
intro 20650
gen 20651
mp 20633 20639 20652
mp 4 20629 20653"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 13
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 13 result12
    (link Peanis.Theory.pa target part12.rest 7 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n0 + n5) = n3) → False)) → False) → (((n1 + n2) = n3) → ((((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n3) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → ((∃ n5 : Nat, ((n0 + n5) = n3)) → (((n1 + n2) = n3) → ((((∃ n5 : Nat, (((Nat.succ n3) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n3)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n3) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (∃ n5 : Nat, ((n0 * n5) = n4))))))))))))) :=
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
