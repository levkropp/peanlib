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
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
* 1 10
s 11
= 3 12
imp 13 6
all 14
imp 15 6
* 2 12
+ 17 0
= 4 18
imp 19 6
all 20
imp 21 6
imp 22 6
imp 16 23
imp 24 6
s 4
+ 26 2
v n6
= 27 28
imp 29 6
all 30
imp 31 6
s 10
+ 33 2
v n3
* 26 35
s 36
= 34 37
imp 38 6
all 39
imp 40 6
v n4
* 2 37
+ 43 10
= 42 44
imp 45 6
all 46
imp 47 6
imp 48 6
imp 41 49
imp 50 6
* 10 2
v n7
= 52 53
imp 54 6
all 55
imp 56 6
= 52 35
imp 58 6
all 59
imp 60 6
= 2 1
imp 61 62
imp 57 63
all 64
s 33
+ 66 2
s 26
* 68 35
s 69
= 67 70
imp 71 6
all 72
imp 73 6
* 2 70
+ 75 33
= 42 76
imp 77 6
all 78
imp 79 6
imp 80 6
imp 74 81
imp 82 6
imp 65 83
imp 65 6
= 34 70
imp 86 6
all 87
imp 88 6
+ 75 10
= 42 90
imp 91 6
all 92
imp 93 6
imp 94 6
imp 89 95
imp 96 6
imp 85 97
imp 98 6
imp 84 99
imp 100 6
imp 51 101
imp 32 102
all 103
all 104
s 35
+ 106 2
s 42
* 108 10
s 109
= 107 110
imp 111 6
all 112
imp 113 6
* 2 110
+ 115 35
= 4 116
imp 117 6
all 118
imp 119 6
imp 120 6
imp 114 121
imp 122 6
imp 123 6
imp 105 124
imp 125 6
imp 126 6
imp 25 127
imp 128 6
imp 129 6
all 130
imp 131 6
imp 132 6
all 133
imp 134 6
s 2
= 136 10
s 1
+ 138 2
= 139 4
imp 140 6
all 141
imp 142 6
imp 62 6
= 2 4
imp 144 145
imp 61 146
all 147
imp 148 6
imp 143 149
imp 150 6
imp 137 151
imp 135 152
imp 9 153
all 154
all 155"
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
= 7 17
imp 231 89
all 232
imp 233 89
imp 215 234
all 235
all 236
s 142
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 127
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 219
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 127
= 184 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 142
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 142
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 119
imp 274 287
all 288
all 289
all 290
all 291
* 183 127
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 142 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 142
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 142
s 322
= 184 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 119
imp 336 349
all 350
all 351
all 352
all 353
all 354
+ 51 1
* 51 5
s 357
= 356 358
imp 359 89
all 360
imp 361 89
* 1 358
+ 363 0
= 17 364
imp 365 89
all 366
imp 367 89
imp 368 89
imp 362 369
imp 370 89
= 184 0
imp 372 89
all 373
imp 374 89
v n7
= 59 376
imp 377 89
all 378
imp 379 89
= 59 127
imp 381 89
all 382
imp 383 89
= 1 51
imp 384 385
imp 380 386
all 387
s 6
+ 389 1
s 183
* 391 127
s 392
= 390 393
imp 394 89
all 395
imp 396 89
* 1 393
+ 398 6
= 142 399
imp 400 89
all 401
imp 402 89
imp 403 89
imp 397 404
imp 405 89
imp 388 406
imp 388 89
= 7 393
imp 409 89
all 410
imp 411 89
+ 398 5
= 142 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 412 418
imp 419 89
imp 408 420
imp 421 89
imp 407 422
imp 423 89
imp 307 424
imp 375 425
all 426
all 427
+ 261 1
= 429 358
imp 430 89
all 431
imp 432 89
+ 363 127
= 17 434
imp 435 89
all 436
imp 437 89
imp 438 89
imp 433 439
imp 440 89
imp 441 89
imp 428 442
imp 443 89
imp 444 89
imp 371 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 453 206
all 454
all 455
= 356 6
imp 457 89
all 458
imp 459 89
all 460
= 279 17
imp 462 89
all 463
imp 464 89
imp 465 89
imp 278 466
imp 467 89
imp 468 89
all 469
imp 470 89
all 471
all 472
imp 316 307
all 474
all 475
all 476
all 477
imp 307 89
all 479
imp 480 89
all 481
all 482
all 483
v n6
s 485
= 184 486
imp 487 89
all 488
imp 489 89
v n8
= 59 491
imp 492 89
all 493
imp 494 89
imp 495 386
all 496
imp 497 406
imp 497 89
imp 499 420
imp 500 89
imp 498 501
imp 502 89
imp 307 503
imp 490 504
all 505
all 506
s 238
* 508 5
s 509
= 429 510
imp 511 89
all 512
imp 513 89
* 1 510
+ 515 127
= 17 516
imp 517 89
all 518
imp 519 89
imp 520 89
imp 514 521
imp 522 89
imp 523 89
imp 507 524
imp 525 89
imp 526 89
imp 371 527
imp 528 89
imp 529 89
all 530
imp 531 89
imp 532 89
all 533
imp 534 89
= 184 376
imp 536 89
all 537
imp 538 89
v n9
= 59 540
imp 541 89
all 542
imp 543 89
imp 544 386
all 545
imp 546 406
imp 546 89
imp 548 420
imp 549 89
imp 547 550
imp 551 89
imp 307 552
imp 539 553
all 554
all 555
* 241 5
s 557
= 429 558
imp 559 89
all 560
imp 561 89
* 1 558
+ 563 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 562 569
imp 570 89
imp 571 89
imp 556 572
imp 573 89
imp 574 89
imp 371 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
= 59 240
imp 584 89
all 585
imp 586 89
= 59 142
imp 588 89
all 589
imp 590 89
imp 591 385
imp 587 592
all 593
imp 594 209
imp 594 89
imp 596 119
imp 597 89
imp 595 598
imp 599 89
imp 600 89
imp 583 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 535 606
all 607
all 608
all 609
= 239 558
imp 611 89
all 612
imp 613 89
+ 563 142
= 17 615
imp 616 89
all 617
imp 618 89
imp 619 89
imp 614 620
imp 621 89
imp 622 89
imp 556 623
imp 624 89
imp 625 89
imp 371 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 583 119
imp 634 635
all 636
all 637
all 638
all 639
= 59 485
imp 641 89
all 642
imp 643 89
imp 644 386
all 645
imp 646 406
imp 646 89
imp 648 420
imp 649 89
imp 647 650
imp 651 89
imp 307 652
imp 375 653
all 654
all 655
imp 371 89
imp 656 657
imp 658 89
imp 659 89
imp 371 660
imp 661 89
imp 662 89
all 663
imp 664 89
imp 665 89
all 666
imp 667 89
all 668
= 356 17
imp 670 89
all 671
imp 672 89
= 356 5
imp 674 89
all 675
imp 676 89
= 356 69
imp 678 89
all 679
imp 680 89
imp 677 681
imp 673 682
all 683
all 684
* 127 1
= 686 17
imp 687 89
all 688
imp 689 89
= 686 69
imp 691 89
all 692
imp 693 89
imp 690 694
all 695
all 696
all 697
imp 188 123
all 699
all 700
= 25 69
imp 702 89
all 703
imp 704 89
imp 677 705
all 706
all 707
= 8 127
imp 709 89
all 710
imp 711 89
= 59 17
imp 713 89
all 714
imp 715 89
imp 712 716
imp 677 717
all 718
imp 136 89
imp 719 720
imp 721 89
imp 722 89
imp 677 723
imp 724 89
imp 725 89
all 726
imp 727 89
all 728
all 729
imp 677 212
all 731
* 5 5
* 5 733
s 734
= 58 735
imp 736 89
all 737
imp 738 89
imp 677 739
all 740
* 127 17
* 742 59
* 163 70
= 743 744
all 745
all 746
all 747
all 748
= 356 142
imp 750 89
all 751
imp 752 89
= 8 142
imp 754 89
all 755
imp 756 89
imp 757 587
imp 677 758
all 759
= 25 127
imp 761 89
all 762
imp 763 89
* 183 240
s 765
* 766 5
* 261 240
s 768
* 769 1
s 770
= 767 771
imp 772 89
all 773
imp 774 89
imp 775 89
all 776
imp 777 89
imp 234 778
imp 764 779
imp 760 780
imp 753 781
all 782
all 783
all 784
all 785
s 70
* 5 787
+ 788 1
* 17 789
s 790
s 69
* 792 787
= 791 793
all 794
all 795
all 796
imp 219 384
imp 677 798
all 799
= 7 127
imp 801 89
all 802
imp 803 89
* 6 142
s 805
* 806 1
* 323 17
s 808
= 807 809
imp 810 89
all 811
imp 812 89
imp 804 813
all 814
imp 815 89
all 816
imp 817 89
imp 800 818
imp 673 819
all 820
all 821
s 266
+ 742 5
* 823 824
+ 17 825
* 1 824
+ 827 17
* 828 261
+ 829 5
= 826 830
all 831
all 832
all 833
all 834
* 323 1
= 836 5
imp 837 89
all 838
imp 839 89
+ 240 5
= 841 329
imp 842 89
all 843
imp 844 89
imp 845 89
imp 327 846
imp 847 89
imp 840 848
imp 336 849
all 850
all 851
all 852
all 853
all 854
= 356 127
imp 856 89
all 857
imp 858 89
imp 712 591
imp 677 860
all 861
= 5 329
imp 863 89
all 864
imp 865 89
imp 866 89
imp 327 867
imp 868 89
= 184 240
imp 870 89
all 871
imp 872 89
* 183 485
s 874
= 7 875
imp 876 89
all 877
imp 878 89
* 1 875
+ 880 5
= 376 881
imp 882 89
all 883
imp 884 89
imp 885 89
imp 879 886
imp 887 89
= 127 881
imp 889 89
all 890
imp 891 89
imp 892 89
imp 879 893
imp 894 89
imp 888 895
imp 873 896
all 897
all 898
imp 899 89
imp 869 900
imp 901 89
imp 902 89
all 903
imp 904 89
imp 712 905
imp 862 906
imp 859 907
all 908
all 909
all 910
all 911
imp 307 757
all 913
all 914
all 915
all 916
= 143 5
imp 918 89
all 919
imp 920 89
* 183 142
s 922
= 7 923
imp 924 89
all 925
imp 926 89
* 1 923
+ 928 5
= 127 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
imp 888 936
imp 873 937
all 938
all 939
imp 940 89
all 941
imp 942 89
imp 921 943
imp 719 944
imp 677 945
all 946
all 947
all 948
all 949
s 246
= 429 951
imp 952 89
all 953
imp 954 89
* 1 951
+ 956 127
= 17 957
imp 958 89
all 959
imp 960 89
imp 961 89
imp 955 962
imp 963 89
= 184 485
imp 965 89
all 966
imp 967 89
* 183 376
s 969
= 7 970
imp 971 89
all 972
imp 973 89
* 1 970
+ 975 5
= 491 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 974 981
imp 982 89
imp 983 307
imp 968 984
all 985
all 986
imp 987 89
imp 964 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 993 89
all 994
imp 995 89
all 996
all 997
all 998
all 999
* 183 491
s 1001
= 7 1002
imp 1003 89
all 1004
imp 1005 89
* 1 1002
+ 1007 5
= 540 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 1006 1013
imp 1014 89
imp 1015 888
imp 873 1016
all 1017
all 1018
= 184 127
imp 1020 89
all 1021
imp 1022 89
= 240 929
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 927 1028
imp 1029 89
imp 1030 888
imp 1023 1031
imp 1019 1032
all 1033
all 1034
all 1035
all 1036
all 1037
all 1038
all 1039
imp 968 504
all 1041
all 1042
imp 964 89
imp 1043 1044
imp 1045 89
imp 1046 89
imp 371 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 591 386
all 1056
imp 1057 89
imp 1058 535
imp 1055 1059
all 1060
all 1061
all 1062
s 261
+ 1064 1
= 1065 510
imp 1066 89
all 1067
imp 1068 89
+ 515 261
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 1077 89
imp 507 1078
imp 1079 89
imp 1080 89
imp 371 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1057 1089
imp 1055 1090
all 1091
all 1092
all 1093
imp 1055 89
all 1095
imp 1096 89
all 1097
all 1098
s 376
= 184 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 553
all 1105
all 1106
s 241
* 1108 5
s 1109
= 429 1110
imp 1111 89
all 1112
imp 1113 89
* 1 1110
+ 1115 127
= 17 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1114 1121
imp 1122 89
imp 1123 89
imp 1107 1124
imp 1125 89
imp 1126 89
imp 371 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
= 1 6
imp 594 1136
= 1 5
imp 596 1138
imp 1139 89
imp 1137 1140
imp 1141 89
imp 1135 1142
imp 634 1143
all 1144
all 1145
all 1146
all 1147
+ 491 485
= 184 1149
imp 1150 89
all 1151
imp 1152 89
v n10
= 59 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 386
all 1159
imp 1160 406
imp 1160 89
imp 1162 420
imp 1163 89
imp 1161 1164
imp 1165 89
imp 307 1166
imp 1153 1167
all 1168
all 1169
+ 485 142
s 1171
* 1172 5
s 1173
= 429 1174
imp 1175 89
all 1176
imp 1177 89
* 1 1174
+ 1179 127
= 17 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1178 1185
imp 1186 89
imp 1187 89
imp 1170 1188
imp 1189 89
imp 1190 89
imp 371 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
+ 127 17
= 8 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
imp 136 1205
imp 1206 89
imp 1199 1207
all 1208
all 1209
imp 1055 1210
all 1211
all 1212
all 1213
= 184 491
imp 1215 89
all 1216
imp 1217 89
imp 1218 1167
all 1219
all 1220
* 486 5
s 1222
= 239 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 142
= 17 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
imp 1236 89
imp 1221 1237
imp 1238 89
imp 1239 89
imp 371 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 539 1167
all 1249
all 1250
imp 1251 572
imp 1252 89
imp 1253 89
imp 371 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 123
imp 1248 1263
imp 147 1264
all 1265
all 1266
all 1267
all 1268
all 1269
= 70 5
imp 1271 89
all 1272
imp 1273 89
imp 207 123
imp 1274 1275
all 1276
all 1277
= 48 5
imp 1279 89
all 1280
imp 1281 89
imp 1282 206
all 1283
imp 716 119
imp 1274 1285
all 1286
all 1287
= 59 51
imp 1289 89
all 1290
imp 1291 89
imp 1292 385
all 1293
imp 716 1293
all 1295
imp 89 89
imp 1296 1297
imp 1297 1296
imp 1299 89
imp 1298 1300
imp 1301 89
all 1302
imp 716 385
imp 1292 1304
all 1305
imp 1306 1297
imp 1297 1306
imp 1308 89
imp 1307 1309
imp 1310 89
all 1311
= 184 51
imp 1313 89
all 1314
imp 1315 89
imp 1292 386
all 1317
imp 1318 406
imp 1318 89
imp 1320 420
imp 1321 89
imp 1319 1322
imp 1323 89
imp 307 1324
imp 1316 1325
all 1326
all 1327
s 51
* 1329 5
s 1330
= 429 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 127
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
imp 1344 89
imp 1328 1345
imp 1346 89
imp 1347 89
imp 371 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 385
all 1357
imp 968 425
all 1359
all 1360
imp 1361 1044
imp 1362 89
imp 1363 89
imp 371 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 677
imp 673 1373
all 1374
all 1375
+ 1329 1
= 1377 5
imp 1378 89
all 1379
imp 1380 89
imp 385 89
imp 1382 1138
imp 716 1383
all 1384
imp 1385 89
imp 1381 1386
imp 1387 89
imp 1388 89
imp 1138 89
imp 1390 89
imp 1382 1391
imp 1392 89
imp 1393 89
imp 716 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1389 1399
imp 1381 1400
all 1401
= 5 0
imp 1403 89
imp 207 1404
imp 1274 1405
all 1406
all 1407
imp 234 89
imp 1381 1409
imp 1410 89
imp 1411 89
imp 716 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1389 1417
imp 1381 1418
all 1419
= 686 5
imp 1421 89
all 1422
imp 1423 89
imp 1274 1424
imp 690 1425
all 1426
all 1427
all 1428
imp 384 1304
all 1430
imp 591 1304
all 1432
imp 1431 1433
imp 690 1434
all 1435
all 1436
all 1437
* 540 491
= 59 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 386
all 1444
imp 1445 406
imp 1445 89
imp 1447 420
imp 1448 89
imp 1446 1449
imp 1450 89
imp 307 1451
imp 968 1452
all 1453
all 1454
imp 1455 1044
imp 1456 89
imp 1457 89
imp 371 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 583 123
all 1467
imp 1466 1468
all 1469
all 1470
all 1471
all 1472
= 686 18
imp 1474 89
all 1475
imp 1476 89
imp 1424 1477
imp 690 1478
all 1479
all 1480
all 1481
= 8 0
imp 1483 89
all 1484
imp 1485 89
imp 1486 206
all 1487
imp 1477 1424
imp 690 1489
all 1490
all 1491
all 1492
= 59 1200
imp 1494 89
all 1495
imp 1496 89
imp 1497 385
imp 384 1498
all 1499
imp 1500 1431
imp 1431 1500
imp 1502 89
imp 1501 1503
imp 1504 89
all 1505
all 1506
imp 968 553
all 1508
all 1509
imp 1510 1044
imp 1511 89
imp 1512 89
imp 371 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1153 553
all 1522
all 1523
+ 240 127
s 1525
+ 1526 1
= 1527 1174
imp 1528 89
all 1529
imp 1530 89
+ 1179 1525
= 17 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1531 1537
imp 1538 89
imp 1539 89
imp 1524 1540
imp 1541 89
imp 1542 89
imp 371 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1521 1551
all 1552
all 1553
imp 1372 1554
all 1555
all 1556
* 240 376
= 184 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 504
all 1563
all 1564
* 127 142
s 1566
+ 1567 1
* 127 240
s 1569
* 1570 5
s 1571
= 1568 1572
imp 1573 89
all 1574
imp 1575 89
* 1 1572
+ 1577 1566
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1576 1583
imp 1584 89
imp 1585 89
imp 1565 1586
imp 1587 89
imp 1588 89
imp 371 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
all 1597
imp 1372 1598
all 1599
all 1600
imp 539 504
all 1602
all 1603
imp 1604 623
imp 1605 89
imp 1606 89
imp 371 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
* 491 376
= 184 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 1452
all 1621
all 1622
* 485 240
s 1624
* 1625 5
s 1626
= 429 1627
imp 1628 89
all 1629
imp 1630 89
* 1 1627
+ 1632 127
= 17 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1631 1638
imp 1639 89
imp 1640 89
imp 1623 1641
imp 1642 89
imp 1643 89
imp 371 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 8 161
imp 1653 89
all 1654
imp 1655 89
imp 1652 1656
imp 1615 1657
all 1658
all 1659
all 1660
all 1661
imp 1372 234
all 1663
imp 1381 1664
all 1665
= 1377 17
imp 1667 89
all 1668
imp 1669 89
imp 804 89
imp 1381 1671
imp 1672 89
imp 1673 89
imp 384 1674
imp 1675 89
imp 1676 89
all 1677
= 1 17
imp 1382 1679
imp 384 1680
all 1681
imp 1682 89
imp 1670 1683
imp 1684 89
imp 1685 89
hyp
spec 1419 5 1687
mp 1670 1688 1687
mp 1686 1689 1687
imp 1372 89
all 1691
spec 1098 1 1687
spec 1097 1 1693
+ 508 1
= 1695 238
imp 1696 89
all 1697
imp 1698 89
spec 196 261 1687
+ 240 1
= 1701 238
imp 1702 89
all 1703
imp 1704 89
= 1695 240
imp 1706 89
all 1707
imp 1708 89
+ 1108 1
= 1710 485
imp 1711 89
all 1712
imp 1713 89
+ 485 1
= 1715 5
imp 1716 89
all 1717
imp 1718 89
= 1710 5
imp 1720 89
all 1721
imp 1722 89
imp 1719 1723
imp 1714 1724
s 486
+ 1726 1
= 1727 17
imp 1728 89
all 1729
imp 1730 89
= 1727 5
imp 1732 89
all 1733
imp 1734 89
imp 123 1735
imp 1731 1736
all 1737
spec 140 1064 1687
spec 1738 142 1739
spec 1725 261 1740
* 127 6
+ 1742 1
= 1743 240
imp 1744 89
all 1745
imp 1746 89
= 1695 1742
imp 1748 89
all 1749
imp 1750 89
* 142 183
= 1710 1752
imp 1753 89
all 1754
imp 1755 89
+ 1752 1
= 1757 5
imp 1758 89
all 1759
imp 1760 89
imp 1761 1723
imp 1756 1762
* 17 208
spec 1738 1764 1739
spec 1763 142 1765
+ 142 1329
+ 1767 1
= 1768 1742
imp 1769 89
all 1770
imp 1771 89
= 1695 1767
imp 1773 89
all 1774
imp 1775 89
+ 240 1329
= 1710 1777
imp 1778 89
all 1779
imp 1780 89
+ 1777 1
= 1782 5
imp 1783 89
all 1784
imp 1785 89
imp 1786 1723
imp 1781 1787
+ 127 1329
spec 1738 1789 1739
spec 1788 1764 1790
= 1064 1789
= 508 1
imp 1793 1723
spec 125 1064 1687
spec 1794 1789 1795
+ 51 127
+ 51 1797
= 1 1767
= 1767 1
+ 51 51
+ 127 1801
+ 142 1801
= 1803 1
+ 127 51
+ 51 1805
+ 142 51
+ 51 1807
= 1808 356
+ 1 142
= 143 1810
spec 15 127 1687
spec 1811 51 1812
refl 1806
law 1814
subst 1809 1805 1797 1813 1815
+ 142 356
+ 51 143
= 1817 1818
+ 240 8
+ 5 1701
= 1820 1821
all 1822
spec 34 127 1687
spec 1823 51 1824
spec 1819 51 1825
subst 1804 1806 1798 1816 1826
= 1767 143
= 1 1801
= 1801 1
+ 51 0
s 1831
= 1832 208
add0 51
law 1834
refl 1832
law 1836
subst 1833 1831 51 1835 1837
addS 51 0
law 1839
subst 1830 1832 1329 1838 1840
refl 1801
law 1842
subst 1829 1801 1329 1841 1843
refl 1789
law 1845
subst 1828 1329 1801 1844 1846
subst 1800 1802 1798 1827 1847
subst 1799 1789 1798 1848 1846
+ 1797 51
+ 51 142
+ 1851 51
= 1852 1
+ 1851 1
= 1854 1818
+ 51 5
+ 1856 1
+ 51 8
= 1857 1858
all 1859
spec 23 51 1687
spec 1860 127 1861
spec 1855 51 1862
subst 1853 1806 1798 1816 1863
s 1797
= 1 1852
+ 1797 0
s 1867
+ 1851 0
s 1869
= 1870 208
add0 1797
law 1872
refl 1868
law 1874
subst 1871 1867 1797 1873 1875
addS 1797 0
law 1877
subst 1853 1868 1865 1876 1878
refl 1850
law 1880
subst 1866 1850 1865 1879 1881
= 508 208
= 238 1
= 1 1807
= 1807 1
+ 127 0
s 1887
+ 142 0
s 1889
= 1890 208
add0 127
law 1892
refl 1888
law 1894
subst 1891 1887 127 1893 1895
addS 127 0
law 1897
subst 1886 1888 261 1896 1898
refl 1805
law 1900
subst 1885 1805 261 1899 1901
subst 1884 1805 1797 1813 1902
refl 1064
law 1904
subst 1883 261 1797 1903 1905
subst 1793 1865 1850 1882 1906
subst 1793 1850 1798 1864 1907
subst 1793 1798 1789 1849 1908
mp 1792 1796 1909
mp 1776 1791 1910
+ 163 127
+ 1912 1
= 1913 1742
imp 1914 89
all 1915
imp 1916 89
= 1768 1912
imp 1918 89
all 1919
imp 1920 89
+ 161 142
= 1782 1922
imp 1923 89
all 1924
imp 1925 89
+ 1922 1
= 1927 5
imp 1928 89
all 1929
imp 1930 89
imp 1931 1786
imp 1926 1932
+ 485 1329
+ 1934 1
= 1935 17
imp 1936 89
all 1937
imp 1938 89
= 1935 5
imp 1940 89
all 1941
imp 1942 89
imp 123 1943
imp 1939 1944
all 1945
+ 70 17
spec 140 1789 1687
spec 1946 1947 1948
spec 1933 1764 1949
= 1377 127
imp 1951 89
all 1952
imp 1953 89
= 143 163
imp 1955 89
all 1956
imp 1957 89
= 1701 161
imp 1959 89
all 1960
imp 1961 89
+ 161 5
= 1782 1963
imp 1964 89
all 1965
imp 1966 89
imp 1381 1967
imp 1962 1968
* 240 127
= 1715 1970
imp 1971 89
all 1972
imp 1973 89
+ 485 17
+ 1975 1
+ 1970 5
= 1976 1977
imp 1978 89
all 1979
imp 1980 89
imp 123 1981
imp 1974 1982
all 1983
+ 376 1
= 1985 127
imp 1986 89
all 1987
imp 1988 89
+ 376 17
+ 1990 1
= 1991 150
imp 1992 89
all 1993
imp 1994 89
imp 123 1995
imp 1989 1996
all 1997
all 1998
spec 159 127 1687
spec 1999 70 2000
spec 1984 1329 2001
spec 1969 17 2002
* 376 485
= 184 2004
imp 2005 89
all 2006
imp 2007 89
= 59 1616
imp 2009 89
all 2010
imp 2011 89
imp 2012 386
all 2013
imp 2014 406
imp 2014 89
imp 2016 420
imp 2017 89
imp 2015 2018
imp 2019 89
imp 307 2020
imp 2008 2021
all 2022
all 2023
+ 486 1
* 240 142
s 2026
* 2027 5
s 2028
= 2025 2029
imp 2030 89
all 2031
imp 2032 89
* 1 2029
+ 2034 485
= 17 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2033 2040
imp 2041 89
imp 2042 89
imp 2024 2043
imp 2044 89
imp 2045 89
imp 371 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 1218 553
all 2055
all 2056
imp 2057 1237
imp 2058 89
imp 2059 89
imp 371 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
= 184 1439
imp 2069 89
all 2070
imp 2071 89
* 1154 540
= 59 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 386
all 2078
imp 2079 406
imp 2079 89
imp 2081 420
imp 2082 89
imp 2080 2083
imp 2084 89
imp 307 2085
imp 2072 2086
all 2087
all 2088
s 2004
* 2090 5
s 2091
= 429 2092
imp 2093 89
all 2094
imp 2095 89
* 1 2092
+ 2097 127
= 17 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2096 2103
imp 2104 89
imp 2105 89
imp 2089 2106
imp 2107 89
imp 2108 89
imp 371 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
* 240 17
= 8 2118
imp 2119 89
all 2120
imp 2121 89
imp 2117 2122
imp 2068 2123
all 2124
* 1154 376
= 184 2126
imp 2127 89
all 2128
imp 2129 89
v n11
* 2131 491
= 59 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 386
all 2137
imp 2138 406
imp 2138 89
imp 2140 420
imp 2141 89
imp 2139 2142
imp 2143 89
imp 307 2144
imp 2130 2145
all 2146
all 2147
* 491 240
s 2149
* 2150 5
s 2151
= 429 2152
imp 2153 89
all 2154
imp 2155 89
* 1 2152
+ 2157 127
= 17 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2156 2163
imp 2164 89
imp 2165 89
imp 2148 2166
imp 2167 89
imp 2168 89
imp 371 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
* 485 17
= 8 2178
imp 2179 89
all 2180
imp 2181 89
imp 2177 2182
imp 1615 2183
all 2184
all 2185
spec 1661 17 1687
spec 2186 5 2187
spec 2125 1 2188
spec 1658 127 2189
mp 1372 2190 1687
imp 873 653
all 2192
all 2193
+ 1100 1
* 261 5
s 2196
= 2195 2197
imp 2198 89
all 2199
imp 2200 89
* 1 2197
+ 2202 376
= 17 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 2201 2208
imp 2209 89
imp 2210 89
imp 2194 2211
imp 2212 89
imp 2213 89
imp 371 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
= 1 742
refl 69
law 2224
subst 2223 69 142 1687 2225
subst 2222 142 69 2226 1687
mp 2054 2191 2227
mp 1958 2003 2228
mp 1954 2229 1687
mp 1921 1950 2230
= 1947 1764
= 1912 1
imp 2233 1931
spec 125 1947 1687
spec 2234 1764 2235
* 1 17
+ 2237 17
= 1 1742
= 1742 1
* 17 356
* 127 1856
= 2242 1
+ 17 2237
+ 1 127
= 128 2245
spec 15 17 1687
spec 2246 2237 2247
* 17 51
+ 2249 70
* 127 51
+ 2251 163
= 2252 1
+ 17 70
+ 127 163
= 2255 128
* 1 127
= 686 2257
spec 66 17 1687
spec 2258 1 2259
refl 2254
law 2261
subst 2256 70 2237 2260 2262
+ 1 163
= 2252 2264
spec 53 17 1687
refl 2250
law 2267
subst 2265 2249 17 2266 2268
subst 2253 2254 2244 2263 2269
* 127 356
+ 2251 686
= 2271 2272
* 142 8
* 142 5
* 142 1
+ 2275 2276
= 2274 2277
all 2278
spec 74 17 1687
spec 2279 51 2280
spec 2273 1 2281
subst 2243 2250 2244 2270 2282
subst 2243 2244 2238 2248 2283
= 1742 686
= 6 1
+ 1 51
spec 15 1 1687
spec 14 51 2288
+ 5 51
= 1 2290
= 2290 1
+ 1 0
s 2293
+ 5 0
s 2295
= 2296 208
add0 1
law 2298
refl 2294
law 2300
subst 2297 2293 1 2299 2301
addS 1 0
law 2303
subst 2292 2294 208 2302 2304
refl 2287
law 2306
subst 2291 2287 208 2305 2307
subst 2286 2287 356 2289 2308
refl 1764
law 2310
subst 2285 208 356 2309 2311
subst 2240 2241 2238 2284 2312
subst 2239 1764 2238 2313 2311
= 1912 2245
refl 1947
law 2316
subst 2315 70 2237 2260 2317
subst 2233 2238 1764 2314 2318
mp 2232 2236 2319
mp 1917 2231 2320
mp 1772 1911 2321
mp 1751 1766 2322
= 1743 1742
imp 2324 89
all 2325
imp 2326 89
= 1757 1752
imp 2328 89
all 2329
imp 2330 89
imp 1761 1761
imp 2331 2332
* 240 261
+ 2334 1
= 2335 17
imp 2336 89
all 2337
imp 2338 89
= 2335 5
imp 2340 89
all 2341
imp 2342 89
imp 123 2343
imp 2339 2344
all 2345
spec 140 1764 1687
spec 2346 1764 2347
spec 2333 142 2348
= 1764 1764
imp 2240 1761
spec 125 1764 1687
spec 2351 1764 2352
mp 2350 2353 2311
mp 2327 2349 2354
+ 742 1
= 2356 240
imp 2357 89
all 2358
imp 2359 89
= 1743 742
imp 2361 89
all 2362
imp 2363 89
* 142 127
= 1757 2365
imp 2366 89
all 2367
imp 2368 89
+ 2365 1
= 2370 5
imp 2371 89
all 2372
imp 2373 89
imp 2374 1761
imp 2369 2375
spec 2346 69 2347
spec 2376 142 2377
= 128 127
imp 2379 89
all 2380
imp 2381 89
= 143 142
imp 2383 89
all 2384
imp 2385 89
= 1757 2275
imp 2387 89
all 2388
imp 2389 89
imp 201 2390
imp 2386 2391
= 1701 240
imp 2393 89
all 2394
imp 2395 89
+ 2118 1
* 240 5
= 2397 2398
imp 2399 89
all 2400
imp 2401 89
imp 123 2402
imp 2396 2403
all 2404
= 1715 127
imp 2406 89
all 2407
imp 2408 89
+ 2178 1
= 2410 163
imp 2411 89
all 2412
imp 2413 89
imp 123 2414
imp 2409 2415
all 2416
all 2417
spec 172 17 1687
spec 2418 17 2419
spec 2405 208 2420
spec 2392 5 2421
spec 107 17 1687
mp 2382 2422 2423
imp 1604 572
imp 2425 89
imp 2426 89
imp 371 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 804
spec 1665 5 1687
= 51 5
imp 2438 89
= 51 1
imp 2440 89
imp 2441 1381
imp 677 2442
spec 225 51 1687
spec 2443 5 2444
= 0 5
imp 2446 89
= 2 17
imp 2448 89
all 2449
imp 2450 89
= 0 1
imp 2452 89
imp 2453 677
imp 112 2454
spec 225 0 1687
spec 2455 5 2456
spec 112 5 1687
mp 2451 2457 2458
= 142 0
imp 2460 89
= 70 240
imp 2462 89
all 2463
imp 2464 89
= 17 0
imp 2466 89
imp 207 2467
imp 1424 2468
spec 1407 5 1687
spec 2469 142 2470
* 5 17
= 2472 142
spec 2463 17 1687
* 17 127
= 2475 1
spec 2258 5 2259
subst 2223 69 2472 2477 2225
subst 2476 69 142 1687 2478
mp 2473 2474 2479
intro 2480
mp 2465 2471 2481
= 0 142
= 356 240
imp 2484 89
all 2485
imp 2486 89
imp 677 2453
spec 204 0 1687
spec 2488 142 2489
= 1377 240
imp 2491 89
all 2492
imp 2493 89
= 356 1329
imp 2495 89
all 2496
imp 2497 89
imp 1381 677
imp 2498 2499
imp 123 677
imp 673 2501
all 2502
spec 140 51 1687
spec 2503 1329 2504
spec 2500 142 2505
spec 117 51 1687
mp 2498 2506 2507
mp 2494 2508 1687
mp 2487 2490 2509
= 1 240
refl 142
law 2512
subst 2511 142 0 1687 2513
mp 2483 2510 2514
intro 2515
mp 2461 2482 2516
refl 0
law 2518
subst 206 0 5 1687 2519
mp 1403 2517 2520
intro 2521
mp 2447 2459 2522
mp 673 2445 2523
= 5 51
= 17 142
= 429 240
imp 2527 89
all 2528
imp 2529 89
= 239 5
imp 2531 89
all 2532
imp 2533 89
= 127 1
imp 2535 89
imp 2534 2536
spec 204 17 1687
spec 2537 142 2538
mp 2530 2539 1687
= 686 127
refl 5
law 2542
subst 1679 5 51 1687 2543
subst 2541 51 5 2544 2266
subst 2223 69 17 2545 2225
subst 2535 69 142 1687 2546
mp 2526 2540 2547
intro 2548
refl 51
law 2550
subst 385 51 5 1687 2551
mp 2525 2549 2552
intro 2553
mp 2439 2524 2554
mp 1670 2437 2555
spec 2436 1 2556
mp 1372 2557 1687
mp 234 2424 2558
mp 2364 2378 2559
= 69 142
= 742 1
imp 2562 2374
spec 125 69 1687
spec 2563 142 2564
mp 2561 2565 1687
mp 2360 2560 2566
mp 1747 2355 2567
mp 1747 2323 2568
mp 1709 1741 2569
= 142 261
= 240 1
imp 2572 1719
spec 125 142 1687
spec 2573 261 2574
= 1 238
refl 261
law 2577
subst 2576 261 142 1687 2578
mp 2571 2575 2579
mp 1705 2570 2580
mp 1699 1700 2581
mp 89 1687 2582
intro 2583
gen 2584
mp 1692 1694 2585
intro 2586
dne 2587
mp 89 1687 2588
intro 2589
gen 2590
mp 383 1687 2591
intro 2592
dne 2593
intro 2594
mp 804 1687 1687
intro 2596
intro 2597
mp 1672 1687 2598
intro 2599
dne 2600
mp 804 2595 2601
intro 2602
mp 1381 1687 1687
intro 2604
intro 2605
mp 1672 1687 2606
intro 2607
dne 2608
mp 1381 2603 2609
intro 2610
mp 1673 1687 1687
intro 2612
intro 2613
mp 1675 1687 2614
intro 2615
dne 2616
mp 1673 2611 2617
intro 2618
mp 384 1687 1687
intro 2620
intro 2621
mp 1675 1687 2622
intro 2623
dne 2624
mp 384 2619 2625
intro 2626
mp 1676 2627 1687
mp 89 1687 2628
intro 2629
gen 2630
mp 1678 1690 2631
intro 2632
dne 2633
intro 2634
= 1377 6
imp 2636 89
all 2637
imp 2638 89
imp 677 2639
spec 190 51 1687
spec 2640 1 2641
imp 2435 677
imp 859 2643
spec 1375 5 1687
spec 2644 1 2645
mp 673 2646 1687
mp 1372 2647 1687
mp 677 2642 2648
subst 1381 208 5 1687 2649
mp 1670 2635 2650
intro 2651
dne 2652
intro 2653
intro 2654
intro 2655
gen 2656
gen 2657
intro 2658
spec 2500 5 2505
mp 2498 2660 2507
mp 1670 2661 1687
= 184 183
imp 2663 89
all 2664
imp 2665 89
= 429 261
imp 2667 89
all 2668
imp 2669 89
= 429 5
imp 2671 89
all 2672
imp 2673 89
imp 2674 2674
imp 2670 2675
= 239 17
imp 2677 89
all 2678
imp 2679 89
imp 123 2534
imp 2680 2681
all 2682
spec 140 6 1687
spec 2683 6 2684
spec 2676 17 2685
= 6 6
= 183 1
imp 2688 2674
spec 125 6 1687
spec 2689 6 2690
refl 6
law 2692
mp 2687 2691 2693
mp 2666 2686 2694
+ 0 5
s 2696
+ 2697 1
= 2698 127
imp 2699 89
all 2700
imp 2701 89
= 184 2697
imp 2703 89
all 2704
imp 2705 89
+ 0 17
s 2707
= 429 2708
imp 2709 89
all 2710
imp 2711 89
+ 2708 1
= 2713 5
imp 2714 89
all 2715
imp 2716 89
imp 2717 2674
imp 2712 2718
s 2
spec 2683 2720 2684
spec 2719 17 2721
= 25 2696
imp 2723 89
all 2724
imp 2725 89
= 429 6
imp 2727 89
all 2728
imp 2729 89
imp 136 2730
spec 190 5 1687
spec 2731 2 2732
imp 2726 89
imp 2451 2734
+ 51 240
= 184 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 504
all 2741
all 2742
* 1865 5
s 2744
= 239 2745
imp 2746 89
all 2747
imp 2748 89
* 1 2745
+ 2750 142
= 17 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2749 2756
imp 2757 89
imp 2758 89
imp 2743 2759
imp 2760 89
imp 2761 89
imp 371 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
+ 51 485
= 184 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 553
all 2776
all 2777
s 1851
* 2779 5
s 2780
= 429 2781
imp 2782 89
all 2783
imp 2784 89
* 1 2781
+ 2786 127
= 17 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2785 2792
imp 2793 89
imp 2794 89
imp 2778 2795
imp 2796 89
imp 2797 89
imp 371 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
= 8 2707
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 112 2811
imp 2812 89
imp 2806 2813
imp 2775 1167
all 2815
all 2816
imp 2817 2795
imp 2818 89
imp 2819 89
imp 371 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 2813
all 2829
imp 1316 504
all 2831
all 2832
= 356 1331
imp 2834 89
all 2835
imp 2836 89
+ 1336 0
= 17 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2837 2843
imp 2844 89
imp 2845 89
imp 2833 2846
imp 2847 89
imp 2848 89
imp 371 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 1316 553
all 2858
all 2859
imp 2860 1345
imp 2861 89
imp 2862 89
imp 371 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
= 59 2131
imp 2872 89
all 2873
imp 2874 89
imp 2875 386
all 2876
imp 2877 406
imp 2877 89
imp 2879 420
imp 2880 89
imp 2878 2881
imp 2882 89
imp 307 2883
imp 2775 2884
all 2885
all 2886
imp 2887 2795
imp 2888 89
imp 2889 89
imp 371 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 1207
all 2899
all 2900
imp 2871 2901
imp 968 1167
all 2903
all 2904
imp 2905 1044
imp 2906 89
imp 2907 89
imp 371 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
v n12
= 59 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 386
all 2922
imp 2923 406
imp 2923 89
imp 2925 420
imp 2926 89
imp 2924 2927
imp 2928 89
imp 307 2929
imp 1153 2930
all 2931
all 2932
imp 2933 1188
imp 2934 89
imp 2935 89
imp 371 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 1207
all 2945
all 2946
imp 2916 2947
all 2948
spec 1213 17 1687
spec 2949 51 2950
spec 2902 0 2951
imp 102 385
imp 591 2953
all 2954
imp 2955 89
imp 375 504
all 2957
all 2958
imp 2959 657
imp 2960 89
imp 2961 89
imp 371 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 375 553
all 2971
all 2972
imp 2973 442
imp 2974 89
imp 2975 89
imp 371 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 587 2953
all 2985
imp 2986 89
imp 2987 2871
imp 2984 2988
imp 490 1167
all 2990
all 2991
imp 2992 524
imp 2993 89
imp 2994 89
imp 371 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 648 3003
imp 2916 3004
all 3005
spec 1062 17 1687
spec 3006 0 3007
spec 2989 0 3008
spec 668 17 1687
mp 2970 3009 3010
= 17 51
= 51 17
imp 1381 2441
spec 204 51 1687
spec 3014 17 3015
mp 1954 3016 1687
= 1 127
refl 17
law 3019
subst 3018 17 51 1687 3020
mp 3013 3017 3021
intro 3022
= 686 0
imp 3024 89
all 3025
imp 3026 89
imp 2541 89
all 3028
imp 3029 89
spec 2954 17 1687
spec 92 17 1687
mp 3030 3031 3032
spec 102 17 1687
mp 3027 3033 3034
mp 3012 3023 3035
intro 3036
mp 2956 3011 3037
mp 2857 2952 3038
spec 2830 1 3039
spec 2814 5 3040
imp 873 553
all 3042
all 3043
+ 241 1
= 3045 2197
imp 3046 89
all 3047
imp 3048 89
+ 2202 240
= 17 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3049 3055
imp 3056 89
imp 3057 89
imp 3044 3058
imp 3059 89
imp 3060 89
imp 371 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
= 1 1856
refl 356
law 3071
subst 3070 356 17 1687 3072
subst 3069 17 356 3073 1687
mp 2770 3041 3074
mp 2726 1687 1687
intro 3076
intro 3077
mp 2735 3075 3078
intro 3079
dne 3080
mp 2726 2733 3081
mp 2706 2722 3082
= 2720 17
= 2697 1
imp 3085 2717
spec 125 2720 1687
spec 3086 17 3087
= 2697 208
spec 3 1 1687
refl 2720
law 3091
subst 3089 2 1 3090 3092
subst 3085 208 2287 2308 3093
subst 3085 2287 356 2289 3094
subst 3085 356 17 1687 3095
mp 3084 3088 3096
mp 2702 3083 3097
mp 1023 2695 3098
mp 1023 1687 3099
intro 3100
gen 3101
mp 672 2662 3102
intro 3103
dne 3104
intro 3105
gen 3106
intro 3107
gen 3108
mp 1666 2659 3109
intro 3110
imp 1620 504
all 3112
all 3113
* 485 142
s 3115
+ 3116 1
= 3117 1627
imp 3118 89
all 3119
imp 3120 89
+ 1632 3115
= 17 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
imp 3121 3127
imp 3128 89
imp 3129 89
imp 3114 3130
imp 3131 89
imp 3132 89
imp 371 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 2072 553
all 3142
all 3143
imp 3144 2106
imp 3145 89
imp 3146 89
imp 371 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 123
= 184 2073
imp 3157 89
all 3158
imp 3159 89
imp 3160 1167
all 3161
all 3162
s 1616
* 3164 5
s 3165
= 429 3166
imp 3167 89
all 3168
imp 3169 89
* 1 3166
+ 3171 127
= 17 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3170 3177
imp 3178 89
imp 3179 89
imp 3163 3180
imp 3181 89
imp 3182 89
imp 371 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 123
all 3192
imp 2117 3193
* 2131 1154
= 59 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 386
all 3200
imp 3201 406
imp 3201 89
imp 3203 420
imp 3204 89
imp 3202 3205
imp 3206 89
imp 307 3207
imp 968 3208
all 3209
all 3210
imp 3211 1044
imp 3212 89
imp 3213 89
imp 371 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 539 2884
all 3223
all 3224
imp 3225 572
imp 3226 89
imp 3227 89
imp 371 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 123
all 3237
imp 3222 3238
all 3239
* 2917 491
= 59 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 386
all 3246
imp 3247 406
imp 3247 89
imp 3249 420
imp 3250 89
imp 3248 3251
imp 3252 89
imp 307 3253
imp 968 3254
all 3255
all 3256
imp 3257 1044
imp 3258 89
imp 3259 89
imp 371 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 1468
all 3269
all 3270
spec 1472 127 1687
spec 3271 17 3272
spec 3240 742 3273
spec 3194 1 3274
mp 1652 3275 1687
spec 3156 163 3276
* 240 491
= 184 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 553
all 3283
all 3284
+ 1570 1
* 127 485
s 3287
* 3288 5
s 3289
= 3286 3290
imp 3291 89
all 3292
imp 3293 89
* 1 3290
+ 3295 1569
= 17 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3294 3301
imp 3302 89
imp 3303 89
imp 3285 3304
imp 3305 89
imp 3306 89
imp 371 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
= 429 1223
imp 3316 89
all 3317
imp 3318 89
+ 1228 127
= 17 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3319 3325
imp 3326 89
imp 3327 89
imp 2057 3328
imp 3329 89
imp 3330 89
imp 371 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
* 240 540
= 184 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 1167
all 3345
all 3346
* 127 376
s 3348
* 3349 5
s 3350
= 1568 3351
imp 3352 89
all 3353
imp 3354 89
* 1 3351
+ 3356 1566
= 17 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 3355 3362
imp 3363 89
imp 3364 89
imp 3347 3365
imp 3366 89
imp 3367 89
imp 371 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
all 3376
imp 3339 3377
spec 1600 17 1687
spec 3378 5 3379
mp 1615 3380 1687
spec 3315 127 3381
mp 3141 3277 3382
intro 3383
intro 3384
gen 3385
gen 3386
gen 3387
gen 3388
mp 1662 3111 3389
intro 3390
* 241 376
= 184 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 504
all 3397
all 3398
+ 323 1
* 769 5
s 3401
= 3400 3402
imp 3403 89
all 3404
imp 3405 89
* 1 3402
+ 3407 322
= 17 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
imp 3415 89
imp 3399 3416
imp 3417 89
imp 3418 89
imp 371 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 1597 3427
all 3428
* 0 485
= 184 3430
imp 3431 89
all 3432
imp 3433 89
imp 3434 425
all 3435
all 3436
* 0 127
s 3438
+ 3439 1
* 0 142
s 3441
* 3442 5
s 3443
= 3440 3444
imp 3445 89
all 3446
imp 3447 89
* 1 3444
+ 3449 3438
= 17 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3448 3455
imp 3456 89
imp 3457 89
imp 3437 3458
imp 3459 89
imp 3460 89
imp 371 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
ind 1597
imp 873 504
all 3471
all 3472
+ 3442 1
= 3474 2197
imp 3475 89
all 3476
imp 3477 89
+ 2202 3441
= 17 3479
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 3478 3484
imp 3485 89
imp 3486 89
imp 3473 3487
imp 3488 89
imp 3489 89
imp 371 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
* 0 5
* 0 17
= 1 3500
spec 49 5 1687
refl 3499
law 3503
subst 3501 3499 0 3502 3504
imp 2959 442
imp 3506 89
imp 3507 89
imp 371 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
= 1 3499
spec 49 1 1687
refl 48
law 3519
subst 3517 48 0 3518 3520
spec 668 5 1687
subst 3516 0 48 3521 3522
subst 3498 0 3499 3505 3523
mp 3469 3470 3524
* 238 240
s 3526
+ 3527 1
= 3528 2197
imp 3529 89
all 3530
imp 3531 89
+ 2202 3526
= 17 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3532 3538
imp 3539 89
imp 3540 89
imp 3044 3541
imp 3542 89
imp 3543 89
imp 371 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
* 208 17
* 5 127
+ 127 3554
= 3555 1
* 6 127
= 1 3557
= 3557 1
* 356 17
* 1856 127
= 3561 1
* 51 17
+ 3563 2237
* 51 127
+ 3565 3554
+ 1 3554
= 3566 3567
spec 56 17 1687
refl 3564
law 3570
subst 3568 3563 17 3569 3571
* 1856 1
+ 55 59
= 3573 3574
all 3575
spec 80 51 1687
spec 3576 1 3577
spec 3575 17 3578
subst 3562 3564 2244 3572 3579
subst 3562 2244 2238 2248 3580
= 3557 2257
refl 3553
law 3583
subst 3582 208 356 2309 3584
subst 3559 3560 2238 3581 3585
subst 3558 3553 2238 3586 3584
subst 3556 2238 3553 3587 2248
* 485 491
+ 491 3589
= 184 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 553
all 3595
all 3596
* 142 485
+ 485 3598
s 3599
* 3600 5
s 3601
= 429 3602
imp 3603 89
all 3604
imp 3605 89
* 1 3602
+ 3607 127
= 17 3608
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 3606 3613
imp 3614 89
imp 3615 89
imp 3597 3616
imp 3617 89
imp 3618 89
imp 371 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
+ 5 64
* 208 5
+ 17 2472
= 3630 1
+ 64 5
* 6 17
= 1 3633
= 3633 1
* 356 5
* 1856 17
= 3637 1
= 25 42
spec 15 5 1687
spec 3639 64 3640
+ 357 64
+ 3563 2472
+ 1 2472
= 3643 3644
spec 56 5 1687
refl 3642
law 3647
subst 3645 357 5 3646 3648
spec 3575 5 3578
subst 3638 3642 3628 3649 3650
subst 3638 3628 3632 3641 3651
= 3633 2237
refl 3629
law 3654
subst 3653 208 356 2309 3655
subst 3635 3636 3632 3652 3656
subst 3634 3629 3632 3657 3655
subst 3631 3632 3629 3658 3641
= 184 3589
imp 3660 89
all 3661
imp 3662 89
imp 3663 553
all 3664
all 3665
s 3598
* 3667 5
s 3668
= 429 3669
imp 3670 89
all 3671
imp 3672 89
* 1 3669
+ 3674 127
= 17 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 3673 3680
imp 3681 89
imp 3682 89
imp 3666 3683
imp 3684 89
imp 3685 89
imp 371 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
= 1527 3602
imp 3695 89
all 3696
imp 3697 89
+ 3607 1525
= 17 3699
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 3698 3704
imp 3705 89
imp 3706 89
imp 3597 3707
imp 3708 89
imp 3709 89
imp 371 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3694 3718
+ 540 485
= 184 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 1167
all 3725
all 3726
+ 485 127
s 3728
+ 3729 1
+ 376 142
s 3731
* 3732 5
s 3733
= 3730 3734
imp 3735 89
all 3736
imp 3737 89
* 1 3734
+ 3739 3728
= 17 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3738 3745
imp 3746 89
imp 3747 89
imp 3727 3748
imp 3749 89
imp 3750 89
imp 371 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 2916 3759
all 3760
imp 968 2884
all 3762
all 3763
imp 3764 1044
imp 3765 89
imp 3766 89
imp 371 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
+ 1154 485
= 184 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 2884
all 3781
all 3782
+ 491 142
s 3784
* 3785 5
s 3786
= 1527 3787
imp 3788 89
all 3789
imp 3790 89
* 1 3787
+ 3792 1525
= 17 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3791 3798
imp 3799 89
imp 3800 89
imp 3783 3801
imp 3802 89
imp 3803 89
imp 371 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3775 3812
all 3813
all 3814
imp 3339 3815
spec 1556 17 1687
spec 3816 5 3817
mp 1615 3818 1687
spec 3761 2237 3819
spec 3719 64 3820
mp 1597 3821 1687
subst 3627 3628 3629 3659 3822
subst 3552 2244 3553 3588 3823
intro 3824
gen 3825
mp 3429 3525 3826
intro 3827
gen 3828
gen 3829
mp 1601 3391 3830
intro 3831
imp 490 553
all 3833
all 3834
imp 3835 524
imp 3836 89
imp 3837 89
imp 371 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
+ 491 486
= 184 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 553
all 3852
all 3853
+ 485 238
s 3855
* 3856 5
s 3857
= 1527 3858
imp 3859 89
all 3860
imp 3861 89
* 1 3858
+ 3863 1525
= 17 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3862 3869
imp 3870 89
imp 3871 89
imp 3854 3872
imp 3873 89
imp 3874 89
imp 371 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3846 3883
all 3884
imp 1553 3885
all 3886
+ 376 0
= 184 3888
imp 3889 89
all 3890
imp 3891 89
imp 3892 504
all 3893
all 3894
+ 142 127
s 3896
+ 3897 1
+ 240 0
s 3899
* 3900 5
s 3901
= 3898 3902
imp 3903 89
all 3904
imp 3905 89
* 1 3902
+ 3907 3896
= 17 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 3906 3913
imp 3914 89
imp 3915 89
imp 3895 3916
imp 3917 89
imp 3918 89
imp 371 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3516 3927
all 3928
ind 1553
+ 491 0
= 184 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 553
all 3936
all 3937
+ 485 0
s 3939
* 3940 5
s 3941
= 1527 3942
imp 3943 89
all 3944
imp 3945 89
* 1 3942
+ 3947 1525
= 17 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3946 3953
imp 3954 89
imp 3955 89
imp 3938 3956
imp 3957 89
imp 3958 89
imp 371 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 2973 657
imp 3968 89
imp 3969 89
imp 371 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 2984 2452
imp 3978 3979
imp 375 1167
all 3981
all 3982
= 239 358
imp 3984 89
all 3985
imp 3986 89
+ 363 142
= 17 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3987 3993
imp 3994 89
imp 3995 89
imp 3983 3996
imp 3997 89
imp 3998 89
imp 371 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 3983 442
imp 4008 89
imp 4009 89
imp 371 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 119
imp 4007 4019
all 4020
imp 3225 623
imp 4022 89
imp 4023 89
imp 371 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 3236 119
imp 4032 4033
all 4034
all 4035
spec 639 17 1687
spec 4036 0 4037
spec 4021 0 4038
spec 3980 1 4039
mp 2970 4040 3010
mp 3516 4041 1687
+ 3900 1
= 4043 2197
imp 4044 89
all 4045
imp 4046 89
+ 2202 3899
= 17 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4047 4053
imp 4054 89
imp 4055 89
imp 3044 4056
imp 4057 89
imp 4058 89
imp 371 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
+ 17 0
= 1 1887
add0 17
law 4070
refl 4068
law 4072
subst 4069 4068 17 4071 4073
= 1 4068
add0 5
law 4076
refl 2295
law 4078
subst 4075 2295 5 4077 4079
subst 3339 5 2295 4080 1687
subst 4067 17 4068 4074 4081
subst 3967 0 1 4042 4082
intro 4083
gen 4084
mp 3929 3930 4085
imp 1262 89
all 4087
imp 3775 89
all 4089
imp 4090 89
spec 1098 127 1687
spec 4091 5 4092
+ 540 1100
= 184 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 1167
all 4099
all 4100
+ 1172 1
+ 376 241
s 4103
* 4104 5
s 4105
= 4102 4106
imp 4107 89
all 4108
imp 4109 89
* 1 4106
+ 4111 1171
= 17 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4110 4117
imp 4118 89
imp 4119 89
imp 4101 4120
imp 4121 89
imp 4122 89
imp 371 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
+ 540 376
= 184 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 1167
all 4137
all 4138
+ 376 240
s 4140
* 4141 5
s 4142
= 3730 4143
imp 4144 89
all 4145
imp 4146 89
* 1 4143
+ 4148 3728
= 17 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4147 4154
imp 4155 89
imp 4156 89
imp 4139 4157
imp 4158 89
imp 4159 89
imp 371 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 644 592
all 4169
imp 4170 89
s 491
+ 1154 4172
= 184 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 2884
all 4178
all 4179
+ 376 127
s 4181
+ 4182 1
s 3847
* 4184 5
s 4185
= 4183 4186
imp 4187 89
all 4188
imp 4189 89
* 1 4186
+ 4191 4181
= 17 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4190 4197
imp 4198 89
imp 4199 89
imp 4180 4200
imp 4201 89
imp 4202 89
imp 371 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4170 209
imp 4171 119
imp 4213 89
imp 4212 4214
imp 1104 1167
all 4216
all 4217
= 239 1110
imp 4219 89
all 4220
imp 4221 89
+ 1115 142
= 17 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 4222 4228
imp 4229 89
imp 4230 89
imp 4218 4231
imp 4232 89
imp 4233 89
imp 371 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 1218 2884
all 4243
all 4244
imp 4245 1237
imp 4246 89
imp 4247 89
imp 371 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
= 184 4172
imp 4257 89
all 4258
imp 4259 89
imp 4260 2884
all 4261
all 4262
* 1726 5
s 4264
= 429 4265
imp 4266 89
all 4267
imp 4268 89
* 1 4265
+ 4270 127
= 17 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4269 4276
imp 4277 89
imp 4278 89
imp 4263 4279
imp 4280 89
imp 4281 89
imp 371 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 587 385
imp 380 4291
all 4292
imp 4293 1136
imp 4293 89
imp 4295 1138
imp 4296 89
imp 4294 4297
imp 4298 89
imp 4290 4299
imp 4256 4300
= 184 540
imp 4302 89
all 4303
imp 4304 89
imp 4305 2930
all 4306
all 4307
* 1100 5
s 4309
= 239 4310
imp 4311 89
all 4312
imp 4313 89
* 1 4310
+ 4315 142
= 17 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 4314 4321
imp 4322 89
imp 4323 89
imp 4308 4324
imp 4325 89
imp 4326 89
imp 371 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
s 540
= 184 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 2930
all 4341
all 4342
s 1100
* 4344 5
s 4345
= 429 4346
imp 4347 89
all 4348
imp 4349 89
* 1 4346
+ 4351 127
= 17 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 4350 4357
imp 4358 89
imp 4359 89
imp 4343 4360
imp 4361 89
imp 4362 89
imp 371 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 644 385
imp 495 4372
all 4373
imp 4374 1136
imp 4374 89
imp 4376 1138
imp 4377 89
imp 4375 4378
imp 4379 89
imp 4371 4380
imp 4335 4381
all 4382
v n13
= 59 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 386
all 4389
imp 4390 406
imp 4390 89
imp 4392 420
imp 4393 89
imp 4391 4394
imp 4395 89
imp 307 4396
imp 539 4397
all 4398
all 4399
imp 4400 623
imp 4401 89
imp 4402 89
imp 371 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 1104 4397
all 4412
all 4413
imp 4414 1124
imp 4415 89
imp 4416 89
imp 371 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 544 592
all 4426
imp 4427 1136
imp 4427 89
imp 4429 1138
imp 4430 89
imp 4428 4431
imp 4432 89
imp 4425 4433
imp 4411 4434
all 4435
all 4436
spec 1147 142 1687
spec 4437 17 4438
spec 4383 1 4439
spec 4301 5 4440
mp 1262 4441 1687
mp 4242 4442 1687
mp 4213 1687 1687
intro 4444
intro 4445
mp 4215 4443 4446
intro 4447
dne 4448
mp 4171 4449 1687
subst 1679 5 1 4450 2543
imp 873 2884
all 4452
all 4453
+ 3732 1
= 4455 2197
imp 4456 89
all 4457
imp 4458 89
+ 2202 3731
= 17 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 4459 4465
imp 4466 89
imp 4467 89
imp 4454 4468
imp 4469 89
imp 4470 89
imp 371 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
s 148
+ 142 183
= 1526 1
+ 17 142
+ 51 4483
+ 240 261
= 1 4485
= 4485 1
+ 51 17
+ 142 4488
+ 240 1797
= 4490 1
+ 51 148
+ 51 1525
= 4493 356
+ 1 240
= 1701 4495
spec 15 142 1687
spec 4496 17 4497
refl 4492
law 4499
subst 4494 148 4483 4498 4500
+ 240 356
+ 51 1701
= 4502 4503
+ 485 8
+ 5 1715
= 4505 4506
all 4507
spec 34 142 1687
spec 4508 51 4509
spec 4504 17 4510
subst 4491 4492 4484 4501 4511
= 4485 1701
= 261 1
+ 17 51
spec 2246 51 2247
= 1 1805
= 1805 1
s 4068
= 1888 208
refl 4519
law 4521
subst 4520 4068 17 4071 4522
addS 17 0
law 4524
subst 4518 4519 183 4523 4525
refl 4515
law 4527
subst 4517 4515 183 4526 4528
subst 4514 4515 4488 4516 4529
refl 4481
law 4531
subst 4513 183 4488 4530 4532
subst 4487 4489 4484 4512 4533
subst 4486 4481 4484 4534 4532
+ 4483 51
+ 127 240
+ 4537 51
= 4538 1
+ 17 1851
+ 127 356
+ 51 128
= 4541 4542
+ 142 8
+ 5 143
= 4544 4545
all 4546
spec 34 17 1687
spec 4547 51 4548
spec 4543 142 4549
+ 17 1807
+ 240 51
+ 127 4552
= 4553 128
spec 4496 51 4497
refl 4551
law 4556
subst 4554 1807 1851 4555 4557
+ 4537 1
+ 127 1701
= 4559 4560
+ 142 5
+ 4562 1
= 4563 4544
all 4564
spec 23 17 1687
spec 4565 142 4566
spec 4561 51 4567
subst 4539 4551 4540 4558 4568
subst 4539 4540 4484 4550 4569
s 4483
= 1 4538
+ 4483 0
s 4573
+ 4537 0
s 4575
= 4576 208
add0 4483
law 4578
refl 4574
law 4580
subst 4577 4573 4483 4579 4581
addS 4483 0
law 4583
subst 4539 4574 4571 4582 4584
refl 4536
law 4586
subst 4572 4536 4571 4585 4587
= 1526 208
refl 4480
law 4590
subst 4589 148 4483 4498 4591
subst 4482 4571 4536 4588 4592
subst 4482 4536 4484 4570 4593
subst 4482 4484 4481 4535 4594
+ 1154 491
s 4596
= 184 4597
imp 4598 89
all 4599
imp 4600 89
imp 4601 2884
all 4602
all 4603
s 1149
s 4605
* 4606 5
s 4607
= 429 4608
imp 4609 89
all 4610
imp 4611 89
* 1 4608
+ 4613 127
= 17 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4612 4619
imp 4620 89
imp 4621 89
imp 4604 4622
imp 4623 89
imp 4624 89
imp 371 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
refl 128
law 4634
= 59 1171
imp 4636 89
all 4637
imp 4638 89
imp 4639 385
imp 644 4640
all 4641
imp 4642 89
= 184 4596
imp 4644 89
all 4645
imp 4646 89
imp 4647 2884
all 4648
all 4649
* 4605 5
s 4651
= 429 4652
imp 4653 89
all 4654
imp 4655 89
* 1 4652
+ 4657 127
= 17 4658
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 4656 4663
imp 4664 89
imp 4665 89
imp 4650 4666
imp 4667 89
imp 4668 89
imp 371 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
= 59 4140
imp 4678 89
all 4679
imp 4680 89
imp 4681 385
imp 380 4682
all 4683
imp 4684 89
imp 4685 4633
imp 4677 4686
imp 968 2930
all 4688
all 4689
imp 4690 1044
imp 4691 89
imp 4692 89
imp 371 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 490 2930
all 4702
all 4703
imp 4704 524
imp 4705 89
imp 4706 89
imp 371 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 499 4715
imp 4701 4716
all 4717
spec 1062 142 1687
spec 4718 148 4719
spec 4687 128 4720
mp 4168 4721 1687
imp 4642 4170
imp 4170 4642
imp 4724 89
imp 4723 4725
= 59 1990
imp 4727 89
all 4728
imp 4729 89
imp 4730 385
imp 380 4731
all 4732
imp 380 1304
all 4734
imp 4733 4735
imp 4735 4733
imp 4737 89
imp 4736 4738
imp 4739 89
spec 1506 142 1687
spec 4740 17 4741
mp 4723 1687 1687
intro 4743
intro 4744
mp 4726 4742 4745
intro 4746
dne 4747
mp 4642 4748 1687
mp 4170 1687 4749
intro 4750
mp 4643 4722 4751
subst 4633 128 128 4635 4752
subst 4479 4480 4481 4595 4753
subst 4211 1 5 4451 4754
mp 4131 1687 4755
intro 4756
mp 4212 1687 1687
intro 4758
intro 4759
mp 4215 4443 4760
intro 4761
dne 4762
mp 4170 4763 1687
subst 1679 5 208 4764 2543
+ 376 238
s 4766
+ 4767 1
= 4768 2197
imp 4769 89
all 4770
imp 4771 89
+ 2202 4766
= 17 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4772 4778
imp 4779 89
imp 4780 89
imp 4454 4781
imp 4782 89
imp 4783 89
imp 371 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
s 128
+ 127 208
s 4562
= 4795 1
+ 51 2245
+ 142 6
= 1 4798
= 4798 1
+ 142 1856
= 4801 1
+ 51 4562
= 4803 356
spec 1811 1 1812
refl 4542
law 4806
subst 4804 128 2245 4805 4807
spec 1819 1 1825
subst 4802 4542 4797 4808 4809
= 4798 143
refl 4794
law 4812
subst 4811 208 356 2309 4813
subst 4800 4541 4797 4810 4814
subst 4799 4794 4797 4815 4813
+ 2245 51
+ 5 142
+ 4818 51
= 4819 1
+ 1 1797
+ 5 356
= 4822 1858
spec 34 1 1687
spec 33 51 4824
spec 4823 127 4825
+ 1 1805
+ 5 1807
= 4828 8
refl 4827
law 4830
subst 4829 1805 1797 1813 4831
+ 4818 1
= 4833 4545
spec 23 1 1687
spec 22 127 4835
spec 4834 51 4836
subst 4820 4827 4821 4832 4837
subst 4820 4821 4797 4826 4838
s 2245
= 1 4819
+ 2245 0
s 4842
+ 4818 0
s 4844
= 4845 208
add0 2245
law 4847
refl 4843
law 4849
subst 4846 4842 2245 4848 4850
addS 2245 0
law 4852
subst 4820 4843 4840 4851 4853
refl 4817
law 4855
subst 4841 4817 4840 4854 4856
= 4795 208
refl 4793
law 4859
subst 4858 128 2245 4805 4860
subst 4796 4840 4817 4857 4861
subst 4796 4817 4797 4839 4862
subst 4796 4797 4794 4816 4863
= 1065 4608
imp 4865 89
all 4866
imp 4867 89
+ 4613 261
= 17 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 4868 4874
imp 4875 89
imp 4876 89
imp 4604 4877
imp 4878 89
imp 4879 89
imp 371 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4684 4888
imp 4677 4889
imp 4704 1078
imp 4891 89
imp 4892 89
imp 371 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 497 4901
imp 4701 4902
all 4903
spec 1093 142 1687
spec 4904 148 4905
spec 4890 128 4906
mp 4168 4907 1687
mp 4724 1687 1687
intro 4909
intro 4910
mp 4726 4742 4911
intro 4912
dne 4913
mp 4170 4914 1687
mp 4642 4908 4915
subst 4633 4793 4794 4864 4916
subst 4792 4480 4481 4595 4917
subst 4211 208 5 4765 4918
mp 4131 1687 4919
intro 4920
mp 4171 4757 4921
intro 4922
dne 4923
intro 4924
imp 4245 3328
imp 4926 89
imp 4927 89
imp 371 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
= 4183 4652
imp 4937 89
all 4938
imp 4939 89
+ 4657 4181
= 17 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 4940 4946
imp 4947 89
imp 4948 89
imp 4650 4949
imp 4950 89
imp 4951 89
imp 371 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4936 4960
spec 4961 1 1687
mp 1262 4962 1687
mp 4168 4925 4963
mp 4131 1687 4964
intro 4965
gen 4966
mp 4088 4093 4967
intro 4968
dne 4969
intro 4970
gen 4971
intro 4972
gen 4973
mp 3887 4086 4974
intro 4975
gen 4976
gen 4977
mp 1557 3832 4978
intro 4979
= 59 3896
imp 4981 89
all 4982
imp 4983 89
imp 4984 385
imp 591 4985
spec 4986 1 1687
mp 384 4987 1687
= 70 142
imp 4989 89
all 4990
imp 4991 89
= 70 4562
imp 4993 89
all 4994
imp 4995 89
imp 1274 4996
imp 4992 4997
spec 1481 1 1687
spec 1480 17 4999
spec 4998 5 5000
mp 384 5001 1687
mp 716 5002 1687
mp 1497 4988 5003
intro 5004
intro 5005
gen 5006
intro 5007
mp 1501 1687 5008
spec 1056 1 1687
mp 384 5010 1687
imp 4996 1274
imp 4992 5012
spec 1492 1 1687
spec 1491 17 5014
spec 5013 5 5015
mp 384 5016 1687
mp 1497 5017 1687
mp 716 5011 5018
intro 5019
intro 5020
gen 5021
intro 5022
mp 1502 5009 5023
intro 5024
gen 5025
gen 5026
mp 1507 4980 5027
intro 5028
= 2276 17
imp 5030 89
all 5031
imp 5032 89
= 2276 1200
imp 5034 89
all 5035
* 240 1
= 5037 127
imp 5038 89
all 5039
imp 5040 89
+ 3896 1
= 5042 142
imp 5043 89
all 5044
imp 5045 89
* 485 1
= 5047 5
imp 5048 89
all 5049
imp 5050 89
subst 3018 17 0 1687 3020
spec 102 142 1687
subst 5051 0 17 5052 5053
intro 5054
= 128 0
imp 5056 89
all 5057
imp 5058 89
spec 1487 17 1687
+ 127 142
+ 5061 1
+ 0 142
= 5062 5063
imp 5064 89
all 5065
imp 5066 89
= 4563 2696
imp 5068 89
all 5069
imp 5070 89
= 143 0
imp 5072 89
all 5073
imp 5074 89
imp 5071 5075
+ 841 1
= 5077 18
imp 5078 89
all 5079
imp 5080 89
= 1701 17
imp 5082 89
all 5083
imp 5084 89
imp 5081 5085
all 5086
spec 181 17 1687
spec 5087 0 5088
spec 5076 127 5089
= 5042 5063
imp 5091 89
all 5092
imp 5093 89
= 5062 3896
imp 5095 89
all 5096
imp 5097 89
+ 142 240
+ 5099 1
+ 240 142
= 5100 5101
imp 5102 89
all 5103
imp 5104 89
+ 5101 1
= 5106 5
imp 5107 89
all 5108
imp 5109 89
= 5100 5
imp 5111 89
all 5112
imp 5113 89
imp 5110 5114
imp 5105 5115
+ 0 127
+ 240 485
+ 5118 1
= 5119 17
imp 5120 89
all 5121
imp 5122 89
= 5119 5
imp 5124 89
all 5125
imp 5126 89
imp 123 5127
imp 5123 5128
all 5129
+ 17 127
spec 140 5131 1687
spec 5130 1200 5132
spec 5116 5117 5133
= 5131 1200
= 5061 1
imp 5136 5114
spec 125 5131 1687
spec 5137 1200 5138
= 1 3896
spec 1811 17 1812
refl 1200
law 5142
subst 5140 1200 5131 5141 5143
mp 5135 5139 5144
mp 5098 5134 5145
= 143 5063
imp 5147 89
all 5148
imp 5149 89
= 5106 240
imp 5151 89
all 5152
imp 5153 89
= 1701 5
imp 5155 89
all 5156
imp 5157 89
imp 5158 5110
imp 5154 5159
+ 485 240
+ 5161 1
= 5162 17
imp 5163 89
all 5164
imp 5165 89
= 5162 5
imp 5167 89
all 5168
imp 5169 89
imp 123 5170
imp 5166 5171
all 5172
spec 140 1200 1687
spec 5173 127 5174
spec 5160 5117 5175
mp 5046 5176 1687
= 127 5117
= 142 1
imp 5179 5158
spec 125 127 1687
spec 5180 5117 5181
= 1 5063
spec 3 127 1687
refl 5117
law 5185
subst 5183 5117 127 5184 5186
mp 5178 5182 5187
mp 5150 5177 5188
mp 5094 5146 5189
mp 5067 5090 5190
mp 5059 5060 5191
mp 2466 5055 5192
intro 5193
+ 2398 1
= 5195 142
imp 5196 89
all 5197
imp 5198 89
= 5042 2398
imp 5200 89
all 5201
imp 5202 89
= 5106 2178
imp 5204 89
all 5205
imp 5206 89
= 2410 5
imp 5208 89
all 5209
imp 5210 89
imp 5211 5110
imp 5207 5212
spec 5173 2276 5174
spec 5213 127 5214
= 1200 2276
= 3896 1
imp 5217 5110
spec 125 1200 1687
spec 5218 2276 5219
= 1 2398
refl 2276
law 5222
subst 5221 2276 1200 1687 5223
mp 5216 5220 5224
mp 5203 5215 5225
= 2397 142
imp 5227 89
all 5228
imp 5229 89
= 5195 2118
imp 5231 89
all 5232
imp 5233 89
* 485 127
= 2410 5235
imp 5236 89
all 5237
imp 5238 89
+ 5235 1
= 5240 5
imp 5241 89
all 5242
imp 5243 89
imp 5244 5211
imp 5239 5245
* 376 127
+ 5247 1
= 5248 17
imp 5249 89
all 5250
imp 5251 89
= 5248 5
imp 5253 89
all 5254
imp 5255 89
imp 123 5256
imp 5252 5257
all 5258
spec 140 2276 1687
spec 5259 2275 5260
spec 5246 127 5261
= 1715 485
imp 5263 89
all 5264
imp 5265 89
* 485 5
= 2410 5267
imp 5268 89
all 5269
imp 5270 89
imp 123 5271
imp 5266 5272
= 1985 376
imp 5274 89
all 5275
imp 5276 89
* 376 17
+ 5278 1
* 376 5
= 5279 5280
imp 5281 89
all 5282
imp 5283 89
imp 123 5284
imp 5277 5285
all 5286
+ 491 1
= 5288 127
imp 5289 89
all 5290
imp 5291 89
* 491 17
+ 5293 1
= 5294 163
imp 5295 89
all 5296
imp 5297 89
imp 123 5298
imp 5292 5299
all 5300
all 5301
spec 172 142 1687
spec 5302 142 5303
spec 5287 1 5304
spec 5273 5 5305
spec 107 142 1687
mp 2396 5306 5307
imp 720 712
spec 221 5 1687
spec 5309 1 5310
mp 215 5311 1687
mp 219 5308 5312
mp 5234 5262 5313
= 2275 127
= 2118 1
imp 5316 5244
spec 125 2275 1687
spec 5317 127 5318
mp 5315 5319 1687
mp 5230 5314 5320
mp 5199 5226 5321
mp 5046 5194 5322
mp 5041 1687 5323
intro 5324
= 5047 142
imp 5326 89
all 5327
imp 5328 89
spec 5327 1 1687
+ 142 5037
= 5331 3896
+ 1 5267
= 5333 1810
= 5267 142
imp 5334 5335
+ 1 5278
= 5337 13
= 5278 5
imp 5338 5339
all 5340
spec 46 5037 1687
spec 5341 127 5342
spec 5336 142 5343
+ 240 5267
= 5345 1
+ 2118 5037
+ 5235 5267
= 5348 1
* 240 25
* 485 150
= 5351 1
= 5351 5047
refl 5350
law 5354
subst 5353 25 5 1687 5355
subst 5352 2398 3896 1687 5356
= 1 5351
* 485 128
+ 5235 5047
= 5359 5360
* 376 8
* 376 1
+ 5280 5363
= 5362 5364
all 5365
spec 74 240 1687
spec 5366 17 5367
spec 5361 1 5368
subst 5358 5350 5347 5369 5355
subst 5349 5350 3896 5357 5370
= 5345 5333
= 1 5235
refl 2118
law 5374
subst 5373 2118 142 1687 5375
refl 5331
law 5377
subst 5372 142 2118 5376 5378
subst 5346 5347 3896 5371 5379
mp 5332 5344 5380
mp 5038 5330 5381
intro 5382
mp 5329 1687 5383
intro 5384
gen 5385
mp 122 1687 5386
intro 5387
dne 5388
mp 5041 1687 5389
intro 5390
mp 215 5325 5391
intro 5392
dne 5393
mp 5041 1687 5394
intro 5395
gen 5396
mp 5036 1687 5397
intro 5398
dne 5399
mp 5033 1687 5400
intro 5401
gen 5402
mp 689 1687 5403
intro 5404
dne 5405
intro 5406
intro 5407
gen 5408
gen 5409
gen 5410
mp 1493 5029 5411
intro 5412
spec 229 1 1687
spec 228 0 5414
mp 1486 5415 1687
spec 112 1 1687
mp 112 5416 5417
intro 5418
gen 5419
mp 1488 5413 5420
intro 5421
imp 5036 89
= 5037 3896
imp 5424 89
all 5425
imp 5426 89
= 2274 1200
spec 5425 8 1687
* 240 18
= 5430 1
+ 2118 2398
= 5432 1
+ 127 2276
+ 142 2398
= 5435 143
refl 5434
law 5437
subst 5436 2276 17 1687 5438
+ 1 2398
= 5432 5440
refl 2277
law 5442
subst 5441 2275 127 1687 5443
subst 5433 5434 1200 5439 5444
= 5350 5347
* 485 8
+ 5267 5047
= 5447 5448
all 5449
spec 74 142 1687
spec 5450 5 5451
spec 5446 1 5452
subst 5431 2277 1200 5445 5453
mp 5428 5429 5454
intro 5455
mp 5427 1687 5456
intro 5457
gen 5458
mp 5032 1687 5459
intro 5460
dne 5461
mp 5423 1687 5462
intro 5463
gen 5464
mp 689 1687 5465
intro 5466
dne 5467
intro 5468
intro 5469
gen 5470
gen 5471
gen 5472
mp 1482 5422 5473
intro 5474
imp 490 1452
all 5476
all 5477
imp 5478 524
imp 5479 89
imp 5480 89
imp 371 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 1135 123
all 5490
imp 5489 5491
all 5492
imp 1470 5493
all 5494
imp 375 2021
all 5496
all 5497
imp 5498 442
imp 5499 89
imp 5500 89
imp 371 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 3516 123
all 5510
imp 5509 5511
all 5512
ind 1470
imp 2984 123
all 5515
imp 5498 657
imp 5517 89
imp 5518 89
imp 371 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 375 1452
all 5528
all 5529
imp 5530 657
imp 5531 89
imp 5532 89
imp 371 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5530 442
imp 5542 89
imp 5543 89
imp 371 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 2452
imp 5541 5553
imp 375 2086
all 5555
all 5556
imp 5557 3996
imp 5558 89
imp 5559 89
imp 371 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5557 442
imp 5569 89
imp 5570 89
imp 371 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 119
imp 5568 5580
all 5581
imp 539 3208
all 5583
all 5584
imp 5585 623
imp 5586 89
imp 5587 89
imp 371 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5585 572
imp 5597 89
imp 5598 89
imp 371 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 119
imp 5596 5608
all 5609
all 5610
spec 639 69 1687
spec 5611 0 5612
spec 5582 0 5613
spec 5554 1 5614
spec 668 69 1687
mp 5527 5615 5616
mp 5509 5617 1687
intro 5417
gen 5619
subst 5516 0 1 5618 5620
intro 5621
gen 5622
mp 5513 5514 5623
imp 539 2086
all 5625
all 5626
imp 5627 572
imp 5628 89
imp 5629 89
imp 371 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 3222 89
all 5641
imp 5642 89
spec 1098 742 1687
spec 5643 5 5644
imp 4260 1167
all 5646
all 5647
imp 5648 4279
imp 5649 89
imp 5650 89
imp 371 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5659 136
all 5660
imp 1221 3328
imp 5662 89
imp 5663 89
imp 371 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 123
all 5673
= 59 1624
imp 5675 89
all 5676
imp 5677 89
imp 5678 592
all 5679
imp 5680 89
imp 4340 2884
all 5682
all 5683
imp 5684 4360
imp 5685 89
imp 5686 89
imp 371 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 123
all 5696
imp 5680 209
imp 5681 119
imp 5699 89
imp 5698 5700
imp 1104 2086
all 5702
all 5703
imp 5704 4231
imp 5705 89
imp 5706 89
imp 371 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 1218 3208
all 5716
all 5717
imp 5718 1237
imp 5719 89
imp 5720 89
imp 371 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 4260 3208
all 5730
all 5731
imp 5732 4279
imp 5733 89
imp 5734 89
imp 371 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
= 59 2004
imp 5744 89
all 5745
imp 5746 89
imp 5747 4291
all 5748
imp 5749 1136
imp 5749 89
imp 5751 1138
imp 5752 89
imp 5750 5753
imp 5754 89
imp 5743 5755
imp 5729 5756
* 2917 2131
= 59 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 386
all 5763
imp 5764 406
imp 5764 89
imp 5766 420
imp 5767 89
imp 5765 5768
imp 5769 89
imp 307 5770
imp 4305 5771
all 5772
all 5773
imp 5774 4324
imp 5775 89
imp 5776 89
imp 371 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 4340 5771
all 5786
all 5787
imp 5788 4360
imp 5789 89
imp 5790 89
imp 371 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 2012 4372
all 5800
imp 5801 1136
imp 5801 89
imp 5803 1138
imp 5804 89
imp 5802 5805
imp 5806 89
imp 5799 5807
imp 5785 5808
all 5809
* 4384 2917
= 59 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 386
all 5816
imp 5817 406
imp 5817 89
imp 5819 420
imp 5820 89
imp 5818 5821
imp 5822 89
imp 307 5823
imp 539 5824
all 5825
all 5826
imp 5827 623
imp 5828 89
imp 5829 89
imp 371 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 1104 5824
all 5839
all 5840
imp 5841 1124
imp 5842 89
imp 5843 89
imp 371 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 1443 592
all 5853
imp 5854 1136
imp 5854 89
imp 5856 1138
imp 5857 89
imp 5855 5858
imp 5859 89
imp 5852 5860
imp 5838 5861
all 5862
all 5863
spec 1147 2365 1687
spec 5864 17 5865
spec 5810 1 5866
spec 5757 5 5867
mp 5638 5868 1687
mp 5715 5869 1687
mp 5699 1687 1687
intro 5871
intro 5872
mp 5701 5870 5873
intro 5874
dne 5875
mp 5681 5876 1687
subst 1679 5 1 5877 2543
imp 4305 2884
all 5879
all 5880
= 429 4310
imp 5882 89
all 5883
imp 5884 89
+ 4315 127
= 17 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 5885 5891
imp 5892 89
imp 5893 89
imp 5881 5894
imp 5895 89
imp 5896 89
imp 371 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 4701 89
all 5908
imp 5909 89
spec 1098 142 1687
spec 5910 127 5911
= 143 17
imp 5913 89
all 5914
imp 5915 89
imp 123 921
imp 5916 5917
imp 123 5158
imp 5085 5919
all 5920
spec 140 17 1687
spec 5921 1 5922
spec 5918 5 5923
= 184 1154
imp 5925 89
all 5926
imp 5927 89
imp 5928 2930
all 5929
all 5930
* 4172 5
s 5932
= 429 5933
imp 5934 89
all 5935
imp 5936 89
* 1 5933
+ 5938 127
= 17 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5937 5944
imp 5945 89
imp 5946 89
imp 5931 5947
imp 5948 89
imp 5949 89
imp 371 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 921
spec 5959 1 1687
mp 5905 5960 1687
mp 136 5924 5961
= 239 4346
imp 5963 89
all 5964
imp 5965 89
+ 4351 142
= 17 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5966 5972
imp 5973 89
imp 5974 89
imp 5684 5975
imp 5976 89
imp 5977 89
imp 371 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
= 1701 241
imp 5987 89
all 5988
imp 5989 89
= 1715 486
imp 5991 89
all 5992
imp 5993 89
= 239 5933
imp 5995 89
all 5996
imp 5997 89
+ 5938 142
= 17 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5998 6004
imp 6005 89
imp 6006 89
imp 5931 6007
imp 6008 89
imp 6009 89
imp 371 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
s 1154
= 184 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 2930
all 6024
all 6025
s 4172
* 6027 5
s 6028
= 429 6029
imp 6030 89
all 6031
imp 6032 89
* 1 6029
+ 6034 127
= 17 6035
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 6033 6040
imp 6041 89
imp 6042 89
imp 6026 6043
imp 6044 89
imp 6045 89
imp 371 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 123
imp 6018 6055
imp 5994 6056
= 1985 1100
imp 6058 89
all 6059
imp 6060 89
= 184 2131
imp 6062 89
all 6063
imp 6064 89
imp 6065 4397
all 6066
all 6067
* 4336 5
s 6069
= 239 6070
imp 6071 89
all 6072
imp 6073 89
* 1 6070
+ 6075 142
= 17 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6074 6081
imp 6082 89
imp 6083 89
imp 6068 6084
imp 6085 89
imp 6086 89
imp 371 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
s 2131
= 184 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 4397
all 6101
all 6102
s 4336
* 6104 5
s 6105
= 429 6106
imp 6107 89
all 6108
imp 6109 89
* 1 6106
+ 6111 127
= 17 6112
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
imp 6110 6117
imp 6118 89
imp 6119 89
imp 6103 6120
imp 6121 89
imp 6122 89
imp 371 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 123
imp 6095 6132
imp 6061 6133
all 6134
= 184 2917
imp 6136 89
all 6137
imp 6138 89
v n14
= 59 6140
imp 6141 89
all 6142
imp 6143 89
imp 6144 386
all 6145
imp 6146 406
imp 6146 89
imp 6148 420
imp 6149 89
imp 6147 6150
imp 6151 89
imp 307 6152
imp 6139 6153
all 6154
all 6155
* 6019 5
s 6157
= 239 6158
imp 6159 89
all 6160
imp 6161 89
* 1 6158
+ 6163 142
= 17 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6162 6169
imp 6170 89
imp 6171 89
imp 6156 6172
imp 6173 89
imp 6174 89
imp 371 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 539 6153
all 6184
all 6185
imp 6186 572
imp 6187 89
imp 6188 89
imp 371 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 123
imp 6183 6198
imp 5292 6199
all 6200
all 6201
v n15
= 59 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 386
all 6208
imp 6209 406
imp 6209 89
imp 6211 420
imp 6212 89
imp 6210 6213
imp 6214 89
imp 307 6215
imp 1218 6216
all 6217
all 6218
imp 6219 1237
imp 6220 89
imp 6221 89
imp 371 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 539 6216
all 6231
all 6232
imp 6233 572
imp 6234 89
imp 6235 89
imp 371 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 123
imp 6230 6245
imp 147 6246
all 6247
all 6248
all 6249
spec 1269 240 1687
spec 6250 142 6251
spec 6202 238 6252
spec 6135 1 6253
spec 6057 5 6254
spec 117 142 1687
mp 5990 6255 6256
mp 5905 6257 1687
mp 5986 6258 1687
mp 219 5962 6259
mp 132 1687 6260
intro 6261
gen 6262
mp 5907 5912 6263
intro 6264
dne 6265
intro 6266
gen 6267
subst 5697 1 5 5878 6268
mp 5661 1687 6269
intro 6270
mp 5698 1687 1687
intro 6272
intro 6273
mp 5701 5870 6274
intro 6275
dne 6276
mp 5680 6277 1687
subst 1679 5 208 6278 2543
= 429 17
imp 6280 89
all 6281
imp 6282 89
imp 380 4372
all 6284
imp 6285 209
imp 6285 89
imp 6287 119
imp 6288 89
imp 6286 6289
imp 380 385
imp 495 6291
all 6292
imp 6293 1136
imp 6293 89
imp 6295 1138
imp 6296 89
imp 6294 6297
imp 6298 89
imp 6054 6299
imp 6018 6300
imp 495 385
imp 544 6302
all 6303
imp 6304 1136
imp 6304 89
imp 6306 1138
imp 6307 89
imp 6305 6308
imp 6309 89
imp 6131 6310
imp 6095 6311
all 6312
imp 6186 623
imp 6314 89
imp 6315 89
imp 371 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 1104 6153
all 6325
all 6326
imp 6327 1124
imp 6328 89
imp 6329 89
imp 371 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 1158 592
all 6339
imp 6340 1136
imp 6340 89
imp 6342 1138
imp 6343 89
imp 6341 6344
imp 6345 89
imp 6338 6346
imp 6324 6347
all 6348
all 6349
spec 1147 240 1687
spec 6350 142 6351
spec 6313 1 6352
spec 6301 5 6353
mp 5905 6354 1687
mp 5986 6355 1687
mp 6286 1687 1687
intro 6357
intro 6358
mp 6290 6356 6359
intro 6360
dne 6361
= 5047 2004
imp 6363 89
all 6364
imp 6365 89
= 5363 1616
imp 6367 89
all 6368
imp 6369 89
imp 1443 1304
all 6371
imp 495 1304
all 6373
imp 6372 6374
imp 6370 6375
* 491 1
= 6377 17
imp 6378 89
all 6379
imp 6380 89
imp 544 1304
all 6382
imp 1431 6383
imp 6381 6384
all 6385
spec 1437 240 1687
spec 6386 1624 6387
spec 6376 142 6388
* 240 485
= 6390 1624
spec 6364 485 1687
= 1 2004
* 1 376
= 5363 6394
spec 66 485 1687
spec 6395 240 6396
refl 1624
law 6398
subst 6393 1624 6390 6397 6399
mp 6391 6392 6400
intro 6401
mp 6366 6389 6402
mp 5801 6403 1687
mp 6285 6362 6404
subst 1679 5 208 6405 2543
= 239 6
imp 6407 89
all 6408
imp 6409 89
imp 921 6410
spec 190 17 1687
spec 6411 1 6412
mp 136 6413 5961
subst 2534 208 5 6406 6414
mp 6283 1687 6415
intro 6416
gen 6417
mp 5907 5912 6418
intro 6419
dne 6420
intro 6421
gen 6422
subst 5697 208 5 6279 6423
mp 5661 1687 6424
intro 6425
mp 5681 6271 6426
intro 6427
dne 6428
intro 6429
imp 5718 3328
imp 6431 89
imp 6432 89
imp 371 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 5905 123
all 6442
imp 6441 6443
spec 6444 1 1687
mp 5638 6445 1687
mp 5674 6430 6446
mp 5661 1687 6447
intro 6448
gen 6449
mp 5640 5645 6450
intro 6451
dne 6452
intro 6453
gen 6454
intro 6455
gen 6456
mp 5495 5624 6457
gen 6458
gen 6459
mp 1473 5475 6460
intro 6461
= 2276 127
imp 6463 89
all 6464
imp 6465 89
= 5037 5
imp 6467 89
all 6468
imp 6469 89
imp 6470 1274
imp 2465 6471
spec 1428 1 1687
spec 1427 127 6473
spec 6472 17 6474
mp 591 6475 1687
mp 6466 6476 1687
mp 384 5010 6477
mp 716 6478 1687
intro 6479
intro 6480
gen 6481
intro 6482
intro 6483
gen 6484
gen 6485
gen 6486
mp 1438 6462 6487
intro 6488
* 142 59
= 6490 17
spec 5039 59 1687
* 240 69
= 6493 1
* 2275 1
* 2118 5
= 6496 1
= 6496 64
refl 6495
law 6499
subst 6498 2275 127 1687 6500
subst 6497 686 17 1687 6501
= 1 6496
* 2118 1
* 240 70
= 6504 6505
* 5267 1
* 485 59
= 6507 6508
all 6509
spec 86 142 1687
spec 6510 5 6511
spec 6506 1 6512
subst 6503 6495 6490 6513 6500
subst 6494 6495 17 6502 6514
mp 6491 6492 6515
intro 6516
mp 5041 1687 6517
intro 6518
gen 6519
mp 689 1687 6520
intro 6521
dne 6522
mp 5033 1687 6523
intro 6524
gen 6525
mp 689 1687 6526
intro 6527
dne 6528
intro 6529
intro 6530
gen 6531
gen 6532
gen 6533
mp 1429 6489 6534
intro 6535
spec 1401 1 1687
mp 1381 6537 1687
mp 1389 6538 1687
imp 1678 89
spec 1677 1 1687
mp 716 1687 1687
spec 2443 1 2444
spec 2455 1 2456
mp 112 6544 5417
spec 1407 1 1687
spec 1406 5 6546
mp 716 6547 1687
spec 2488 5 2489
mp 673 6549 2662
subst 1679 5 0 1687 2543
mp 2446 6550 6551
intro 6552
mp 1404 6548 6553
subst 206 0 1 1687 2519
mp 206 6554 6555
intro 6556
mp 2453 6545 6557
mp 677 6543 6558
subst 385 51 1 1687 2551
mp 385 1687 6560
intro 6561
mp 2441 6559 6562
mp 1381 1687 6563
spec 225 1 1687
spec 224 5 6565
spec 1277 1 1687
spec 1276 5 6567
mp 716 6568 1687
mp 1404 6569 6553
mp 219 6566 6570
mp 1390 6571 1687
mp 234 6564 6572
intro 6573
mp 1411 6542 6574
intro 6575
mp 1414 6541 6576
intro 6577
intro 6578
mp 1390 1687 1687
intro 6580
intro 6581
mp 1392 1687 6582
intro 6583
dne 6584
mp 1390 6579 6585
intro 6586
mp 1382 1687 1687
intro 6588
intro 6589
mp 1392 1687 6590
intro 6591
dne 6592
mp 1382 6587 6593
intro 6594
mp 1393 1687 1687
intro 6596
intro 6597
mp 1395 1687 6598
intro 6599
dne 6600
mp 1393 6595 6601
intro 6602
intro 6542
intro 6604
mp 1395 1687 6605
intro 6606
dne 6607
mp 716 6603 6608
intro 6609
mp 1396 6610 1687
mp 6540 1687 6611
intro 6612
gen 6613
mp 1398 6539 6614
intro 6615
dne 6616
intro 6617
intro 6618
gen 6619
mp 1420 6536 6620
intro 6621
spec 1283 1 1687
subst 716 5 0 1687 1687
mp 1282 6623 6624
mp 206 1687 6625
intro 6626
intro 6627
intro 6628
gen 6629
gen 6630
mp 1408 6622 6631
intro 6632
imp 1679 89
imp 6634 89
imp 1382 6635
imp 6636 89
imp 6637 89
imp 384 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
spec 6641 1 1687
mp 1390 6588 1687
intro 6645
mp 1393 6542 6646
intro 6647
mp 1396 6644 6648
intro 6649
mp 6643 1687 6650
intro 6651
dne 6652
intro 6653
intro 6654
gen 6655
mp 1385 2604 6656
intro 6657
mp 1388 1687 6658
intro 6659
dne 6660
intro 6661
intro 6662
gen 6663
mp 1402 6633 6664
intro 6665
imp 2525 89
= 184 1329
imp 6668 89
all 6669
imp 6670 89
imp 6671 425
all 6672
all 6673
s 1329
* 6675 5
s 6676
= 1377 6677
imp 6678 89
all 6679
imp 6680 89
* 1 6677
+ 6682 51
= 17 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6681 6688
imp 6689 89
imp 6690 89
imp 6674 6691
imp 6692 89
imp 6693 89
imp 371 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6671 504
all 6703
all 6704
imp 6705 6691
imp 6706 89
imp 6707 89
imp 371 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 2643
imp 1954 6717
= 1377 142
imp 6719 89
all 6720
imp 6721 89
imp 6671 553
all 6723
all 6724
= 239 6677
imp 6726 89
all 6727
imp 6728 89
+ 6682 142
= 17 6730
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 6729 6735
imp 6736 89
imp 6737 89
imp 6725 6738
imp 6739 89
imp 6740 89
imp 371 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 3339 123
imp 6749 6750
imp 6722 6751
all 6752
imp 6671 1167
all 6754
all 6755
imp 6756 6738
imp 6757 89
imp 6758 89
imp 371 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 1263
imp 1954 6768
all 6769
all 6770
imp 4256 3237
imp 147 6772
all 6773
all 6774
all 6775
spec 1269 5 1687
spec 6776 1329 6777
spec 6771 5 6778
spec 6753 51 6779
spec 6718 1 6780
mp 1670 6781 1687
imp 384 1293
all 6783
imp 1316 425
all 6785
all 6786
imp 6787 2846
imp 6788 89
imp 6789 89
imp 371 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 2833 1345
imp 6799 89
imp 6800 89
imp 371 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 591 1293
all 6810
= 1065 6677
imp 6812 89
all 6813
imp 6814 89
+ 6682 261
= 17 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6815 6821
imp 6822 89
imp 6823 89
imp 6705 6824
imp 6825 89
imp 6826 89
imp 371 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6811 6835
imp 6809 6836
imp 587 386
all 6838
imp 3835 1078
imp 6840 89
imp 6841 89
imp 371 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6839 6850
imp 1521 6851
all 6852
spec 1093 5 1687
spec 6853 51 6854
spec 6837 0 6855
imp 384 2953
all 6857
imp 6858 89
imp 428 657
imp 6860 89
imp 6861 89
imp 371 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 2956 6809
imp 3516 6871
imp 6839 89
imp 6873 3846
imp 1521 6874
all 6875
spec 1062 5 1687
spec 6876 0 6877
spec 6872 0 6878
mp 6870 6879 3522
spec 3014 5 3015
mp 1670 6881 1687
mp 2438 6882 2544
intro 6883
= 70 0
imp 6885 89
all 6886
imp 6887 89
= 70 17
imp 6889 89
all 6890
imp 6891 89
spec 6857 5 1687
spec 92 5 1687
mp 6892 6893 6894
spec 102 5 1687
mp 6888 6895 6896
mp 2525 6884 6897
intro 6898
mp 6859 6880 6899
mp 6798 6856 6900
imp 6784 1297
imp 1297 6784
imp 6903 89
imp 6902 6904
spec 1302 5 1687
mp 6903 1687 1687
intro 6907
intro 6908
mp 6905 6906 6909
intro 6910
dne 6911
intro 1687
mp 1297 6912 6913
mp 6784 6901 6914
mp 6702 6782 6915
mp 1372 6916 1687
intro 6917
mp 673 2445 1687
mp 2525 1687 2552
intro 6920
mp 2439 6919 6921
mp 1670 6918 6922
mp 677 1687 6923
intro 6924
imp 2440 677
spec 125 51 1687
spec 6926 1 6927
spec 1357 1 1687
= 239 2197
imp 6930 89
all 6931
imp 6932 89
+ 2202 142
= 17 6934
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 6933 6939
imp 6940 89
imp 6941 89
imp 2194 6942
imp 6943 89
imp 6944 89
imp 371 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
subst 6953 5 51 1687 1687
mp 1356 6929 6954
refl 1
law 6956
subst 1138 1 51 6955 6957
mp 2440 6928 6958
mp 677 1687 6959
intro 6960
mp 6667 6925 6961
intro 6962
dne 6963
intro 6964
intro 6965
gen 6966
gen 6967
mp 1376 6666 6968
intro 6969
= 1377 1331
imp 6971 89
all 6972
imp 6973 89
+ 1336 51
= 17 6975
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6974 6980
imp 6981 89
imp 6982 89
imp 1328 6983
imp 6984 89
imp 6985 89
imp 371 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
= 239 1331
imp 6995 89
all 6996
imp 6997 89
+ 1336 142
= 17 6999
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 6998 7004
imp 7005 89
imp 7006 89
imp 1328 7007
imp 7008 89
imp 7009 89
imp 371 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 1356 119
imp 7018 7019
all 7020
imp 539 1325
all 7022
all 7023
imp 7024 623
imp 7025 89
imp 7026 89
imp 371 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7024 572
imp 7036 89
imp 7037 89
imp 371 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7046 119
imp 7035 7047
all 7048
all 7049
spec 639 51 1687
spec 7050 51 7051
spec 7021 1 7052
spec 7020 51 7053
mp 1356 7054 1687
imp 1292 2953
all 7056
imp 375 1325
all 7058
all 7059
imp 7060 657
imp 7061 89
imp 7062 89
imp 371 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7060 442
imp 7072 89
imp 7073 89
imp 371 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
= 1065 1331
imp 7083 89
all 7084
imp 7085 89
+ 1336 261
= 17 7087
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 7086 7092
imp 7093 89
imp 7094 89
imp 1328 7095
imp 7096 89
imp 7097 89
imp 371 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7057 7106
imp 7082 7107
imp 968 1325
all 7109
all 7110
imp 7111 1044
imp 7112 89
imp 7113 89
imp 371 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 490 1325
all 7123
all 7124
imp 7125 1078
imp 7126 89
imp 7127 89
imp 371 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 1318 7136
imp 7122 7137
all 7138
spec 1093 51 1687
spec 7139 0 7140
spec 7108 0 7141
spec 668 51 1687
mp 7071 7142 7143
imp 7057 1297
imp 1297 7057
imp 7146 89
imp 7145 7147
spec 1311 0 1687
mp 7146 1687 1687
intro 7150
intro 7151
mp 7148 7149 7152
intro 7153
dne 7154
mp 1297 7155 6913
mp 7057 7144 7156
mp 6994 7055 7157
intro 7158
gen 7159
mp 1358 6970 7160
intro 7161
intro 6913
mp 1307 1687 7163
spec 1293 1 1687
mp 1292 7165 1687
intro 7166
intro 7167
gen 7168
intro 7169
mp 1308 7164 7170
intro 7171
gen 7172
mp 1312 7162 7173
intro 7174
mp 1298 1687 7163
mp 1299 7176 7170
intro 7177
gen 7178
mp 1303 7175 7179
intro 7180
spec 1287 1 1687
spec 1286 51 7182
mp 1292 7183 1687
spec 97 1 1687
mp 97 7184 7185
intro 7186
gen 7187
mp 1294 7181 7188
intro 7189
= 17 1
imp 712 7191
imp 136 7192
spec 229 5 1687
spec 7193 1 7194
imp 207 136
imp 1424 7196
spec 1277 5 1687
spec 7197 1 7198
mp 1274 7199 1687
mp 207 7200 1687
mp 123 7195 7201
mp 1404 6569 1687
mp 219 7202 7203
mp 119 1687 7204
intro 7205
subst 119 0 5 6551 1687
intro 7207
= 48 17
imp 7209 89
all 7210
imp 7211 89
spec 1283 5 1687
subst 384 1 0 1687 1687
mp 7212 7213 7214
mp 1403 7208 7215
subst 1138 1 5 7216 6957
mp 119 1687 7217
intro 7218
mp 207 7206 7219
intro 7220
dne 7221
mp 119 1687 7222
intro 7223
subst 1138 1 0 1687 6957
subst 7191 0 1 7225 1687
intro 7226
mp 206 7227 6625
mp 119 1687 7228
intro 7229
mp 1404 7224 7230
intro 7231
dne 7232
intro 7233
intro 7234
gen 7235
gen 7236
mp 1288 7190 7237
intro 7238
subst 3517 48 5 1687 3520
subst 7191 48 0 3518 7240
mp 1403 1687 7241
intro 7242
gen 7243
mp 1281 1687 7244
intro 7245
dne 7246
intro 7247
gen 7248
mp 1284 7239 7249
intro 7250
+ 163 1
= 7252 17
imp 7253 89
all 7254
imp 7255 89
= 128 163
imp 7257 89
all 7258
imp 7259 89
= 143 161
imp 7261 89
all 7262
imp 7263 89
= 162 5
imp 7265 89
all 7266
imp 7267 89
imp 7268 921
imp 7264 7269
spec 5921 70 5922
spec 7270 5 7271
= 143 2275
imp 7273 89
all 7274
imp 7275 89
imp 677 7276
spec 707 17 1687
spec 7277 1 7278
mp 206 1687 6555
intro 7280
mp 2453 6545 7281
mp 677 7279 7282
mp 7260 7272 7283
= 163 1
imp 7285 7268
spec 125 70 1687
spec 7286 5 7287
mp 1271 7288 1687
mp 7256 7284 7289
intro 7290
* 17 0
mul0 17
law 7293
= 163 686
refl 70
law 7296
subst 7295 1 0 1687 7297
subst 7285 7292 0 7294 7298
= 1 163
subst 7300 70 5 1687 7297
subst 7191 70 0 7299 7301
mp 1403 1687 7302
intro 7303
mp 207 7291 7304
mp 132 1687 7305
intro 7306
gen 7307
mp 1273 1687 7308
intro 7309
dne 7310
intro 7311
intro 7312
gen 7313
gen 7314
mp 1278 7251 7315
intro 7316
= 25 150
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 132 7322
+ 540 240
= 184 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 2884
all 7329
all 7330
* 4182 5
s 7332
= 239 7333
imp 7334 89
all 7335
imp 7336 89
* 1 7333
+ 7338 142
= 17 7339
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 7337 7344
imp 7345 89
imp 7346 89
imp 7331 7347
imp 7348 89
imp 7349 89
imp 371 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 3780 2930
all 7359
all 7360
= 429 3787
imp 7362 89
all 7363
imp 7364 89
+ 3792 127
= 17 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 7365 7371
imp 7372 89
imp 7373 89
imp 7361 7374
imp 7375 89
imp 7376 89
imp 371 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
= 8 148
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
imp 921 7390
imp 7391 89
imp 7385 7392
+ 2131 485
= 184 7394
imp 7395 89
all 7396
imp 7397 89
imp 7398 4397
all 7399
all 7400
+ 540 142
s 7402
* 7403 5
s 7404
= 429 7405
imp 7406 89
all 7407
imp 7408 89
* 1 7405
+ 7410 127
= 17 7411
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 7409 7416
imp 7417 89
imp 7418 89
imp 7401 7419
imp 7420 89
imp 7421 89
imp 371 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
+ 240 17
= 8 7431
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
imp 5158 7436
imp 7437 89
imp 7430 7438
all 7439
= 3045 4310
imp 7441 89
all 7442
imp 7443 89
+ 4315 240
= 17 7445
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 7444 7450
imp 7451 89
imp 7452 89
imp 5881 7453
imp 7454 89
imp 7455 89
imp 371 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
+ 2917 485
= 184 7465
imp 7466 89
all 7467
imp 7468 89
imp 7469 6153
all 7470
all 7471
+ 1154 142
s 7473
* 7474 5
s 7475
= 429 7476
imp 7477 89
all 7478
imp 7479 89
* 1 7476
+ 7481 127
= 17 7482
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 7480 7487
imp 7488 89
imp 7489 89
imp 7472 7490
imp 7491 89
imp 7492 89
imp 371 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 1207
all 7502
all 7503
imp 5958 7504
imp 968 4397
all 7506
all 7507
imp 7508 1044
imp 7509 89
imp 7510 89
imp 371 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 1153 6216
all 7520
all 7521
imp 7522 1188
imp 7523 89
imp 7524 89
imp 371 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 1207
all 7534
all 7535
imp 7519 7536
all 7537
spec 1213 240 1687
spec 7538 142 7539
spec 7505 17 7540
mp 7464 7541 1687
spec 7440 1 7542
spec 7393 5 7543
imp 873 2930
all 7545
all 7546
imp 7547 3058
imp 7548 89
imp 7549 89
imp 371 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
= 1 841
refl 143
law 7560
subst 7559 143 127 1687 7561
subst 7558 127 143 7562 1687
mp 7358 7544 7563
mp 132 1687 1687
intro 7565
intro 7566
mp 7323 7564 7567
intro 7568
dne 7569
mp 132 1687 7570
intro 7571
gen 7572
mp 146 1687 7573
intro 7574
dne 7575
intro 7576
intro 7577
intro 7578
gen 7579
gen 7580
gen 7581
gen 7582
gen 7583
mp 1270 7317 7584
intro 7585
imp 3851 1167
all 7587
all 7588
= 429 3858
imp 7590 89
all 7591
imp 7592 89
+ 3863 127
= 17 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7593 7599
imp 7600 89
imp 7601 89
imp 7589 7602
imp 7603 89
imp 7604 89
imp 371 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
+ 127 183
= 8 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 136 7619
imp 7620 89
imp 7613 7621
all 7622
imp 1209 7623
all 7624
imp 3892 553
all 7626
all 7627
= 429 3902
imp 7629 89
all 7630
imp 7631 89
+ 3907 127
= 17 7633
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
imp 7632 7638
imp 7639 89
imp 7640 89
imp 7628 7641
imp 7642 89
imp 7643 89
imp 371 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
= 8 4068
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 123 7657
imp 7658 89
imp 7652 7659
all 7660
ind 1209
imp 7191 136
spec 125 5 1687
spec 7663 1 7664
= 3045 1223
imp 7666 89
all 7667
imp 7668 89
+ 1228 240
= 17 7670
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 7669 7675
imp 7676 89
imp 7677 89
imp 1221 7678
imp 7679 89
imp 7680 89
imp 371 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 5672 7191
imp 7689 7690
imp 5881 4324
imp 7692 89
imp 7693 89
imp 371 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 5905 119
imp 7702 7703
all 7704
imp 539 2930
all 7706
all 7707
imp 7708 623
imp 7709 89
imp 7710 89
imp 371 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7708 572
imp 7720 89
imp 7721 89
imp 371 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 119
imp 7719 7731
all 7732
all 7733
spec 639 127 1687
spec 7734 17 7735
spec 7705 5 7736
spec 7691 1 7737
mp 634 7738 1687
imp 873 1167
all 7740
all 7741
imp 7742 6942
imp 7743 89
imp 7744 89
imp 371 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
subst 7753 4068 17 4071 1687
mp 583 7739 7754
mp 119 7665 7755
mp 123 1687 7756
= 1 2295
spec 125 1 1687
spec 124 2295 7759
subst 1679 5 1 7755 2543
subst 119 5 2295 4080 7761
mp 7758 7760 7762
mp 7656 7757 7763
intro 7764
intro 7765
gen 7766
mp 7661 7662 7767
imp 4136 2884
all 7769
all 7770
= 429 4143
imp 7772 89
all 7773
imp 7774 89
+ 4148 127
= 17 7776
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
imp 7775 7781
imp 7782 89
imp 7783 89
imp 7771 7784
imp 7785 89
imp 7786 89
imp 371 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
spec 5910 150 5911
+ 142 261
= 25 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 5916 7804
imp 7805 89
= 8 3896
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 921 7811
imp 7812 89
imp 380 4640
all 7814
imp 7815 89
+ 240 238
= 8 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 5158 7822
imp 7823 89
imp 7815 209
imp 7816 119
imp 7826 89
imp 7825 7827
s 4132
= 184 7829
imp 7830 89
all 7831
imp 7832 89
imp 7833 2884
all 7834
all 7835
s 4141
* 7837 5
s 7838
= 239 7839
imp 7840 89
all 7841
imp 7842 89
* 1 7839
+ 7844 142
= 17 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 7843 7850
imp 7851 89
imp 7852 89
imp 7836 7853
imp 7854 89
imp 7855 89
imp 371 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 4647 2930
all 7865
all 7866
= 239 4652
imp 7868 89
all 7869
imp 7870 89
+ 4657 142
= 17 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7871 7877
imp 7878 89
imp 7879 89
imp 7867 7880
imp 7881 89
imp 7882 89
imp 371 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 4601 2930
all 7892
all 7893
imp 7894 4622
imp 7895 89
imp 7896 89
imp 371 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 495 4682
all 7906
imp 7907 1136
imp 7907 89
imp 7909 1138
imp 7910 89
imp 7908 7911
imp 7912 89
imp 7905 7913
imp 7891 7914
+ 2131 540
= 184 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 4397
all 7921
all 7922
* 7829 5
s 7924
= 239 7925
imp 7926 89
all 7927
imp 7928 89
* 1 7925
+ 7930 142
= 17 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 7929 7936
imp 7937 89
imp 7938 89
imp 7923 7939
imp 7940 89
imp 7941 89
imp 371 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
s 7916
= 184 7951
imp 7952 89
all 7953
imp 7954 89
imp 7955 4397
all 7956
all 7957
s 7829
* 7959 5
s 7960
= 429 7961
imp 7962 89
all 7963
imp 7964 89
* 1 7961
+ 7966 127
= 17 7967
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 7965 7972
imp 7973 89
imp 7974 89
imp 7958 7975
imp 7976 89
imp 7977 89
imp 371 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
= 59 1149
imp 7987 89
all 7988
imp 7989 89
imp 7990 385
imp 544 7991
all 7992
imp 7993 1136
imp 7993 89
imp 7995 1138
imp 7996 89
imp 7994 7997
imp 7998 89
imp 7986 7999
imp 7950 8000
all 8001
spec 6350 148 6351
spec 8002 1 8003
spec 7915 5 8004
mp 7795 8005 1687
= 1 1526
subst 8007 4480 4484 4594 4591
subst 4487 4484 4480 8008 4534
subst 7558 4481 4480 8009 1687
mp 7864 8006 8010
mp 7826 1687 1687
intro 8012
intro 8013
mp 7828 8011 8014
intro 8015
dne 8016
mp 7816 8017 1687
subst 1679 5 1 8018 2543
= 8 7799
imp 8020 89
all 8021
imp 8022 89
mp 921 1687 1687
= 5042 7799
imp 8025 89
all 8026
imp 8027 89
= 25 5101
imp 8029 89
all 8030
imp 8031 89
imp 5110 123
imp 8032 8033
spec 140 1 1687
spec 139 1200 8035
spec 8034 7614 8036
mp 7810 8037 1687
= 128 261
imp 8039 89
all 8040
imp 8041 89
= 5106 841
imp 8043 89
all 8044
imp 8045 89
imp 921 8046
imp 2396 8047
+ 485 5
= 1976 8049
imp 8050 89
all 8051
imp 8052 89
imp 123 8053
imp 5266 8054
all 8055
spec 1999 127 2000
spec 8056 17 8057
spec 8048 183 8058
spec 107 127 1687
mp 2386 8059 8060
spec 117 17 1687
mp 8042 8061 8062
mp 8028 8038 8063
mp 8023 8024 8064
intro 8065
subst 7824 1 5 8019 8066
mp 7806 1687 8067
intro 8068
mp 7825 1687 1687
intro 8070
intro 8071
mp 7828 8011 8072
intro 8073
dne 8074
mp 7815 8075 1687
subst 1679 5 208 8076 2543
= 7 7799
imp 8078 89
all 8079
imp 8080 89
= 143 6
imp 8082 89
all 8083
imp 8084 89
= 1715 17
imp 8086 89
all 8087
imp 8088 89
imp 123 1719
imp 8089 8090
all 8091
spec 140 127 1687
spec 8092 1 8093
spec 5920 208 8094
mp 921 8095 1687
spec 117 1 1687
mp 117 8096 8097
mp 8085 1687 8098
= 7 6
imp 8100 89
all 8101
imp 8102 89
imp 201 201
imp 2666 8104
imp 123 2674
imp 6283 8106
all 8107
spec 140 208 1687
spec 8108 208 8109
spec 8105 7614 8110
= 208 208
imp 2286 201
spec 125 208 1687
spec 8113 208 8114
refl 208
law 8116
mp 8112 8115 8117
mp 8103 8111 8118
= 3898 7799
imp 8120 89
all 8121
imp 8122 89
= 7 3897
imp 8124 89
all 8125
imp 8126 89
s 5101
= 184 8128
imp 8129 89
all 8130
imp 8131 89
+ 8128 1
= 8133 5
imp 8134 89
all 8135
imp 8136 89
imp 8137 201
imp 8132 8138
s 1200
spec 8108 8140 8109
spec 8139 7614 8141
spec 190 1 1687
spec 189 1200 8143
mp 7810 8144 1687
mp 8127 8142 8145
= 8140 7614
= 3897 1
imp 8148 8137
spec 125 8140 1687
spec 8149 7614 8150
+ 51 5131
= 1 7799
= 7799 1
+ 127 4488
+ 142 1797
= 8156 1
+ 51 1200
+ 51 3896
= 8159 356
refl 8158
law 8161
subst 8160 1200 5131 5141 8162
spec 1819 17 1825
subst 8157 8158 8152 8163 8164
= 7799 143
refl 7614
law 8167
subst 8166 183 4488 4530 8168
subst 8154 8155 8152 8165 8169
subst 8153 7614 8152 8170 8168
+ 5131 51
+ 5061 51
= 8173 1
+ 17 1797
spec 4543 127 4549
+ 17 1805
+ 127 1807
= 8178 128
refl 8177
law 8180
subst 8179 1805 1797 1813 8181
+ 127 143
= 5062 8183
spec 4565 127 4566
spec 8184 51 8185
subst 8174 8177 8175 8182 8186
subst 8174 8175 8152 8176 8187
s 5131
= 1 8173
+ 5131 0
s 8191
+ 5061 0
s 8193
= 8194 208
add0 5131
law 8196
refl 8192
law 8198
subst 8195 8191 5131 8197 8199
addS 5131 0
law 8201
subst 8174 8192 8189 8200 8202
refl 8172
law 8204
subst 8190 8172 8189 8203 8205
= 3897 208
refl 8140
law 8208
subst 8207 1200 5131 5141 8209
subst 8148 8189 8172 8206 8210
subst 8148 8172 8152 8188 8211
subst 8148 8152 7614 8171 8212
mp 8147 8151 8213
mp 8123 8146 8214
mp 8081 8119 8215
mp 8081 8099 8216
intro 8217
subst 7824 208 5 8077 8218
mp 7806 1687 8219
intro 8220
mp 7816 8069 8221
intro 8222
dne 8223
intro 8224
mp 7810 1687 1687
intro 8226
intro 8227
mp 7812 1687 8228
intro 8229
dne 8230
mp 7810 8225 8231
intro 8232
intro 8024
intro 8234
mp 7812 1687 8235
intro 8236
dne 8237
mp 921 8233 8238
intro 8239
imp 7867 4666
imp 8241 89
imp 8242 89
imp 371 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
= 8 5101
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
imp 5158 8256
imp 8257 89
imp 8251 8258
spec 8259 1 1687
mp 7795 8260 1687
mp 7813 8240 8261
mp 7806 1687 8262
intro 8263
gen 8264
mp 7797 7798 8265
intro 8266
dne 8267
intro 8268
gen 8269
intro 8270
gen 8271
mp 7625 7768 8272
intro 8273
gen 8274
gen 8275
gen 8276
mp 1214 7586 8277
intro 8278
= 1695 1110
imp 8280 89
all 8281
imp 8282 89
+ 1115 238
= 17 8284
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
imp 8283 8289
imp 8290 89
imp 8291 89
imp 1107 8292
imp 8293 89
imp 8294 89
imp 371 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
= 239 4265
imp 8304 89
all 8305
imp 8306 89
+ 4270 142
= 17 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8307 8313
imp 8314 89
imp 8315 89
imp 5648 8316
imp 8317 89
imp 8318 89
imp 371 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 5659 119
imp 8327 8328
imp 5695 119
imp 5986 8330
all 8331
spec 7734 183 7735
spec 8332 1 8333
spec 8329 6 8334
mp 1135 8335 1687
imp 644 4291
all 8337
= 1065 4265
imp 8339 89
all 8340
imp 8341 89
+ 4270 261
= 17 8343
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
imp 8342 8348
imp 8349 89
imp 8350 89
imp 5648 8351
imp 8352 89
imp 8353 89
imp 371 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
imp 8338 8362
imp 5672 8363
imp 490 2884
all 8365
all 8366
imp 8367 1078
imp 8368 89
imp 8369 89
imp 371 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 388 8378
imp 3775 8379
all 8380
spec 1093 127 1687
spec 8381 17 8382
spec 8364 5 8383
mp 634 8384 1687
mp 594 8385 1687
mp 8303 8336 8386
intro 8387
mp 1137 1687 8388
imp 1107 4231
imp 8390 89
imp 8391 89
imp 371 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
spec 8329 5 8334
mp 1135 8401 1687
imp 8338 89
imp 8403 5659
imp 5672 8404
imp 8367 524
imp 8406 89
imp 8407 89
imp 371 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 408 8416
imp 3775 8417
all 8418
spec 1062 127 1687
spec 8419 17 8420
spec 8405 5 8421
mp 634 8422 1687
mp 596 8423 1687
mp 8400 8402 8424
intro 8425
mp 1139 8389 8426
intro 8427
intro 8428
intro 8429
gen 8430
gen 8431
gen 8432
gen 8433
mp 1148 8279 8434
intro 8435
imp 535 89
all 8437
imp 8438 89
imp 1097 8439
all 8440
imp 453 89
all 8442
imp 8443 89
ind 1097
spec 8442 0 1687
spec 668 1 1687
mp 668 8446 8447
intro 8448
mp 8444 8445 8449
imp 1135 89
all 8451
imp 8452 89
spec 8451 1 1687
imp 596 1135
imp 583 8455
spec 3006 5 3007
spec 8456 1 8457
mp 1055 8458 1687
mp 1058 8459 1687
mp 535 8454 8460
intro 8461
mp 8453 1687 8462
intro 8463
spec 8451 208 1687
= 1065 1110
imp 8466 89
all 8467
imp 8468 89
+ 1115 261
= 17 8470
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 8469 8475
imp 8476 89
imp 8477 89
imp 1107 8478
imp 8479 89
imp 8480 89
imp 371 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 594 8489
imp 583 8490
imp 2992 1078
imp 8492 89
imp 8493 89
imp 371 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 646 8502
imp 2916 8503
all 8504
spec 1093 17 1687
spec 8505 5 8506
spec 8491 1 8507
mp 1055 8508 1687
mp 1057 8509 1687
mp 1089 8465 8510
intro 8511
mp 8453 1687 8512
intro 8513
mp 1058 8464 8514
intro 8515
dne 8516
mp 8453 1687 8517
intro 8518
gen 8519
mp 1096 1687 8520
intro 8521
dne 8522
intro 8523
gen 8524
mp 8441 8450 8525
gen 8526
mp 1099 8436 8527
intro 8528
= 1710 4265
imp 8530 89
all 8531
imp 8532 89
+ 4270 241
= 17 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 8533 8539
imp 8540 89
imp 8541 89
imp 5648 8542
imp 8543 89
imp 8544 89
imp 371 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
= 7 766
imp 8554 89
all 8555
imp 8556 89
* 1 766
+ 8558 5
= 485 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8557 8564
imp 8565 89
imp 8566 307
imp 4260 8567
all 8568
all 8569
imp 8570 89
imp 8541 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
all 8577
imp 888 307
imp 4340 8579
all 8580
all 8581
imp 8582 89
imp 4359 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
= 540 976
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 974 8596
imp 8597 89
imp 8598 307
imp 968 8599
all 8600
all 8601
imp 8602 89
imp 964 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
all 8611
all 8612
spec 999 5 1687
spec 8613 1 8614
spec 997 261 8615
spec 8591 183 8616
= 1727 4346
imp 8618 89
all 8619
imp 8620 89
+ 4351 486
= 17 8622
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 8621 8627
imp 8628 89
imp 8629 89
imp 5684 8630
imp 8631 89
imp 8632 89
imp 371 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
+ 4344 1
= 8642 6029
imp 8643 89
all 8644
imp 8645 89
+ 6034 1100
= 17 8647
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 8646 8652
imp 8653 89
imp 8654 89
imp 6026 8655
imp 8656 89
imp 8657 89
imp 371 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 6293 8541
= 3045 4265
imp 8668 89
all 8669
imp 8670 89
+ 4270 240
= 17 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 8671 8677
imp 8678 89
imp 6295 8679
imp 8680 89
imp 8667 8681
imp 8682 89
= 127 364
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
imp 362 8688
imp 8689 89
= 240 300
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 298 8695
imp 8696 89
= 240 399
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
imp 397 8702
imp 8703 89
imp 2877 8704
= 240 413
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 412 8710
imp 8711 89
imp 2879 8712
imp 8713 89
imp 8705 8714
imp 8715 89
imp 8697 8716
imp 4340 8717
all 8718
all 8719
= 127 8622
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
imp 8621 8725
imp 8726 89
imp 8727 89
imp 8720 8728
imp 8729 89
imp 8730 89
imp 8690 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
spec 8664 5 1687
spec 8734 1 1687
s 3565
= 356 8739
imp 8740 89
all 8741
imp 8742 89
* 1 8739
+ 8744 0
= 142 8745
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
imp 8743 8750
imp 8751 89
= 356 486
imp 8753 89
all 8754
imp 8755 89
= 356 1100
imp 8757 89
all 8758
imp 8759 89
* 51 142
s 8761
= 7 8762
imp 8763 89
all 8764
imp 8765 89
* 1 8762
+ 8767 5
= 240 8768
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8766 8773
imp 8774 89
s 3563
= 7 8776
imp 8777 89
all 8778
imp 8779 89
* 1 8776
+ 8781 5
= 127 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8780 8787
imp 8788 89
imp 8775 8789
imp 8760 8790
spec 8569 0 1687
spec 8791 0 8792
spec 460 240 1687
mp 8756 8793 8794
mp 8752 8795 1687
mp 371 1687 8796
= 5 376
imp 8798 89
* 391 240
s 8800
= 390 8801
imp 8802 89
all 8803
imp 8804 89
* 1 8801
+ 8806 6
= 485 8807
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
imp 8805 8812
imp 8813 89
+ 391 1
= 8815 4172
imp 8816 89
all 8817
imp 8818 89
= 1065 4336
imp 8820 89
all 8821
imp 8822 89
* 1064 485
s 8824
= 7 8825
imp 8826 89
all 8827
imp 8828 89
* 1 8825
+ 8830 5
= 376 8831
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 8829 8836
imp 8837 89
* 1064 142
s 8839
= 7 8840
imp 8841 89
all 8842
imp 8843 89
* 1 8840
+ 8845 5
= 240 8846
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
imp 8844 8851
imp 8852 89
imp 8838 8853
imp 8823 8854
imp 983 8566
imp 6023 8856
all 8857
spec 8858 6 1687
spec 8855 208 8859
= 1065 6
imp 8861 89
all 8862
imp 8863 89
imp 2674 8864
spec 190 6 1687
spec 8865 376 8866
mp 1218 8867 1687
mp 8819 8860 8868
imp 1160 8814
= 7 8801
imp 8871 89
all 8872
imp 8873 89
+ 8806 5
= 485 8875
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 8874 8880
imp 8881 89
imp 1162 8882
imp 8883 89
imp 8870 8884
= 429 540
imp 8886 89
all 8887
imp 8888 89
* 261 485
s 8890
= 7 8891
imp 8892 89
all 8893
imp 8894 89
* 1 8891
+ 8896 5
= 376 8897
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 8895 8902
imp 8903 89
imp 2875 592
all 8905
= 390 8825
imp 8907 89
all 8908
imp 8909 89
+ 8830 6
= 376 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
imp 8910 8916
imp 8917 89
imp 8906 8918
imp 8906 89
imp 8920 8838
imp 8921 89
imp 8919 8922
imp 8923 89
imp 8904 8924
imp 8889 8925
* 391 376
s 8927
= 390 8928
imp 8929 89
all 8930
imp 8931 89
* 1 8928
+ 8933 6
= 491 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8932 8939
imp 8940 89
imp 2923 8941
= 7 8928
imp 8943 89
all 8944
imp 8945 89
+ 8933 5
= 491 8947
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 8946 8952
imp 8953 89
imp 2925 8954
imp 8955 89
imp 8942 8956
imp 8957 89
imp 983 8958
imp 5928 8959
all 8960
spec 8961 5 1687
spec 8926 1 8962
mp 1218 8963 1687
all 8858
imp 6100 1016
all 8966
all 8967
= 429 4336
imp 8969 89
all 8970
imp 8971 89
imp 348 8904
imp 8972 8973
imp 8968 8974
s 2917
= 184 8976
imp 8977 89
all 8978
imp 8979 89
* 183 540
s 8981
= 7 8982
imp 8983 89
all 8984
imp 8985 89
* 1 8982
+ 8987 5
= 1154 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 8986 8993
imp 8994 89
imp 8995 983
imp 8980 8996
all 8997
all 8998
imp 8566 983
imp 6023 9000
imp 8999 9001
all 9002
* 183 1154
s 9004
= 7 9005
imp 9006 89
all 9007
imp 9008 89
* 1 9005
+ 9010 5
= 2131 9011
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
imp 9009 9016
imp 9017 89
imp 9018 1015
imp 873 9019
all 9020
all 9021
imp 888 1015
imp 1023 9023
imp 9022 9024
all 9025
all 9026
* 183 2131
s 9028
= 7 9029
imp 9030 89
all 9031
imp 9032 89
* 1 9029
+ 9034 5
= 2917 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 9033 9040
imp 9041 89
= 1154 881
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
imp 879 9047
imp 9048 89
imp 9042 9049
imp 873 9050
all 9051
all 9052
= 491 929
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
imp 927 9058
imp 9059 89
imp 9060 8995
imp 1023 9061
imp 9053 9062
all 9063
all 9064
all 9065
* 183 2917
s 9067
= 7 9068
imp 9069 89
all 9070
imp 9071 89
* 1 9068
+ 9073 5
= 4384 9074
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
imp 9072 9079
imp 9080 89
imp 9081 888
imp 873 9082
all 9083
all 9084
imp 1030 9018
imp 1023 9086
imp 9085 9087
all 9088
all 9089
all 9090
all 9091
= 6140 1008
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 1006 9097
imp 9098 89
imp 9099 888
imp 873 9100
all 9101
all 9102
= 2917 881
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 879 9108
imp 9109 89
imp 1030 9110
imp 1023 9111
imp 9103 9112
all 9113
all 9114
all 9115
all 9116
all 9117
spec 1039 240 1687
spec 9118 142 9119
spec 9092 127 9120
spec 9066 17 9121
spec 9027 1100 9122
spec 9003 5 9123
spec 8975 1 9124
mp 8965 9125 1687
mp 4260 9126 1687
mp 307 9127 1687
mp 8566 8964 9128
mp 8870 1687 1687
intro 9130
intro 9131
mp 8885 9129 9132
intro 9133
dne 9134
mp 1160 9135 1687
mp 8814 8869 9136
intro 9137
mp 1161 1687 9138
spec 8855 1 8859
mp 8819 9140 8868
mp 8883 1687 1687
intro 9142
intro 9143
mp 8885 9129 9144
intro 9145
dne 9146
mp 1162 9147 1687
mp 8882 9141 9148
intro 9149
mp 1163 9139 9150
intro 9151
intro 9152
= 25 491
imp 9154 89
all 9155
imp 9156 89
imp 7191 89
imp 9158 2674
imp 136 9159
spec 225 5 1687
spec 9160 376 9161
imp 2730 136
spec 700 5 1687
spec 9163 376 9164
mp 4260 9165 1687
mp 9157 9162 9166
mp 8799 9167 1687
mp 1218 9153 9168
mp 1166 1687 9169
intro 9170
imp 2875 1304
all 9172
* 389 142
s 9174
= 8815 9175
imp 9176 89
all 9177
imp 9178 89
* 1 9175
+ 9180 183
= 240 9181
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
imp 9179 9186
imp 9187 89
imp 9173 9188
imp 9173 89
= 184 9175
imp 9191 89
all 9192
imp 9193 89
+ 9180 17
= 240 9195
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
imp 9194 9200
imp 9201 89
imp 9190 9202
imp 9203 89
imp 9189 9204
imp 9205 89
subst 1679 5 376 1687 2543
imp 1158 385
imp 2875 9208
all 9209
* 6104 142
s 9211
= 390 9212
imp 9213 89
all 9214
imp 9215 89
* 1 9212
+ 9217 6
= 240 9218
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 9216 9223
imp 9224 89
imp 9210 9225
imp 9210 89
= 7 9212
imp 9228 89
all 9229
imp 9230 89
+ 9217 5
= 240 9232
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
imp 9231 9237
imp 9238 89
imp 9227 9239
imp 9240 89
imp 9226 9241
imp 9242 89
* 4172 127
s 9244
= 7 9245
imp 9246 89
all 9247
imp 9248 89
* 1 9245
+ 9250 5
= 142 9251
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
imp 9249 9256
imp 9257 89
= 2195 9245
imp 9259 89
all 9260
imp 9261 89
+ 9250 376
= 142 9263
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 9262 9268
imp 9269 89
+ 4172 1
* 4336 142
s 9272
= 9271 9273
imp 9274 89
all 9275
imp 9276 89
* 1 9273
+ 9278 491
= 240 9279
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 9277 9284
imp 9285 89
= 7 9273
imp 9287 89
all 9288
imp 9289 89
+ 9278 5
= 240 9291
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 9290 9296
imp 9297 89
= 376 1
imp 9298 9299
imp 9286 9300
* 6019 240
s 9302
= 184 9303
imp 9304 89
all 9305
imp 9306 89
* 1 9303
+ 9308 17
= 485 9309
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
imp 9307 9314
imp 9315 89
= 7 9303
imp 9317 89
all 9318
imp 9319 89
+ 9308 5
= 485 9321
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
imp 9320 9326
imp 9327 89
imp 9328 119
imp 9316 9329
all 9330
= 184 8891
imp 9332 89
all 9333
imp 9334 89
+ 8896 17
= 376 9336
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 9335 9341
imp 9342 89
imp 8904 119
imp 9343 9344
all 9345
all 9346
= 491 329
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
imp 327 9352
imp 9353 89
= 491 341
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
imp 340 9359
imp 9360 89
imp 9361 119
imp 9354 9362
all 9363
all 9364
all 9365
spec 354 127 1687
spec 9366 17 9367
spec 9347 376 9368
spec 9331 485 9369
spec 9301 1 9370
* 4172 240
s 9372
= 2195 9373
imp 9374 89
all 9375
imp 9376 89
* 1 9373
+ 9378 376
= 485 9379
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 9377 9384
imp 9385 89
= 9271 4172
imp 9387 89
all 9388
imp 9389 89
+ 4336 1
= 9391 4336
imp 9392 89
all 9393
imp 9394 89
* 4336 485
s 9396
= 7 9397
imp 9398 89
all 9399
imp 9400 89
* 1 9397
+ 9402 5
= 376 9403
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
imp 9401 9408
imp 9409 89
imp 9410 9298
imp 9395 9411
spec 8858 376 1687
spec 9412 485 9413
spec 107 1100 1687
mp 9390 9414 9415
mp 9386 9416 1687
mp 9270 9371 9417
= 184 806
imp 9419 89
all 9420
imp 9421 89
* 1 806
+ 9423 17
= 240 9424
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 9422 9429
imp 9430 89
subst 9431 5 376 1687 1687
mp 9258 9418 9432
subst 9243 485 1 9433 1687
subst 9206 376 5 9207 9434
mp 1166 1687 9435
intro 9436
mp 8799 9171 9437
intro 9438
dne 9439
intro 9440
intro 9441
gen 9442
gen 9443
mp 5648 1687 9444
mp 8541 9445 1687
intro 9446
mp 8544 8797 9447
intro 9448
mp 8547 8738 9449
intro 9450
mp 8736 8737 9451
intro 9452
intro 9453
mp 8667 1687 6913
mp 6293 1687 1687
intro 9456
dne 9457
intro 9458
mp 8680 9455 9459
intro 9460
mp 8683 9454 9461
intro 9462
mp 8570 1687 1687
intro 9464
intro 9465
mp 8572 1687 9466
intro 9467
dne 9468
mp 8570 9463 9469
intro 9470
mp 8541 1687 1687
intro 9472
intro 9473
mp 8572 1687 9474
intro 9475
dne 9476
mp 8541 9471 9477
intro 9478
mp 8573 9479 1687
mp 8666 1687 9480
intro 9481
gen 9482
mp 8575 1687 9483
intro 9484
dne 9485
mp 8641 1687 9486
intro 9487
gen 9488
mp 8578 8617 9489
intro 9490
dne 9491
intro 9492
mp 964 1687 1687
intro 9494
intro 9495
mp 1045 1687 9496
intro 9497
dne 9498
mp 964 9493 9499
intro 9500
mp 1043 1687 1687
intro 9502
intro 9503
mp 1045 1687 9504
intro 9505
dne 9506
mp 1043 9501 9507
intro 9508
mp 1046 1687 1687
intro 9510
intro 9511
mp 1048 1687 9512
intro 9513
dne 9514
mp 1046 9509 9515
intro 9516
mp 371 1687 1687
intro 9518
intro 9519
mp 1048 1687 9520
intro 9521
dne 9522
mp 371 9517 9523
intro 9524
mp 1049 9525 1687
mp 8553 1687 9526
intro 9527
gen 9528
mp 1051 1687 9529
intro 9530
dne 9531
mp 8303 1687 9532
intro 9533
gen 9534
mp 1054 1687 9535
intro 9536
dne 9537
intro 9538
intro 9539
gen 9540
gen 9541
gen 9542
mp 1094 8529 9543
intro 9544
imp 8679 89
imp 5648 9546
imp 9547 89
imp 9548 89
imp 371 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 8679 8571
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
spec 8591 17 8616
= 2025 4346
imp 9566 89
all 9567
imp 9568 89
+ 4351 485
= 17 9570
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
imp 9569 9575
imp 9576 89
imp 9577 89
imp 5684 9578
imp 9579 89
imp 9580 89
imp 371 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
= 2195 6029
imp 9590 89
all 9591
imp 9592 89
+ 6034 376
= 17 9594
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
imp 9593 9599
imp 9600 89
imp 9601 89
imp 6026 9602
imp 9603 89
imp 9604 89
imp 371 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
= 127 9570
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
imp 9569 9618
imp 9619 89
imp 9620 89
imp 8720 9621
imp 9622 89
imp 9623 89
imp 8690 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
spec 9611 5 1687
spec 9627 1 1687
mp 8679 9445 1687
intro 9632
mp 9548 8797 9633
intro 9634
mp 9551 9631 9635
intro 9636
mp 9629 9630 9637
intro 9638
intro 9639
mp 8667 1687 9459
mp 8680 9641 6913
intro 9642
mp 8683 9640 9643
intro 9644
mp 9558 1687 9466
intro 9646
dne 9647
mp 8570 9645 9648
intro 9649
mp 8679 1687 1687
intro 9651
intro 9652
mp 9558 1687 9653
intro 9654
dne 9655
mp 8679 9650 9656
intro 9657
mp 9559 9658 1687
mp 9613 1687 9659
intro 9660
gen 9661
mp 9561 1687 9662
intro 9663
dne 9664
mp 9589 1687 9665
intro 9666
gen 9667
mp 9564 9565 9668
intro 9669
dne 9670
intro 9671
mp 964 9672 9499
intro 9673
mp 1043 9674 9507
intro 9675
mp 1046 9676 9515
intro 9677
mp 371 9678 9523
intro 9679
mp 1049 9680 1687
mp 9557 1687 9681
intro 9682
gen 9683
mp 1051 1687 9684
intro 9685
dne 9686
mp 8400 1687 9687
intro 9688
gen 9689
mp 1054 1687 9690
intro 9691
dne 9692
intro 9693
intro 9694
gen 9695
gen 9696
gen 9697
mp 1063 9545 9698
intro 9699
* 261 376
s 9701
= 7 9702
imp 9703 89
all 9704
imp 9705 89
* 1 9702
+ 9707 5
= 491 9708
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 9706 9713
imp 9714 89
imp 9715 89
all 9716
imp 1015 89
all 9718
imp 9719 89
= 1154 300
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 298 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
all 9730
spec 483 485 1687
spec 9731 240 9732
spec 9720 5 9733
= 184 9702
imp 9735 89
all 9736
imp 9737 89
+ 9707 17
= 491 9739
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 9738 9744
imp 9745 89
* 238 491
s 9747
= 7 9748
imp 9749 89
all 9750
imp 9751 89
* 1 9748
+ 9753 5
= 540 9754
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 9752 9759
imp 9760 89
= 184 769
imp 9762 89
all 9763
imp 9764 89
* 1 769
+ 9766 17
= 485 9767
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 9765 9772
imp 9773 89
= 7 769
imp 9775 89
all 9776
imp 9777 89
+ 9766 5
= 485 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9778 9784
imp 9785 89
* 238 485
s 9787
= 184 9788
imp 9789 89
all 9790
imp 9791 89
* 1 9788
+ 9793 17
= 376 9794
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
imp 9792 9799
imp 9800 89
= 7 9788
imp 9802 89
all 9803
imp 9804 89
+ 9793 5
= 376 9806
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
imp 9805 9811
imp 9812 89
imp 9813 119
imp 9801 9814
s 3392
= 184 9816
imp 9817 89
all 9818
imp 9819 89
* 1 9816
+ 9821 17
= 491 9822
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 9820 9827
imp 9828 89
= 7 9816
imp 9830 89
all 9831
imp 9832 89
+ 9821 5
= 491 9834
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 9833 9839
imp 9840 89
imp 9841 119
imp 9829 9842
all 9843
* 261 491
s 9845
= 184 9846
imp 9847 89
all 9848
imp 9849 89
* 1 9846
+ 9851 17
= 540 9852
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
imp 9850 9857
imp 9858 89
= 7 9846
imp 9860 89
all 9861
imp 9862 89
+ 9851 5
= 540 9864
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 9863 9869
imp 9870 89
imp 9871 119
imp 9859 9872
all 9873
all 9874
= 1154 329
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
imp 327 9880
imp 9881 89
= 1154 341
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
imp 340 9887
imp 9888 89
imp 9889 119
imp 9882 9890
all 9891
all 9892
all 9893
spec 354 240 1687
spec 9894 142 9895
spec 9875 17 9896
spec 9844 1 9897
spec 9815 5 9898
= 429 142
imp 9900 89
all 9901
imp 9902 89
= 239 240
imp 9904 89
all 9905
imp 9906 89
imp 9761 9813
imp 9907 9908
imp 968 8996
all 9910
spec 9911 17 1687
spec 9909 1 9912
mp 9903 9913 1687
mp 9715 9914 1687
mp 9786 9899 9915
mp 9774 9916 1687
subst 9761 1 5 9917 1687
mp 9746 1687 9918
intro 9919
gen 9920
mp 9717 9734 9921
intro 9922
dne 9923
intro 9924
intro 9925
intro 9926
gen 9927
gen 9928
gen 9929
gen 9930
gen 9931
gen 9932
gen 9933
mp 1040 9700 9934
intro 9935
imp 757 716
imp 677 9937
all 9938
+ 7431 1
= 9940 5
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9939 9945
imp 9946 89
imp 9947 89
imp 677 9948
imp 9949 89
imp 9950 89
all 9951
+ 3728 1
= 9953 5
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
imp 719 9958
imp 9959 89
imp 9960 89
imp 677 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
spec 729 128 1687
spec 9966 5 9967
imp 1015 307
imp 539 9969
all 9970
all 9971
imp 9972 89
imp 622 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 983 936
imp 968 9982
all 9983
all 9984
imp 9985 89
all 9986
= 8 240
imp 9988 89
all 9989
imp 9990 89
imp 9991 716
imp 677 9992
all 9993
imp 1015 936
imp 539 9995
all 9996
all 9997
imp 9998 89
all 9999
imp 10000 89
imp 1719 10001
imp 9994 10002
imp 677 10003
= 1985 5
imp 10005 89
all 10006
imp 10007 89
imp 8995 936
imp 873 10009
all 10010
all 10011
imp 10012 89
all 10013
imp 10014 89
imp 10008 10015
imp 719 10016
imp 677 10017
all 10018
= 5288 5
imp 10020 89
all 10021
imp 10022 89
= 2131 881
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
imp 879 10028
imp 10029 89
imp 10030 936
imp 873 10031
all 10032
all 10033
imp 10034 89
all 10035
imp 10036 89
imp 10023 10037
imp 719 10038
imp 677 10039
all 10040
all 10041
spec 949 142 1687
spec 10042 127 10043
spec 10019 17 10044
spec 10004 1 10045
mp 677 10046 1687
mp 9939 10047 1687
= 1701 7431
imp 10049 89
all 10050
imp 10051 89
= 1715 3728
imp 10053 89
all 10054
imp 10055 89
imp 9957 1719
imp 10056 10057
= 1985 17
imp 10059 89
all 10060
imp 10061 89
imp 123 10008
imp 10062 10063
all 10064
spec 140 142 1687
spec 10065 4562 10066
spec 10058 1 10067
= 4562 4562
spec 10050 5 1687
refl 4562
law 10071
mp 10069 10070 10072
intro 10073
mp 10052 10068 10074
mp 9944 10075 1687
mp 5158 10048 10076
imp 8995 307
imp 1218 10078
all 10079
all 10080
imp 10081 89
imp 7677 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
* 241 127
s 10091
= 239 10092
imp 10093 89
all 10094
imp 10095 89
* 1 10092
+ 10097 142
= 5 10098
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
imp 10096 10103
imp 10104 89
= 142 8559
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
imp 8557 10110
imp 10111 89
= 127 8559
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
imp 8557 10117
imp 10118 89
imp 10112 10119
imp 539 10120
all 10121
all 10122
imp 10123 89
imp 10105 10124
imp 10125 89
imp 10126 89
all 10127
imp 9991 384
imp 677 10129
all 10130
= 8 485
imp 10132 89
all 10133
imp 10134 89
imp 10135 591
imp 677 10136
all 10137
* 486 142
s 10139
= 184 10140
imp 10141 89
all 10142
imp 10143 89
* 1 10140
+ 10145 17
= 5 10146
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 10144 10151
imp 10152 89
= 240 881
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
imp 879 10158
imp 10159 89
imp 10160 895
imp 1218 10161
all 10162
all 10163
imp 10164 89
imp 10153 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 712 10170
imp 10138 10171
imp 859 10172
imp 712 587
imp 677 10174
all 10175
= 5 9767
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
imp 9765 10181
imp 10182 89
= 485 976
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
imp 974 10188
imp 10189 89
= 127 976
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 974 10195
imp 10196 89
imp 10190 10197
imp 873 10198
all 10199
all 10200
imp 10201 89
imp 10183 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 757 10207
imp 10176 10208
imp 753 10209
all 10210
spec 911 1 1687
spec 910 5 10212
spec 10211 127 10213
spec 10173 17 10214
mp 673 10215 1687
mp 10131 10216 1687
= 9953 17
imp 10218 89
all 10219
imp 10220 89
= 128 3728
imp 10222 89
all 10223
imp 10224 89
= 143 3731
imp 10226 89
all 10227
imp 10228 89
+ 3731 1
= 10230 5
imp 10231 89
all 10232
imp 10233 89
imp 10234 921
imp 10229 10235
spec 5921 7431 5922
spec 10236 5 10237
+ 17 240
= 10239 7431
spec 10223 240 1687
spec 2246 240 2247
mp 10240 10241 10242
intro 10243
mp 10225 10238 10244
mp 10221 10245 1687
mp 132 10217 10246
= 2025 4310
imp 10248 89
all 10249
imp 10250 89
+ 4315 485
= 17 10252
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
imp 10251 10257
imp 10258 89
imp 9018 307
imp 4305 10260
all 10261
all 10262
imp 10263 89
imp 10259 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
spec 10270 1 1687
imp 1015 10119
imp 539 10274
all 10275
all 10276
imp 10277 89
imp 10105 10278
imp 10279 89
spec 10085 17 1687
mp 10105 1687 1687
= 429 491
imp 10283 89
all 10284
imp 10285 89
= 240 8897
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 8895 10291
imp 10292 89
= 142 8897
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 8895 10298
imp 10299 89
imp 10293 10300
imp 10286 10301
= 240 976
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
imp 974 10307
imp 10308 89
imp 10190 10309
imp 4305 10310
all 10311
spec 10312 5 1687
spec 10302 1 10313
mp 539 10314 1687
* 261 540
s 10316
= 7 10317
imp 10318 89
all 10319
imp 10320 89
* 1 10317
+ 10322 5
= 1154 10323
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
imp 10321 10328
imp 10329 89
imp 10330 10293
imp 10286 10331
imp 9018 10190
imp 4305 10333
all 10334
spec 10335 5 1687
spec 10332 1 10336
mp 539 10337 1687
mp 1015 10338 1687
mp 10112 10315 10339
intro 10340
intro 10341
gen 10342
gen 10343
mp 10277 10282 10344
intro 10345
mp 10280 10281 10346
intro 10347
mp 10087 10273 10348
intro 10349
intro 10350
mp 10123 1687 1687
intro 10352
intro 10353
mp 10125 1687 10354
intro 10355
dne 10356
mp 10123 10351 10357
intro 10358
intro 10282
intro 10360
mp 10125 1687 10361
intro 10362
dne 10363
mp 10105 10359 10364
intro 10365
mp 10126 10366 1687
mp 10272 1687 10367
intro 10368
gen 10369
mp 10128 10247 10370
intro 10371
dne 10372
mp 10090 1687 10373
intro 10374
gen 10375
mp 9987 10077 10376
intro 10377
dne 10378
intro 10379
mp 9944 1687 1687
intro 10381
intro 10382
mp 9946 1687 10383
intro 10384
dne 10385
mp 9944 10380 10386
intro 10387
mp 9939 1687 1687
intro 10389
intro 10390
mp 9946 1687 10391
intro 10392
dne 10393
mp 9939 10388 10394
intro 10395
mp 9947 1687 1687
intro 10397
intro 10398
mp 9949 1687 10399
intro 10400
dne 10401
mp 9947 10396 10402
intro 10403
mp 677 1687 1687
intro 10405
intro 10406
mp 9949 1687 10407
intro 10408
dne 10409
mp 677 10404 10410
intro 10411
mp 9950 10412 1687
mp 9981 1687 10413
intro 10414
gen 10415
mp 9952 9968 10416
intro 10417
dne 10418
gen 10419
gen 10420
gen 10421
gen 10422
mp 1000 9936 10423
intro 10424
= 184 142
imp 10426 89
all 10427
imp 10428 89
imp 983 10119
imp 10429 10430
all 10431
all 10432
imp 10433 89
all 10434
imp 10435 89
imp 712 10436
all 10437
= 25 17
imp 10439 89
all 10440
imp 10441 89
spec 10437 5 1687
spec 107 5 1687
mp 10442 10443 10444
intro 10445
= 184 238
imp 10447 89
all 10448
imp 10449 89
imp 10450 10430
all 10451
all 10452
imp 10453 89
all 10454
imp 10455 89
imp 804 10456
imp 10437 10457
all 10458
imp 375 937
all 10460
all 10461
imp 10462 89
all 10463
imp 10464 89
imp 2451 10465
ind 10437
= 0 300
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
imp 298 10472
imp 10473 89
imp 8566 10474
imp 375 10475
all 10476
all 10477
spec 10463 0 1687
= 184 17
imp 10480 89
all 10481
imp 10482 89
spec 196 5 1687
= 429 0
imp 10485 89
all 10486
imp 10487 89
imp 112 2674
imp 10488 10489
spec 2683 0 2684
spec 10490 5 10491
mp 375 10492 1687
mp 2451 10493 2458
mp 10483 10484 10494
intro 10495
dne 10496
intro 10497
intro 10498
gen 10499
gen 10500
mp 10478 10479 10501
intro 10502
intro 10503
mp 10466 10467 10504
mp 712 1687 1687
= 184 241
imp 10507 89
all 10508
imp 10509 89
imp 1015 895
imp 10510 10511
all 10512
all 10513
imp 10514 89
all 10515
imp 10516 89
imp 8904 89
all 10518
imp 983 89
all 10520
imp 10521 89
= 540 300
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
imp 298 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
all 10532
spec 483 240 1687
spec 10533 142 10534
spec 10522 5 10535
imp 8995 10197
imp 490 10537
all 10538
all 10539
imp 10540 89
all 10541
imp 10542 89
= 184 3527
imp 10544 89
all 10545
imp 10546 89
* 1 3527
+ 10548 17
= 5 10549
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 10547 10554
imp 10555 89
imp 10309 10197
imp 968 10557
all 10558
all 10559
imp 10560 89
imp 10556 10561
imp 10562 89
imp 10563 89
all 10564
imp 9991 644
imp 677 10566
all 10567
* 241 485
s 10569
= 184 10570
imp 10571 89
all 10572
imp 10573 89
* 1 10570
+ 10575 17
= 5 10576
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
imp 10574 10581
imp 10582 89
= 485 1008
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 1006 10588
imp 10589 89
= 127 1008
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
imp 1006 10595
imp 10596 89
imp 10590 10597
imp 539 10598
all 10599
all 10600
imp 10601 89
imp 10583 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 9991 10607
imp 10568 10608
imp 2487 10609
= 356 485
imp 10611 89
all 10612
imp 10613 89
imp 712 380
imp 677 10615
all 10616
= 5 9739
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
imp 9738 10622
imp 10623 89
= 376 8988
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 8986 10629
imp 10630 89
= 127 8988
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 8986 10636
imp 10637 89
imp 10631 10638
imp 873 10639
all 10640
all 10641
imp 10642 89
imp 10624 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10135 10648
imp 10617 10649
imp 10614 10650
all 10651
= 491 881
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
imp 879 10657
imp 10658 89
imp 10659 895
imp 873 10660
all 10661
all 10662
imp 10663 89
imp 869 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
imp 712 10669
imp 862 10670
imp 859 10671
all 10672
all 10673
spec 911 5 1687
spec 10674 127 10675
spec 10652 17 10676
spec 10610 1 10677
mp 753 10678 1687
= 8 376
imp 10680 89
all 10681
imp 10682 89
imp 10683 644
imp 677 10684
spec 10685 1 1687
mp 677 10686 1687
= 143 485
imp 10688 89
all 10689
imp 10690 89
= 25 240
imp 10692 89
all 10693
imp 10694 89
imp 5158 123
imp 10695 10696
spec 139 127 8035
spec 10697 240 10698
mp 757 10699 1687
mp 10691 10700 1687
mp 10135 10687 10701
intro 10702
intro 10703
gen 10704
mp 760 10679 10705
= 1985 142
imp 10707 89
all 10708
imp 10709 89
imp 10023 123
imp 9157 10711
spec 139 485 8035
spec 10712 127 10713
* 238 376
s 10715
= 7 10716
imp 10717 89
all 10718
imp 10719 89
* 1 10716
+ 10721 5
= 491 10722
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 10720 10727
imp 10728 89
= 8 491
imp 10730 89
all 10731
imp 10732 89
imp 10729 10733
= 8 540
imp 10735 89
all 10736
imp 10737 89
imp 1015 10738
all 10739
= 8 1154
imp 10741 89
all 10742
imp 10743 89
imp 9727 10744
all 10745
all 10746
spec 916 485 1687
spec 10747 240 10748
spec 10740 17 10749
spec 10734 1 10750
mp 8904 10751 1687
mp 10683 10714 10752
mp 10710 10753 1687
mp 757 10706 10754
imp 9018 10597
imp 1104 10756
all 10757
all 10758
imp 10759 89
all 10760
imp 10761 89
spec 10760 1 1687
= 5 240
imp 10764 89
= 429 376
imp 10766 89
all 10767
imp 10768 89
= 485 9864
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
imp 9863 10774
imp 10775 89
= 142 9864
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
imp 9863 10781
imp 10782 89
imp 10776 10783
imp 10769 10784
= 240 8988
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
imp 8986 10790
imp 10791 89
imp 10631 10792
imp 1218 10793
all 10794
spec 10795 5 1687
spec 10785 1 10796
mp 968 10797 1687
* 261 1154
s 10799
= 7 10800
imp 10801 89
all 10802
imp 10803 89
* 1 10800
+ 10805 5
= 2131 10806
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10804 10811
imp 10812 89
imp 10813 10776
imp 10769 10814
imp 9042 10631
imp 1218 10816
all 10817
spec 10818 5 1687
spec 10815 1 10819
mp 968 10820 1687
mp 8995 10821 1687
mp 10309 10798 10822
intro 10823
= 25 485
imp 10825 89
all 10826
imp 10827 89
spec 9160 240 9161
spec 9163 240 9164
mp 490 10830 1687
mp 10828 10829 10831
mp 10765 10832 1687
mp 968 10824 10833
mp 10197 1687 10834
intro 10835
* 6 491
s 10837
= 184 10838
imp 10839 89
all 10840
imp 10841 89
* 1 10838
+ 10843 17
= 142 10844
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
imp 10842 10849
imp 10850 89
subst 1679 5 240 1687 2543
* 486 540
s 10853
= 7 10854
imp 10855 89
all 10856
imp 10857 89
* 1 10854
+ 10859 5
= 1154 10860
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
imp 10858 10865
imp 10866 89
* 1100 491
s 10868
= 7 10869
imp 10870 89
all 10871
imp 10872 89
* 1 10869
+ 10874 5
= 142 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 10873 10880
imp 10881 89
= 239 10854
imp 10883 89
all 10884
imp 10885 89
+ 10859 142
= 1154 10887
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
imp 10886 10892
imp 10893 89
* 1100 1154
s 10895
= 3045 10896
imp 10897 89
all 10898
imp 10899 89
* 1 10896
+ 10901 240
= 2131 10902
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 10900 10907
imp 10908 89
= 7 10896
imp 10910 89
all 10911
imp 10912 89
+ 10901 5
= 2131 10914
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
imp 10913 10919
imp 10920 89
imp 10921 5179
imp 10909 10922
* 4172 2131
s 10924
= 184 10925
imp 10926 89
all 10927
imp 10928 89
* 1 10925
+ 10930 17
= 2917 10931
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
imp 10929 10936
imp 10937 89
= 7 10925
imp 10939 89
all 10940
imp 10941 89
+ 10930 5
= 2917 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10942 10948
imp 10949 89
imp 10950 119
imp 10938 10951
all 10952
* 261 2917
s 10954
= 184 10955
imp 10956 89
all 10957
imp 10958 89
* 1 10955
+ 10960 17
= 4384 10961
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
imp 10959 10966
imp 10967 89
= 7 10955
imp 10969 89
all 10970
imp 10971 89
+ 10960 5
= 4384 10973
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
imp 10972 10978
imp 10979 89
imp 10980 119
imp 10968 10981
all 10982
all 10983
= 6140 329
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
imp 327 10989
imp 10990 89
= 6140 341
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
imp 340 10996
imp 10997 89
imp 10998 119
imp 10991 10999
all 11000
all 11001
all 11002
spec 354 540 1687
spec 11003 491 11004
spec 10984 240 11005
spec 10953 127 11006
spec 10923 1 11007
mp 10894 11008 1687
mp 10867 11009 1687
subst 10882 127 1 11010 1687
intro 11011
* 6 1154
s 11013
= 184 11014
imp 11015 89
all 11016
imp 11017 89
* 1 11014
+ 11019 17
= 2131 11020
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
imp 11018 11025
imp 11026 89
= 1 485
refl 240
law 11029
subst 11028 240 5 10852 11030
subst 11027 5 240 11031 1687
mp 10867 11012 11032
subst 10851 240 5 10852 11033
mp 10197 1687 11034
intro 11035
mp 10765 10836 11036
intro 11037
dne 11038
intro 11039
intro 11040
gen 11041
gen 11042
mp 10540 10763 11043
intro 11044
intro 11045
mp 10560 1687 1687
intro 11047
intro 11048
mp 10562 1687 11049
intro 11050
dne 11051
mp 10560 11046 11052
intro 11053
mp 10556 1687 1687
intro 11055
intro 11056
mp 10562 1687 11057
intro 11058
dne 11059
mp 10556 11054 11060
intro 11061
mp 10563 11062 1687
mp 10762 1687 11063
intro 11064
gen 11065
mp 10565 10755 11066
intro 11067
dne 11068
mp 10543 1687 11069
intro 11070
gen 11071
mp 10519 10536 11072
intro 11073
dne 11074
mp 10517 1687 11075
intro 11076
gen 11077
mp 10435 10506 11078
intro 11079
dne 11080
intro 11081
= 25 183
imp 11083 89
all 11084
imp 11085 89
imp 201 123
imp 11086 11087
spec 139 208 8035
spec 11088 17 11089
mp 117 11090 8097
mp 804 11091 1687
mp 712 11082 11092
intro 11093
intro 11094
gen 11095
mp 10459 10505 11096
mp 10438 10446 11097
intro 11098
intro 11099
intro 11100
gen 11101
gen 11102
gen 11103
gen 11104
mp 950 10425 11105
intro 11106
mp 304 1687 1687
intro 11108
intro 11109
mp 306 1687 11110
intro 11111
dne 11112
+ 5 299
= 11114 142
spec 10693 299 1687
* 5 323
+ 17 11117
= 11118 1
subst 2511 142 300 1687 2513
spec 3639 299 3640
subst 11119 300 142 11120 11121
mp 11115 11116 11122
intro 11123
mp 10695 1687 11124
intro 11125
gen 11126
mp 303 11113 11127
intro 11128
dne 11129
intro 11130
gen 11131
gen 11132
gen 11133
gen 11134
mp 917 11107 11135
intro 11136
= 7 142
imp 11138 89
all 11139
imp 11140 89
* 6 240
s 11142
* 11143 1
* 3527 17
s 11145
= 11144 11146
imp 11147 89
all 11148
imp 11149 89
imp 11141 11150
all 11151
imp 11152 89
all 11153
imp 219 587
imp 677 11155
all 11156
* 6 485
s 11158
* 11159 1
* 8891 17
s 11161
= 11160 11162
imp 11163 89
all 11164
imp 11165 89
imp 804 11166
all 11167
imp 11168 89
all 11169
imp 11170 89
imp 11157 11171
imp 753 11172
spec 821 17 1687
spec 11173 5 11174
mp 859 11175 1687
mp 862 11176 1687
= 429 3527
imp 11178 89
all 11179
imp 11180 89
+ 10548 127
= 5 11182
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 11181 11187
imp 11188 89
imp 983 10197
imp 968 11190
all 11191
all 11192
imp 11193 89
imp 11189 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
* 323 5
s 11200
* 322 240
+ 11202 17
* 11201 11203
+ 240 11204
= 11205 329
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
imp 327 11210
imp 11211 89
* 10570 127
s 11213
* 10569 376
+ 11215 142
* 11214 11216
+ 376 11217
= 11218 881
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
imp 879 11223
imp 11224 89
imp 888 11225
imp 873 11226
all 11227
all 11228
imp 11229 89
imp 11212 11230
imp 11231 89
s 308
* 293 142
+ 11234 5
* 11233 11235
+ 142 11236
spec 11197 11237 1687
= 25 322
imp 11239 89
all 11240
imp 11241 89
spec 2731 293 2732
= 143 322
imp 11244 89
all 11245
imp 11246 89
= 25 142
imp 11248 89
all 11249
imp 11250 89
= 128 240
imp 11252 89
all 11253
imp 11254 89
imp 5158 136
imp 11255 11256
all 5918
spec 140 5 1687
spec 11258 127 11259
spec 11257 293 11260
mp 11251 11261 1687
+ 8761 1
= 11263 322
imp 11264 89
all 11265
imp 11266 89
= 143 8761
imp 11268 89
all 11269
imp 11270 89
* 51 240
= 1701 11272
imp 11273 89
all 11274
imp 11275 89
+ 11272 1
= 11277 5
imp 11278 89
all 11279
imp 11280 89
imp 11281 5158
imp 11276 11282
spec 8092 3565 8093
spec 11283 293 11284
= 127 3565
spec 5180 3565 5181
= 1 8761
spec 56 127 1687
refl 3565
law 11290
subst 11288 3565 127 11289 11291
mp 11286 11287 11292
mp 11271 11285 11293
= 356 261
imp 11295 89
all 11296
imp 11297 89
= 356 238
imp 11299 89
all 11300
imp 11301 89
= 11277 246
imp 11303 89
all 11304
imp 11305 89
imp 5158 11306
imp 11302 11307
= 356 241
imp 11309 89
all 11310
imp 11311 89
+ 3563 1
= 11313 557
imp 11314 89
all 11315
imp 11316 89
imp 123 11317
imp 11312 11318
all 11319
= 11313 163
imp 11321 89
all 11322
imp 11323 89
imp 123 11324
imp 859 11325
all 11326
all 11327
spec 172 51 1687
spec 11328 183 11329
spec 11320 127 11330
spec 11308 127 11331
spec 460 17 1687
mp 11298 11332 11333
mp 2386 11334 8060
mp 11267 11294 11335
mp 11247 11262 11336
mp 11242 11243 11337
mp 327 1687 11338
* 1 11235
+ 11340 142
* 11341 294
+ 11342 5
= 11237 11343
spec 11207 11341 1687
s 836
* 11346 11203
+ 240 11347
* 1 11203
+ 11349 240
* 11350 323
+ 11351 17
= 11348 11352
* 3527 1
s 11354
* 3526 485
+ 11356 5
* 11355 11357
+ 485 11358
* 1 11357
+ 11360 485
* 11361 3527
+ 11362 5
= 11359 11363
all 11364
* 10570 1
s 11366
* 10569 17
+ 11368 5
* 11367 11369
+ 17 11370
* 1 11369
+ 11372 17
* 11373 10570
+ 11374 5
= 11371 11375
all 11376
all 11377
spec 834 293 1687
spec 11378 142 11379
spec 11365 5 11380
spec 11353 1 11381
mp 11344 11345 11382
intro 11383
mp 11209 11339 11384
intro 11385
mp 11212 1687 11386
* 875 1
= 11388 11217
imp 11389 89
all 11390
imp 11391 89
* 9702 1
= 11393 5
imp 11394 89
all 11395
imp 11396 89
+ 491 5
= 11398 9739
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 9738 11403
imp 11404 89
imp 11397 11405
imp 9746 11406
+ 11356 127
* 11146 11408
= 184 9748
imp 11410 89
all 11411
imp 11412 89
+ 9753 17
= 540 11414
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 11413 11419
imp 11420 89
* 9748 1
= 11422 5
imp 11423 89
all 11424
imp 11425 89
+ 540 5
= 11427 11414
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
imp 11413 11432
imp 11433 89
imp 11426 11434
imp 11421 11435
all 11436
= 184 10317
imp 11438 89
all 11439
imp 11440 89
+ 10322 17
= 1154 11442
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
imp 11441 11447
imp 11448 89
* 10317 1
= 11450 5
imp 11451 89
all 11452
imp 11453 89
+ 1154 5
= 11455 11442
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
imp 11441 11460
imp 11461 89
imp 11454 11462
imp 11449 11463
all 11464
all 11465
= 2131 329
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
imp 327 11471
imp 11472 89
+ 2131 5
= 11474 329
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
imp 327 11479
imp 11480 89
imp 840 11481
imp 11473 11482
all 11483
all 11484
all 11485
spec 854 485 1687
spec 11486 240 11487
spec 11466 5 11488
spec 11437 1 11489
spec 11407 11409 11490
mp 888 11491 1687
= 11388 11214
imp 11493 89
all 11494
imp 11495 89
* 486 376
s 11497
* 11498 142
s 11499
= 11393 11500
imp 11501 89
all 11502
imp 11503 89
* 11500 5
= 11393 11505
imp 11506 89
all 11507
imp 11508 89
imp 11504 11509
= 11422 17
imp 11511 89
all 11512
imp 11513 89
= 11422 69
imp 11515 89
all 11516
imp 11517 89
imp 11514 11518
all 11519
spec 697 11143 1687
spec 11520 11146 11521
spec 11510 11408 11522
= 7 485
imp 11524 89
all 11525
imp 11526 89
* 6 376
s 11528
* 11529 1
= 11530 11500
imp 11531 89
all 11532
imp 11533 89
imp 11527 11534
spec 11535 5 1687
mp 873 11536 1687
mp 11496 11523 11537
mp 11392 11492 11538
intro 11539
intro 11540
gen 11541
gen 11542
mp 11229 11387 11543
intro 11544
mp 11232 11238 11545
intro 11546
mp 11199 1687 11547
intro 11548
gen 11549
mp 11154 11177 11550
intro 11551
dne 11552
intro 11553
intro 11554
intro 11555
gen 11556
gen 11557
gen 11558
gen 11559
mp 912 11137 11560
intro 11561
mp 327 1687 1687
intro 11563
intro 11564
mp 335 1687 11565
intro 11566
dne 11567
mp 327 1687 11568
mp 333 1687 1687
intro 11570
intro 11571
mp 335 1687 11572
intro 11573
dne 11574
= 1975 11182
imp 11576 89
all 11577
imp 11578 89
= 11354 17
imp 11580 89
all 11581
+ 10575 142
= 4181 11583
imp 11584 89
all 11585
imp 11586 89
* 8 3527
+ 11588 127
= 1975 11589
spec 11585 8 1687
* 18 10570
+ 11592 142
= 2245 11593
* 5 3527
+ 11595 127
= 1 376
refl 485
law 11598
subst 11597 485 11596 1687 11599
* 17 10570
+ 11601 142
+ 11602 1
= 11603 11593
* 10570 5
= 1 11605
refl 11354
law 11607
subst 11606 11354 17 1687 11608
subst 3018 17 11354 11609 3020
+ 11602 11605
= 11611 1
* 142 240
* 1 11613
* 1 240
* 5 11613
* 5 240
+ 11617 127
+ 11616 11618
+ 5 11619
+ 11615 11620
+ 11614 11621
+ 1 11622
= 1 11593
= 11593 1
+ 11616 11617
+ 5 11626
+ 11615 11627
+ 11614 11628
+ 1 11629
+ 11630 127
* 5 6390
* 5 485
* 17 6390
* 17 485
+ 11634 11635
+ 17 11636
+ 11633 11637
+ 11632 11638
+ 5 11639
+ 11640 142
= 11641 1
+ 11629 127
+ 1 11643
+ 11639 142
+ 5 11645
= 11646 8
= 11645 1
+ 11628 127
+ 11614 11649
+ 11638 142
+ 11632 11651
+ 11632 1
= 11652 11653
= 11651 1
+ 11627 127
+ 11615 11656
+ 11637 142
+ 11633 11658
+ 11633 1
= 11659 11660
= 11658 1
+ 11626 127
+ 5 11663
+ 11636 142
+ 17 11665
= 11666 25
+ 11636 1
+ 11635 1
+ 11634 11669
= 11668 11670
* 485 376
* 127 11672
+ 11673 5
+ 11674 1
+ 11673 8
= 11675 11676
all 11677
spec 23 11616 1687
spec 11678 11617 11679
spec 11671 127 11680
refl 11664
law 11682
subst 11667 11663 11619 11681 11683
+ 11637 1
+ 17 11668
= 11685 11686
+ 127 8
= 174 11688
all 11689
spec 23 5 1687
spec 11690 11626 11691
spec 11687 127 11692
subst 11662 11664 11620 11684 11693
refl 11657
law 11695
subst 11661 11656 11620 11694 11696
+ 11638 1
+ 11633 11685
= 11698 11699
* 17 376
+ 11701 5
+ 11702 1
+ 11701 8
= 11703 11704
all 11705
spec 23 11615 1687
spec 11706 11627 11707
spec 11700 127 11708
subst 11655 11657 11621 11697 11709
refl 11650
law 11711
subst 11654 11649 11621 11710 11712
+ 11639 1
+ 11632 11698
= 11714 11715
* 17 11672
+ 11717 5
+ 11718 1
+ 11717 8
= 11719 11720
all 11721
spec 23 11614 1687
spec 11722 11628 11723
spec 11716 127 11724
subst 11648 11650 11622 11713 11725
refl 11644
law 11727
subst 11647 11643 11622 11726 11728
+ 11640 1
+ 5 11714
= 11730 11731
spec 22 11629 4835
spec 11732 127 11733
subst 11642 11644 11623 11729 11734
= 11593 1810
= 11592 1
+ 11613 240
+ 51 11738
* 13 11739
+ 5 17
+ 6390 485
+ 51 11742
* 11741 11743
= 11744 1
+ 11614 11615
+ 1 11746
+ 11747 11627
+ 11632 11633
+ 5 11749
+ 11750 11637
= 11751 1
+ 11746 11627
+ 1 11753
+ 11749 11637
+ 5 11755
= 11756 8
+ 11749 1
+ 11632 11660
= 11758 11759
spec 11722 11615 11723
spec 11760 11627 11761
refl 11754
law 11763
subst 11757 11753 11629 11762 11764
+ 11750 1
+ 5 11758
= 11766 11767
spec 22 11746 4835
spec 11768 11627 11769
subst 11752 11754 11630 11765 11770
* 1 11739
* 5 11739
+ 11772 11773
* 5 11743
* 17 11743
+ 11775 11776
= 11777 1
+ 11747 11773
+ 11750 11776
= 11780 11766
= 11776 1
* 5 51
* 5 11738
+ 11783 11784
* 17 11742
+ 2249 11786
= 11787 1
+ 5 11784
+ 17 11786
= 11790 25
+ 6390 1
* 17 11792
+ 11634 70
= 11793 11794
* 127 8
+ 163 686
= 11796 11797
all 11798
spec 74 5 1687
spec 11799 11613 11800
spec 11795 240 11801
refl 11789
law 11803
subst 11791 11784 11626 11802 11804
+ 1 11786
= 11787 11806
spec 53 5 1687
refl 11785
law 11809
subst 11807 11783 5 11808 11810
subst 11788 11789 11627 11805 11811
= 2241 2250
spec 11799 51 11800
spec 11813 11738 11814
subst 11782 11785 11627 11812 11815
refl 11779
law 11817
subst 11781 11773 11627 11816 11818
+ 1 11776
= 11777 11820
= 11775 1
* 1 11738
+ 52 11823
* 5 11742
+ 11783 11825
= 11826 1
+ 1 11823
+ 5 11825
= 11829 8
* 5 11792
+ 11632 59
= 11831 11832
spec 74 1 1687
spec 73 11613 11834
spec 11833 240 11835
refl 11828
law 11837
subst 11830 11823 11746 11836 11838
+ 1 11825
= 11826 11840
spec 53 1 1687
refl 11824
law 11843
subst 11841 52 1 11842 11844
subst 11827 11828 11747 11839 11845
* 5 356
+ 11783 59
= 11847 11848
spec 73 51 11834
spec 11849 11738 11850
subst 11822 11824 11747 11846 11851
refl 11774
law 11853
subst 11821 11772 11747 11852 11854
subst 11778 11779 11748 11819 11855
* 11741 1
+ 59 70
= 11857 11858
spec 80 1 1687
spec 79 5 11860
spec 11859 11739 11861
subst 11745 11774 11748 11856 11862
subst 11745 11748 11630 11771 11863
* 13 3527
* 11741 10570
= 11866 11857
= 10570 1
+ 11738 51
+ 11742 51
= 11870 1
+ 11613 2736
+ 6390 356
+ 51 11792
= 11873 11874
+ 11672 8
+ 11672 1
+ 5 11877
= 11876 11878
all 11879
spec 34 11613 1687
spec 11880 51 11881
spec 11875 240 11882
+ 11613 4552
+ 485 51
+ 6390 11885
= 11886 11792
+ 1 485
= 1715 11888
spec 15 240 1687
spec 11889 51 11890
refl 11884
law 11892
subst 11887 4552 2736 11891 11893
+ 11742 1
+ 6390 1715
= 11895 11896
+ 11672 5
+ 11898 1
= 11899 11876
all 11900
spec 23 11613 1687
spec 11901 240 11902
spec 11897 51 11903
subst 11871 11884 11872 11894 11904
subst 11871 11872 11739 11883 11905
s 11738
= 1 11870
+ 11738 0
s 11909
+ 11742 0
s 11911
= 11912 208
add0 11738
law 11914
refl 11910
law 11916
subst 11913 11909 11738 11915 11917
addS 11738 0
law 11919
subst 11871 11910 11907 11918 11920
refl 11869
law 11922
subst 11908 11869 11907 11921 11923
= 10570 208
= 10569 1
* 1851 240
* 2736 485
= 11928 1
+ 240 11613
spec 11889 11613 11890
+ 11272 11613
* 51 485
+ 11933 6390
+ 1 6390
= 11934 11935
spec 56 240 1687
refl 11932
law 11938
subst 11936 11272 240 11937 11939
* 2736 1
+ 55 5037
= 11941 11942
spec 3576 142 3577
spec 11943 240 11944
subst 11929 11932 11930 11940 11945
subst 11929 11930 11738 11931 11946
* 1 485
= 10569 11948
= 241 1
= 1 4552
= 4552 1
= 3900 208
add0 142
law 11954
refl 1890
law 11956
subst 11953 1889 142 11955 11957
addS 142 0
law 11959
subst 11952 1890 238 11958 11960
refl 1807
law 11962
subst 11951 1807 238 11961 11963
subst 11950 1807 1851 4555 11964
refl 3526
law 11966
subst 11949 238 1851 11965 11967
subst 11926 11927 11738 11947 11968
refl 3527
law 11970
subst 11925 3526 11738 11969 11971
subst 11868 11907 11869 11924 11972
subst 11868 11869 11739 11906 11973
refl 11865
law 11975
subst 11867 3527 11739 11974 11976
= 11592 10575
spec 3639 1 3640
refl 11588
law 11980
subst 11978 8 13 11979 11981
subst 11737 11865 11740 11977 11982
subst 11737 11740 11630 11864 11983
refl 11589
law 11985
subst 11736 11588 11630 11984 11986
subst 11625 11631 11623 11735 11987
subst 11624 11589 11623 11988 11986
+ 11620 11747
+ 11635 142
+ 11634 11991
+ 17 11992
+ 11993 11750
= 11994 1
+ 11615 11619
+ 11614 11996
+ 1 11997
+ 5 11998
+ 11633 11992
+ 11632 12000
+ 5 12001
+ 17 12002
= 12003 1
+ 5 11997
+ 1 12005
+ 17 12001
+ 5 12007
= 12008 8
= 12007 1
+ 5 11996
+ 11614 12011
+ 17 12000
+ 11632 12013
= 12014 11653
+ 17 11660
+ 11633 25
= 12016 12017
+ 5 128
= 11688 12019
all 12020
spec 34 5 1687
spec 12021 11615 12022
spec 12018 11619 12023
refl 12012
law 12025
subst 12015 12011 11621 12024 12026
+ 17 11653
+ 11632 25
= 12028 12029
spec 12021 11614 12022
spec 12030 11996 12031
subst 12010 12012 11622 12027 12032
refl 12006
law 12034
subst 12009 12005 11622 12033 12035
spec 12021 1 12022
spec 32 11997 12037
subst 12004 12006 11623 12036 12038
+ 11619 11747
+ 5 12040
+ 11992 11750
+ 17 12042
= 12043 25
= 12042 1
+ 11615 11618
+ 11614 12046
+ 1 12047
+ 11616 12048
+ 11633 11991
+ 11632 12050
+ 5 12051
+ 11634 12052
= 12053 1
+ 11616 12047
+ 1 12055
+ 11634 12051
+ 5 12057
= 12058 8
= 12057 1
+ 11616 12046
+ 11614 12061
+ 11634 12050
+ 11632 12063
= 12064 11653
+ 11634 11660
+ 11634 1
+ 11633 12067
= 12066 12068
+ 11673 1
+ 5 12070
= 11676 12071
all 12072
spec 34 11616 1687
spec 12073 11615 12074
spec 12069 11618 12075
refl 12062
law 12077
subst 12065 12061 11996 12076 12078
+ 11634 11653
+ 11632 12067
= 12080 12081
spec 12073 11614 12074
spec 12082 12046 12083
subst 12060 12062 11997 12079 12084
refl 12056
law 12086
subst 12059 12055 11997 12085 12087
+ 11634 8
+ 5 12067
= 12089 12090
spec 12073 1 12074
spec 12091 12047 12092
subst 12054 12056 11998 12088 12093
+ 11618 11747
+ 11616 12095
+ 11991 11750
+ 11634 12097
= 12098 12067
= 12097 1
+ 11615 127
+ 11614 12101
+ 1 12102
+ 11617 12103
+ 11633 142
+ 11632 12105
+ 5 12106
+ 11635 12107
= 12108 1
+ 11617 12102
+ 1 12110
+ 11635 12106
+ 5 12112
= 12113 8
= 12112 1
+ 11617 12101
+ 11614 12116
+ 11635 12105
+ 11632 12118
= 12119 11653
+ 11635 11660
+ 11633 11669
= 12121 12122
+ 3348 8
+ 3348 1
+ 5 12125
= 12124 12126
all 12127
spec 34 11617 1687
spec 12128 11615 12129
spec 12123 127 12130
refl 12117
law 12132
subst 12120 12116 12046 12131 12133
+ 11635 11653
+ 11632 11669
= 12135 12136
spec 12128 11614 12129
spec 12137 12101 12138
subst 12115 12117 12047 12134 12139
refl 12111
law 12141
subst 12114 12110 12047 12140 12142
+ 11635 8
+ 5 11669
= 12144 12145
spec 12128 1 12129
spec 12146 12102 12147
subst 12109 12111 12048 12143 12148
+ 127 11747
+ 11617 12150
+ 142 11750
+ 11635 12152
= 12153 11669
= 12152 1
+ 127 11746
+ 1 12156
+ 142 11749
+ 5 12158
= 12159 8
= 12158 1
+ 127 11615
+ 11614 12162
+ 142 11633
+ 11632 12164
= 12165 11653
spec 1811 11615 1812
refl 12163
law 12168
subst 12166 12162 12101 12167 12169
+ 142 11653
+ 11632 143
= 12171 12172
spec 1823 11614 1824
spec 12173 11615 12174
subst 12161 12163 12102 12170 12175
refl 12157
law 12177
subst 12160 12156 12102 12176 12178
spec 1823 1 1824
spec 4546 11746 12180
subst 12155 12157 12103 12179 12181
refl 12151
law 12183
subst 12154 12150 12103 12182 12184
+ 11991 1
+ 11635 143
= 12186 12187
+ 3348 5
+ 12189 1
= 12190 12124
all 12191
spec 23 11617 1687
spec 12192 127 12193
spec 12188 11747 12194
subst 12100 12151 12104 12185 12195
subst 12100 12104 12048 12149 12196
refl 12096
law 12198
subst 12099 12095 12048 12197 12199
+ 11992 1
+ 11634 12186
= 12201 12202
spec 11678 11618 11679
spec 12203 11747 12204
subst 12045 12096 12049 12200 12205
subst 12045 12049 11998 12094 12206
refl 12041
law 12208
subst 12044 12040 11998 12207 12209
+ 11993 1
+ 17 12201
= 12211 12212
spec 11690 11619 11691
spec 12213 11747 12214
subst 11995 12041 11999 12210 12215
subst 11995 11999 11623 12039 12216
+ 11620 11354
+ 11993 11605
= 12219 12211
= 11605 1
* 11739 1
* 11743 5
= 12223 1
* 11738 1
+ 55 12225
* 11742 5
+ 357 12227
= 12228 1
+ 1 12225
+ 5 12227
= 12231 8
= 12227 1
* 11613 1
+ 12234 5037
* 6390 5
+ 12236 5267
= 12237 1
+ 11614 5037
+ 11632 5267
= 12240 11653
= 5047 11948
spec 66 240 1687
spec 12242 1 12243
refl 12239
law 12245
subst 12241 5037 11615 12244 12246
= 12237 5333
= 12236 1
* 142 11615
* 240 11633
= 12251 1
* 1 142
* 12253 240
* 11617 1
* 5 5037
= 12255 12256
spec 86 1 1687
spec 85 142 12258
spec 12257 240 12259
* 2276 240
* 2398 485
= 12262 11948
= 5037 11615
spec 66 142 1687
spec 12264 1 12265
refl 12261
law 12267
subst 12263 2276 12253 12266 12268
= 1 12262
* 2398 1
* 240 59
= 12271 12272
spec 6510 1 6511
spec 12273 240 12274
subst 12270 12261 12250 12275 12268
subst 12252 12261 12254 12269 12276
subst 12252 12254 11614 12260 12277
* 142 5037
* 240 5267
= 12280 5037
refl 12279
law 12282
subst 12281 5037 11615 12244 12283
* 6390 1
* 240 5047
= 12285 12286
spec 6510 240 6511
spec 12287 1 12288
subst 12249 12279 12250 12284 12289
subst 12249 12250 11614 12278 12290
refl 12235
law 12292
subst 12248 12234 11614 12291 12293
subst 12238 12239 11746 12247 12294
* 11742 1
+ 12285 5047
= 12296 12297
* 11898 1
* 11672 1
+ 12300 59
= 12299 12301
all 12302
spec 80 11613 1687
spec 12303 240 12304
spec 12298 1 12305
subst 12233 12235 11746 12295 12306
refl 12230
law 12308
subst 12232 12225 11746 12307 12309
+ 1 12227
= 12228 12311
spec 56 1 1687
refl 12226
law 12314
subst 12312 55 1 12313 12315
subst 12229 12230 11747 12310 12316
* 11743 1
+ 55 12296
= 12318 12319
spec 3576 11738 3577
spec 12320 1 12321
subst 12224 12226 11747 12317 12322
= 11605 64
subst 12324 3527 11739 11974 11608
subst 12221 12222 11747 12323 12325
refl 12218
law 12327
subst 12220 11354 11747 12326 12328
+ 1 11605
= 11611 12330
= 11602 1
= 11602 1810
= 11601 1
= 11601 70
refl 11595
law 12336
subst 12335 3527 11739 11974 12337
subst 12334 11773 11627 11816 12338
refl 11596
law 12340
subst 12333 11595 11627 12339 12341
subst 12332 11656 11620 11694 12342
+ 11596 11354
refl 12344
law 12345
subst 12331 11596 11620 12343 12346
subst 11612 12218 11990 12329 12347
subst 11612 11990 11623 12217 12348
subst 11612 11623 11589 11989 12349
subst 11604 11354 17 11610 12350
subst 11594 11596 485 11600 12351
mp 11590 11591 12352
intro 12353
mp 11587 1687 12354
intro 12355
gen 12356
mp 11582 1687 12357
intro 12358
dne 12359
mp 11579 1687 12360
intro 12361
gen 12362
mp 332 11575 12363
intro 12364
dne 12365
mp 845 11569 12366
intro 12367
intro 12368
intro 12369
gen 12370
gen 12371
gen 12372
gen 12373
gen 12374
mp 855 11562 12375
intro 12376
+ 2365 17
* 951 12378
+ 127 12379
= 12380 1
* 1 3554
* 1 2475
* 127 127
* 17 12384
* 1 12385
+ 17 2475
+ 5 12387
+ 12386 12388
+ 12383 12389
+ 12382 12390
+ 64 12391
* 5 12378
+ 12393 127
* 12394 238
+ 12395 17
= 1 12396
= 12396 1
+ 12386 12387
+ 12383 12399
+ 12382 12400
+ 64 12401
+ 12402 5
* 17 142
* 5 12404
* 5 1566
* 142 142
* 127 12407
* 5 12408
+ 127 1566
+ 12409 12410
+ 12406 12411
+ 12405 12412
+ 2472 12413
+ 12414 17
= 12415 1
+ 12401 5
+ 64 12417
+ 12413 17
+ 2472 12419
+ 2472 1
= 12420 12421
= 12419 1
+ 12400 5
+ 12382 12424
+ 12412 17
+ 12405 12426
+ 12405 1
= 12427 12428
= 12426 1
+ 12399 5
+ 12383 12431
+ 12411 17
+ 12406 12433
+ 12406 1
= 12434 12435
= 12433 1
+ 12387 5
+ 12386 12438
+ 12410 17
+ 12409 12440
+ 12409 1
= 12441 12442
= 12440 1
+ 5 2475
+ 17 12445
+ 127 25
+ 17 128
= 12447 12448
spec 4547 5 4548
spec 12449 2475 12450
+ 2475 5
+ 17 12452
+ 1566 17
+ 127 12454
= 12455 128
+ 1566 1
+ 1 1566
= 12457 12458
spec 15 2475 1687
spec 12459 5 12460
refl 12453
law 12462
subst 12456 12452 12445 12461 12463
+ 12410 1
+ 127 12457
= 12465 12466
spec 4565 2475 4566
spec 12467 5 12468
subst 12444 12453 12446 12464 12469
subst 12444 12446 12388 12451 12470
refl 12439
law 12472
subst 12443 12438 12388 12471 12473
+ 12411 1
+ 12409 12465
= 12475 12476
* 240 240
* 142 12478
* 17 12479
+ 12480 5
+ 12481 1
+ 12480 8
= 12482 12483
all 12484
spec 23 12386 1687
spec 12485 12387 12486
spec 12477 5 12487
subst 12437 12439 12389 12474 12488
refl 12432
law 12490
subst 12436 12431 12389 12489 12491
+ 12412 1
+ 12406 12475
= 12493 12494
* 17 11613
+ 12496 5
+ 12497 1
+ 12496 8
= 12498 12499
all 12500
spec 23 12383 1687
spec 12501 12399 12502
spec 12495 5 12503
subst 12430 12432 12390 12492 12504
refl 12425
law 12506
subst 12429 12424 12390 12505 12507
+ 12413 1
+ 12405 12493
= 12509 12510
* 17 1569
+ 12512 5
+ 12513 1
+ 12512 8
= 12514 12515
all 12516
spec 23 12382 1687
spec 12517 12400 12518
spec 12511 5 12519
subst 12423 12425 12391 12508 12520
refl 12418
law 12522
subst 12422 12417 12391 12521 12523
+ 12414 1
+ 2472 12509
= 12525 12526
+ 12452 1
+ 2475 8
= 12528 12529
all 12530
spec 23 64 1687
spec 12531 12401 12532
spec 12527 5 12533
subst 12416 12418 12392 12524 12534
= 12396 42
= 12395 1
+ 12383 17
+ 64 12538
* 12539 1797
+ 12406 127
+ 2472 12541
* 12542 1851
= 12543 1
+ 64 12382
+ 12545 12400
+ 2472 12405
+ 12547 1
+ 2472 12428
= 12548 12549
spec 12531 12382 12532
spec 12550 12400 12551
* 64 1797
* 12538 1797
+ 12553 12554
* 2472 1851
* 12541 1851
+ 12556 12557
= 12558 1
+ 12545 12554
+ 12547 12557
= 12561 12548
= 12557 1
+ 12383 12386
+ 12564 12387
+ 12406 12409
+ 12566 1
+ 12406 12442
= 12567 12568
spec 12501 12386 12502
spec 12569 12387 12570
* 12383 1797
* 17 1797
+ 12572 12573
* 12406 1851
* 127 1851
+ 12575 12576
= 12577 1
+ 12564 12573
+ 12566 12576
= 12580 12567
= 12576 1
+ 2249 2475
+ 2251 1566
= 12584 12458
refl 12583
law 12586
subst 12585 2249 17 2266 12587
spec 2273 127 2281
subst 12582 12583 12387 12588 12589
refl 12579
law 12591
subst 12581 12573 12387 12590 12592
+ 1 12576
= 12577 12594
= 12575 1
* 12383 51
* 12383 127
+ 12597 12598
* 12406 51
* 12406 142
+ 12600 12601
= 12602 1
+ 12383 12598
+ 12406 12601
= 12605 12435
= 12601 1
* 2475 127
* 1 12608
* 1566 142
* 5 12610
= 12611 59
* 1566 1
* 127 2276
= 12613 12614
= 6495 6490
all 12616
spec 86 17 1687
spec 12617 127 12618
spec 12615 127 12619
refl 12609
law 12621
subst 12612 12608 12385 12620 12622
* 12406 1
* 5 12613
= 12624 12625
spec 85 2475 12258
spec 12626 127 12627
subst 12607 12609 12386 12623 12628
refl 12604
law 12630
subst 12606 12598 12386 12629 12631
+ 1 12601
= 12602 12633
spec 53 12383 1687
refl 12599
law 12636
subst 12634 12597 12383 12635 12637
subst 12603 12604 12564 12632 12638
* 12406 356
+ 12600 12624
= 12640 12641
* 12496 8
* 12496 5
* 12496 1
+ 12644 12645
= 12643 12646
all 12647
spec 74 12383 1687
spec 12648 51 12649
spec 12642 127 12650
subst 12596 12599 12564 12639 12651
refl 12574
law 12653
subst 12595 12572 12564 12652 12654
subst 12578 12579 12565 12593 12655
* 12541 1
+ 12624 686
= 12657 12658
* 12497 1
+ 12645 59
= 12660 12661
all 12662
spec 80 12383 1687
spec 12663 17 12664
spec 12659 1797 12665
subst 12563 12574 12565 12656 12666
subst 12563 12565 12400 12571 12667
refl 12560
law 12669
subst 12562 12554 12400 12668 12670
+ 1 12557
= 12558 12672
= 12556 1
* 64 51
* 64 127
+ 12675 12676
* 2472 51
* 2472 142
+ 12678 12679
= 12680 1
+ 64 12676
+ 2472 12679
= 12683 12421
* 2472 1
* 5 70
= 12685 12686
spec 85 5 12258
spec 12687 127 12688
refl 12682
law 12690
subst 12684 12676 12382 12689 12691
+ 1 12679
= 12680 12693
spec 53 64 1687
refl 12677
law 12696
subst 12694 12675 64 12695 12697
subst 12681 12682 12545 12692 12698
* 2472 356
+ 12678 12685
= 12700 12701
* 2475 8
* 2475 5
* 2475 1
+ 12704 12705
= 12703 12706
all 12707
spec 74 64 1687
spec 12708 51 12709
spec 12702 127 12710
subst 12674 12677 12545 12699 12711
refl 12555
law 12713
subst 12673 12553 12545 12712 12714
subst 12559 12560 12546 12671 12715
* 12542 1
+ 12685 12657
= 12717 12718
* 12452 1
+ 12705 59
= 12720 12721
all 12722
spec 80 64 1687
spec 12723 12538 12724
spec 12719 1797 12725
subst 12544 12555 12546 12716 12726
subst 12544 12546 12402 12552 12727
* 12539 261
* 12542 238
= 12730 12717
refl 12729
law 12732
subst 12731 261 1797 1903 12733
* 1 238
= 12395 12735
= 12394 1
+ 64 12383
+ 12738 17
+ 2472 12406
+ 12740 1
+ 2472 12435
= 12741 12742
spec 12531 12383 12532
spec 12743 17 12744
= 12394 2245
= 12393 1
* 1 12445
* 5 25
+ 2472 59
= 12749 12750
spec 73 5 11834
spec 12751 2475 12752
= 12393 59
= 12378 1
= 12378 42
= 2276 12253
spec 66 127 1687
spec 12757 17 12758
refl 824
law 12760
subst 12756 742 2475 12759 12761
subst 12755 12452 12445 12461 12762
refl 827
law 12764
subst 12754 824 12445 12763 12765
subst 12747 12748 12738 12753 12766
refl 828
law 12768
subst 12746 827 12738 12767 12769
subst 12737 12739 12539 12745 12770
refl 829
law 12772
subst 12736 828 12539 12771 12773
subst 12537 12729 12540 12734 12774
subst 12537 12540 12402 12728 12775
refl 830
law 12777
subst 12536 829 12402 12776 12778
subst 12398 12403 12392 12535 12779
subst 12397 830 12392 12780 12778
+ 12386 12445
+ 12383 12782
+ 12382 12783
+ 64 12784
+ 17 12785
+ 17 1566
+ 12409 12787
+ 12406 12788
+ 12405 12789
+ 2472 12790
+ 127 12791
= 12792 1
+ 17 12784
+ 64 12794
+ 127 12790
+ 2472 12796
= 12797 12421
= 12796 1
+ 17 12783
+ 12382 12800
+ 127 12789
+ 12405 12802
= 12803 12428
= 12802 1
+ 17 12782
+ 12383 12806
+ 127 12788
+ 12406 12808
= 12809 12435
= 12808 1
+ 12386 12446
+ 127 12787
+ 12409 12813
= 12814 12442
refl 12812
law 12816
subst 12815 12446 12388 12451 12817
+ 127 12442
+ 12409 128
= 12819 12820
spec 4547 12386 4548
spec 12821 12445 12822
subst 12811 12812 12389 12818 12823
refl 12807
law 12825
subst 12810 12806 12389 12824 12826
+ 127 12435
+ 12406 128
= 12828 12829
spec 4547 12383 4548
spec 12830 12782 12831
subst 12805 12807 12390 12827 12832
refl 12801
law 12834
subst 12804 12800 12390 12833 12835
+ 127 12428
+ 12405 128
= 12837 12838
spec 4547 12382 4548
spec 12839 12783 12840
subst 12799 12801 12391 12836 12841
refl 12795
law 12843
subst 12798 12794 12391 12842 12844
+ 127 12421
+ 2472 128
= 12846 12847
spec 4547 64 4548
spec 12848 12784 12849
subst 12793 12795 12392 12845 12850
= 12380 128
= 12379 1
+ 1 2257
+ 51 12854
* 12855 12445
* 5 142
+ 5 12857
+ 51 12858
* 12859 12787
= 12860 1
+ 12382 12564
+ 64 12862
+ 12445 12863
+ 12405 12566
+ 2472 12865
+ 12787 12866
= 12867 1
+ 12386 2475
+ 12383 12869
+ 12382 12870
+ 64 12871
+ 5 12872
+ 12409 1566
+ 12406 12874
+ 12405 12875
+ 2472 12876
+ 17 12877
= 12878 1
+ 5 12871
+ 64 12880
+ 17 12876
+ 2472 12882
= 12883 12421
= 12882 1
+ 5 12870
+ 12382 12886
+ 17 12875
+ 12405 12888
= 12889 12428
= 12888 1
+ 5 12869
+ 12383 12892
+ 17 12874
+ 12406 12894
= 12895 12435
+ 17 12442
+ 12409 25
= 12897 12898
spec 12021 12386 12022
spec 12899 2475 12900
refl 12893
law 12902
subst 12896 12892 12782 12901 12903
+ 17 12435
+ 12406 25
= 12905 12906
spec 12021 12383 12022
spec 12907 12869 12908
subst 12891 12893 12783 12904 12909
refl 12887
law 12911
subst 12890 12886 12783 12910 12912
+ 17 12428
+ 12405 25
= 12914 12915
spec 12021 12382 12022
spec 12916 12870 12917
subst 12885 12887 12784 12913 12918
refl 12881
law 12920
subst 12884 12880 12784 12919 12921
+ 17 12421
+ 2472 25
= 12923 12924
spec 12021 64 12022
spec 12925 12871 12926
subst 12879 12881 12785 12922 12927
+ 2475 12863
+ 5 12929
+ 1566 12866
+ 17 12931
= 12932 25
= 12931 1
+ 2475 12862
+ 64 12935
+ 1566 12865
+ 2472 12937
= 12938 12421
= 12937 1
+ 2475 12564
+ 12382 12941
+ 1566 12566
+ 12405 12943
= 12944 12428
= 12943 1
+ 2475 12386
+ 12383 12947
+ 1566 12409
+ 12406 12949
= 12950 12435
spec 12459 12386 12460
refl 12948
law 12953
subst 12951 12947 12869 12952 12954
+ 1566 12435
+ 12406 12457
= 12956 12957
+ 11613 8
+ 11613 1
+ 5 12960
= 12959 12961
all 12962
spec 34 2475 1687
spec 12963 12383 12964
spec 12958 12386 12965
subst 12946 12948 12870 12955 12966
refl 12942
law 12968
subst 12945 12941 12870 12967 12969
+ 1566 12428
+ 12405 12457
= 12971 12972
spec 12963 12382 12964
spec 12973 12564 12974
subst 12940 12942 12871 12970 12975
refl 12936
law 12977
subst 12939 12935 12871 12976 12978
+ 1566 12421
+ 2472 12457
= 12980 12981
spec 12963 64 12964
spec 12982 12862 12983
subst 12934 12936 12872 12979 12984
refl 12930
law 12986
subst 12933 12929 12872 12985 12987
+ 12787 1
+ 17 12457
= 12989 12990
spec 11690 2475 11691
spec 12991 12863 12992
subst 12868 12930 12873 12988 12993
subst 12868 12873 12785 12928 12994
* 51 12445
* 12854 12445
+ 12996 12997
* 51 12787
* 12858 12787
+ 12999 13000
= 13001 1
+ 12445 12997
+ 12787 13000
= 13004 12989
= 13000 1
+ 12382 12386
+ 12738 13007
+ 12405 12409
+ 12740 13009
= 13010 1
+ 12383 13007
+ 64 13012
+ 12406 13009
+ 2472 13014
= 13015 12421
+ 12406 12428
+ 12405 12435
= 13017 13018
+ 12496 1
+ 5 13020
= 12499 13021
all 13022
spec 34 12383 1687
spec 13023 12382 13024
spec 13019 12386 13025
refl 13013
law 13027
subst 13016 13012 12862 13026 13028
spec 12743 13007 12744
subst 13011 13013 12863 13029 13030
* 2257 12445
+ 12748 13032
* 5 12787
* 12857 12787
+ 13034 13035
= 13036 1
+ 12738 13032
+ 12740 13035
= 13039 12741
= 13035 1
* 2257 5
* 2257 2475
+ 13042 13043
* 12857 17
* 12857 1566
+ 13045 13046
= 13047 1
+ 12382 13043
+ 12405 13046
= 13050 12428
= 13046 1
* 127 2475
* 1 13053
* 142 1566
* 5 13055
= 13056 59
= 13055 1
* 742 127
* 2365 142
= 13060 12253
refl 13059
law 13062
subst 13061 742 2475 12759 13063
= 1 13060
* 2365 1
* 142 686
= 13066 13067
all 12273
spec 86 127 1687
spec 13069 17 13070
spec 13068 127 13071
subst 13065 13059 13053 13072 13063
subst 13058 13059 12608 13064 13073
subst 13058 12608 12385 12620 13074
refl 13054
law 13076
subst 13057 13053 12385 13075 13077
* 12857 1
* 5 2276
= 13079 13080
spec 85 127 12258
spec 13081 2475 13082
subst 13052 13054 12386 13078 13083
refl 13049
law 13085
subst 13051 13043 12386 13084 13086
+ 1 13046
= 13047 13088
= 13045 1
* 1 163
* 5 161
= 13092 59
spec 12757 5 12758
refl 13091
law 13095
subst 13093 163 3554 13094 13096
spec 13081 5 13082
subst 13090 13091 12382 13097 13098
refl 13044
law 13100
subst 13089 13042 12382 13099 13101
subst 13048 13049 13007 13087 13102
* 12857 25
+ 13045 13079
= 13104 13105
* 17 240
* 13107 8
* 13107 5
* 13107 1
+ 13109 13110
= 13108 13111
all 13112
spec 74 2257 1687
spec 13113 5 13114
spec 13106 2475 13115
subst 13041 13044 13007 13103 13116
refl 13038
law 13118
subst 13040 13032 13007 13117 13119
+ 1 13035
= 13036 13121
refl 13033
law 13123
subst 13122 12748 12738 12753 13124
subst 13037 13038 13008 13120 13125
* 12858 1
+ 59 13079
= 13127 13128
spec 79 2257 11860
spec 13129 12445 13130
subst 13006 13033 13008 13126 13131
subst 13006 13008 12863 13031 13132
refl 13003
law 13134
subst 13005 12997 12863 13133 13135
+ 1 13000
= 13001 13137
= 12999 1
* 51 2475
+ 357 13140
* 51 1566
+ 3563 13142
= 13143 1
+ 5 13140
+ 17 13142
= 13146 25
spec 56 2475 1687
refl 13145
law 13149
subst 13147 13140 2475 13148 13150
+ 1 13142
= 13143 13152
refl 13141
law 13154
subst 13153 357 5 3646 13155
subst 13144 13145 12445 13151 13156
* 51 25
+ 3563 55
= 13158 13159
* 51 8
+ 357 55
= 13161 13162
all 13163
spec 74 51 1687
spec 13164 5 13165
spec 13160 2475 13166
subst 13139 13141 12445 13157 13167
refl 12998
law 13169
subst 13138 12996 12445 13168 13170
subst 13002 13003 12864 13136 13171
* 12859 1
+ 55 13127
= 13173 13174
spec 3576 12854 3577
spec 13175 12445 13176
subst 12861 12998 12864 13172 13177
subst 12861 12864 12785 12995 13178
* 12855 824
* 12859 12378
= 13181 13173
refl 13180
law 13183
subst 13182 824 12445 12763 13184
* 1 12378
= 12379 13186
= 951 1
+ 12854 51
+ 12858 51
= 13190 1
+ 51 2257
+ 1 13192
spec 4823 2257 4825
+ 2257 51
+ 1 13195
+ 12857 51
+ 5 13197
= 13198 8
+ 12857 1
+ 1 12857
= 13200 13201
spec 15 2257 1687
spec 13202 51 13203
refl 13196
law 13205
subst 13199 13195 13192 13204 13206
+ 12858 1
+ 5 13200
= 13208 13209
spec 22 2257 4835
spec 13210 51 13211
subst 13191 13196 13193 13207 13212
subst 13191 13193 12855 13194 13213
s 12854
= 1 13190
+ 12854 0
s 13217
+ 12858 0
s 13219
= 13220 208
add0 12854
law 13222
refl 13218
law 13224
subst 13221 13217 12854 13223 13225
addS 12854 0
law 13227
subst 13191 13218 13215 13226 13228
refl 13189
law 13230
subst 13216 13189 13215 13229 13231
= 951 208
= 246 1
* 1797 1
* 1851 5
= 13236 1
+ 55 686
+ 357 2275
= 13239 1
+ 1 686
+ 5 2275
= 13242 8
spec 12757 1 12758
refl 13241
law 13245
subst 13243 686 2257 13244 13246
+ 1 2275
= 13239 13248
refl 13238
law 13250
subst 13249 55 1 12313 13251
subst 13240 13241 12854 13247 13252
* 1851 1
+ 55 2276
= 13254 13255
spec 3576 127 3577
spec 13256 1 13257
subst 13237 13238 12854 13253 13258
= 246 64
refl 266
law 13261
subst 13260 261 1797 1903 13262
subst 13234 13235 12854 13259 13263
refl 823
law 13265
subst 13233 266 12854 13264 13266
subst 13188 13215 13189 13232 13267
subst 13188 13189 12855 13214 13268
refl 825
law 13270
subst 13187 823 12855 13269 13271
subst 12853 13180 12856 13185 13272
subst 12853 12856 12785 13179 13273
refl 826
law 13275
subst 12852 825 12785 13274 13276
subst 12381 12786 12392 12851 13277
subst 12381 12392 830 12781 13278
gen 13279
gen 13280
gen 13281
gen 13282
mp 835 12377 13283
intro 13284
imp 804 11150
all 13286
imp 13287 89
all 13288
imp 13289 89
imp 219 13290
all 13291
spec 13291 1 1687
spec 107 1 1687
mp 107 13293 13294
intro 13295
imp 278 11150
all 13297
imp 13298 89
all 13299
imp 13300 89
imp 234 13301
imp 13291 13302
all 13303
= 7 0
imp 13305 89
all 13306
imp 13307 89
imp 13308 813
all 13309
imp 13310 89
all 13311
imp 13312 89
imp 112 13313
ind 13291
s 3557
* 13316 1
* 294 0
s 13318
= 13317 13319
imp 13320 89
all 13321
imp 13322 89
imp 13308 13323
all 13324
spec 13311 0 1687
spec 196 1 1687
imp 112 201
imp 375 13328
spec 8108 0 8109
spec 13329 1 13330
mp 13308 13331 1687
mp 112 13332 5417
mp 195 13327 13333
intro 13334
dne 13335
intro 13336
gen 13337
mp 13325 13326 13338
intro 13339
intro 13340
mp 13314 13315 13341
spec 11088 5 11089
mp 117 13343 8097
mp 234 13344 1687
mp 219 1687 13345
= 7 238
imp 13347 89
all 13348
imp 13349 89
* 10570 17
s 13351
= 11160 13352
imp 13353 89
all 13354
imp 13355 89
imp 13350 13356
all 13357
imp 13358 89
all 13359
imp 13360 89
= 3401 11355
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
all 13366
* 875 5
= 13368 11367
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 11141 13375
imp 2386 13376
imp 10568 13377
imp 2487 13378
imp 10135 380
imp 677 13380
all 13381
* 970 5
s 11393
= 13383 13384
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
imp 234 13391
imp 10695 13392
imp 13382 13393
imp 10614 13394
all 13395
= 356 376
imp 13397 89
all 13398
imp 13399 89
imp 757 495
imp 677 13401
all 13402
* 1002 5
* 9846 1
s 13405
= 13404 13406
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
imp 234 13413
imp 764 13414
imp 13403 13415
imp 13400 13416
all 13417
all 13418
spec 785 127 1687
spec 13419 17 13420
spec 13396 17 13421
spec 13379 5 13422
mp 753 13423 1687
mp 760 13424 1687
mp 2382 13425 2423
mp 1023 13426 1687
= 7 241
imp 13428 89
all 13429
imp 13430 89
* 11498 17
s 13432
= 11530 13433
imp 13434 89
all 13435
imp 13436 89
imp 13431 13437
all 13438
imp 13439 89
all 13440
imp 13441 89
= 7 486
imp 13443 89
all 13444
imp 13445 89
* 10838 1
* 10869 17
s 13448
= 13447 13449
imp 13450 89
all 13451
imp 13452 89
imp 13446 13453
all 13454
imp 13455 89
all 13456
imp 13457 89
* 142 13433
+ 13459 17
* 11498 13460
s 13461
= 11530 13462
imp 13463 89
all 13464
imp 13465 89
imp 13431 13466
all 13467
* 17 11355
+ 13469 1
spec 13456 13470 1687
* 1002 1
= 13472 5
imp 13473 89
all 13474
imp 13475 89
s 11605
* 11214 13477
* 127 13477
+ 13479 5
* 10570 13480
s 13481
= 1 13462
* 11498 1
s 13484
* 142 13485
+ 13486 1
* 11498 13487
s 13488
* 11500 13485
= 13489 13490
* 10869 1
s 13492
* 5 13493
+ 13494 1
* 10869 13495
s 13496
* 10869 5
s 13498
* 13499 13493
= 13497 13500
all 13501
spec 796 10570 1687
spec 13502 127 13503
spec 13491 5 13504
refl 13482
law 13506
subst 13483 13482 13478 13505 13507
= 1 142
imp 13509 89
* 11500 13433
= 11530 13511
imp 13512 89
all 13513
imp 13514 89
* 10869 240
s 13516
= 13472 13517
imp 13518 89
all 13519
imp 13520 89
* 13517 5
= 13472 13522
imp 13523 89
all 13524
imp 13525 89
imp 13521 13526
= 11450 17
imp 13528 89
all 13529
imp 13530 89
= 11450 69
imp 13532 89
all 13533
imp 13534 89
imp 13531 13535
all 13536
* 208 485
s 13538
spec 697 13539 1687
spec 13537 11214 13540
spec 13527 13477 13541
= 7 240
imp 13543 89
all 13544
imp 13545 89
= 13447 13517
imp 13547 89
all 13548
imp 13549 89
imp 11527 13550
spec 13551 1 1687
spec 224 142 6565
spec 700 1 1687
spec 699 142 13554
mp 13431 13555 1687
mp 9991 13553 13556
mp 13510 13557 1687
mp 13546 13552 13558
mp 11534 13542 13559
mp 13515 1687 13560
intro 13561
* 10869 127
s 13563
* 13517 13564
= 13447 13565
imp 13566 89
all 13567
imp 13568 89
subst 1138 1 142 1687 6957
* 486 491
s 13571
* 13572 1
= 13573 5
imp 13574 89
all 13575
imp 13576 89
* 13477 11214
= 1 13511
* 11500 1
* 1 11500
= 13580 13581
spec 66 11214 1687
spec 13582 13477 13583
refl 13478
law 13585
subst 13579 13478 13578 13584 13586
* 9816 1
= 13588 13433
imp 13589 89
all 13590
imp 13591 89
= 13573 13564
imp 13593 89
all 13594
imp 13595 89
* 13564 5
= 13573 13597
imp 13598 89
all 13599
imp 13600 89
imp 13596 13601
* 1100 540
s 13603
* 13604 1
= 13605 17
imp 13606 89
all 13607
imp 13608 89
= 13605 69
imp 13610 89
all 13611
imp 13612 89
imp 13609 13613
all 13614
spec 697 9788 1687
spec 13615 13477 13616
spec 13602 11214 13617
* 9788 17
= 13619 13477
spec 13590 17 1687
mp 13620 13621 1687
intro 13622
mp 13592 13618 13623
subst 13577 13578 13478 13587 13624
subst 13569 142 1 13570 13625
mp 13515 1687 13626
intro 13627
mp 13510 13562 13628
intro 13629
dne 13630
subst 13476 13478 13482 13508 13631
intro 13632
gen 13633
mp 13468 13471 13634
intro 13635
mp 13458 1687 13636
intro 13637
gen 13638
mp 13364 1687 13639
intro 13640
dne 13641
mp 13442 1687 13642
intro 13643
gen 13644
mp 13367 13427 13645
intro 13646
dne 13647
mp 13361 1687 13648
intro 13649
gen 13650
mp 13289 13346 13651
intro 13652
dne 13653
intro 13654
intro 13655
gen 13656
mp 13304 13342 13657
mp 13292 13296 13658
intro 13659
intro 13660
gen 13661
gen 13662
mp 822 13285 13663
intro 13664
s 163
* 17 13666
+ 13667 5
* 127 13668
s 13669
= 13670 1
* 17 17
* 5 13672
* 1 13673
+ 2237 2472
+ 13674 13675
+ 51 13676
s 742
* 13678 13666
= 1 13679
= 13679 1
+ 51 2472
+ 51 2237
* 13682 13683
+ 51 2475
+ 51 3554
* 13685 13686
= 13687 1
+ 13674 2472
+ 13683 13689
* 5 12385
+ 13691 2475
+ 13686 13692
= 13693 1
+ 2237 13689
+ 51 13695
+ 3554 13692
+ 51 13697
= 13698 356
+ 13691 1
+ 3554 13700
+ 3554 1
+ 13691 13702
= 13701 13703
+ 12404 8
+ 12404 1
+ 5 13706
= 13705 13707
all 13708
spec 34 2237 1687
spec 13709 13674 13710
spec 13704 2472 13711
refl 13696
law 13713
subst 13699 13695 13676 13712 13714
+ 13686 1
+ 51 13702
= 13716 13717
spec 1860 2237 1861
spec 13718 13689 13719
subst 13694 13696 13677 13715 13720
* 51 13683
* 2472 13683
+ 13722 13723
* 51 13686
* 2475 13686
+ 13725 13726
= 13727 1
+ 13683 13723
+ 13686 13726
= 13730 13716
= 13726 1
+ 2472 13674
+ 2475 1
+ 1 2475
= 13734 13735
spec 15 2472 1687
spec 13736 13674 13737
* 2472 2237
+ 12678 13739
* 2475 51
* 2475 3554
+ 13741 13742
= 13743 1
+ 2472 13739
+ 2475 13742
= 13746 13734
= 13742 1
* 1 13672
* 5 13749
* 5 12384
* 17 13751
= 13752 1
* 64 13672
spec 12687 13672 12688
* 59 13672
* 69 12384
* 1 12384
= 13757 13758
= 70 2237
spec 66 5 1687
spec 13760 1 13761
refl 13756
law 13763
subst 13759 59 64 13762 13764
= 1 13757
* 163 1
* 127 59
= 13767 13768
all 13769
spec 86 5 1687
spec 13770 1 13771
spec 84 13672 13772
subst 13766 13756 13750 13773 13764
subst 13753 13756 13754 13765 13774
subst 13753 13754 13674 13755 13775
* 17 2237
* 5 13777
* 127 3554
* 17 13779
= 13780 70
= 13779 1
* 2237 17
* 3554 1
* 5 686
= 13784 13785
spec 85 17 12258
spec 13786 17 13787
* 70 17
* 163 127
= 13790 2257
refl 13789
law 13792
subst 13791 70 2237 2260 13793
= 1 13790
spec 12617 1 12618
spec 13769 17 13796
subst 13795 13789 13777 13797 13793
subst 13782 13789 13783 13794 13798
subst 13782 13783 13749 13788 13799
refl 13778
law 13801
subst 13781 13777 13749 13800 13802
* 17 686
= 12705 13804
spec 13770 17 13771
spec 13805 2237 13806
subst 13748 13778 13750 13803 13807
subst 13748 13750 13674 13776 13808
refl 13745
law 13810
subst 13747 13739 13674 13809 13811
+ 1 13742
= 13743 13813
spec 53 2472 1687
refl 13740
law 13816
subst 13814 12678 2472 13815 13817
subst 13744 13745 13733 13812 13818
* 2475 356
+ 13741 12705
= 13820 13821
* 1566 8
* 1566 5
+ 13824 12613
= 13823 13825
all 13826
spec 74 2472 1687
spec 13827 51 13828
spec 13822 2237 13829
subst 13732 13740 13733 13819 13830
subst 13732 13733 13689 13738 13831
refl 13729
law 13833
subst 13731 13723 13689 13832 13834
+ 1 13726
= 13727 13836
= 13725 1
* 51 51
* 51 2237
+ 13839 13840
* 51 3554
+ 13839 13842
= 13843 1
+ 51 13840
+ 51 13842
= 13846 356
spec 56 2237 1687
refl 13845
law 13849
subst 13847 13840 2237 13848 13850
+ 1 13842
= 13843 13852
spec 56 51 1687
refl 13841
law 13855
subst 13853 13839 51 13854 13856
subst 13844 13845 13683 13851 13857
* 51 356
+ 13839 55
= 13859 13860
spec 13164 51 13165
spec 13861 2237 13862
subst 13838 13841 13683 13858 13863
refl 13724
law 13865
subst 13837 13722 13683 13864 13866
subst 13728 13729 13690 13835 13867
* 13685 1
+ 55 12705
= 13869 13870
spec 3576 2472 3577
spec 13871 13683 13872
subst 13688 13724 13690 13868 13873
subst 13688 13690 13677 13721 13874
* 13682 787
* 13685 13666
= 13877 13869
= 13666 1
+ 2237 51
= 13702 3567
spec 15 2237 1687
spec 13881 51 13882
s 2237
+ 3554 51
= 1 13885
= 13885 1
+ 2237 0
s 13888
+ 3554 0
s 13890
= 13891 208
add0 2237
law 13893
refl 13889
law 13895
subst 13892 13888 2237 13894 13896
addS 2237 0
law 13898
subst 13887 13889 13884 13897 13899
refl 13880
law 13901
subst 13886 13880 13884 13900 13902
= 13666 208
refl 787
law 13905
subst 13904 70 2237 2260 13906
subst 13879 13884 13880 13903 13907
subst 13879 13880 13683 13883 13908
refl 13876
law 13910
subst 13878 787 13683 13909 13911
* 1 13666
= 13679 13913
= 13678 1
+ 2472 51
spec 13736 51 13737
s 2472
+ 2475 51
= 1 13919
= 13919 1
+ 2472 0
s 13922
+ 2475 0
s 13924
= 13925 208
add0 2472
law 13927
refl 13923
law 13929
subst 13926 13922 2472 13928 13930
addS 2472 0
law 13932
subst 13921 13923 13918 13931 13933
refl 13916
law 13935
subst 13920 13916 13918 13934 13936
= 13678 208
refl 792
law 13939
subst 13938 69 2472 2477 13940
subst 13915 13918 13916 13937 13941
subst 13915 13916 13682 13917 13942
refl 793
law 13944
subst 13914 792 13682 13943 13945
subst 13681 13876 13684 13912 13946
subst 13681 13684 13677 13875 13947
subst 13680 793 13677 13948 13945
+ 13676 51
+ 3554 2475
+ 13691 13951
+ 13952 51
= 13953 1
+ 51 13675
+ 13674 13955
+ 13691 356
+ 51 13700
= 13957 13958
* 17 12408
+ 13960 8
+ 13960 1
+ 5 13962
= 13961 13963
all 13964
spec 34 13674 1687
spec 13965 51 13966
spec 13959 13675 13967
+ 13675 51
+ 13674 13969
+ 13951 51
+ 13691 13971
= 13972 13700
= 13971 1
+ 2237 13682
+ 3554 356
= 13976 13717
spec 13709 51 13710
spec 13977 2472 13978
+ 2237 13916
+ 3554 13919
= 13981 13702
refl 13980
law 13983
subst 13982 13916 13682 13917 13984
+ 13951 1
+ 3554 13734
= 13986 13987
+ 12404 5
+ 13989 1
= 13990 13705
all 13991
spec 23 2237 1687
spec 13992 2472 13993
spec 13988 51 13994
subst 13974 13980 13975 13985 13995
subst 13974 13975 13955 13979 13996
refl 13970
law 13998
subst 13973 13969 13955 13997 13999
+ 13952 1
+ 13691 13986
= 14001 14002
+ 13960 5
+ 14004 1
= 14005 13961
all 14006
spec 23 13674 1687
spec 14007 13675 14008
spec 14003 51 14009
subst 13954 13970 13956 14000 14010
subst 13954 13956 13677 13968 14011
s 13676
= 1 13953
+ 13676 0
s 14015
+ 13952 0
s 14017
= 14018 208
add0 13676
law 14020
refl 14016
law 14022
subst 14019 14015 13676 14021 14023
addS 13676 0
law 14025
subst 13954 14016 14013 14024 14026
refl 13950
law 14028
subst 14014 13950 14013 14027 14029
= 13670 208
= 13669 1
* 1 2472
+ 14033 5
+ 1 14034
* 17 14035
* 5 2475
+ 14037 17
+ 5 14038
* 127 14039
= 14040 1
* 17 14034
+ 70 14042
* 127 14038
+ 163 14044
= 14045 1
+ 2237 14042
+ 3554 14044
= 14048 13702
= 14044 1
* 17 14033
+ 14051 69
* 127 14037
+ 14053 742
= 14054 1
+ 13674 69
+ 13691 742
= 14057 13700
refl 14056
law 14059
subst 14058 69 2472 2477 14060
+ 1 742
= 14054 14062
= 14053 1
* 17 2472
* 1 14065
* 5 13053
= 14067 59
= 13053 1
* 2472 17
spec 13805 17 13806
* 69 17
= 13059 2257
refl 14072
law 14074
subst 14073 69 2472 2477 14075
= 1 13059
* 742 1
* 127 70
= 14078 14079
spec 12617 5 12618
spec 14080 17 14081
subst 14077 14072 14065 14082 14075
subst 14069 14072 14070 14076 14083
subst 14069 14070 13673 14071 14084
refl 14066
law 14086
subst 14068 14065 13673 14085 14087
* 2237 2472
spec 13786 2472 13787
* 70 2472
* 163 2475
= 14092 12383
refl 14091
law 14094
subst 14093 70 2237 2260 14095
= 1 14092
spec 13769 2472 13796
subst 14097 14091 14051 14098 14095
subst 14064 14091 14089 14096 14099
subst 14064 14089 14066 14090 14100
subst 14064 14066 13674 14088 14101
refl 14052
law 14103
subst 14063 14051 13674 14102 14104
subst 14055 14056 13689 14061 14105
+ 14037 1
* 127 14107
+ 14053 686
= 14108 14109
spec 2279 14033 2280
spec 14110 5 14111
subst 14050 14052 13689 14106 14112
refl 14047
law 14114
subst 14049 14042 13689 14113 14115
+ 1 14044
= 14045 14117
refl 14043
law 14119
subst 14118 70 2237 2260 14120
subst 14046 14047 13695 14116 14121
spec 2279 1 2280
spec 11798 14034 14123
subst 14041 14043 13695 14122 14124
subst 14041 13695 13676 13712 14125
= 13669 686
= 13668 1
+ 14034 1
+ 14038 5
= 14130 1
+ 14033 13
+ 14037 8
+ 5 14107
= 14133 14134
* 17 1566
+ 14136 8
+ 14136 1
+ 5 14138
= 14137 14139
all 14140
spec 34 14033 1687
spec 14141 1 14142
spec 14135 5 14143
+ 14033 8
+ 14037 18
= 14146 14107
refl 14145
law 14148
subst 14147 8 13 11979 14149
+ 14038 1
+ 14037 25
= 14151 14152
+ 14136 5
+ 14154 1
= 14155 14137
all 14156
spec 23 14033 1687
spec 14157 5 14158
spec 14153 1 14159
subst 14131 14145 14132 14150 14160
subst 14131 14132 14035 14144 14161
= 13668 13
= 13667 1
* 5 13683
* 17 13686
= 14166 1
+ 5 14033
spec 3639 14033 3640
* 5 2237
+ 11783 14170
* 17 3554
+ 2249 14172
= 14173 1
+ 5 14170
+ 17 14172
= 14176 25
= 14172 1
* 64 17
spec 12687 17 12688
* 59 17
* 69 127
= 14182 2257
refl 14181
law 14184
subst 14183 59 64 13762 14185
= 1 14182
spec 84 17 13772
subst 14187 14181 14170 14188 14185
subst 14178 14181 14179 14186 14189
subst 14178 14179 14033 14180 14190
refl 14175
law 14192
subst 14177 14170 14033 14191 14193
+ 1 14172
= 14173 14195
refl 14171
law 14197
subst 14196 11783 5 11808 14198
subst 14174 14175 14168 14194 14199
spec 11813 2237 11814
subst 14167 14171 14168 14200 14201
subst 14167 14168 14034 14169 14202
= 13667 70
refl 788
law 14205
subst 14204 787 13683 13909 14206
subst 14164 14165 14034 14203 14207
refl 789
law 14209
subst 14163 788 14034 14208 14210
subst 14128 14129 14035 14162 14211
refl 790
law 14213
subst 14127 789 14035 14212 14214
subst 14032 14036 13676 14126 14215
refl 791
law 14217
subst 14031 790 13676 14216 14218
subst 13671 14013 13950 14030 14219
subst 13671 13950 13677 14012 14220
subst 13671 13677 793 13949 14221
gen 14222
gen 14223
gen 14224
mp 797 13665 14225
intro 14226
* 8891 5
* 9788 1
s 14229
= 14228 14230
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
= 58 240
imp 14238 89
all 14239
spec 10567 208 1687
spec 460 1 1687
mp 460 14241 14242
= 128 142
imp 14244 89
all 14245
imp 14246 89
imp 921 201
imp 10429 14248
spec 8108 17 8109
spec 14249 127 14250
+ 208 5
= 14252 17
spec 802 5 1687
+ 6 17
= 14255 1
+ 51 13
+ 183 5
= 1 14258
= 14258 1
+ 4488 5
= 14261 1
+ 51 18
= 14263 356
refl 1858
law 14265
subst 14264 8 13 11979 14266
+ 4488 1
+ 51 25
= 14268 14269
spec 1860 5 1861
spec 14270 1 14271
subst 14262 1858 14257 14267 14272
= 14258 13
spec 3639 51 3640
= 1 4515
= 4515 1
= 4519 208
refl 2296
law 14279
subst 14278 2295 5 4077 14280
addS 5 0
law 14282
subst 14277 2296 6 14281 14283
refl 2290
law 14285
subst 14276 2290 6 14284 14286
subst 2688 2290 1856 14275 14287
refl 7
law 14289
subst 14274 6 1856 14288 14290
subst 14260 1857 14257 14273 14291
subst 14259 7 14257 14292 14290
+ 356 5
spec 1860 1 1861
spec 1859 5 14295
= 14255 42
refl 14252
law 14298
subst 14297 208 356 2309 14299
subst 14256 14294 14257 14296 14300
subst 14256 14257 7 14293 14301
subst 14256 7 17 1687 14302
mp 14253 14254 14303
intro 14304
mp 804 14251 14305
mp 14247 14306 1687
mp 11141 14243 14307
* 10716 5
s 13588
= 14309 14310
imp 14311 89
all 14312
imp 14313 89
imp 14314 89
all 14315
imp 14316 89
* 8891 1
* 8890 8890
* 8890 14319
s 14320
= 14318 14321
imp 14322 89
all 14323
= 356 8890
imp 14325 89
all 14326
imp 14327 89
spec 740 765 1687
= 356 246
imp 14330 89
all 14331
imp 14332 89
imp 677 14333
imp 11302 14334
spec 684 183 1687
spec 14335 240 14336
mp 11298 14337 11333
mp 10614 14338 1687
mp 14328 14329 14339
* 241 491
s 14341
* 14342 5
s 13573
= 14343 14344
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
all 14349
imp 14350 89
* 238 17
* 238 10715
* 14352 14353
+ 14354 5
* 10716 14355
= 14356 14310
imp 14357 89
all 14358
imp 14359 89
* 261 8890
* 2196 14361
+ 14362 1
spec 14349 14363 1687
* 8891 14363
* 9788 14362
s 14366
= 14365 14367
spec 14358 14362 1687
= 14356 1
* 8891 14362
+ 14371 14318
* 10716 14354
+ 14373 14309
= 14374 1
+ 14371 14321
* 10715 10715
* 10715 14377
s 14378
+ 14373 14379
= 14380 1
* 874 14362
s 14382
+ 14371 14383
* 9701 14354
s 14385
+ 14373 14386
= 14387 1
+ 8891 874
* 14389 14362
s 14390
+ 10716 9701
* 14392 14354
s 14393
* 1 14354
s 14395
= 14394 14396
= 1 9816
= 9816 1
+ 261 183
* 14400 485
s 14401
+ 238 261
* 14403 376
s 14404
= 14405 1
+ 8890 874
s 14407
= 1 14392
+ 10716 1
+ 10715 1
s 14411
= 14410 14412
spec 11 8890 1687
spec 14413 874 14414
refl 14389
law 14416
subst 14409 14389 14408 14415 14417
= 14405 208
* 14403 1
+ 249 266
= 14420 14421
+ 241 5
* 14423 1
* 241 1
+ 14425 59
= 14424 14426
all 14427
spec 80 261 1687
spec 14428 183 14429
spec 14422 485 14430
refl 14402
law 14432
subst 14419 14401 14407 14431 14433
subst 14406 14408 14389 14418 14434
s 6394
= 9816 14436
+ 261 17
s 14438
= 1 14403
addS 261 17
law 14441
refl 14400
law 14443
subst 14440 14400 14439 14442 14444
= 241 208
+ 238 127
= 1 14447
refl 14438
law 14449
subst 14448 14438 142 1687 14450
refl 238
law 14452
subst 14446 142 14438 14451 14453
subst 11950 14439 14400 14445 14454
refl 9788
law 14456
subst 14437 238 14400 14455 14457
subst 14399 14402 14389 14435 14458
subst 14398 9788 14389 14459 14457
refl 14391
law 14461
subst 14397 14389 9788 14460 14462
+ 14371 14382
s 14464
+ 14373 14385
s 14466
= 14467 208
= 1 14393
* 14392 1
* 10716 1
* 9701 1
+ 14471 14472
= 14470 14473
+ 14342 5
* 14475 1
* 14342 1
+ 14477 59
= 14476 14478
all 14479
spec 80 8891 1687
spec 14480 874 14481
spec 14474 14362 14482
refl 14390
law 14484
subst 14469 14390 14464 14483 14485
refl 14465
law 14487
subst 14468 14464 14390 14486 14488
addS 14371 14382
law 14490
subst 14388 14465 14391 14489 14491
subst 14388 14391 14367 14463 14492
+ 14373 208
= 14380 14494
= 1 14385
= 14385 1
* 183 2196
* 485 14361
* 14498 14499
* 376 14353
* 1 14501
= 14502 14378
* 261 14352
= 1 14504
= 14504 1
* 183 5
* 261 14507
* 261 17
* 238 14509
= 14510 249
refl 14508
law 14512
subst 14511 14507 485 1687 14513
+ 14037 3554
+ 2472 14515
+ 5 14516
= 1 14510
= 14510 1
+ 5 2472
* 1797 14520
* 1851 12387
= 14522 1
+ 14520 14515
+ 12387 1
+ 17 13734
= 14525 14526
spec 11690 2472 11691
spec 14527 14515 14528
* 51 14520
* 127 14520
+ 14530 14531
* 51 12387
* 142 12387
+ 14533 14534
= 14535 1
+ 14520 14531
+ 12387 14534
= 14538 14525
= 14534 1
+ 3554 14037
+ 1 12404
= 13706 14542
spec 15 3554 1687
spec 14543 14037 14544
* 127 2472
+ 163 14546
* 142 2475
+ 161 14548
= 14549 1
+ 3554 14546
+ 12404 14548
= 14552 13706
= 14548 1
* 5 742
* 17 2365
= 14556 70
refl 14555
law 14558
subst 14557 742 2475 12759 14559
* 3554 17
* 12404 1
* 17 2276
= 14562 14563
spec 13770 127 13771
spec 14564 17 14565
* 163 17
* 161 127
= 14568 2257
refl 14567
law 14570
subst 14569 163 3554 13094 14571
= 1 14568
* 161 1
* 142 70
= 14574 14575
spec 13069 5 13070
spec 14576 17 14577
subst 14573 14567 14546 14578 14571
subst 14554 14567 14561 14572 14579
subst 14554 14561 14555 14566 14580
subst 14554 14555 14037 14560 14581
refl 14551
law 14583
subst 14553 14546 14037 14582 14584
+ 1 14548
= 14549 14586
refl 14547
law 14588
subst 14587 163 3554 13094 14589
subst 14550 14551 14541 14585 14590
* 142 25
+ 161 2276
= 14592 14593
* 240 8
+ 2398 5037
= 14595 14596
all 14597
spec 74 127 1687
spec 14598 5 14599
spec 14594 2472 14600
subst 14540 14547 14541 14591 14601
subst 14540 14541 14515 14545 14602
refl 14537
law 14604
subst 14539 14531 14515 14603 14605
+ 1 14534
= 14535 14607
= 14533 1
* 51 2472
+ 357 14610
+ 3563 13140
= 14612 1
+ 5 14610
+ 17 13140
= 14615 25
spec 56 2472 1687
refl 14614
law 14618
subst 14616 14610 2472 14617 14619
+ 1 13140
= 14612 14621
refl 14611
law 14623
subst 14622 357 5 3646 14624
subst 14613 14614 14520 14620 14625
spec 13160 2472 13166
subst 14609 14611 14520 14626 14627
refl 14532
law 14629
subst 14608 14530 14520 14628 14630
subst 14536 14537 14524 14606 14631
spec 13256 14520 13257
subst 14523 14532 14524 14632 14633
subst 14523 14524 14517 14529 14634
* 1797 14507
* 1851 14509
= 14637 13254
= 14509 1
* 4488 5
* 1797 17
= 14641 1
+ 357 69
+ 3563 742
= 14644 1
+ 5 69
+ 17 742
= 14647 25
refl 14646
law 14649
subst 14648 69 2472 2477 14650
= 14644 14062
refl 14643
law 14653
subst 14652 357 5 3646 14654
subst 14645 14646 14520 14651 14655
= 13235 13238
spec 3576 17 3577
spec 14657 5 14658
subst 14642 14643 14520 14656 14659
= 14509 2237
refl 14507
law 14662
subst 14661 183 4488 4530 14663
subst 14639 14640 14520 14660 14664
refl 14636
law 14666
subst 14638 14507 14520 14665 14667
* 1 14509
= 14510 14669
subst 14670 261 1797 1903 14513
subst 14519 14636 14521 14668 14671
subst 14519 14521 14517 14635 14672
subst 14518 14508 14517 14673 14513
+ 5 3554
* 4488 14675
+ 17 12404
* 1797 14677
= 14678 1
+ 2472 14037
+ 14675 14680
+ 2475 14136
+ 14677 14682
= 14683 1
+ 3554 14680
+ 5 14685
+ 12404 14682
+ 17 14687
= 14688 25
= 14687 1
+ 2472 14541
+ 12404 14136
+ 2475 14692
= 14693 13734
refl 14691
law 14695
subst 14694 14541 14515 14545 14696
+ 12404 13734
+ 2475 13706
= 14698 14699
+ 1569 8
+ 1569 1
+ 5 14702
= 14701 14703
all 14704
spec 34 3554 1687
spec 14705 2472 14706
spec 14700 14037 14707
subst 14690 14691 14516 14697 14708
refl 14686
law 14710
subst 14689 14685 14516 14709 14711
+ 14677 1
+ 17 13706
= 14713 14714
spec 11690 3554 11691
spec 14715 14680 14716
subst 14684 14686 14517 14712 14717
* 51 14675
* 17 14675
+ 14719 14720
* 51 14677
* 127 14677
+ 14722 14723
= 14724 1
+ 14675 14720
+ 14677 14723
= 14727 14713
= 14723 1
+ 69 14172
* 127 12404
+ 742 14731
= 14732 1
+ 2472 14172
+ 2475 14731
= 14735 13734
= 14731 1
* 2472 127
spec 13805 127 13806
* 742 142
= 14740 12253
refl 14182
law 14742
subst 14741 69 2472 2477 14743
= 1 14740
spec 14080 127 14081
subst 14745 14182 14172 14746 14743
subst 14737 14182 14738 14744 14747
subst 14737 14738 14037 14739 14748
refl 14734
law 14750
subst 14736 14172 14037 14749 14751
+ 1 14731
= 14732 14753
refl 14730
law 14755
subst 14754 69 2472 2477 14756
subst 14733 14734 14680 14752 14757
* 127 25
+ 742 686
= 14759 14760
spec 2279 5 2280
spec 14761 3554 14762
subst 14729 14730 14680 14758 14763
refl 14726
law 14765
subst 14728 14720 14680 14764 14766
+ 1 14723
= 14724 14768
= 14722 1
+ 357 13842
* 51 12404
+ 3563 14772
= 14773 1
+ 5 13842
+ 17 14772
= 14776 25
spec 56 3554 1687
refl 14775
law 14779
subst 14777 13842 3554 14778 14780
+ 1 14772
= 14773 14782
refl 14771
law 14784
subst 14783 357 5 3646 14785
subst 14774 14775 14675 14781 14786
spec 13160 3554 13166
subst 14770 14771 14675 14787 14788
refl 14721
law 14790
subst 14769 14719 14675 14789 14791
subst 14725 14726 14681 14767 14792
spec 14657 14675 14658
subst 14679 14721 14681 14793 14794
subst 14679 14681 14517 14718 14795
* 4488 2196
* 1797 14352
= 14798 13235
= 14352 1
* 1797 5
* 1851 17
= 14802 1
+ 357 163
+ 3563 161
= 14805 1
+ 5 163
+ 17 161
= 14808 25
refl 14807
law 14810
subst 14809 163 3554 13094 14811
+ 1 161
= 14805 14813
refl 14804
law 14815
subst 14814 357 5 3646 14816
subst 14806 14807 14675 14812 14817
spec 13256 5 13257
subst 14803 14804 14675 14818 14819
= 14352 2237
refl 2196
law 14822
subst 14821 261 1797 1903 14823
subst 14800 14801 14675 14820 14824
refl 14797
law 14826
subst 14799 2196 14675 14825 14827
* 1 14352
= 14504 14829
refl 14498
law 14831
subst 14830 183 4488 4530 14832
subst 14506 14797 14676 14828 14833
subst 14506 14676 14517 14796 14834
subst 14506 14517 14508 14674 14835
subst 14506 14508 8890 14514 14836
subst 14505 14498 8890 14837 14832
* 10715 1
= 14839 14378
= 1 14501
= 14501 1
* 485 261
* 14843 8890
* 376 238
* 14845 10715
* 1 10715
= 14846 14847
spec 6395 261 6396
refl 14844
law 14850
subst 14848 14843 8890 14849 14851
= 1 14846
* 14845 1
* 376 249
= 14854 14855
* 491 5
* 14857 1
* 491 59
= 14858 14859
all 14860
spec 86 485 1687
spec 14861 261 14862
spec 14856 8890 14863
subst 14853 14844 14499 14864 14851
subst 14842 14844 14319 14852 14865
refl 14499
law 14867
subst 14841 14499 14319 14866 14868
refl 14320
law 14870
subst 14840 14319 14499 14869 14871
subst 14503 8890 14498 14838 14872
* 14352 1
* 9701 14874
* 14504 5363
= 14875 14876
* 9747 59
* 246 6377
= 14878 14879
all 14880
* 241 17
* 14882 59
* 557 70
= 14883 14884
all 14885
all 14886
spec 748 183 1687
spec 14887 485 14888
spec 14881 2196 14889
spec 14877 14361 14890
subst 14497 14500 14320 14873 14891
refl 14382
law 14893
subst 14496 14382 14320 14892 14894
refl 14376
law 14896
subst 14495 14320 14382 14895 14897
subst 14381 14384 14367 14493 14898
+ 14373 1
= 14374 14900
refl 14372
law 14902
subst 14901 14318 14321 1687 14903
subst 14375 14376 14367 14899 14904
+ 14354 1
* 10716 14906
+ 14373 14471
= 14907 14908
* 14342 8
+ 14343 14477
= 14910 14911
all 14912
spec 74 8891 1687
spec 14913 14362 14914
spec 14909 1 14915
subst 14370 14372 14367 14905 14916
mp 14368 14369 14917
intro 14918
mp 14360 14364 14919
intro 14920
mp 14351 1687 14921
intro 14922
gen 14923
mp 14324 14340 14924
intro 14925
dne 14926
mp 14317 1687 14927
intro 14928
gen 14929
mp 14240 14308 14930
intro 14931
dne 14932
mp 14237 1687 14933
intro 14934
gen 14935
mp 233 1687 14936
intro 14937
dne 14938
intro 14939
intro 14940
intro 14941
intro 14942
gen 14943
gen 14944
gen 14945
gen 14946
mp 786 14227 14947
intro 14948
* 2365 69
= 14950 1
* 127 83
* 127 69
* 142 14953
= 14954 1
* 127 12686
* 161 163
= 1 14957
spec 14576 70 14577
refl 744
law 14960
subst 14958 744 14956 14959 14961
= 14954 2276
= 14953 1
* 17 163
= 1 14965
= 14965 1
= 14965 70
refl 12686
law 14969
subst 14968 70 2237 2260 14970
subst 14967 14170 14033 14191 14971
subst 14966 12686 14033 14972 14970
* 17 64
= 14546 1
* 1 69
= 14555 59
refl 14976
law 14978
subst 14977 69 2472 2477 14979
* 2237 5
spec 13786 5 13787
* 70 5
= 14567 2237
refl 14983
law 14985
subst 14984 70 2237 2260 14986
= 1 14567
spec 13769 5 13796
subst 14988 14983 14974 14989 14986
subst 14975 14983 14981 14987 14990
subst 14975 14981 14976 14982 14991
subst 14975 14976 14033 14980 14992
= 14953 686
refl 83
law 14995
subst 14994 59 64 13762 14996
subst 14964 14974 14033 14993 14997
subst 14964 14033 12686 14973 14998
refl 14952
law 15000
subst 14963 83 12686 14999 15001
subst 14955 14956 744 14962 15002
spec 13068 59 13071
subst 14951 14952 744 15003 15004
gen 15005
gen 15006
gen 15007
gen 15008
mp 749 14949 15009
intro 15010
spec 731 1 1687
mp 677 15012 1687
* 183 1
* 17 13672
s 15015
= 15014 15016
imp 15017 89
all 15018
imp 15019 89
s 59
* 6 15021
= 15022 735
spec 15018 15021 1687
s 64
* 208 15025
* 1 1
* 1 15027
s 15028
= 15026 15029
subst 1679 5 208 1687 2543
* 6 5
s 15032
* 389 15033
= 15034 1
+ 15027 15028
+ 15027 15036
+ 15027 15037
+ 1 15038
+ 1 15039
+ 1 15040
+ 51 15041
+ 51 15042
* 208 208
* 208 15044
s 15045
* 6 6
* 6 15047
s 15048
= 1 15049
= 15049 1
+ 15042 51
+ 733 734
+ 733 15053
+ 733 15054
+ 5 15055
+ 5 15056
+ 5 15057
+ 51 15058
+ 15059 51
= 15060 1
+ 15041 51
+ 51 15062
+ 15058 51
+ 51 15064
= 15065 356
= 15064 1
+ 51 15040
+ 1 15068
spec 4823 15040 4825
+ 15040 51
+ 1 15071
+ 15057 51
+ 5 15073
= 15074 8
= 15073 1
+ 51 15039
+ 1 15077
spec 4823 15039 4825
+ 15039 51
+ 1 15080
+ 15056 51
+ 5 15082
= 15083 8
= 15082 1
+ 51 15038
+ 1 15086
spec 4823 15038 4825
+ 15038 51
+ 1 15089
+ 15055 51
+ 5 15091
= 15092 8
= 15091 1
+ 51 15037
+ 15027 15095
+ 733 356
+ 733 1
+ 51 15098
= 15097 15099
+ 13672 8
+ 13672 1
+ 5 15102
= 15101 15103
all 15104
spec 34 15027 1687
spec 15105 51 15106
spec 15100 15037 15107
+ 15037 51
+ 15027 15109
+ 15054 51
+ 733 15111
= 15112 15098
= 15111 1
+ 51 15036
+ 15027 15115
spec 15100 15036 15107
+ 15036 51
+ 15027 15118
+ 15053 51
+ 733 15120
= 15121 15098
= 15120 1
+ 51 15028
+ 15027 15124
spec 15100 15028 15107
+ 15028 51
+ 15027 15127
+ 734 51
+ 733 15129
= 15130 15098
+ 734 1
+ 1 734
= 15132 15133
spec 15 15028 1687
spec 15134 51 15135
refl 15128
law 15137
subst 15131 15127 15124 15136 15138
+ 15053 1
+ 733 15132
= 15140 15141
+ 13672 5
+ 15143 1
= 15144 15101
all 15145
spec 23 15027 1687
spec 15146 15028 15147
spec 15142 51 15148
subst 15123 15128 15125 15139 15149
subst 15123 15125 15115 15126 15150
refl 15119
law 15152
subst 15122 15118 15115 15151 15153
+ 15054 1
+ 733 15140
= 15155 15156
spec 15146 15036 15147
spec 15157 51 15158
subst 15114 15119 15116 15154 15159
subst 15114 15116 15095 15117 15160
refl 15110
law 15162
subst 15113 15109 15095 15161 15163
+ 15055 1
+ 733 15155
= 15165 15166
spec 15146 15037 15147
spec 15167 51 15168
subst 15094 15110 15096 15164 15169
subst 15094 15096 15086 15108 15170
refl 15090
law 15172
subst 15093 15089 15086 15171 15173
+ 15056 1
+ 5 15165
= 15175 15176
spec 22 15038 4835
spec 15177 51 15178
subst 15085 15090 15087 15174 15179
subst 15085 15087 15077 15088 15180
refl 15081
law 15182
subst 15084 15080 15077 15181 15183
+ 15057 1
+ 5 15175
= 15185 15186
spec 22 15039 4835
spec 15187 51 15188
subst 15076 15081 15078 15184 15189
subst 15076 15078 15068 15079 15190
refl 15072
law 15192
subst 15075 15071 15068 15191 15193
+ 15058 1
+ 5 15185
= 15195 15196
spec 22 15040 4835
spec 15197 51 15198
subst 15067 15072 15069 15194 15199
subst 15067 15069 15042 15070 15200
refl 15063
law 15202
subst 15066 15062 15042 15201 15203
+ 15059 1
+ 51 15195
= 15205 15206
spec 1860 15041 1861
spec 15207 51 15208
subst 15061 15063 15043 15204 15209
s 15042
= 1 15060
+ 15042 0
s 15213
+ 15059 0
s 15215
= 15216 208
add0 15042
law 15218
refl 15214
law 15220
subst 15217 15213 15042 15219 15221
addS 15042 0
law 15223
subst 15061 15214 15211 15222 15224
refl 15052
law 15226
subst 15212 15052 15211 15225 15227
= 15049 208
= 15048 1
+ 1 15027
+ 1 15231
+ 51 15232
* 356 15233
+ 5 733
+ 5 15235
+ 51 15236
* 1856 15237
= 15238 1
+ 1 15037
+ 15233 15240
+ 5 15054
+ 15237 15242
= 15243 1
+ 15232 15240
+ 51 15245
+ 15236 15242
+ 51 15247
= 15248 356
= 15247 1
+ 15231 15240
+ 1 15251
+ 15235 15242
+ 5 15253
= 15254 8
= 15253 1
+ 15027 15240
+ 1 15257
+ 733 15242
+ 5 15259
= 15260 8
+ 733 8
+ 5 15098
= 15262 15263
spec 15105 1 15106
spec 15264 15037 15265
refl 15258
law 15267
subst 15261 15257 15039 15266 15268
+ 15235 1
= 15270 15263
spec 22 15027 4835
spec 15271 15240 15272
subst 15256 15258 15040 15269 15273
refl 15252
law 15275
subst 15255 15251 15040 15274 15276
+ 15236 1
+ 5 15270
= 15278 15279
spec 22 15231 4835
spec 15280 15240 15281
subst 15250 15252 15041 15277 15282
refl 15246
law 15284
subst 15249 15245 15041 15283 15285
+ 15237 1
+ 51 15278
= 15287 15288
spec 1860 15232 1861
spec 15289 15240 15290
subst 15244 15246 15042 15286 15291
* 51 15233
* 1 15233
+ 15293 15294
* 51 15237
* 5 15237
+ 15296 15297
= 15298 1
+ 15233 15294
+ 15237 15297
= 15301 15287
= 15297 1
* 1 15232
+ 52 15304
* 5 15236
+ 11783 15306
= 15307 1
+ 1 15304
+ 5 15306
= 15310 8
= 15306 1
* 1 15231
+ 15027 15313
* 5 15235
+ 733 15315
= 15316 15098
* 5 8
+ 733 59
= 15318 15319
spec 73 1 11834
spec 15320 15027 15321
refl 15314
law 15323
subst 15317 15313 15036 15322 15324
spec 15320 15231 15321
subst 15312 15314 15037 15325 15326
refl 15309
law 15328
subst 15311 15304 15037 15327 15329
+ 1 15306
= 15307 15331
refl 15305
law 15333
subst 15332 52 1 11842 15334
subst 15308 15309 15240 15330 15335
spec 11849 15232 11850
subst 15303 15305 15240 15336 15337
refl 15300
law 15339
subst 15302 15294 15240 15338 15340
+ 1 15297
= 15298 15342
= 15296 1
* 51 15232
+ 13839 15345
* 51 15236
+ 13839 15347
= 15348 1
+ 51 15345
+ 51 15347
= 15351 356
= 15347 1
* 51 15231
+ 55 15354
* 51 15235
+ 357 15356
= 15357 1
+ 1 15354
+ 5 15356
= 15360 8
= 15356 1
* 51 15027
+ 55 15363
* 51 733
+ 357 15365
= 15366 1
+ 1 15363
+ 5 15365
= 15369 8
spec 56 15027 1687
refl 15368
law 15372
subst 15370 15363 15027 15371 15373
+ 1 15365
= 15366 15375
refl 15364
law 15377
subst 15376 55 1 12313 15378
subst 15367 15368 15231 15374 15379
spec 13164 1 13165
spec 13163 15027 15381
subst 15362 15364 15231 15380 15382
refl 15359
law 15384
subst 15361 15354 15231 15383 15385
+ 1 15356
= 15357 15387
refl 15355
law 15389
subst 15388 55 1 12313 15390
subst 15358 15359 15232 15386 15391
spec 13163 15231 15381
subst 15353 15355 15232 15392 15393
refl 15350
law 15395
subst 15352 15345 15232 15394 15396
+ 1 15347
= 15348 15398
refl 15346
law 15400
subst 15399 13839 51 13854 15401
subst 15349 15350 15233 15397 15402
spec 13861 15232 13862
subst 15344 15346 15233 15403 15404
refl 15295
law 15406
subst 15343 15293 15233 15405 15407
subst 15299 15300 15241 15341 15408
spec 3575 15233 3578
subst 15239 15295 15241 15409 15410
subst 15239 15241 15042 15292 15411
* 356 15044
* 1856 15047
= 15414 3573
= 15047 1
* 356 356
* 1856 1856
= 15418 1
+ 356 15231
spec 1859 15231 14295
* 1 356
+ 13859 15422
* 51 1856
* 5 1856
+ 15424 15425
= 15426 1
+ 356 15422
+ 1856 15425
= 15429 1857
= 15425 1
+ 52 15027
+ 11783 733
+ 1 733
= 15433 15434
refl 15432
law 15436
subst 15435 52 1 11842 15437
spec 11849 1 11850
subst 15431 15432 15231 15438 15439
refl 15428
law 15441
subst 15430 15422 15231 15440 15442
+ 1 15425
= 15426 15444
= 15424 1
+ 13839 357
= 15447 1
+ 51 55
+ 51 357
= 15450 356
refl 15449
law 15452
subst 15451 55 1 12313 15453
+ 1 357
= 15447 15455
refl 13860
law 15457
subst 15456 13839 51 13854 15458
subst 15448 15449 356 15454 15459
spec 13861 1 13862
subst 15446 13860 356 15460 15461
refl 15423
law 15463
subst 15445 13859 356 15462 15464
subst 15427 15428 15420 15443 15465
spec 3575 356 3578
subst 15419 15423 15420 15466 15467
subst 15419 15420 15233 15421 15468
* 356 208
* 1856 6
= 15471 3573
refl 15470
law 15473
subst 15472 208 356 2309 15474
* 1 6
= 15047 15476
refl 15044
law 15478
subst 15477 208 356 2309 15479
subst 15416 15470 15417 15475 15480
subst 15416 15417 15233 15469 15481
refl 15413
law 15483
subst 15415 15044 15233 15482 15484
* 1 15047
= 15048 15486
refl 15045
law 15488
subst 15487 208 356 2309 15489
subst 15230 15413 15234 15485 15490
subst 15230 15234 15042 15412 15491
refl 15046
law 15493
subst 15229 15045 15042 15492 15494
subst 15051 15211 15052 15228 15495
subst 15051 15052 15043 15210 15496
subst 15050 15046 15043 15497 15494
+ 51 356
+ 51 15231
* 15499 15500
+ 51 1856
+ 51 15235
* 15502 15503
= 15504 1
+ 1 15240
+ 51 15506
+ 15500 15507
+ 5 15242
+ 51 15509
+ 15503 15510
= 15511 1
+ 15231 15507
+ 51 15513
+ 15235 15510
+ 51 15515
= 15516 356
= 15515 1
+ 15027 15507
+ 1 15519
+ 733 15510
+ 5 15521
= 15522 8
= 15521 1
+ 15027 15506
+ 51 15525
+ 733 15509
+ 51 15527
= 15528 356
= 15527 1
spec 15264 15240 15265
subst 15530 15258 15040 15269 15531
refl 15526
law 15533
subst 15529 15525 15040 15532 15534
spec 15100 15506 15107
subst 15524 15526 15068 15535 15536
refl 15520
law 15538
subst 15523 15519 15068 15537 15539
spec 15271 15507 15272
subst 15518 15520 15069 15540 15541
subst 15518 15069 15042 15070 15542
refl 15514
law 15544
subst 15517 15513 15042 15543 15545
+ 15503 1
+ 51 15270
= 15547 15548
spec 1860 15231 1861
spec 15549 15507 15550
subst 15512 15514 15043 15546 15551
* 51 15500
* 356 15500
+ 15553 15554
* 51 15503
* 1856 15503
+ 15556 15557
= 15558 1
+ 15500 15554
+ 15503 15557
= 15561 15547
= 15557 1
+ 1 15036
+ 15500 15564
+ 5 15053
+ 15503 15566
= 15567 1
+ 15231 15564
+ 51 15569
+ 15235 15566
+ 51 15571
= 15572 356
= 15571 1
+ 15027 15564
+ 1 15575
+ 733 15566
+ 5 15577
= 15578 8
spec 15264 15036 15265
refl 15576
law 15581
subst 15579 15575 15240 15580 15582
spec 15271 15564 15272
subst 15574 15576 15506 15583 15584
refl 15570
law 15586
subst 15573 15569 15506 15585 15587
spec 15549 15564 15550
subst 15568 15570 15507 15588 15589
* 1 15500
+ 15553 15591
* 5 15503
+ 15556 15593
= 15594 1
+ 15500 15591
+ 15503 15593
= 15597 15547
= 15593 1
+ 52 15313
+ 11783 15315
= 15601 1
+ 1 15313
+ 5 15315
= 15604 8
refl 15603
law 15606
subst 15605 15313 15036 15322 15607
+ 1 15315
= 15601 15609
refl 15600
law 15611
subst 15610 52 1 11842 15612
subst 15602 15603 15564 15608 15613
spec 11849 15231 11850
subst 15599 15600 15564 15614 15615
refl 15596
law 15617
subst 15598 15591 15564 15616 15618
+ 1 15593
= 15594 15620
= 15556 1
+ 13839 15354
+ 13839 15356
= 15624 1
+ 51 15354
+ 51 15356
= 15627 356
refl 15626
law 15629
subst 15628 15354 15231 15383 15630
= 15624 15387
refl 15623
law 15633
subst 15632 13839 51 13854 15634
subst 15625 15626 15500 15631 15635
spec 13861 15231 13862
subst 15622 15623 15500 15636 15637
refl 15592
law 15639
subst 15621 15553 15500 15638 15640
subst 15595 15596 15565 15619 15641
spec 3575 15500 3578
subst 15563 15592 15565 15642 15643
subst 15563 15565 15507 15590 15644
refl 15560
law 15646
subst 15562 15554 15507 15645 15647
+ 1 15557
= 15558 15649
refl 15555
law 15651
subst 15650 15553 15500 15638 15652
subst 15559 15560 15508 15648 15653
* 15502 1
+ 55 3573
= 15655 15656
spec 3576 356 3577
spec 15657 15500 15658
subst 15505 15555 15508 15654 15659
subst 15505 15508 15043 15552 15660
* 208 1
s 15662
* 15499 15663
* 15502 15033
= 15665 15655
= 15033 1
+ 15231 51
+ 15235 51
= 15669 1
+ 51 15027
+ 1 15671
spec 4823 15027 4825
+ 15027 51
+ 1 15674
+ 733 51
+ 5 15676
= 15677 8
= 15098 15434
spec 15 15027 1687
spec 15679 51 15680
refl 15675
law 15682
subst 15678 15674 15671 15681 15683
spec 15271 51 15272
subst 15670 15675 15672 15684 15685
subst 15670 15672 15500 15673 15686
s 15231
= 1 15669
+ 15231 0
s 15690
+ 15235 0
s 15692
= 15693 208
add0 15231
law 15695
refl 15691
law 15697
subst 15694 15690 15231 15696 15698
addS 15231 0
law 15700
subst 15670 15691 15688 15699 15701
refl 15668
law 15703
subst 15689 15668 15688 15702 15704
= 15033 208
= 15032 1
* 356 1
* 1856 5
= 15709 1
+ 55 15027
+ 357 733
= 15712 15434
refl 15711
law 15714
subst 15713 55 1 12313 15715
spec 3575 1 3578
subst 15710 15711 15231 15716 15717
= 15032 64
refl 15662
law 15720
subst 15719 208 356 2309 15721
subst 15707 15708 15231 15718 15722
refl 15663
law 15724
subst 15706 15662 15231 15723 15725
subst 15667 15688 15668 15705 15726
subst 15667 15668 15500 15687 15727
refl 15664
law 15729
subst 15666 15663 15500 15728 15730
* 1 15033
= 15034 15732
s 208
= 389 1
+ 356 51
+ 1856 51
= 15737 1
+ 51 2287
+ 51 2290
= 15740 356
refl 15739
law 15742
subst 15741 2287 356 2289 15743
spec 1859 51 14295
subst 15738 15739 15499 15744 15745
s 356
= 1 15737
+ 356 0
s 15749
+ 1856 0
s 15751
= 15752 208
add0 356
law 15754
refl 15750
law 15756
subst 15753 15749 356 15755 15757
addS 356 0
law 15759
subst 15738 15750 15747 15758 15760
refl 15736
law 15762
subst 15748 15736 15747 15761 15763
= 389 208
refl 15734
law 15766
subst 15765 208 356 2309 15767
subst 15735 15747 15736 15764 15768
subst 15735 15736 15499 15746 15769
* 15734 15663
refl 15771
law 15772
subst 15733 15734 15499 15770 15773
subst 15035 15664 15501 15731 15774
subst 15035 15501 15043 15661 15775
subst 15035 15043 15046 15498 15776
subst 15030 208 5 15031 15777
mp 15023 15024 15778
intro 15779
mp 15020 1687 15780
intro 15781
gen 15782
mp 211 15013 15783
intro 15784
dne 15785
intro 15786
gen 15787
mp 741 15011 15788
intro 15789
spec 213 1 1687
spec 2488 1 2489
mp 677 15792 1687
mp 2452 15793 7225
intro 15794
mp 207 15791 15795
intro 15796
gen 15797
mp 732 15790 15798
intro 15799
= 8 261
imp 15801 89
all 15802
imp 15803 89
imp 15804 716
imp 677 15805
all 15806
imp 15807 720
imp 15808 89
imp 15809 89
imp 677 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 728 15815
all 15816
imp 1486 716
imp 677 15818
all 15819
imp 15820 215
imp 15821 89
imp 15822 89
imp 677 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
ind 728
= 59 183
imp 15830 89
all 15831
imp 15832 89
imp 1486 15833
imp 677 15834
all 15835
imp 117 89
imp 15836 15837
imp 15838 89
imp 15839 89
imp 460 15840
imp 15841 89
spec 15826 208 1687
mp 460 1687 14242
= 356 0
imp 15845 89
all 15846
imp 15847 89
spec 196 0 1687
spec 2503 1 2504
spec 2502 0 15850
mp 677 15851 1687
mp 1486 15852 1687
mp 15848 15849 15853
intro 15854
dne 15855
intro 15856
intro 15857
gen 15858
mp 15836 1687 15859
mp 117 15860 8097
intro 15861
mp 15839 15844 15862
intro 15863
mp 15842 15843 15864
intro 15865
mp 15828 15829 15866
= 8 238
imp 15868 89
all 15869
imp 15870 89
imp 15871 716
imp 677 15872
all 15873
imp 921 89
imp 15874 15875
imp 15876 89
imp 15877 89
imp 677 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
* 5 183
= 356 15884
imp 15885 89
all 15886
imp 15887 89
* 17 261
= 59 15889
imp 15890 89
all 15891
imp 15892 89
imp 15804 15893
imp 677 15894
all 15895
= 128 15884
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
imp 15896 15901
imp 15902 89
imp 15903 89
imp 15888 15904
imp 15905 89
spec 15881 15476 1687
= 356 183
imp 15908 89
all 15909
imp 15910 89
spec 684 1 1687
spec 683 6 15912
mp 677 15913 1687
spec 460 5 1687
mp 15911 15914 15915
mp 15888 1687 15916
= 1 183
imp 15918 89
= 70 127
imp 15920 89
all 15921
imp 15922 89
= 70 163
imp 15924 89
all 15925
imp 15926 89
imp 15923 15927
spec 697 1 1687
spec 696 5 15929
spec 15928 183 15930
imp 757 384
imp 677 15932
spec 15933 1 1687
mp 677 15934 1687
spec 699 17 13554
spec 224 183 6565
mp 15804 15937 1687
mp 15919 15938 1687
mp 278 15936 15939
mp 712 15935 15940
mp 716 15931 15941
mp 15893 1687 15942
intro 15943
= 64 15884
spec 15891 5 1687
= 2237 15889
subst 1138 1 183 1687 6957
* 1 261
= 266 15949
spec 66 183 1687
spec 15950 5 15951
subst 15947 183 1 15948 15952
mp 15945 15946 15953
intro 15954
mp 15893 1687 15955
intro 15956
mp 15919 15944 15957
intro 15958
dne 15959
intro 15960
intro 15961
gen 15962
mp 15896 1687 15963
= 8 15884
imp 15965 89
all 15966
imp 15967 89
spec 5918 15476 5923
mp 136 15969 1687
spec 707 1 1687
spec 706 6 15971
mp 15911 15972 15915
mp 15968 15970 15973
mp 15900 15964 15974
intro 15975
mp 15903 15917 15976
intro 15977
mp 15906 15907 15978
intro 15979
intro 15980
mp 136 1687 1687
intro 15982
intro 15983
mp 721 1687 15984
intro 15985
dne 15986
mp 136 15981 15987
intro 15988
mp 719 1687 1687
intro 15990
intro 15991
mp 721 1687 15992
intro 15993
dne 15994
mp 719 15989 15995
intro 15996
mp 722 1687 1687
intro 15998
intro 15999
mp 724 1687 16000
intro 16001
dne 16002
mp 722 15997 16003
intro 16004
mp 724 1687 10407
intro 16006
dne 16007
mp 677 16005 16008
intro 16009
mp 725 16010 1687
mp 15883 1687 16011
intro 16012
gen 16013
mp 727 1687 16014
intro 16015
dne 16016
intro 16017
gen 16018
mp 15817 15867 16019
gen 16020
mp 730 15800 16021
intro 16022
+ 2249 1
= 16024 69
imp 16025 89
all 16026
imp 16027 89
= 25 2249
imp 16029 89
all 16030
imp 16031 89
= 128 2251
imp 16033 89
all 16034
imp 16035 89
+ 2251 1
= 16037 5
imp 16038 89
all 16039
imp 16040 89
imp 16041 136
imp 16036 16042
spec 11258 11783 11259
spec 16043 59 16044
= 5 11783
spec 7663 11783 7664
= 1 2249
refl 11783
law 16049
subst 16048 11783 5 11808 16050
mp 16046 16047 16051
mp 16032 16045 16052
= 16037 163
imp 16054 89
all 16055
imp 16056 89
imp 677 16057
imp 2382 16058
= 162 2275
imp 16060 89
all 16061
imp 16062 89
imp 123 16063
imp 2386 16064
all 16065
= 1701 127
imp 16067 89
all 16068
imp 16069 89
= 2397 163
imp 16071 89
all 16072
imp 16073 89
imp 123 16074
imp 16070 16075
all 16076
all 16077
spec 172 5 1687
spec 16078 5 16079
spec 16066 51 16080
spec 16059 1 16081
mp 10442 16082 10444
mp 677 16083 1687
mp 16028 16053 16084
intro 16085
gen 16086
gen 16087
mp 708 16023 16088
intro 16089
+ 4515 1
= 16091 2290
imp 16092 89
all 16093
imp 16094 89
= 4563 18
imp 16096 89
all 16097
imp 16098 89
imp 16099 5916
all 16100
spec 181 5 1687
spec 16101 1 16102
spec 179 51 16103
= 184 2290
imp 16105 89
all 16106
imp 16107 89
= 16091 183
imp 16109 89
all 16110
imp 16111 89
+ 1805 1
= 16113 261
imp 16114 89
all 16115
imp 16116 89
= 16113 5
imp 16118 89
all 16119
imp 16120 89
imp 2674 16121
imp 16117 16122
+ 1807 1
= 16124 17
imp 16125 89
all 16126
imp 16127 89
= 16124 5
imp 16129 89
all 16130
imp 16131 89
imp 123 16132
imp 16128 16133
all 16134
spec 140 2290 1687
spec 16135 6 16136
spec 16123 2287 16137
= 2290 6
imp 14277 16121
spec 125 2290 1687
spec 16140 6 16141
subst 15918 6 1856 14288 2693
subst 14277 1856 6 16143 14275
mp 16139 16142 16144
mp 16112 16138 16145
= 7 2290
imp 16147 89
all 16148
imp 16149 89
= 429 183
imp 16151 89
all 16152
imp 16153 89
imp 201 2674
imp 16154 16155
spec 2683 208 2684
spec 16156 2287 16157
mp 188 16158 1687
= 208 2287
spec 8113 2287 8114
subst 2291 2287 356 2289 2307
subst 2286 356 2287 16162 2309
mp 16160 16161 16163
mp 16150 16159 16164
mp 16108 16146 16165
mp 16095 16104 16166
intro 16167
gen 16168
gen 16169
mp 701 16090 16170
intro 16171
= 2276 742
imp 16173 89
all 16174
imp 16175 89
* 127 64
= 16177 69
spec 16174 64 1687
* 142 2472
= 16180 1
* 686 5
* 2275 17
= 16183 2237
refl 16182
law 16185
subst 16184 686 17 1687 16186
= 1 16183
spec 13069 1 13070
spec 12616 5 16189
subst 16188 16182 16177 16190 16186
subst 16181 16182 69 16187 16191
mp 16178 16179 16192
intro 16193
mp 16176 1687 16194
intro 16195
gen 16196
mp 689 1687 16197
intro 16198
dne 16199
intro 16200
gen 16201
gen 16202
gen 16203
mp 698 16172 16204
intro 16205
+ 13839 1
= 16207 69
imp 16208 89
all 16209
imp 16210 89
= 356 13839
imp 16212 89
all 16213
imp 16214 89
= 16207 5
imp 16216 89
all 16217
imp 16218 89
imp 16219 677
imp 16215 16220
spec 2503 13839 2504
spec 16221 59 16222
= 51 13839
spec 6926 13839 6927
= 1 13839
refl 13839
law 16227
subst 16226 13839 51 13854 16228
mp 16224 16225 16229
mp 16215 16223 16230
= 16207 163
imp 16232 89
all 16233
imp 16234 89
imp 677 16235
imp 859 16236
= 11313 2275
imp 16238 89
all 16239
imp 16240 89
imp 123 16241
imp 753 16242
all 16243
spec 11328 5 11329
spec 16244 51 16245
spec 16237 1 16246
mp 673 16247 1687
mp 677 16248 1687
mp 16211 16231 16249
intro 16250
intro 16251
gen 16252
gen 16253
mp 685 16206 16254
intro 16255
= 0 364
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
imp 362 16261
imp 16262 89
= 0 399
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
imp 397 16268
imp 16269 89
imp 6839 16270
= 0 413
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
imp 412 16276
imp 16277 89
imp 6873 16278
imp 16279 89
imp 16271 16280
imp 16281 89
imp 10474 16282
imp 375 16283
all 16284
all 16285
imp 16263 89
imp 16286 16287
imp 16288 89
imp 16289 89
imp 16263 16290
imp 16291 89
imp 16292 89
all 16293
imp 16294 89
spec 666 0 1687
* 51 0
s 16297
= 356 16298
imp 16299 89
all 16300
imp 16301 89
* 1 16298
+ 16303 0
= 0 16304
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
imp 16302 16309
imp 16310 89
* 183 0
s 16312
= 7 16313
imp 16314 89
all 16315
imp 16316 89
* 1 16313
+ 16318 5
= 0 16319
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
imp 16317 16324
imp 16325 89
* 391 0
s 16327
= 390 16328
imp 16329 89
all 16330
imp 16331 89
* 1 16328
+ 16333 6
= 0 16334
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
imp 16332 16339
imp 16340 89
imp 1057 16341
= 7 16328
imp 16343 89
all 16344
imp 16345 89
+ 16333 5
= 0 16347
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
imp 16346 16352
imp 16353 89
imp 1058 16354
imp 16355 89
imp 16342 16356
imp 16357 89
imp 16326 16358
imp 375 16359
all 16360
all 16361
imp 16311 89
imp 16362 16363
imp 16364 89
imp 16365 89
imp 16311 16366
imp 16367 89
spec 16293 0 1687
= 1831 16298
spec 16300 0 1687
= 1831 1
= 1 16298
= 16298 208
mul0 51
law 16375
refl 16298
law 16377
subst 16374 16297 0 16376 16378
subst 16373 16298 51 16379 16378
subst 16372 51 16298 16380 1835
mp 16370 16371 16381
intro 16382
mp 16302 1687 16383
* 0 16298
+ 16385 0
= 0 16386
spec 16306 0 1687
= 1 16386
= 16386 1
+ 0 0
add0 0
law 16392
= 16386 2293
= 16385 1
* 0 51
spec 49 51 1687
= 16385 48
refl 16385
law 16399
subst 16398 16298 51 16379 16400
subst 16395 16396 0 16397 16401
refl 16386
law 16403
subst 16394 16385 0 16402 16404
subst 16390 16391 0 16393 16405
subst 16389 16386 0 16406 16404
mp 16387 16388 16407
intro 16408
mp 16308 16384 16409
intro 16410
mp 16311 1687 16411
mp 16362 1687 10501
mp 16311 16413 16411
intro 16414
mp 16365 16412 16415
intro 16416
mp 16368 16369 16417
intro 16418
mp 16295 16296 16419
intro 16420
gen 16421
mp 669 16256 16422
intro 16423
imp 1135 119
imp 8400 16425
all 16426
all 16427
imp 638 16428
all 16429
imp 2959 3996
imp 16431 89
imp 16432 89
imp 371 16433
imp 16434 89
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 3516 119
imp 16441 16442
all 16443
all 16444
ind 638
imp 2984 206
spec 455 17 1687
spec 16447 1 16448
mp 3516 16449 1687
subst 1138 1 0 16450 6957
spec 16447 5 16448
mp 16441 16452 1687
subst 7191 0 1 16451 16453
intro 16454
intro 16455
gen 16456
gen 16457
mp 16445 16446 16458
= 17 208
imp 8338 16460
imp 8403 7191
imp 16462 89
imp 16461 16463
imp 16464 89
imp 16465 89
imp 5672 16466
imp 16467 89
imp 16468 89
all 16469
imp 6290 89
imp 16471 89
imp 5905 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
imp 5659 16477
imp 495 592
all 16479
imp 16480 209
imp 16480 89
imp 16482 119
imp 16483 89
imp 16481 16484
imp 16485 89
imp 16486 89
imp 7730 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 8416 16492
all 16493
spec 609 127 1687
spec 16494 17 16495
spec 16478 5 16496
mp 8400 16497 1687
imp 6285 16460
imp 6287 7191
imp 16500 89
imp 16499 16501
imp 16502 89
imp 16503 89
imp 5905 16504
imp 16505 89
imp 16506 89
all 16507
imp 6293 209
imp 6295 119
imp 16510 89
imp 16509 16511
imp 16512 89
imp 16513 89
imp 5958 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 5695 16519
imp 4400 572
imp 16521 89
imp 16522 89
imp 371 16523
imp 16524 89
imp 16525 89
all 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
imp 4427 209
imp 4429 119
imp 16533 89
imp 16532 16534
imp 16535 89
imp 16536 89
imp 16531 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 4715 16542
all 16543
spec 609 142 1687
spec 16544 127 16545
spec 16520 5 16546
mp 8327 16547 1687
= 127 17
mp 16500 1687 1687
intro 16550
intro 16551
mp 16502 1687 16552
intro 16553
dne 16554
mp 6287 16555 1687
subst 3018 17 1 16556 3020
= 3045 5933
imp 16558 89
all 16559
imp 16560 89
+ 5938 240
= 17 16562
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
imp 16561 16567
imp 16568 89
imp 16569 89
imp 5931 16570
imp 16571 89
imp 16572 89
imp 371 16573
imp 16574 89
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 5958 7191
imp 16581 16582
= 429 6070
imp 16584 89
all 16585
imp 16586 89
+ 6075 127
= 17 16588
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
imp 16587 16593
imp 16594 89
imp 16595 89
imp 6068 16596
imp 16597 89
imp 16598 89
imp 371 16599
imp 16600 89
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
all 16605
imp 16606 89
imp 16607 119
imp 6095 16608
all 16609
spec 16610 5 1687
spec 16583 1 16611
mp 7702 16612 1687
mp 5905 16613 1687
subst 7191 1 17 16557 16614
= 127 6
imp 6285 16616
= 127 5
imp 6287 16618
imp 16619 89
imp 16617 16620
mp 16619 1687 1687
intro 16622
intro 16623
mp 16621 1687 16624
intro 16625
dne 16626
mp 6287 16627 1687
subst 5179 5 17 16615 16628
mp 16549 1687 16629
intro 16630
mp 16499 1687 1687
intro 16632
intro 16633
mp 16502 1687 16634
intro 16635
dne 16636
mp 6285 16637 1687
subst 3018 17 208 16638 3020
= 183 208
subst 16640 5 1 16614 2693
subst 2688 208 17 16639 16641
mp 16617 1687 1687
intro 16643
intro 16644
mp 16621 1687 16645
intro 16646
dne 16647
mp 6285 16648 1687
subst 5179 6 17 16642 16649
mp 16549 1687 16650
intro 16651
mp 6287 16631 16652
intro 16653
dne 16654
intro 16655
mp 16503 1687 1687
intro 16657
intro 16658
mp 16505 1687 16659
intro 16660
dne 16661
mp 16503 16656 16662
intro 16663
mp 5905 1687 1687
intro 16665
intro 16666
mp 16505 1687 16667
intro 16668
dne 16669
mp 5905 16664 16670
intro 16671
mp 16506 16672 1687
mp 16549 1687 16673
intro 16674
gen 16675
mp 16508 16548 16676
intro 16677
dne 16678
intro 16679
mp 16465 1687 1687
intro 16681
intro 16682
mp 16467 1687 16683
intro 16684
dne 16685
mp 16465 16680 16686
intro 16687
mp 5672 1687 1687
intro 16689
intro 16690
mp 16467 1687 16691
intro 16692
dne 16693
mp 5672 16688 16694
intro 16695
mp 16468 16696 1687
mp 37 1687 16697
intro 16698
gen 16699
mp 16470 16498 16700
intro 16701
dne 16702
intro 16703
intro 16704
gen 16705
gen 16706
intro 16707
gen 16708
mp 16430 16459 16709
gen 16710
mp 640 16424 16711
intro 16712
imp 16470 89
= 127 208
imp 6285 16715
imp 6287 2535
imp 16717 89
imp 16716 16718
imp 16719 89
imp 16720 89
imp 5905 16721
imp 16722 89
imp 16723 89
all 16724
imp 16725 89
s 14882
= 7 16727
imp 16728 89
all 16729
imp 16730 89
* 1 16727
+ 16732 5
= 127 16733
imp 16734 89
all 16735
imp 16736 89
imp 16737 89
imp 16731 16738
imp 16739 89
imp 16740 89
all 16741
imp 8697 89
all 16743
imp 16744 89
all 16745
spec 483 5 1687
spec 16746 1 16747
spec 481 127 16748
= 142 208
imp 6293 16750
imp 6295 5179
imp 16752 89
imp 16751 16753
imp 16754 89
imp 16755 89
imp 5958 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
spec 16759 1 1687
= 142 364
imp 16763 89
all 16764
imp 16765 89
imp 16766 89
imp 362 16767
imp 16768 89
= 485 300
imp 16770 89
all 16771
imp 16772 89
imp 16773 89
imp 298 16774
imp 16775 89
= 485 399
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
imp 397 16781
imp 16782 89
imp 1160 16783
= 485 413
imp 16785 89
all 16786
imp 16787 89
imp 16788 89
imp 412 16789
imp 16790 89
imp 1162 16791
imp 16792 89
imp 16784 16793
imp 16794 89
imp 16776 16795
imp 1218 16796
all 16797
all 16798
= 184 1223
imp 16800 89
all 16801
imp 16802 89
+ 1228 17
= 142 16804
imp 16805 89
all 16806
imp 16807 89
imp 16808 89
imp 16803 16809
imp 16810 89
imp 16811 89
imp 16799 16812
imp 16813 89
imp 16814 89
imp 16769 16815
imp 16816 89
imp 16817 89
all 16818
imp 16819 89
spec 5903 17 1687
= 356 8776
imp 16822 89
all 16823
imp 16824 89
+ 8781 0
= 127 16826
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
imp 16825 16831
imp 16832 89
* 391 142
s 16834
= 390 16835
imp 16836 89
all 16837
imp 16838 89
* 1 16835
+ 16840 6
= 240 16841
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
imp 16839 16846
imp 16847 89
imp 546 16848
= 7 16835
imp 16850 89
all 16851
imp 16852 89
+ 16840 5
= 240 16854
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
imp 16853 16859
imp 16860 89
imp 548 16861
imp 16862 89
imp 16849 16863
imp 16864 89
imp 1030 16865
imp 539 16866
all 16867
all 16868
imp 16869 16741
imp 16870 89
imp 16871 89
imp 16833 16872
imp 16873 89
spec 16818 5 1687
mp 16833 1687 1687
= 429 4172
imp 16877 89
all 16878
imp 16879 89
* 1064 240
s 16881
= 390 16882
imp 16883 89
all 16884
imp 16885 89
* 1 16882
+ 16887 6
= 485 16888
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
imp 16886 16893
imp 16894 89
imp 6340 16895
= 7 16882
imp 16897 89
all 16898
imp 16899 89
+ 16887 5
= 485 16901
imp 16902 89
all 16903
imp 16904 89
imp 16905 89
imp 16900 16906
imp 16907 89
imp 6342 16908
imp 16909 89
imp 16896 16910
imp 16911 89
imp 9786 16912
imp 16880 16913
* 391 485
s 16915
= 390 16916
imp 16917 89
all 16918
imp 16919 89
* 1 16916
+ 16921 6
= 376 16922
imp 16923 89
all 16924
imp 16925 89
imp 16926 89
imp 16920 16927
imp 16928 89
imp 2877 16929
= 7 16916
imp 16931 89
all 16932
imp 16933 89
+ 16921 5
= 376 16935
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
imp 16934 16940
imp 16941 89
imp 2879 16942
imp 16943 89
imp 16930 16944
imp 16945 89
imp 888 16946
imp 4340 16947
all 16948
spec 16949 5 1687
spec 16914 1 16950
imp 10023 2674
imp 10286 16952
spec 2683 485 2684
spec 16953 486 16954
mp 539 16955 1687
spec 117 485 1687
mp 6061 16956 16957
mp 1104 16951 16958
mp 1030 16959 1687
intro 16960
intro 16961
gen 16962
gen 16963
mp 16869 1687 16964
mp 16740 16965 1687
intro 16966
mp 16871 16876 16967
intro 16968
mp 16874 16875 16969
intro 16970
mp 16820 16821 16971
intro 16972
mp 5905 1687 16973
* 1108 17
s 16975
= 390 16976
imp 16977 89
all 16978
imp 16979 89
* 1 16976
+ 16981 6
= 127 16982
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
imp 16980 16987
imp 16988 89
= 239 16976
imp 16990 89
all 16991
imp 16992 89
+ 16981 142
= 127 16994
imp 16995 89
all 16996
imp 16997 89
imp 16998 89
imp 16993 16999
imp 17000 89
* 1726 127
s 17002
= 3045 17003
imp 17004 89
all 17005
imp 17006 89
* 1 17003
+ 17008 240
= 142 17009
imp 17010 89
all 17011
imp 17012 89
imp 17013 89
imp 17007 17014
imp 17015 89
= 7 17003
imp 17017 89
all 17018
imp 17019 89
+ 17008 5
= 142 17021
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
imp 17020 17026
imp 17027 89
imp 17028 5179
imp 17016 17029
* 4344 142
s 17031
= 184 17032
imp 17033 89
all 17034
imp 17035 89
* 1 17032
+ 17037 17
= 240 17038
imp 17039 89
all 17040
imp 17041 89
imp 17042 89
imp 17036 17043
imp 17044 89
= 7 17032
imp 17046 89
all 17047
imp 17048 89
+ 17037 5
= 240 17050
imp 17051 89
all 17052
imp 17053 89
imp 17054 89
imp 17049 17055
imp 17056 89
imp 17057 119
imp 17045 17058
all 17059
imp 9786 119
imp 9774 17061
all 17062
all 17063
= 376 329
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
imp 327 17069
imp 17070 89
= 376 341
imp 17072 89
all 17073
imp 17074 89
imp 17075 89
imp 340 17076
imp 17077 89
imp 17078 119
imp 17071 17079
all 17080
all 17081
all 17082
spec 354 17 1687
spec 17083 5 17084
spec 17064 238 17085
spec 17060 127 17086
spec 17030 208 17087
mp 17001 17088 1687
imp 6285 16989
= 7 16976
imp 17091 89
all 17092
imp 17093 89
+ 16981 5
= 127 17095
imp 17096 89
all 17097
imp 17098 89
imp 17099 89
imp 17094 17100
imp 17101 89
imp 6287 17102
imp 17103 89
imp 17090 17104
= 3045 241
imp 17106 89
all 17107
imp 17108 89
= 2025 486
imp 17110 89
all 17111
imp 17112 89
* 486 127
s 17114
= 7 17115
imp 17116 89
all 17117
imp 17118 89
* 1 17115
+ 17120 5
= 142 17121
imp 17122 89
all 17123
imp 17124 89
imp 17125 89
imp 17119 17126
imp 17127 89
= 390 17003
imp 17129 89
all 17130
imp 17131 89
+ 17008 6
= 142 17133
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
imp 17132 17138
imp 17139 89
imp 6293 17140
imp 6295 17028
imp 17142 89
imp 17141 17143
imp 17144 89
imp 17128 17145
imp 17113 17146
imp 1104 16866
all 17148
spec 17149 142 1687
spec 17147 1 17150
spec 107 238 1687
mp 17109 17151 17152
mp 16740 17153 1687
mp 17090 1687 1687
intro 17155
intro 17156
mp 17105 17154 17157
intro 17158
dne 17159
mp 6285 17160 1687
mp 16989 17089 17161
intro 17162
mp 16716 1687 17163
spec 17030 1 17087
mp 17001 17165 1687
mp 17103 1687 1687
intro 17167
intro 17168
mp 17105 17154 17169
intro 17170
dne 17171
mp 6287 17172 1687
mp 17102 17166 17173
intro 17174
mp 16717 17164 17175
intro 17176
mp 16720 16974 17177
intro 17178
mp 16723 16762 17179
intro 17180
mp 16761 1687 17181
intro 17182
gen 17183
mp 16742 16749 17184
intro 17185
dne 17186
intro 17187
mp 523 1687 1687
intro 17189
intro 17190
mp 525 1687 17191
intro 17192
dne 17193
mp 523 17188 17194
intro 17195
mp 507 1687 1687
intro 17197
intro 17198
mp 525 1687 17199
intro 17200
dne 17201
mp 507 17196 17202
intro 17203
mp 526 1687 1687
intro 17205
intro 17206
mp 528 1687 17207
intro 17208
dne 17209
mp 526 17204 17210
intro 17211
mp 528 1687 9520
intro 17213
dne 17214
mp 371 17212 17215
intro 17216
mp 529 17217 1687
mp 16726 1687 17218
intro 17219
gen 17220
mp 531 1687 17221
intro 17222
dne 17223
mp 16714 1687 17224
intro 17225
gen 17226
mp 534 1687 17227
intro 17228
dne 17229
intro 17230
gen 17231
gen 17232
gen 17233
mp 610 16713 17234
intro 17235
imp 316 89
all 17237
+ 836 5
= 17239 17
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
imp 340 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
spec 472 3629 1687
spec 17249 17 17250
imp 348 89
all 17252
imp 17253 89
spec 17252 1 1687
= 17239 240
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
imp 340 17260
imp 17261 89
imp 17262 348
* 766 1
+ 17264 5
= 17265 485
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
imp 8557 17270
imp 17271 89
imp 17272 8566
all 17273
= 309 376
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
imp 298 17279
imp 17280 89
= 376 300
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
imp 298 17286
imp 17287 89
imp 17281 17288
all 17289
all 17290
spec 477 127 1687
spec 17291 17 17292
spec 17274 5 17293
spec 17263 1 17294
mp 316 17295 1687
mp 307 17255 17296
intro 17297
mp 17254 1687 17298
intro 17299
gen 17300
mp 17238 17251 17301
intro 17302
dne 17303
gen 17304
gen 17305
gen 17306
mp 484 17236 17307
intro 17308
mp 298 1687 1687
intro 17310
intro 17311
mp 315 1687 17312
intro 17313
dne 17314
mp 298 1687 17315
mp 313 1687 1687
intro 17317
intro 17318
mp 315 1687 17319
intro 17320
dne 17321
spec 331 1 1687
+ 11200 17
= 17324 42
= 836 328
spec 66 294 1687
spec 17326 1 17327
refl 309
law 17329
subst 17325 308 299 17328 17330
= 1 17324
subst 17332 309 142 1687 17330
subst 2572 309 300 17331 17333
mp 301 17323 17334
intro 17335
mp 333 1687 17336
intro 17337
gen 17338
mp 312 17322 17339
intro 17340
dne 17341
mp 304 17316 17342
intro 17343
intro 17344
gen 17345
gen 17346
gen 17347
gen 17348
mp 478 17309 17349
intro 17350
= 279 183
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
imp 278 17356
imp 17357 89
imp 17358 89
all 17359
imp 17360 89
imp 471 17361
all 17362
= 7 183
imp 17364 89
all 17365
imp 17366 89
+ 15014 5
= 17368 0
imp 17369 89
all 17370
imp 17371 89
imp 17372 89
imp 17367 17373
imp 17374 89
imp 17375 89
all 17376
imp 17377 89
ind 471
+ 58 0
= 17380 0
imp 17381 89
all 17382
imp 17383 89
imp 17384 89
imp 460 17385
imp 17386 89
spec 17376 0 1687
* 208 0
+ 17389 0
= 17390 0
spec 17382 0 1687
* 6 0
+ 17393 0
= 17394 1
mul0 208
law 17396
add0 17389
law 17398
subst 17395 17389 0 17397 17399
mp 17391 17392 17400
intro 17401
mp 17384 15844 17402
intro 17403
mp 17387 17388 17404
intro 17405
mp 17378 17379 17406
+ 249 5
= 17408 261
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
imp 13350 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
mp 465 1687 1687
intro 17419
intro 17420
mp 467 1687 17421
intro 17422
dne 17423
+ 14425 5
= 17425 238
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
imp 13431 17430
imp 17431 89
imp 17432 89
all 17433
imp 17434 89
= 6 261
imp 17436 89
= 8815 238
imp 17438 89
all 17439
imp 17440 89
+ 249 183
= 17442 261
imp 17443 89
all 17444
imp 17445 89
imp 17446 89
imp 17441 17447
imp 17448 89
spec 17433 6 1687
imp 2688 89
= 1065 5
imp 17452 89
all 17453
imp 17454 89
imp 17451 17455
imp 2674 17456
spec 225 6 1687
spec 17457 261 17458
mp 10450 17459 1687
mp 17437 17460 1687
mp 17441 1687 17461
+ 266 6
= 17463 183
spec 17444 1 1687
+ 246 183
= 17466 1
s 279
+ 246 17
s 17469
= 17470 208
refl 17468
law 17472
subst 17471 279 17 1687 17473
addS 266 5
law 17475
subst 17467 17468 183 17474 17476
mp 17464 17465 17477
intro 17478
mp 17446 17462 17479
intro 17480
mp 17449 17450 17481
intro 17482
mp 17435 1687 17483
intro 17484
+ 249 0
= 17486 261
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
imp 11302 17491
imp 17492 89
spec 17433 0 1687
spec 460 127 1687
mp 11302 1687 17495
* 261 208
+ 17497 0
= 17498 183
spec 17488 208 1687
* 238 6
+ 17501 0
= 17502 1
+ 266 261
+ 246 238
= 17505 1
+ 64 1
+ 64 183
= 17507 17508
subst 15918 6 261 1687 2693
subst 2576 261 6 17510 2578
+ 58 6
refl 17512
law 17513
subst 17509 6 261 17511 17514
subst 17506 17463 183 17477 17515
mulS 261 1
law 17517
add0 17497
law 17519
subst 17503 17497 17504 17518 17520
subst 17503 17504 183 17516 17521
mp 17499 17500 17522
intro 17523
mp 17490 17496 17524
intro 17525
mp 17493 17494 17526
intro 17527
mp 17435 1687 17528
intro 17529
mp 17437 17485 17530
intro 17531
dne 17532
mp 17435 1687 17533
intro 17534
gen 17535
mp 464 17424 17536
intro 17537
dne 17538
intro 17539
mp 278 1687 1687
intro 17541
intro 17542
mp 467 1687 17543
intro 17544
dne 17545
mp 278 17540 17546
mp 17418 1687 17547
intro 17548
gen 17549
mp 470 1687 17550
intro 17551
dne 17552
intro 17553
gen 17554
mp 17363 17407 17555
gen 17556
mp 473 17351 17557
intro 17558
imp 112 460
spec 190 0 1687
spec 17560 1 17561
mp 112 17562 5417
gen 17563
mp 461 17559 17564
intro 17565
= 239 8776
imp 17567 89
all 17568
imp 17569 89
+ 8781 142
= 127 17571
imp 17572 89
all 17573
imp 17574 89
imp 17575 89
imp 17570 17576
imp 17577 89
imp 8789 2535
imp 17578 17579
= 184 8739
imp 17581 89
all 17582
imp 17583 89
+ 8744 17
= 142 17585
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
imp 17584 17590
imp 17591 89
= 7 8739
imp 17593 89
all 17594
imp 17595 89
+ 8744 5
= 142 17597
imp 17598 89
all 17599
imp 17600 89
imp 17601 89
imp 17596 17602
imp 17603 89
imp 17604 119
imp 17592 17605
all 17606
= 485 329
imp 17608 89
all 17609
imp 17610 89
imp 17611 89
imp 327 17612
imp 17613 89
= 485 341
imp 17615 89
all 17616
imp 17617 89
imp 17618 89
imp 340 17619
imp 17620 89
imp 17621 119
imp 17614 17622
all 17623
all 17624
all 17625
spec 354 5 1687
spec 17626 1 17627
spec 352 0 17628
spec 17607 17 17629
spec 17580 0 17630
mp 441 17631 1687
mp 371 17632 1687
intro 17633
mp 441 1687 1687
intro 17635
intro 17636
mp 443 1687 17637
intro 17638
dne 17639
mp 441 17634 17640
intro 17641
mp 428 1687 1687
intro 17643
intro 17644
mp 443 1687 17645
intro 17646
dne 17647
mp 428 17642 17648
intro 17649
mp 444 1687 1687
intro 17651
intro 17652
mp 446 1687 17653
intro 17654
dne 17655
mp 444 17650 17656
intro 17657
mp 446 1687 9520
intro 17659
dne 17660
mp 371 17658 17661
intro 17662
mp 447 17663 1687
mp 2466 1687 17664
intro 17665
gen 17666
mp 449 1687 17667
intro 17668
dne 17669
mp 1403 1687 17670
intro 17671
gen 17672
mp 452 1687 17673
intro 17674
dne 17675
intro 17676
gen 17677
gen 17678
mp 456 17566 17679
intro 17680
+ 836 17
= 17682 240
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
imp 327 17687
imp 17688 89
+ 11354 127
= 17690 485
imp 17691 89
all 17692
imp 17693 89
imp 17694 89
imp 11181 17695
imp 17696 89
= 7 3527
imp 17698 89
all 17699
imp 17700 89
+ 11354 5
= 17702 485
imp 17703 89
all 17704
imp 17705 89
imp 17706 89
imp 17701 17707
imp 17708 89
imp 17709 7191
imp 17697 17710
+ 11366 17
= 17712 376
imp 17713 89
all 17714
imp 17715 89
imp 17716 89
imp 10574 17717
imp 17718 89
= 7 10570
imp 17720 89
all 17721
imp 17722 89
+ 11366 5
= 17724 376
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
imp 17723 17729
imp 17730 89
imp 17731 119
imp 17719 17732
all 17733
= 267 491
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
imp 265 17739
imp 17740 89
= 279 491
imp 17742 89
all 17743
imp 17744 89
imp 17745 89
imp 278 17746
imp 17747 89
imp 17748 119
imp 17741 17749
all 17750
all 17751
spec 291 142 1687
spec 17752 293 17753
spec 17734 5 17754
spec 17711 1 17755
+ 10548 5
= 485 17757
imp 17758 89
all 17759
imp 17760 89
imp 17761 89
imp 17701 17762
imp 17763 89
imp 17764 17709
+ 11388 5
= 17766 376
imp 17767 89
all 17768
imp 17769 89
imp 17770 89
imp 879 17771
imp 17772 89
imp 888 17773
all 17774
= 491 300
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
imp 298 17780
imp 17781 89
= 309 491
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
imp 298 17787
imp 17788 89
imp 17782 17789
all 17790
all 17791
spec 320 142 1687
spec 17792 127 17793
spec 17775 17 17794
spec 17765 5 17795
mp 336 17796 1687
mp 17689 17756 17797
spec 17765 1 17795
mp 348 17799 1687
mp 17262 17798 17800
intro 17801
intro 17802
gen 17803
gen 17804
gen 17805
gen 17806
gen 17807
mp 355 17681 17808
intro 17809
mp 306 1687 17312
intro 17811
dne 17812
mp 298 1687 17813
spec 17684 1 1687
= 17324 1
subst 17816 300 142 11120 17331
mp 310 17815 17817
intro 17818
mp 17686 1687 17819
intro 17820
gen 17821
mp 303 11113 17822
intro 17823
dne 17824
mp 313 17814 17825
intro 17826
intro 17827
gen 17828
gen 17829
gen 17830
gen 17831
mp 321 17810 17832
intro 17833
imp 251 89
all 17835
= 247 17469
= 1810 2245
= 142 127
imp 17838 17839
= 4495 13
= 240 5
imp 17841 17842
all 17843
spec 46 127 1687
spec 17844 17 17845
spec 17840 246 17846
+ 14882 142
= 17848 1
= 485 1
+ 14425 127
+ 14882 127
= 17851 17852
= 429 241
imp 17854 89
all 17855
imp 17856 89
= 239 486
imp 17858 89
all 17859
imp 17860 89
+ 557 127
= 17862 485
+ 14425 142
= 17864 485
imp 17865 219
imp 17863 17866
imp 17861 17867
= 3045 1100
imp 17869 89
all 17870
imp 17871 89
+ 1222 142
= 17873 376
* 486 1
+ 17875 240
= 17876 376
imp 17877 219
imp 17874 17878
imp 17872 17879
all 17880
= 2025 4172
imp 17882 89
all 17883
imp 17884 89
+ 4309 240
= 17886 491
* 1100 1
+ 17888 17
= 17889 491
imp 17890 219
imp 17887 17891
imp 17885 17892
all 17893
all 17894
= 239 4336
imp 17896 89
all 17897
imp 17898 89
+ 5932 127
= 17900 540
* 4172 1
+ 17902 17
= 17903 540
imp 17904 219
imp 17901 17905
imp 17899 17906
all 17907
all 17908
all 17909
= 247 1154
= 250 1154
imp 17912 219
imp 17911 17913
imp 245 17914
all 17915
all 17916
all 17917
all 17918
spec 259 240 1687
spec 17919 142 17920
spec 17910 17 17921
spec 17895 127 17922
spec 17881 1 17923
spec 17868 5 17924
mp 17857 17925 1687
mp 251 17926 1687
mp 248 17927 1687
mp 123 7195 17928
= 3045 486
imp 17930 89
all 17931
imp 17932 89
= 17848 485
= 17851 485
imp 17935 712
imp 17934 17936
imp 17933 17937
= 2025 1100
imp 17939 89
all 17940
imp 17941 89
+ 1222 240
= 17943 376
+ 17875 142
= 17945 376
imp 17946 219
imp 17944 17947
imp 17942 17948
all 17949
= 2195 4172
imp 17951 89
all 17952
imp 17953 89
+ 4309 485
= 17955 491
imp 17956 17891
imp 17954 17957
all 17958
all 17959
spec 17910 127 17921
spec 17960 17 17961
spec 17950 5 17962
spec 17938 1 17963
mp 245 17964 1687
mp 248 17965 1687
mp 251 17966 1687
mp 219 17929 17967
subst 1679 5 1 17968 2543
subst 1138 1 5 17969 6957
refl 17469
law 17971
subst 17853 5 1 17970 17972
= 1 17862
refl 250
law 17975
subst 17974 250 240 1687 17976
subst 17850 250 17469 17973 17977
subst 17849 240 17469 17978 1687
mp 17837 17847 17979
mp 16549 1687 17980
intro 17981
gen 17982
mp 17836 1687 17983
intro 17984
dne 17985
mp 37 1687 17986
intro 17987
gen 17988
mp 270 1687 17989
intro 17990
dne 17991
intro 17992
mp 283 1687 1687
intro 17994
intro 17995
mp 285 1687 17996
intro 17997
dne 17998
mp 283 17993 17999
intro 18000
mp 285 1687 17543
intro 18002
dne 18003
mp 278 18001 18004
intro 18005
mp 286 18006 1687
intro 18007
mp 271 1687 1687
intro 18009
intro 18010
mp 273 1687 18011
intro 18012
dne 18013
mp 271 18008 18014
intro 18015
mp 265 1687 1687
intro 18017
intro 18018
mp 273 1687 18019
intro 18020
dne 18021
mp 265 18016 18022
intro 18023
mp 274 18024 1687
intro 18025
intro 18026
gen 18027
gen 18028
gen 18029
gen 18030
mp 292 17834 18031
intro 18032
s 17848
+ 18034 1
= 18035 17848
imp 18036 89
all 18037
imp 18038 89
spec 196 247 1687
+ 17862 1
= 18041 17848
imp 18042 89
all 18043
imp 18044 89
= 18035 17862
imp 18046 89
all 18047
imp 18048 89
+ 17114 240
s 18050
+ 18051 1
* 486 17
+ 18053 142
= 18052 18054
imp 18055 89
all 18056
imp 18057 89
+ 18054 1
= 18059 5
imp 18060 89
all 18061
imp 18062 89
= 18052 5
imp 18064 89
all 18065
imp 18066 89
imp 18063 18067
imp 18058 18068
* 1100 142
+ 18070 485
s 18071
+ 18072 1
= 18073 17
imp 18074 89
all 18075
imp 18076 89
= 18073 5
imp 18078 89
all 18079
imp 18080 89
imp 123 18081
imp 18077 18082
all 18083
s 247
spec 140 18085 1687
spec 18084 250 18086
spec 18069 247 18087
+ 14882 241
+ 18089 1
= 18090 17862
imp 18091 89
all 18092
imp 18093 89
= 18035 18089
imp 18095 89
all 18096
imp 18097 89
+ 17114 486
= 18052 18099
imp 18100 89
all 18101
imp 18102 89
+ 18099 1
= 18104 5
imp 18105 89
all 18106
imp 18107 89
imp 18108 18067
imp 18103 18109
spec 18084 17505 18086
spec 18110 250 18111
+ 14882 238
+ 18113 1
= 18114 18089
imp 18115 89
all 18116
imp 18117 89
= 18035 18113
imp 18119 89
all 18120
imp 18121 89
+ 17114 241
= 18052 18123
imp 18124 89
all 18125
imp 18126 89
+ 18123 1
= 18128 5
imp 18129 89
all 18130
imp 18131 89
imp 18132 18067
imp 18127 18133
+ 246 261
spec 18084 18135 18086
spec 18134 17505 18136
= 18085 18135
= 18034 1
imp 18139 18067
spec 125 18085 1687
spec 18140 18135 18141
= 1 18113
addS 246 127
law 18144
refl 18135
law 18146
subst 18143 18135 18085 18145 18147
mp 18138 18142 18148
mp 18122 18137 18149
+ 14882 1
= 18151 14882
imp 18152 89
all 18153
imp 18154 89
+ 17114 1
= 18156 17114
imp 18157 89
all 18158
imp 18159 89
= 3045 5
imp 18161 89
all 18162
imp 18163 89
+ 17114 5
= 18128 18165
imp 18166 89
all 18167
imp 18168 89
imp 18164 18169
imp 18160 18170
+ 18070 1
= 18172 18070
imp 18173 89
all 18174
imp 18175 89
+ 18070 17
+ 18177 1
+ 18070 5
= 18178 18179
imp 18180 89
all 18181
imp 18182 89
imp 123 18183
imp 18176 18184
all 18185
+ 9372 1
= 18187 127
imp 18188 89
all 18189
imp 18190 89
+ 9372 17
+ 18192 1
= 18193 150
imp 18194 89
all 18195
imp 18196 89
imp 123 18197
imp 18191 18198
all 18199
all 18200
spec 159 246 1687
spec 18201 246 18202
spec 18186 261 18203
spec 18171 238 18204
spec 107 246 1687
mp 18155 18205 18206
mp 245 18207 1687
mp 18118 18150 18208
mp 18098 18112 18209
+ 557 1
= 18211 17862
imp 18212 89
all 18213
imp 18214 89
= 18090 557
imp 18216 89
all 18217
imp 18218 89
= 18104 18053
imp 18220 89
all 18221
imp 18222 89
+ 18053 1
= 18224 5
imp 18225 89
all 18226
imp 18227 89
imp 18228 18108
imp 18223 18229
+ 18070 1100
+ 18231 1
= 18232 17
imp 18233 89
all 18234
imp 18235 89
= 18232 5
imp 18237 89
all 18238
imp 18239 89
imp 123 18240
imp 18236 18241
all 18242
spec 140 17505 1687
spec 18243 249 18244
spec 18230 250 18245
* 241 183
+ 18247 1
= 18248 557
imp 18249 89
all 18250
imp 18251 89
= 18090 18247
imp 18253 89
all 18254
imp 18255 89
* 486 261
= 18104 18257
imp 18258 89
all 18259
imp 18260 89
+ 18257 1
= 18262 5
imp 18263 89
all 18264
imp 18265 89
imp 18266 18108
imp 18261 18267
spec 18243 17501 18244
spec 18268 249 18269
= 17505 17501
= 18089 1
imp 18272 18108
spec 125 17505 1687
spec 18273 17501 18274
= 1 18247
mulS 238 5
law 18277
refl 17501
law 18279
subst 18276 17501 17505 18278 18280
mp 18271 18275 18281
mp 18256 18270 18282
= 18262 1222
imp 18284 89
all 18285
imp 18286 89
imp 2674 18287
imp 17113 18288
= 2195 1100
imp 18290 89
all 18291
imp 18292 89
* 1100 17
+ 18294 1
= 18295 4309
imp 18296 89
all 18297
imp 18298 89
imp 123 18299
imp 18293 18300
all 18301
= 9271 127
imp 18303 89
all 18304
imp 18305 89
* 4172 17
+ 18307 1
= 18308 163
imp 18309 89
all 18310
imp 18311 89
imp 123 18312
imp 18306 18313
all 18314
all 18315
spec 172 238 1687
spec 18316 238 18317
spec 18302 6 18318
spec 18289 1 18319
mp 17109 18320 17152
mp 201 18321 1687
mp 18252 18283 18322
mp 18219 18246 18323
= 250 250
spec 18213 17 1687
mp 18325 18326 17976
intro 18327
mp 18215 18324 18328
mp 18094 18210 18329
mp 18049 18088 18330
= 250 247
= 17862 1
imp 18333 18063
spec 125 250 1687
spec 18334 247 18335
= 1 17848
refl 247
law 18338
subst 18337 247 240 1687 18339
subst 18333 240 247 18340 1687
mp 18332 18336 18341
mp 18045 18331 18342
mp 18039 18040 18343
intro 18344
imp 219 89
spec 236 1 1687
spec 235 5 18347
mp 18346 18348 1687
mp 201 18345 18349
intro 18350
dne 18351
intro 18352
intro 18353
intro 18354
gen 18355
gen 18356
gen 18357
gen 18358
gen 18359
gen 18360
mp 260 18033 18361
intro 18362
mp 219 6566 5312
subst 1138 1 5 1687 6957
mp 119 7665 18365
mp 123 1687 18366
intro 18367
mp 1390 18364 18368
intro 18369
gen 18370
gen 18371
mp 237 18363 18372
intro 18373
spec 2683 1 2684
spec 8107 5 18375
spec 9160 1 9161
mp 123 18377 1687
mp 202 18378 1687
mp 201 18376 18379
mp 219 18380 1687
mp 10483 10484 18381
intro 18382
dne 18383
intro 18384
intro 18385
gen 18386
gen 18387
mp 230 18374 18388
intro 18389
mp 207 15791 1687
= 239 127
imp 18392 89
all 18393
imp 18394 89
spec 18393 1 1687
+ 238 5
= 18397 1
= 1 148
refl 150
law 18400
subst 18399 150 17 1687 18401
subst 3018 17 150 18402 3020
= 18397 143
+ 1797 1
+ 1851 5
= 18406 1
spec 1855 1 1862
subst 18407 4542 4797 4808 18408
= 18397 13
refl 429
law 18411
subst 18410 261 1797 1903 18412
subst 18398 18405 4797 18409 18413
subst 18398 4797 4794 4816 18414
subst 18404 208 5 15031 18415
subst 18398 150 17 18403 18416
mp 6280 18396 18417
intro 18418
mp 18395 1687 18419
intro 18420
gen 18421
mp 211 18391 18422
intro 18423
dne 18424
mp 6283 1687 18425
intro 18426
= 127 128
subst 18428 0 1 7225 4074
subst 2535 25 5 1687 18429
mp 37 1687 18430
intro 18431
dne 18432
mp 6283 1687 18433
intro 18434
mp 207 18427 18435
intro 18436
dne 18437
mp 6283 1687 18438
intro 18439
gen 18440
mp 122 1687 18441
intro 18442
dne 18443
intro 18444
intro 18445
gen 18446
gen 18447
mp 226 18390 18448
intro 18449
imp 201 89
= 8 183
imp 18452 89
all 18453
imp 18454 89
imp 18451 18455
all 18456
imp 221 18457
all 18458
imp 112 89
imp 18460 1486
all 18461
ind 221
mp 112 1687 5417
intro 18464
dne 18465
intro 18466
gen 18467
mp 18462 18463 18468
= 25 261
imp 18470 89
all 18471
imp 18472 89
spec 189 17 8143
imp 15875 757
spec 18475 1 1687
mp 136 6413 1687
subst 2534 208 5 15031 18477
mp 6283 1687 18478
intro 18479
mp 720 18476 18480
mp 712 18474 18481
subst 15871 208 5 15031 18482
mp 18473 1687 18483
intro 18484
gen 18485
mp 211 18391 18486
intro 18487
dne 18488
mp 18455 1687 18489
intro 18490
spec 112 6 1687
subst 15804 0 1 7225 18492
mp 18455 1687 18493
intro 18494
mp 207 18491 18495
intro 18496
dne 18497
intro 18498
gen 18499
intro 18500
gen 18501
mp 18459 18469 18502
mp 222 18450 18503
intro 18504
= 208 0
imp 18506 89
= 6 208
imp 18508 89
all 18509
imp 18510 89
imp 18507 18511
imp 213 18512
all 18513
= 0 0
imp 18515 89
= 0 208
imp 18517 89
all 18518
imp 18519 89
imp 18516 18520
ind 213
mp 18515 1687 2519
intro 18523
dne 18524
intro 18525
mp 18521 18522 18526
spec 18509 1 1687
mp 8112 18528 8117
intro 18529
intro 18530
intro 18531
gen 18532
mp 18514 18527 18533
mp 214 18505 18534
intro 18535
mp 201 18376 1687
spec 124 5 7759
subst 1679 5 1 1687 2543
mp 1138 18538 18539
mp 219 18537 18540
mp 10483 10484 18541
intro 18542
intro 18543
gen 18544
gen 18545
mp 205 18536 18546
intro 18547
nz 1
law 18549
+ 5 208
= 18551 2295
+ 1 6
= 18553 2293
= 6 0
imp 18554 18555
+ 1 183
= 18557 13
= 183 5
imp 18558 18559
all 18560
spec 46 208 1687
spec 18561 0 18562
spec 18556 5 18563
+ 17 6
= 18565 1
subst 14260 5 2295 4080 1687
+ 17 1856
= 18568 1
+ 17 356
= 18570 14269
spec 12021 51 12022
spec 18571 1 18572
subst 18569 1858 14257 14267 18573
= 18565 25
refl 18551
law 18576
subst 18575 208 356 2309 18577
subst 18566 4822 14257 18574 18578
subst 18566 14257 7 14293 18579
subst 18566 7 2295 18567 18580
mp 18552 18564 18581
mp 18506 18550 18582
mp 89 1687 18583
intro 18584
gen 18585
mp 194 1687 18586
intro 18587
dne 18588
intro 18589
gen 18590
mp 197 18548 18591
intro 18592
spec 16152 1 1687
+ 261 5
= 18595 208
= 1 150
refl 25
law 18598
subst 18597 25 5 1687 18599
subst 1679 5 25 18600 2543
= 18595 1
+ 51 42
s 25
s 150
= 1 18605
= 18605 1
+ 42 51
+ 5 127
+ 18609 51
= 18610 1
+ 1 4488
spec 4823 17 4825
+ 1 4515
+ 5 1805
= 18615 8
refl 18614
law 18617
subst 18616 4515 4488 4516 18618
+ 18609 1
= 18620 12019
spec 22 17 4835
spec 18621 51 18622
subst 18611 18614 18612 18619 18623
subst 18611 18612 18603 18613 18624
s 42
= 1 18610
+ 42 0
s 18628
+ 18609 0
s 18630
= 18631 208
add0 42
law 18633
refl 18629
law 18635
subst 18632 18628 42 18634 18636
addS 42 0
law 18638
subst 18611 18629 18626 18637 18639
refl 18608
law 18641
subst 18627 18608 18626 18640 18642
= 18605 208
spec 2246 1 2247
refl 18604
law 18646
subst 18644 25 42 18645 18647
subst 18607 18626 18608 18643 18648
subst 18607 18608 18603 18625 18649
subst 18606 18604 18603 18650 18647
+ 1797 5
= 18652 1
+ 51 150
= 18654 356
refl 14269
law 18656
subst 18655 25 42 18645 18657
= 18405 4542
spec 1860 17 1861
spec 18659 1 18660
subst 18653 14269 18603 18658 18661
= 18595 13
refl 184
law 18664
subst 18663 183 4488 4530 18665
subst 18602 14268 18603 18662 18666
subst 18602 18603 18604 18651 18667
subst 18596 25 5 18601 18668
mp 185 18594 18669
intro 18670
mp 16154 1687 18671
intro 18672
gen 18673
mp 122 1687 18674
intro 18675
dne 18676
intro 18677
gen 18678
gen 18679
mp 191 18593 18680
intro 18681
spec 145 1 1687
+ 128 5
= 18684 18
= 4563 128
= 4562 127
imp 18686 18687
= 9940 8
= 7431 5
imp 18689 18690
all 18691
spec 40 128 1687
spec 18692 17 18693
spec 18688 5 18694
+ 4562 17
= 18696 1
+ 1 18609
+ 148 5
= 1 18699
= 18699 1
+ 4483 5
= 18702 1
+ 5 2245
spec 32 127 12037
+ 17 4562
= 18706 25
refl 12019
law 18708
subst 18707 128 2245 4805 18709
+ 4483 1
+ 17 143
= 18711 18712
spec 11690 127 11691
spec 18713 1 18714
subst 18703 12019 18704 18710 18715
subst 18703 18704 18698 18705 18716
= 18699 13
spec 1811 5 1812
refl 174
law 18720
subst 18718 150 18609 18719 18721
subst 18701 18620 18698 18717 18722
subst 18700 174 18698 18723 18721
+ 2245 5
+ 4818 17
= 18726 1
+ 1 150
+ 5 148
= 18729 8
refl 18728
law 18731
subst 18730 150 18609 18719 18732
spec 4834 5 4836
subst 18727 18728 18698 18733 18734
= 18696 42
refl 18684
law 18737
subst 18736 128 2245 4805 18738
subst 18697 18725 18698 18735 18739
subst 18697 18698 174 18724 18740
subst 18697 174 18 1687 18741
mp 18685 18695 18742
mp 129 18683 18743
intro 18744
mp 147 1687 18745
intro 18746
gen 18747
mp 177 1687 18748
intro 18749
dne 18750
intro 18751
gen 18752
gen 18753
gen 18754
mp 182 18682 18755
intro 18756
+ 1970 1
= 18758 161
imp 18759 89
all 18760
imp 18761 89
+ 3115 1
= 18763 1970
imp 18764 89
all 18765
imp 18766 89
+ 3554 2276
+ 1970 18768
= 18769 161
spec 18765 18768 1687
+ 12404 64
+ 3115 18772
= 18773 2257
= 1 1975
refl 841
law 18776
subst 18775 841 142 1687 18777
subst 2511 142 841 18778 2513
* 1975 5
+ 12404 18780
+ 3115 18781
* 1975 1
= 18782 18783
= 1 4562
subst 18785 128 17 1687 4635
subst 3018 17 128 18786 3020
= 18782 1
+ 3554 1569
+ 11615 18789
+ 64 18790
* 841 128
* 1975 4562
= 1 18793
= 18793 1
+ 5 240
* 18796 2245
+ 17 485
* 18798 4818
= 18799 1
+ 64 3554
+ 11615 1569
+ 18801 18802
+ 2472 12404
+ 11633 3598
+ 18804 18805
= 18806 1
+ 3554 18802
+ 64 18808
+ 12404 18805
+ 2472 18810
= 18811 12421
+ 12404 11660
+ 11633 13706
= 18813 18814
spec 14705 11615 14706
spec 18815 1569 18816
refl 18809
law 18818
subst 18812 18808 18790 18817 18819
+ 18804 1
+ 2472 13706
= 18821 18822
spec 12531 3554 12532
spec 18823 18802 18824
subst 18807 18809 18791 18820 18825
* 5 2245
* 240 2245
+ 18827 18828
* 17 4818
* 485 4818
+ 18830 18831
= 18832 1
+ 18801 18828
+ 18804 18831
= 18835 18821
= 18831 1
+ 5037 1970
+ 5267 3115
= 18839 1
+ 11615 1970
+ 11633 3115
= 18842 11660
spec 12242 127 12243
refl 18841
law 18845
subst 18843 1970 1569 18844 18846
+ 1 3115
= 18839 18848
refl 18838
law 18850
subst 18849 5037 11615 12244 18851
subst 18840 18841 18802 18847 18852
spec 5366 1 5367
spec 5449 127 18854
subst 18837 18838 18802 18853 18855
refl 18834
law 18857
subst 18836 18828 18802 18856 18858
+ 1 18831
= 18832 18860
= 18830 1
+ 59 3554
+ 69 12404
= 18864 14542
refl 18863
law 18866
subst 18865 59 64 13762 18867
spec 11799 1 11800
spec 72 127 18869
subst 18862 18863 18801 18868 18870
refl 18829
law 18872
subst 18861 18827 18801 18871 18873
subst 18833 18834 18803 18859 18874
* 18798 1
+ 70 5047
= 18876 18877
* 150 1
+ 686 59
= 18879 18880
all 18881
spec 80 5 1687
spec 18882 240 18883
spec 18878 2245 18884
subst 18800 18829 18803 18875 18885
subst 18800 18803 18791 18826 18886
* 18796 128
* 18798 4562
= 18889 18876
refl 18888
law 18891
subst 18890 128 2245 4805 18892
* 1 4562
= 18793 18894
spec 11889 5 11890
refl 18792
law 18897
subst 18895 841 18796 18896 18898
subst 18795 18888 18797 18893 18899
subst 18795 18797 18791 18887 18900
subst 18794 18792 18791 18901 18898
+ 11615 3554
+ 64 18903
+ 1569 18904
+ 11633 12404
+ 2472 18906
+ 3598 18907
= 18908 1
+ 1569 18903
+ 64 18910
+ 3598 18906
+ 2472 18912
= 18913 12421
= 18912 1
+ 1569 3554
+ 11615 18916
+ 3598 12404
+ 11633 18918
= 18919 11660
+ 3598 1
+ 1 3598
= 18921 18922
spec 15 1569 1687
spec 18923 3554 18924
refl 18917
law 18926
subst 18920 18916 18789 18925 18927
+ 3598 11660
+ 11633 18921
= 18929 18930
+ 1558 8
+ 1558 1
+ 5 18933
= 18932 18934
all 18935
spec 34 1569 1687
spec 18936 11615 18937
spec 18931 3554 18938
subst 18915 18917 18790 18928 18939
refl 18911
law 18941
subst 18914 18910 18790 18940 18942
+ 3598 12421
+ 2472 18921
= 18944 18945
spec 18936 64 18937
spec 18946 18903 18947
subst 18909 18911 18791 18943 18948
* 841 1
+ 3554 18950
+ 1569 18951
+ 3598 18781
= 18953 18921
= 18781 1
+ 64 11615
+ 3554 18956
+ 2472 11633
+ 12404 18958
= 18959 1
+ 3554 11615
+ 64 18961
+ 12404 11633
+ 2472 18963
= 18964 12421
spec 14543 11615 14544
refl 18962
law 18967
subst 18965 18961 18903 18966 18968
+ 12404 12421
= 18970 18822
spec 14705 64 14706
spec 18971 11615 18972
subst 18960 18962 18904 18969 18973
= 18781 13706
= 18780 1
* 18796 1
* 18798 5
= 18978 1
+ 59 5037
+ 69 5267
= 18981 1
+ 64 5037
+ 2472 5267
= 18984 12421
refl 18983
law 18986
subst 18985 5037 11615 12244 18987
= 18981 5333
refl 18980
law 18990
subst 18989 59 64 13762 18991
subst 18982 18983 18956 18988 18992
spec 18878 1 18884
subst 18979 18980 18956 18993 18994
= 18780 64
refl 18950
law 18997
subst 18996 841 18796 18896 18998
subst 18976 18977 18956 18995 18999
refl 18951
law 19001
subst 18975 18950 18956 19000 19002
subst 18955 18957 18904 18974 19003
refl 18952
law 19005
subst 18954 18951 18904 19004 19006
+ 1 18781
= 18782 19008
+ 1970 18951
refl 19010
law 19011
subst 19009 1970 1569 18844 19012
subst 18788 18952 18905 19007 19013
subst 18788 18905 18791 18949 19014
subst 18788 18791 18792 18902 19015
subst 18784 128 17 18787 19016
subst 18774 841 142 18779 19017
mp 18770 18771 19018
intro 19019
mp 18767 1687 19020
intro 19021
gen 19022
mp 131 1687 19023
intro 19024
dne 19025
mp 18762 1687 19026
intro 19027
gen 19028
mp 146 1687 19029
intro 19030
dne 19031
intro 19032
intro 19033
gen 19034
gen 19035
gen 19036
gen 19037
mp 173 18757 19038
intro 19039
+ 1525 1
= 19041 148
imp 19042 89
all 19043
imp 19044 89
+ 1171 1
= 19046 1525
imp 19047 89
all 19048
imp 19049 89
+ 1525 8
= 19051 148
spec 19048 8 1687
+ 1171 18
= 19054 2245
= 19054 1976
= 19054 1
+ 5 4537
+ 1 19058
+ 841 128
+ 1975 4562
= 1 19061
= 19061 1
+ 18796 2245
+ 18798 4818
= 19065 1
+ 1 4537
+ 5 19067
spec 32 4537 12037
+ 240 2245
+ 5 19070
+ 485 4818
+ 17 19072
= 19073 25
= 19072 1
+ 1 1525
+ 5 1171
= 19077 8
spec 11889 127 11890
refl 19076
law 19080
subst 19078 1525 4537 19079 19081
+ 376 8
+ 5 1985
= 19083 19084
all 19085
spec 34 240 1687
spec 19086 1 19087
spec 4507 127 19088
subst 19075 19076 19067 19082 19089
refl 19071
law 19091
subst 19074 19070 19067 19090 19092
+ 18798 1
+ 17 1715
= 19094 19095
spec 11690 240 11691
spec 19096 2245 19097
subst 19066 19071 19068 19093 19098
subst 19066 19068 19059 19069 19099
+ 18796 128
+ 18798 4562
= 19102 19094
refl 19101
law 19104
subst 19103 128 2245 4805 19105
+ 1 4562
= 19061 19107
refl 19060
law 19109
subst 19108 841 18796 18896 19110
subst 19063 19101 19064 19106 19111
subst 19063 19064 19059 19100 19112
subst 19062 19060 19059 19113 19110
+ 4537 13
+ 142 485
+ 19116 11741
= 19117 1
+ 1 18796
+ 127 19119
+ 5 18798
+ 142 19121
= 19122 1
+ 127 18796
+ 1 19124
+ 142 18798
+ 5 19126
= 19127 8
+ 142 25
= 19129 18712
spec 1823 5 1824
spec 19130 240 19131
refl 19125
law 19133
subst 19128 19124 19058 19132 19134
spec 4546 18796 12180
subst 19123 19125 19059 19135 19136
+ 240 13
+ 127 19138
+ 485 11741
+ 142 19140
= 19141 143
= 19140 1
+ 1 841
+ 5 1975
= 19145 8
refl 19144
law 19147
subst 19146 841 18796 18896 19148
spec 4507 5 19088
subst 19143 19144 19119 19149 19150
refl 19139
law 19152
subst 19142 19138 19119 19151 19153
+ 19116 1
+ 142 1715
= 19155 19156
= 5077 1820
all 19158
spec 23 127 1687
spec 19159 240 19160
spec 19157 13 19161
subst 19118 19139 19120 19154 19162
subst 19118 19120 19059 19137 19163
+ 4537 8
+ 19116 18
= 19166 19155
refl 19165
law 19168
subst 19167 8 13 11979 19169
+ 1 18
= 19054 19171
refl 19051
law 19173
subst 19172 1525 4537 19079 19174
subst 19057 19165 19115 19170 19175
subst 19057 19115 19059 19164 19176
subst 19057 19059 19060 19114 19177
subst 19056 128 17 18787 19178
subst 19055 841 142 18779 19179
mp 19052 19053 19180
intro 19181
mp 19050 1687 19182
intro 19183
gen 19184
mp 131 1687 19185
intro 19186
dne 19187
mp 19045 1687 19188
intro 19189
gen 19190
mp 146 1687 19191
intro 19192
dne 19193
intro 19194
intro 19195
gen 19196
gen 19197
gen 19198
gen 19199
mp 160 19040 19200
intro 19201
= 4544 17
spec 16068 8 1687
+ 240 18
= 19205 1
= 19205 13
= 1 7431
subst 19208 4562 127 1687 10072
refl 127
law 19210
subst 13509 127 4562 19209 19211
+ 1 4818
+ 7431 5
= 1 19214
= 19214 1
+ 10239 5
= 19217 1
+ 5 1810
spec 32 142 12037
+ 17 841
= 19221 25
spec 4496 1 4497
refl 4545
law 19224
subst 19222 143 1810 19223 19225
+ 10239 1
+ 17 1701
= 19227 19228
spec 11690 142 11691
spec 19229 1 19230
subst 19218 4545 19219 19226 19231
subst 19218 19219 19213 19220 19232
= 19214 13
spec 4496 5 4497
refl 4563
law 19236
subst 19234 4562 4818 19235 19237
subst 19216 4833 19213 19233 19238
subst 19215 4563 19213 19239 19237
+ 142 13
+ 240 11741
= 19242 1
+ 5 7431
= 19244 8
refl 19107
law 19246
subst 19245 4562 4818 19235 19247
spec 4508 1 4509
spec 1822 5 19249
subst 19243 19107 19213 19248 19250
= 19205 1701
refl 4544
law 19253
subst 19252 8 13 11979 19254
subst 19206 19241 19213 19251 19255
subst 19206 19213 4563 19240 19256
subst 19207 4562 127 19212 19257
subst 19206 128 17 18787 19258
mp 19203 19204 19259
intro 19260
mp 16070 1687 19261
intro 19262
gen 19263
mp 131 1687 19264
intro 19265
dne 19266
mp 5916 1687 19267
intro 19268
gen 19269
mp 131 1687 19270
intro 19271
dne 19272
intro 19273
intro 19274
gen 19275
gen 19276
gen 19277
mp 141 19202 19278
intro 19279
= 2295 1
spec 121 0 1687
= 4068 1
subst 19283 5 1 1687 4077
mp 19281 19282 19284
intro 19285
intro 19286
gen 19287
gen 19288
mp 126 19280 19289
intro 19290
= 2287 208
spec 115 51 1687
subst 1136 208 356 2309 8117
subst 2292 356 208 19294 2289
mp 19292 19293 19295
intro 19296
gen 19297
mp 118 19291 19298
intro 19299
spec 110 1 1687
mp 3 19301 3090
intro 19302
gen 19303
mp 113 19300 19304
intro 19305
= 2293 1
spec 105 0 1687
mp 19307 19308 2299
intro 19309
gen 19310
mp 108 19306 19311
intro 19312
* 1 0
= 19314 0
spec 100 0 1687
mul0 1
law 19317
mp 19315 19316 19318
intro 19319
gen 19320
mp 103 19313 19321
intro 19322
spec 95 1 1687
mp 56 19324 12313
intro 19325
gen 19326
mp 98 19323 19327
intro 19328
spec 90 51 1687
mp 53 19330 11842
intro 19331
gen 19332
mp 93 19329 19333
intro 19334
* 69 208
* 5 208
* 17 19337
= 19336 19338
imp 84 19339
all 19340
* 59 0
* 5 19314
= 19342 19343
ind 84
* 69 0
= 19346 1
* 5 0
= 7292 70
= 1 19348
refl 19314
law 19351
subst 19350 19314 0 19318 19352
refl 19348
law 19354
subst 19349 0 19314 19353 19355
= 1 7292
mul0 5
law 19358
subst 19357 19348 0 19359 19355
subst 2452 19348 19343 19356 19360
mul0 59
law 19362
subst 19347 0 19343 19361 19363
mp 19344 19345 19364
* 742 6
= 19366 1
+ 82 69
* 742 5
+ 19369 742
= 19370 1
+ 83 69
+ 14953 742
= 19373 1
+ 59 5
* 17 19375
+ 69 17
* 127 19377
= 19378 686
* 17 6
= 1 19380
mulS 5 1
law 19382
refl 19337
law 19384
subst 19381 19337 19375 19383 19385
refl 19376
law 19387
subst 19379 19375 19337 19386 19388
= 1 19378
+ 69 1
* 127 19391
+ 14953 686
= 19392 19393
spec 2279 59 2280
spec 19394 5 19395
subst 19390 19376 19372 19396 19388
subst 19374 19376 19338 19389 19397
= 19370 14062
refl 19368
law 19400
subst 19399 82 83 1687 19401
subst 19371 19372 19338 19398 19402
mulS 69 1
law 19404
subst 19367 19368 19338 19403 19405
intro 19406
gen 19407
mp 19341 19365 19408
gen 19409
gen 19410
mp 87 19335 19411
intro 19412
* 1200 5
= 19414 1
* 1 18
* 5 1200
= 19417 1
+ 2237 64
+ 3554 2472
= 19420 1
+ 70 64
+ 163 2472
= 19423 7252
spec 66 1 1687
spec 65 5 19425
refl 19422
law 19427
subst 19424 64 59 19426 19428
= 19420 3644
spec 65 17 19425
refl 19419
law 19432
subst 19430 2237 70 19431 19433
subst 19421 19422 77 19429 19434
* 5 128
+ 3554 59
= 19436 19437
spec 73 17 11834
spec 19438 5 19439
subst 19418 19419 77 19435 19440
* 1200 1
* 1 1200
= 19442 19443
spec 66 18 1687
spec 19444 1 19445
subst 19415 19416 77 19441 19446
gen 19447
gen 19448
gen 19449
mp 81 19413 19450
intro 19451
* 17 18551
+ 69 1764
= 19453 19454
imp 72 19455
all 19456
* 5 2293
+ 59 19348
= 19458 19459
ind 72
* 17 2295
= 19462 1
= 69 1
+ 59 0
+ 69 0
= 19466 19391
refl 19465
law 19468
subst 19467 0 19348 19360 19469
= 1 19466
add0 59
law 19472
subst 19471 19465 59 19473 19469
subst 19464 19465 19459 19470 19474
= 19462 70
refl 19458
law 19477
subst 19476 2293 1 2299 19478
subst 19463 59 19459 19475 19479
mp 19460 19461 19480
* 127 18565
= 19482 1
* 17 9
s 18
* 127 19485
= 19486 1
+ 68 17
* 127 18
+ 19489 127
= 19490 1
+ 71 17
+ 742 163
+ 19493 127
= 19494 1
+ 69 1947
+ 742 1912
= 19497 2356
mulS 17 1
law 19499
subst 2239 1764 1947 19500 2311
refl 19496
law 19502
subst 19498 1947 1764 19501 19503
+ 19493 1
+ 742 7252
= 19505 19506
+ 2365 5
+ 19508 1
+ 2365 8
= 19509 19510
all 19511
spec 23 69 1687
spec 19512 70 19513
spec 19507 17 19514
subst 19495 19496 19454 19504 19515
= 19490 2245
refl 19488
law 19518
subst 19517 68 71 1687 19519
subst 19491 19492 19454 19516 19520
mulS 17 8
law 19522
subst 19487 19488 19454 19521 19523
= 19482 686
addS 5 1
law 19526
refl 19453
law 19528
subst 19525 18551 9 19527 19529
subst 19483 19484 19454 19524 19530
intro 19531
gen 19532
mp 19457 19481 19533
gen 19534
gen 19535
mp 75 19452 19536
intro 19537
= 19337 3629
imp 65 19539
all 19540
= 19314 48
ind 65
= 19348 1
subst 19544 0 48 3521 19318
mp 19542 19543 19545
= 19380 1
= 19377 1
spec 62 1 1687
spec 61 5 19549
subst 3634 3629 3632 19550 3655
= 19377 42
refl 19375
law 19553
subst 19552 59 64 1687 19554
subst 19548 3632 3629 19551 19555
subst 19547 19375 3629 19556 19383
intro 19557
gen 19558
mp 19541 19546 19559
gen 19560
mp 67 19538 19561
intro 19562
* 6 208
+ 19337 208
= 19564 19565
imp 61 19566
all 19567
+ 19314 0
= 17389 19569
ind 61
= 17393 1
+ 19348 0
= 1 19573
add0 19314
law 19575
refl 19569
law 19577
subst 19574 19569 19314 19576 19578
subst 2452 19314 19569 19579 19353
subst 19572 0 19569 19580 17397
mp 19570 19571 19581
* 183 6
= 19583 1
+ 14507 183
= 19585 1
+ 60 6
+ 69 5
+ 19588 183
= 19589 1
+ 60 5
s 19591
+ 19588 17
s 19593
= 19594 1
+ 19375 1
s 19596
+ 19377 5
s 19598
= 19599 1
+ 19375 208
+ 19377 6
= 19602 18553
refl 19601
law 19604
subst 19603 19375 19337 19386 19605
= 1 19602
addS 19375 1
law 19608
subst 19607 19601 19597 19609 19605
subst 19600 19601 19565 19606 19610
= 19594 208
+ 19588 1
+ 19391 5
= 19613 19614
+ 824 1
+ 2356 5
= 19616 19617
all 19618
spec 29 59 1687
spec 19619 1 19620
spec 19615 5 19621
refl 19592
law 19623
subst 19612 19591 19596 19622 19624
subst 19595 19597 19565 19611 19625
addS 60 5
law 19627
subst 19590 19592 19565 19626 19628
= 19585 18557
subst 19630 58 60 1687 17514
subst 19586 19587 19565 19629 19631
mulS 6 1
law 19633
subst 19584 17512 19565 19632 19634
intro 19635
gen 19636
mp 19568 19582 19637
gen 19638
mp 63 19563 19639
intro 19640
* 51 208
= 19642 208
imp 56 19643
all 19644
= 16297 0
ind 56
mp 19646 19647 16376
* 51 6
= 19649 1
+ 55 51
+ 357 51
= 19652 1
+ 55 0
s 19654
+ 357 0
s 19656
= 19657 1
s 55
= 358 208
refl 19659
law 19661
subst 19660 55 1 1687 19662
= 19657 208
add0 55
law 19665
refl 19655
law 19667
subst 19664 19654 55 19666 19668
subst 19658 19659 208 19663 19669
addS 55 0
law 19671
subst 19653 19655 208 19670 19672
mulS 51 1
law 19674
subst 19650 19651 208 19673 19675
intro 19676
gen 19677
mp 19645 19648 19678
mp 57 19641 19679
intro 19680
= 11783 1
+ 19314 1
+ 19348 5
= 19684 1
= 19684 13
refl 19683
law 19687
subst 19686 19314 0 19318 19688
subst 19685 2 1 3090 19689
mulS 1 0
law 19691
subst 19682 19683 1 19690 19692
gen 19693
mp 54 19681 19694
intro 19695
* 0 208
= 19697 0
imp 49 19698
all 19699
* 0 0
= 19701 0
ind 49
mul0 0
law 19704
mp 19702 19703 19705
* 0 6
= 19707 1
+ 48 0
+ 3499 0
= 19710 1
add0 48
law 19712
subst 19711 48 0 1687 19713
mulS 0 1
law 19715
subst 19708 19709 0 19714 19716
intro 19717
gen 19718
mp 19700 19706 19719
mp 50 19696 19720
intro 19721
= 128 25
imp 19723 16549
= 143 8
= 142 5
imp 19725 19726
all 19727
spec 40 17 1687
spec 19728 5 19729
spec 19724 1 19730
= 150 1
= 18609 1
spec 14 5 2288
subst 19733 13 8 19734 1687
subst 19732 42 8 19735 18645
mp 36 19731 19736
intro 19737
gen 19738
gen 19739
gen 19740
mp 47 19722 19741
intro 19742
+ 17 208
= 19744 18551
imp 19745 37
imp 38 19746
all 19747
= 2295 2293
imp 19749 119
ind 38
subst 19283 2293 1 2299 1687
subst 7191 2295 1 19752 4080
intro 19753
mp 19750 19751 19754
= 18604 9
inj 25 8
law 19757
+ 127 6
= 19759 1
subst 19760 18551 9 19527 1687
= 1 19759
addS 17 1
law 19763
refl 19744
law 19765
subst 19762 19744 18604 19764 19766
subst 18607 19744 9 19761 19767
mp 19756 19758 19768
mp 36 1687 19769
intro 19770
intro 19771
gen 19772
mp 19748 19755 19773
gen 19774
gen 19775
mp 41 19743 19776
intro 19777
+ 127 18
= 19779 1
+ 1200 5
= 19781 1
+ 11741 1
+ 5131 1
= 19784 12448
spec 11690 17 11691
spec 19785 1 19786
= 19781 13
spec 2246 5 2247
refl 19
law 19790
subst 19788 18 11741 19789 19791
subst 19782 19783 31 19787 19792
= 1 19781
+ 1200 1
= 19795 12447
spec 4565 5 4566
spec 19796 1 19797
subst 19794 19 20 19798 19791
subst 19780 19 31 19793 19799
gen 19800
gen 19801
gen 19802
mp 35 19778 19803
intro 19804
+ 17 13
+ 150 17
= 1 19807
spec 4565 1 4566
spec 11689 5 19809
refl 26
law 19811
subst 19808 26 19806 19810 19812
= 19779 128
refl 20
law 19815
subst 19814 8 13 11979 19816
subst 19780 19806 26 19813 19817
subst 19782 20 26 19818 19798
gen 19819
gen 19820
gen 19821
mp 30 19805 19822
intro 19823
+ 18 208
+ 17 18551
= 19825 19826
imp 21 19827
all 19828
+ 8 0
+ 5 2293
= 19830 19831
ind 21
+ 18 0
= 19834 1
= 18 25
refl 2293
law 19837
subst 7758 2293 1 2299 19838
refl 8
law 19840
subst 19836 1 2293 19839 19841
add0 8
law 19843
subst 19835 8 19831 19842 19844
mp 19832 19833 19845
+ 1200 6
= 19847 1
s 19
s 19781
= 19850 1
s 20
s 19779
= 19853 1
+ 17 9
+ 127 19485
= 19856 128
= 1 18565
subst 19858 18551 9 19527 18577
refl 19855
law 19860
subst 19857 9 18551 19859 19861
= 1 19856
addS 17 8
law 19864
subst 19863 19855 19852 19865 19861
subst 19854 19855 19826 19862 19866
= 19850 208
refl 19849
law 19869
subst 19868 19 20 1687 19870
subst 19851 19852 19826 19867 19871
addS 18 1
law 19873
subst 19848 19849 19826 19872 19874
intro 19875
gen 19876
mp 19829 19846 19877
gen 19878
gen 19879
mp 24 19824 19880
intro 19881
= 18551 14252
imp 14 19883
all 19884
= 2293 2
ind 14
= 1 2696
refl 2
law 19889
subst 19888 2 1 3090 19890
subst 19281 1 2 19891 2299
mp 19886 19887 19892
= 19485 1
s 13
= 1 14255
spec 11 1 1687
spec 10 5 19897
subst 19896 14252 19895 19898 14299
= 19485 208
refl 9
law 19901
subst 19900 8 13 1687 19902
subst 19894 19895 14252 19899 19903
subst 18566 9 14252 19904 19527
intro 19905
gen 19906
mp 19885 19893 19907
gen 19908
mp 16 19882 19909
intro 19910
+ 6 208
s 18551
= 19912 19913
imp 10 19914
all 19915
+ 208 0
= 19917 2294
ind 10
+ 6 0
= 19920 1
subst 18508 1 2293 19839 8117
add0 208
law 19923
subst 19921 208 2294 19922 19924
mp 19918 19919 19925
+ 183 6
= 19927 1
s 7
s 14258
= 19930 1
s 9
s 19485
= 19933 208
refl 19932
law 19935
subst 19934 9 18551 19859 19936
= 19930 208
refl 19929
law 19939
subst 19938 7 9 1687 19940
subst 19931 19932 19913 19937 19941
addS 6 1
law 19943
subst 19928 19929 19913 19942 19944
intro 19945
gen 19946
mp 19916 19926 19947
gen 19948
mp 12 19911 19949
intro 19950
+ 0 208
= 19952 208
imp 3 19953
all 19954
= 16391 0
ind 3
mp 19956 19957 16393
+ 0 6
= 19959 1
subst 3089 2 1 1687 3092
addS 0 1
law 19962
subst 19960 2720 208 19961 19963
intro 19964
gen 19965
mp 19955 19958 19966
mp 4 19951 19967"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 15
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 15 result10
    (link Peanis.Theory.pa target part10.rest 7 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((Nat.succ n1) = n0) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (((Nat.succ n1) = n0) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))))))))) :=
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
