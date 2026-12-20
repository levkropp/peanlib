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
z
= 0 1
bot
imp 2 3
v n0
= 5 1
imp 6 3
* 0 5
= 8 1
imp 9 3
imp 7 10
imp 4 11
all 12
all 13"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
v n4
+ 117 1
= 118 102
imp 119 89
all 120
imp 121 89
* 117 17
+ 123 1
* 102 5
= 124 125
imp 126 89
all 127
imp 128 89
imp 98 129
imp 122 130
all 131
all 132
all 133
all 134
= 7 5
imp 136 89
all 137
imp 138 89
imp 139 89
all 140
s 17
+ 142 1
= 143 5
imp 144 89
all 145
imp 146 89
imp 94 89
imp 147 148
all 149
all 150
= 1 0
imp 152 89
s 1
= 5 154
imp 155 89
all 156
imp 157 89
imp 153 158
all 159
imp 148 147
imp 98 161
all 162
all 163
+ 51 1
= 165 17
imp 166 89
all 167
imp 168 89
= 165 5
imp 170 89
all 171
imp 172 89
= 165 69
imp 174 89
all 175
imp 176 89
imp 173 177
imp 169 178
all 179
all 180
= 0 59
= 0 1
imp 183 89
imp 173 184
hyp
spec 150 0 186
spec 185 59 187
= 165 102
imp 189 89
all 190
imp 191 89
= 165 125
imp 193 89
all 194
imp 195 89
imp 173 196
imp 192 197
spec 180 5 186
spec 198 1 199
= 0 5
imp 201 89
= 2 17
imp 203 89
all 204
imp 205 89
imp 184 173
imp 92 207
spec 163 0 186
spec 208 5 209
spec 92 5 186
mp 206 210 211
= 5 0
refl 0
law 214
subst 152 0 5 186 215
mp 213 186 216
intro 217
mp 202 212 218
mp 169 200 219
spec 208 1 209
spec 92 1 186
mp 92 221 222
subst 152 0 1 186 215
mp 152 186 224
intro 225
mp 184 223 226
mp 173 220 227
mp 177 188 228
= 1 69
refl 59
law 231
subst 230 59 0 186 232
mp 182 229 233
intro 234
intro 235
intro 236
gen 237
gen 238
intro 239
* 51 51
+ 241 1
= 242 69
imp 243 89
all 244
imp 245 89
= 165 241
imp 247 89
all 248
imp 249 89
= 242 5
imp 251 89
all 252
imp 253 89
imp 254 173
imp 250 255
imp 98 173
imp 169 257
all 258
spec 115 51 186
spec 259 241 260
spec 256 59 261
= 51 241
= 51 1
imp 264 173
spec 100 51 186
spec 265 241 266
= 1 241
spec 56 51 186
refl 241
law 270
subst 268 241 51 269 271
mp 263 267 272
mp 250 262 273
= 242 125
imp 275 89
all 276
imp 277 89
imp 173 278
imp 192 279
= 165 117
imp 281 89
all 282
imp 283 89
* 51 17
+ 285 1
* 117 5
= 286 287
imp 288 89
all 289
imp 290 89
imp 98 291
imp 284 292
all 293
= 286 125
imp 295 89
all 296
imp 297 89
imp 98 298
imp 192 299
all 300
all 301
spec 134 51 186
spec 302 5 303
spec 294 51 304
spec 280 1 305
mp 169 306 186
mp 173 307 186
mp 246 274 308
intro 309
intro 310
gen 311
gen 312
mp 181 240 313
intro 314
s 102
+ 316 1
= 317 17
imp 318 89
all 319
imp 320 89
spec 159 1 186
mp 153 322 186
s 117
+ 324 1
= 325 102
imp 326 89
all 327
imp 328 89
spec 327 1 186
+ 324 5
= 331 1
+ 102 5
= 1 102
+ 117 17
= 1 335
refl 333
law 337
subst 336 333 17 186 338
refl 17
law 340
subst 334 17 333 339 341
= 331 118
= 1 17
refl 5
law 345
subst 344 5 154 186 346
+ 1 102
+ 51 348
+ 102 154
+ 117 6
= 1 351
= 351 1
+ 102 165
+ 51 5
+ 117 355
= 356 1
+ 51 103
+ 117 5
+ 51 359
= 360 165
+ 1 117
= 118 362
spec 15 102 186
spec 363 1 364
refl 358
law 366
subst 361 103 348 365 367
+ 117 165
+ 51 118
= 369 370
v n5
+ 372 8
+ 372 1
+ 5 374
= 373 375
all 376
spec 34 102 186
spec 377 51 378
spec 371 1 379
subst 357 358 349 368 380
= 351 118
= 6 1
+ 1 51
spec 15 1 186
spec 14 51 385
+ 5 51
= 1 387
= 387 1
+ 1 0
s 390
+ 5 0
s 392
= 393 154
add0 1
law 395
refl 391
law 397
subst 394 390 1 396 398
addS 1 0
law 400
subst 389 391 154 399 401
refl 384
law 403
subst 388 384 154 402 404
subst 383 384 165 386 405
refl 350
law 407
subst 382 154 165 406 408
subst 353 354 349 381 409
subst 352 350 349 410 408
+ 51 102
+ 412 1
+ 51 117
+ 414 5
= 415 1
+ 414 1
= 417 370
+ 355 1
+ 51 8
= 419 420
all 421
spec 23 51 186
spec 422 102 423
spec 418 1 424
subst 416 358 349 368 425
= 331 13
= 324 1
+ 102 51
spec 363 51 364
+ 117 51
= 1 431
= 431 1
+ 102 0
s 434
+ 117 0
s 436
= 437 154
add0 102
law 439
refl 435
law 441
subst 438 434 102 440 442
addS 102 0
law 444
subst 433 435 316 443 445
refl 429
law 447
subst 432 429 316 446 448
subst 428 429 412 430 449
refl 317
law 451
subst 427 316 412 450 452
subst 332 413 349 426 453
subst 332 349 350 411 454
subst 343 154 5 347 455
subst 332 333 17 342 456
mp 318 330 457
intro 458
mp 329 186 459
intro 460
gen 461
mp 157 323 462
intro 463
dne 464
mp 321 186 465
intro 466
= 102 1
= 102 103
= 1 5
refl 1
law 471
subst 470 1 0 186 472
= 1 434
+ 17 0
add0 17
law 476
refl 475
law 478
subst 474 475 17 477 479
subst 469 0 1 473 480
subst 468 25 5 186 481
mp 37 186 482
intro 483
dne 484
mp 321 186 485
intro 486
mp 153 467 487
intro 488
dne 489
mp 321 186 490
intro 491
gen 492
mp 97 186 493
intro 494
dne 495
intro 496
intro 497
gen 498
gen 499
mp 164 315 500
intro 501
= 154 0
imp 503 89
= 6 154
imp 505 89
all 506
imp 507 89
imp 504 508
imp 159 509
all 510
= 0 0
imp 512 89
= 0 154
imp 514 89
all 515
imp 516 89
imp 513 517
ind 159
mp 512 186 215
intro 520
dne 521
intro 522
mp 518 519 523
= 154 154
spec 506 1 186
refl 154
law 527
mp 525 526 528
intro 529
intro 530
intro 531
gen 532
mp 511 524 533
mp 160 502 534
intro 535
= 143 17
imp 537 89
all 538
imp 539 89
spec 140 5 186
= 8 17
imp 542 89
all 543
imp 544 89
= 317 5
imp 546 89
all 547
imp 548 89
imp 98 549
imp 321 550
= 325 17
imp 552 89
all 553
imp 554 89
= 325 5
imp 556 89
all 557
imp 558 89
imp 98 559
imp 555 560
all 561
spec 115 6 186
spec 562 1 563
spec 551 5 564
mp 147 565 186
spec 100 1 186
spec 99 5 567
subst 344 5 1 186 346
mp 470 568 569
mp 545 566 570
mp 540 541 571
intro 572
intro 573
gen 574
gen 575
mp 151 536 576
intro 577
nz 1
law 579
+ 5 154
= 581 392
+ 1 6
= 583 390
= 6 0
imp 584 585
+ 1 142
= 587 13
= 142 5
imp 588 589
all 590
spec 46 154 186
spec 591 0 592
spec 586 5 593
+ 17 6
= 595 1
+ 142 5
= 597 1
= 1 475
add0 5
law 600
refl 392
law 602
subst 599 392 5 601 603
subst 598 5 392 604 186
+ 51 13
= 1 597
+ 51 17
+ 608 5
= 609 1
+ 51 18
= 611 165
= 25 42
spec 15 5 186
spec 613 1 614
refl 420
law 616
subst 612 8 13 615 617
+ 608 1
+ 51 25
= 619 620
spec 422 5 423
spec 621 1 622
subst 610 420 606 618 623
= 597 13
= 142 1
spec 613 51 614
+ 17 51
= 1 628
= 628 1
s 475
= 631 154
refl 393
law 633
subst 632 392 5 601 634
addS 5 0
law 636
subst 630 393 6 635 637
refl 387
law 639
subst 629 387 6 638 640
subst 626 387 355 627 641
refl 7
law 643
subst 625 6 355 642 644
subst 598 419 606 624 645
subst 607 7 606 646 644
+ 5 165
+ 17 355
= 649 1
+ 17 165
= 651 620
+ 102 8
+ 5 103
= 653 654
all 655
spec 34 5 186
spec 656 51 657
spec 652 1 658
subst 650 420 606 618 659
= 595 25
refl 581
law 662
subst 661 154 165 406 663
subst 596 648 606 660 664
subst 596 606 7 647 665
subst 596 7 392 605 666
mp 582 594 667
mp 503 580 668
mp 89 186 669
intro 670
gen 671
mp 138 186 672
intro 673
dne 674
intro 675
gen 676
mp 141 578 677
intro 678
* 372 102
+ 680 1
= 681 123
imp 682 89
all 683
imp 684 89
v n6
* 686 117
+ 687 1
= 688 680
imp 689 89
all 690
imp 691 89
* 5 102
* 117 1
+ 693 694
+ 680 695
= 696 123
spec 690 695 186
* 17 117
+ 699 64
+ 687 700
* 1 102
= 701 702
+ 372 5
= 1 372
+ 686 17
= 1 706
refl 704
law 708
subst 707 704 117 186 709
refl 117
law 711
subst 705 117 704 710 712
* 706 5
+ 699 714
+ 687 715
* 706 1
= 716 717
= 1 359
refl 103
law 720
subst 719 103 17 186 721
subst 334 17 103 722 341
= 716 1
* 1 372
* 102 372
+ 693 726
+ 725 727
+ 64 728
* 704 103
* 706 359
= 1 731
= 731 1
+ 5 372
* 734 348
+ 17 686
+ 5 117
* 736 737
= 738 1
+ 64 693
+ 725 726
+ 740 741
* 5 17
+ 743 699
* 5 686
* 117 686
+ 745 746
+ 744 747
= 748 1
+ 693 741
+ 64 750
+ 699 747
+ 743 752
+ 743 1
= 753 754
+ 745 1
+ 699 756
+ 699 1
+ 745 758
= 757 759
+ 726 8
+ 726 1
+ 5 762
= 761 763
all 764
spec 34 693 186
spec 765 725 766
spec 760 726 767
refl 751
law 769
subst 755 750 728 768 770
+ 744 1
+ 743 758
= 772 773
* 17 102
+ 775 5
+ 776 1
+ 775 8
= 777 778
all 779
spec 23 64 186
spec 780 693 781
spec 774 741 782
subst 749 751 729 771 783
* 5 348
* 372 348
+ 785 786
* 17 737
* 686 737
+ 788 789
= 790 1
+ 740 786
+ 744 789
= 793 772
= 789 1
* 372 1
+ 796 680
* 686 5
+ 798 687
= 799 1
+ 725 680
+ 745 687
= 802 756
* 686 1
* 1 686
= 804 805
spec 66 372 186
spec 806 102 807
refl 801
law 809
subst 803 680 726 808 810
+ 1 687
= 799 812
spec 806 1 807
refl 797
law 815
subst 813 796 725 814 816
subst 800 801 741 811 817
* 686 8
+ 798 804
= 819 820
v n7
* 822 8
* 822 5
* 822 1
+ 824 825
= 823 826
all 827
spec 74 372 186
spec 828 1 829
spec 821 102 830
subst 795 797 741 818 831
refl 792
law 833
subst 794 786 741 832 834
+ 1 789
= 790 836
= 788 1
+ 59 693
+ 69 699
+ 1 699
= 840 841
* 1 17
= 70 843
spec 66 5 186
spec 844 1 845
refl 839
law 847
subst 842 59 64 846 848
* 102 8
* 102 1
+ 125 851
= 850 852
all 853
spec 74 5 186
spec 854 1 855
spec 72 102 856
subst 838 839 740 849 857
refl 787
law 859
subst 837 785 740 858 860
subst 791 792 742 835 861
* 736 1
+ 70 804
= 863 864
* 333 1
+ 851 59
= 866 867
all 868
spec 80 5 186
spec 869 372 870
spec 865 348 871
subst 739 787 742 862 872
subst 739 742 729 784 873
* 734 103
* 736 359
= 876 863
refl 875
law 878
subst 877 103 348 365 879
* 1 359
= 731 881
+ 686 1
+ 1 686
= 883 884
spec 15 372 186
spec 885 5 886
refl 730
law 888
subst 882 704 734 887 889
subst 733 875 735 880 890
subst 733 735 729 874 891
subst 732 730 729 892 889
+ 725 693
+ 64 894
+ 726 895
+ 745 699
+ 743 897
+ 746 898
= 899 1
+ 726 894
+ 64 901
+ 746 897
+ 743 903
= 904 754
= 903 1
+ 726 693
+ 725 907
+ 746 699
+ 745 909
= 910 756
+ 746 1
+ 1 746
= 912 913
spec 15 726 186
spec 914 693 915
refl 908
law 917
subst 911 907 727 916 918
+ 746 756
+ 745 912
= 920 921
* 372 822
+ 923 8
+ 923 1
+ 5 925
= 924 926
all 927
spec 34 726 186
spec 928 725 929
spec 922 693 930
subst 906 908 728 919 931
refl 902
law 933
subst 905 901 728 932 934
+ 746 754
+ 743 912
= 936 937
spec 928 64 929
spec 938 894 939
subst 900 902 729 935 940
* 704 1
+ 693 942
+ 726 943
+ 746 715
= 945 912
= 715 1
+ 64 725
+ 693 948
+ 743 745
+ 699 950
= 951 1
+ 693 725
+ 64 953
+ 699 745
+ 743 955
= 956 754
= 758 841
spec 15 693 186
spec 958 725 959
refl 954
law 961
subst 957 953 894 960 962
+ 699 754
= 964 773
spec 765 64 766
spec 965 725 966
subst 952 954 895 963 967
= 715 758
= 714 1
* 734 1
* 736 5
= 972 1
+ 59 796
+ 69 798
= 975 1
+ 64 796
+ 743 798
= 978 754
refl 977
law 980
subst 979 796 725 814 981
+ 1 798
= 975 983
refl 974
law 985
subst 984 59 64 846 986
subst 976 977 948 982 987
spec 865 1 871
subst 973 974 948 988 989
= 714 64
refl 942
law 992
subst 991 704 734 887 993
subst 970 971 948 990 994
refl 943
law 996
subst 969 942 948 995 997
subst 947 949 895 968 998
refl 944
law 1000
subst 946 943 895 999 1001
+ 1 715
= 716 1003
+ 680 943
refl 1005
law 1006
subst 1004 680 726 808 1007
subst 724 944 896 1002 1008
subst 724 896 729 941 1009
subst 724 729 730 893 1010
subst 718 103 17 723 1011
subst 703 704 117 713 1012
mp 697 698 1013
intro 1014
mp 692 186 1015
intro 1016
gen 1017
mp 106 186 1018
intro 1019
dne 1020
mp 685 186 1021
intro 1022
gen 1023
mp 121 186 1024
intro 1025
dne 1026
intro 1027
intro 1028
gen 1029
gen 1030
gen 1031
gen 1032
mp 135 679 1033
intro 1034
= 118 17
imp 1036 89
all 1037
imp 1038 89
= 374 102
imp 1040 89
all 1041
imp 1042 89
+ 117 8
= 1044 17
spec 1041 8 186
+ 372 18
= 1047 1
= 1047 13
= 1 117
+ 372 17
= 1 1051
refl 359
law 1053
subst 1052 359 102 186 1054
refl 102
law 1056
subst 1050 102 359 1055 1057
+ 1 737
+ 359 1
+ 1051 5
= 1 1061
= 1061 1
+ 737 1
+ 17 372
+ 1065 5
= 1066 1
+ 5 362
spec 656 1 657
spec 32 117 1069
+ 5 118
+ 17 704
= 1072 25
+ 1 372
= 374 1074
spec 15 117 186
spec 1075 1 1076
refl 1071
law 1078
subst 1073 118 362 1077 1079
+ 1065 1
+ 17 374
= 1081 1082
+ 333 1
= 1084 653
all 1085
spec 23 5 186
spec 1086 117 1087
spec 1083 1 1088
subst 1067 1071 1068 1080 1089
subst 1067 1068 1059 1070 1090
= 1061 13
spec 1075 5 1076
refl 1060
law 1094
subst 1092 359 737 1093 1095
subst 1063 1064 1059 1091 1096
subst 1062 1060 1059 1097 1095
+ 117 13
+ 5 17
+ 372 1100
= 1101 1
+ 1 359
+ 5 1051
= 1104 8
refl 1103
law 1106
subst 1105 359 737 1093 1107
+ 686 8
+ 5 883
= 1109 1110
all 1111
spec 34 117 186
spec 1112 1 1113
spec 376 5 1114
subst 1102 1103 1059 1108 1115
= 1047 374
refl 1044
law 1118
subst 1117 8 13 615 1119
subst 1048 1099 1059 1116 1120
subst 1048 1059 1060 1098 1121
subst 1049 359 102 1058 1122
subst 1048 103 17 723 1123
mp 1045 1046 1124
intro 1125
mp 1043 186 1126
intro 1127
gen 1128
mp 106 186 1129
intro 1130
dne 1131
mp 1039 186 1132
intro 1133
gen 1134
mp 106 186 1135
intro 1136
dne 1137
intro 1138
intro 1139
gen 1140
gen 1141
gen 1142
mp 116 1035 1143
intro 1144
= 392 1
spec 96 0 186
= 475 1
subst 1148 5 1 186 601
mp 1146 1147 1149
intro 1150
intro 1151
gen 1152
gen 1153
mp 101 1145 1154
intro 1155
spec 90 1 186
spec 3 1 186
mp 3 1157 1158
intro 1159
gen 1160
mp 93 1156 1161
intro 1162
* 69 154
* 5 154
* 17 1165
= 1164 1166
imp 84 1167
all 1168
* 59 0
* 1 0
* 5 1171
= 1170 1172
ind 84
* 69 0
= 1175 1
* 5 0
* 17 0
= 1178 70
= 1 1177
mul0 1
law 1181
refl 1171
law 1183
subst 1180 1171 0 1182 1184
refl 1177
law 1186
subst 1179 0 1171 1185 1187
= 1 1178
mul0 5
law 1190
subst 1189 1177 0 1191 1187
subst 183 1177 1172 1188 1192
mul0 59
law 1194
subst 1176 0 1172 1193 1195
mp 1173 1174 1196
* 102 17
* 1198 6
= 1199 1
+ 82 69
* 1198 5
+ 1202 1198
= 1203 1
+ 83 69
* 102 69
+ 1206 1198
= 1207 1
+ 59 5
* 17 1209
+ 69 17
* 102 1211
= 1212 851
* 17 6
= 1 1214
mulS 5 1
law 1216
refl 1165
law 1218
subst 1215 1165 1209 1217 1219
refl 1210
law 1221
subst 1213 1209 1165 1220 1222
= 1 1212
+ 69 1
* 102 1225
+ 1206 851
= 1226 1227
* 117 8
+ 287 694
= 1229 1230
all 1231
spec 74 17 186
spec 1232 59 1233
spec 1228 5 1234
subst 1224 1210 1205 1235 1222
subst 1208 1210 1166 1223 1236
+ 1 1198
= 1203 1238
refl 1201
law 1240
subst 1239 82 83 186 1241
subst 1204 1205 1166 1237 1242
mulS 69 1
law 1244
subst 1200 1201 1166 1243 1245
intro 1246
gen 1247
mp 1169 1197 1248
gen 1249
gen 1250
mp 87 1163 1251
intro 1252
+ 102 17
* 1254 5
= 1255 1
* 1 18
* 5 1254
= 1258 1
+ 843 64
+ 693 743
= 1261 1
+ 70 64
+ 125 743
+ 125 1
= 1264 1265
spec 66 1 186
spec 65 5 1267
refl 1263
law 1269
subst 1266 64 59 1268 1270
+ 1 743
= 1261 1272
spec 65 17 1267
refl 1260
law 1275
subst 1273 843 70 1274 1276
subst 1262 1263 77 1271 1277
* 5 103
+ 693 59
= 1279 1280
spec 74 1 186
spec 73 17 1282
spec 1281 5 1283
subst 1259 1260 77 1278 1284
* 1254 1
* 1 1254
= 1286 1287
spec 66 18 186
spec 1288 1 1289
subst 1256 1257 77 1285 1290
gen 1291
gen 1292
gen 1293
mp 81 1253 1294
intro 1295
* 17 581
* 17 154
+ 69 1298
= 1297 1299
imp 72 1300
all 1301
* 5 390
+ 59 1177
= 1303 1304
ind 72
* 17 392
= 1307 1
= 69 1
+ 59 0
+ 69 0
= 1311 1225
refl 1310
law 1313
subst 1312 0 1177 1192 1314
= 1 1311
add0 59
law 1317
subst 1316 1310 59 1318 1314
subst 1309 1310 1304 1315 1319
= 1307 70
refl 1303
law 1322
subst 1321 390 1 396 1323
subst 1308 59 1304 1320 1324
mp 1305 1306 1325
* 102 595
= 1327 1
* 17 9
s 18
* 102 1330
= 1331 1
+ 68 17
* 102 18
+ 1334 102
= 1335 1
+ 71 17
+ 1198 125
+ 1338 102
= 1339 1
+ 70 17
+ 69 1341
+ 125 102
+ 1198 1343
+ 1198 1
= 1344 1345
* 102 6
= 1 1347
mulS 17 1
law 1349
refl 1298
law 1351
subst 1348 1298 1341 1350 1352
refl 1342
law 1354
subst 1346 1341 1298 1353 1355
+ 1338 1
+ 1198 1265
= 1357 1358
* 117 102
+ 1360 5
+ 1361 1
+ 1360 8
= 1362 1363
all 1364
spec 23 69 186
spec 1365 70 1366
spec 1359 17 1367
subst 1340 1342 1299 1356 1368
= 1335 348
refl 1333
law 1371
subst 1370 68 71 186 1372
subst 1336 1337 1299 1369 1373
mulS 17 8
law 1375
subst 1332 1333 1299 1374 1376
= 1327 851
addS 5 1
law 1379
refl 1297
law 1381
subst 1378 581 9 1380 1382
subst 1328 1329 1299 1377 1383
intro 1384
gen 1385
mp 1302 1326 1386
gen 1387
gen 1388
mp 75 1296 1389
intro 1390
* 154 5
= 1165 1392
imp 65 1393
all 1394
= 1171 48
ind 65
= 1177 1
* 0 5
= 1 1399
spec 49 1 186
refl 48
law 1402
subst 1400 48 0 1401 1403
subst 1398 0 48 1404 1182
mp 1396 1397 1405
= 1214 1
= 1211 1
+ 64 5
* 6 17
= 1 1410
spec 62 1 186
spec 61 5 1412
refl 1392
law 1414
subst 1411 1392 1409 1413 1415
= 1211 42
refl 1209
law 1418
subst 1417 59 64 186 1419
subst 1408 1409 1392 1416 1420
subst 1407 1209 1392 1421 1217
intro 1422
gen 1423
mp 1395 1406 1424
gen 1425
mp 67 1391 1426
intro 1427
* 6 154
+ 1165 154
= 1429 1430
imp 61 1431
all 1432
* 154 0
+ 1171 0
= 1434 1435
ind 61
* 6 0
= 1438 1
+ 1177 0
= 1 1440
add0 1171
law 1442
refl 1435
law 1444
subst 1441 1435 1171 1443 1445
subst 183 1171 1435 1446 1185
mul0 154
law 1448
subst 1439 0 1435 1447 1449
mp 1436 1437 1450
* 142 6
= 1452 1
+ 58 6
* 142 5
+ 1455 142
= 1456 1
+ 60 6
+ 69 5
+ 1459 142
= 1460 1
+ 60 5
s 1462
+ 1459 17
s 1464
= 1465 1
+ 1209 1
s 1467
+ 1211 5
s 1469
= 1470 1
+ 1209 154
+ 1211 6
= 1473 583
refl 1472
law 1475
subst 1474 1209 1165 1220 1476
= 1 1473
addS 1209 1
law 1479
subst 1478 1472 1468 1480 1476
subst 1471 1472 1430 1477 1481
= 1465 154
+ 1459 1
+ 1225 5
= 1484 1485
+ 1198 5
+ 1487 1
+ 1345 5
= 1488 1489
all 1490
spec 29 59 186
spec 1491 1 1492
spec 1486 5 1493
refl 1463
law 1495
subst 1483 1462 1467 1494 1496
subst 1466 1468 1430 1482 1497
addS 60 5
law 1499
subst 1461 1463 1430 1498 1500
= 1456 587
refl 1454
law 1503
subst 1502 58 60 186 1504
subst 1457 1458 1430 1501 1505
mulS 6 1
law 1507
subst 1453 1454 1430 1506 1508
intro 1509
gen 1510
mp 1433 1451 1511
gen 1512
mp 63 1428 1513
intro 1514
* 51 154
= 1516 154
imp 56 1517
all 1518
* 51 0
= 1520 0
ind 56
mul0 51
law 1523
mp 1521 1522 1524
* 51 6
= 1526 1
+ 55 51
* 51 5
+ 1529 51
= 1530 1
+ 55 0
s 1532
+ 1529 0
s 1534
= 1535 1
s 55
s 1529
= 1538 154
refl 1537
law 1540
subst 1539 55 1 186 1541
= 1535 154
add0 55
law 1544
refl 1533
law 1546
subst 1543 1532 55 1545 1547
subst 1536 1537 154 1542 1548
addS 55 0
law 1550
subst 1531 1533 154 1549 1551
mulS 51 1
law 1553
subst 1527 1528 154 1552 1554
intro 1555
gen 1556
mp 1519 1525 1557
mp 57 1515 1558
intro 1559
* 5 51
= 1561 1
+ 1171 1
+ 1177 5
= 1564 1
= 1564 13
refl 1563
law 1567
subst 1566 1171 0 1182 1568
subst 1565 2 1 1158 1569
mulS 1 0
law 1571
subst 1562 1563 1 1570 1572
gen 1573
mp 54 1560 1574
intro 1575
* 0 154
= 1577 0
imp 49 1578
all 1579
* 0 0
= 1581 0
ind 49
mul0 0
law 1584
mp 1582 1583 1585
* 0 6
= 1587 1
+ 48 0
+ 1399 0
= 1590 1
add0 48
law 1592
subst 1591 48 0 186 1593
mulS 0 1
law 1595
subst 1588 1589 0 1594 1596
intro 1597
gen 1598
mp 1580 1586 1599
mp 50 1576 1600
intro 1601
= 103 25
= 102 17
imp 1603 1604
= 118 8
= 117 5
imp 1606 1607
all 1608
spec 40 17 186
spec 1609 5 1610
spec 1605 1 1611
= 333 1
+ 5 102
= 1614 1
spec 14 5 385
subst 1615 13 8 1616 186
= 103 348
spec 15 17 186
spec 1618 1 1619
subst 1613 42 8 1617 1620
mp 36 1612 1621
intro 1622
gen 1623
gen 1624
gen 1625
mp 47 1602 1626
intro 1627
+ 17 154
= 1629 581
imp 1630 37
imp 38 1631
all 1632
= 392 390
imp 1634 94
ind 38
= 17 1
subst 1148 390 1 396 186
subst 1637 392 1 1638 604
intro 1639
mp 1635 1636 1640
s 25
= 1642 9
inj 25 8
law 1644
s 333
= 1646 1
+ 102 6
= 1648 1
subst 1649 581 9 1380 186
= 1 1648
addS 17 1
law 1652
refl 1629
law 1654
subst 1651 1629 1642 1653 1655
subst 1647 1629 9 1650 1656
mp 1643 1645 1657
mp 36 186 1658
intro 1659
intro 1660
gen 1661
mp 1633 1641 1662
gen 1663
gen 1664
mp 41 1628 1665
intro 1666
+ 102 18
= 1668 1
+ 1254 5
= 1670 1
+ 1100 1
+ 17 102
+ 1673 1
+ 17 103
= 1674 1675
spec 1086 17 1087
spec 1676 1 1677
= 1670 13
spec 1618 5 1619
refl 19
law 1681
subst 1679 18 1100 1680 1682
subst 1671 1672 31 1678 1683
= 1 1670
+ 1254 1
+ 102 25
= 1686 1687
= 1060 1044
all 1689
spec 23 17 186
spec 1690 5 1691
spec 1688 1 1692
subst 1685 19 20 1693 1682
subst 1669 19 31 1684 1694
gen 1695
gen 1696
gen 1697
mp 35 1667 1698
intro 1699
+ 17 13
+ 333 17
= 1 1702
spec 1690 1 1691
spec 1085 5 1704
refl 26
law 1706
subst 1703 26 1701 1705 1707
= 1668 103
refl 20
law 1710
subst 1709 8 13 615 1711
subst 1669 1701 26 1708 1712
subst 1671 20 26 1713 1693
gen 1714
gen 1715
gen 1716
mp 30 1700 1717
intro 1718
+ 18 154
+ 17 581
= 1720 1721
imp 21 1722
all 1723
+ 8 0
+ 5 390
= 1725 1726
ind 21
+ 18 0
= 1729 1
= 18 25
= 1 392
refl 390
law 1733
subst 1732 390 1 396 1734
refl 8
law 1736
subst 1731 1 390 1735 1737
add0 8
law 1739
subst 1730 8 1726 1738 1740
mp 1727 1728 1741
+ 1254 6
= 1743 1
s 19
s 1670
= 1746 1
s 20
s 1668
= 1749 1
+ 17 9
+ 102 1330
= 1752 103
= 1 595
subst 1754 581 9 1380 663
refl 1751
law 1756
subst 1753 9 581 1755 1757
= 1 1752
addS 17 8
law 1760
subst 1759 1751 1748 1761 1757
subst 1750 1751 1721 1758 1762
= 1746 154
refl 1745
law 1765
subst 1764 19 20 186 1766
subst 1747 1748 1721 1763 1767
addS 18 1
law 1769
subst 1744 1745 1721 1768 1770
intro 1771
gen 1772
mp 1724 1742 1773
gen 1774
gen 1775
mp 24 1719 1776
intro 1777
+ 154 5
= 581 1779
imp 14 1780
all 1781
= 390 2
ind 14
+ 0 5
= 1 1785
refl 2
law 1787
subst 1786 2 1 1158 1788
subst 1146 1 2 1789 396
mp 1783 1784 1790
= 1330 1
s 13
+ 6 17
= 1 1794
spec 11 1 186
spec 10 5 1796
refl 1779
law 1798
subst 1795 1779 1793 1797 1799
= 1330 154
refl 9
law 1802
subst 1801 8 13 186 1803
subst 1792 1793 1779 1800 1804
subst 596 9 1779 1805 1380
intro 1806
gen 1807
mp 1782 1791 1808
gen 1809
mp 16 1778 1810
intro 1811
+ 6 154
s 581
= 1813 1814
imp 10 1815
all 1816
+ 154 0
= 1818 391
ind 10
+ 6 0
= 1821 1
subst 505 1 390 1735 528
add0 154
law 1824
subst 1822 154 391 1823 1825
mp 1819 1820 1826
+ 142 6
= 1828 1
s 7
s 597
= 1831 1
s 9
s 1330
= 1834 154
refl 1833
law 1836
subst 1835 9 581 1755 1837
= 1831 154
refl 1830
law 1840
subst 1839 7 9 186 1841
subst 1832 1833 1814 1838 1842
addS 6 1
law 1844
subst 1829 1830 1814 1843 1845
intro 1846
gen 1847
mp 1817 1827 1848
gen 1849
mp 12 1812 1850
intro 1851
+ 0 154
= 1853 154
imp 3 1854
all 1855
+ 0 0
= 1857 0
ind 3
add0 0
law 1860
mp 1858 1859 1861
+ 0 6
= 1863 1
s 2
s 1785
= 1866 154
refl 1865
law 1868
subst 1867 2 1 186 1869
addS 0 1
law 1871
subst 1864 1865 154 1870 1872
intro 1873
gen 1874
mp 1856 1862 1875
mp 4 1852 1876"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n0 * n1) = 0) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n0 * n1) = 0) → False))))) :=
  exportedNegative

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
