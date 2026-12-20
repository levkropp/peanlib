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
z
= 0 1
v n1
= 3 1
imp 2 4
s 1
v n0
+ 6 7
v n3
= 8 9
bot
imp 10 11
all 12
imp 13 11
s 3
+ 15 7
v n4
= 16 17
imp 18 11
all 19
imp 20 11
* 9 0
+ 22 7
= 23 17
imp 24 11
imp 21 25
imp 26 11
imp 27 11
all 28
imp 29 11
imp 14 30
imp 31 11
imp 5 32
imp 33 11
= 7 9
imp 2 35
= 16 9
imp 37 11
all 38
imp 39 11
* 9 7
+ 41 3
= 42 17
imp 43 11
all 44
imp 45 11
imp 46 11
imp 40 47
imp 48 11
imp 14 49
imp 50 11
imp 36 51
imp 52 11
* 0 3
+ 54 7
= 55 9
imp 53 56
imp 34 57
all 58
all 59
all 60
all 61"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 155 5
imp 169 89
all 170
imp 171 89
imp 99 89
imp 172 173
all 174
all 175
= 1 0
imp 177 89
s 1
= 5 179
imp 180 89
all 181
imp 182 89
imp 178 183
all 184
imp 103 89
= 8 17
imp 187 89
all 188
imp 189 89
imp 186 190
all 191
all 192
imp 173 172
imp 103 194
all 195
all 196
imp 190 99
imp 103 198
all 199
all 200
+ 51 1
= 202 5
imp 203 89
all 204
imp 205 89
imp 206 183
all 207
= 7 17
imp 209 89
all 210
imp 211 89
imp 186 212
all 213
all 214
s 122
+ 216 1
v n5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 216 5
+ 224 107
= 225 218
* 216 1
+ 227 17
= 228 218
imp 229 190
imp 226 230
imp 223 231
all 232
all 233
all 234
all 235
all 236
all 237
s 107
+ 239 1
= 240 218
imp 241 89
all 242
imp 243 89
* 122 107
+ 245 17
= 246 218
imp 247 89
imp 244 248
imp 249 89
= 7 218
imp 251 89
all 252
imp 253 89
* 122 5
+ 255 1
= 256 218
imp 257 89
imp 254 258
imp 259 89
= 107 5
= 17 1
imp 262 89
imp 261 263
imp 264 89
imp 260 265
imp 250 266
all 267
all 268
all 269
all 270
all 271
all 272
= 202 107
imp 274 89
all 275
imp 276 89
= 17 0
= 5 0
imp 278 279
= 7 122
imp 281 89
all 282
imp 283 89
* 107 17
+ 285 1
= 286 122
imp 287 89
imp 284 288
imp 289 89
imp 290 89
all 291
imp 292 89
imp 277 293
imp 294 89
imp 280 295
imp 296 89
= 1 107
imp 278 298
= 7 107
imp 300 89
all 301
imp 302 89
* 107 1
+ 304 5
= 305 122
imp 306 89
all 307
imp 308 89
imp 309 89
imp 303 310
imp 311 89
imp 277 312
imp 313 89
imp 299 314
imp 315 89
+ 69 1
= 317 107
imp 318 89
imp 303 319
imp 320 89
imp 316 321
imp 297 322
imp 277 323
all 324
all 325
all 326
all 327
imp 278 89
hyp
= 202 122
imp 331 89
all 332
imp 333 89
= 107 0
imp 335 278
+ 245 1
= 337 218
imp 338 89
imp 254 339
imp 340 89
imp 341 89
all 342
imp 343 89
imp 334 344
imp 345 89
imp 336 346
imp 347 89
= 1 122
imp 335 349
* 122 1
+ 351 5
= 352 218
imp 353 89
all 354
imp 355 89
imp 356 89
imp 284 357
imp 358 89
imp 334 359
imp 360 89
imp 350 361
imp 362 89
imp 363 290
imp 348 364
imp 334 365
= 202 218
imp 367 89
all 368
imp 369 89
= 122 0
imp 371 279
v n6
= 7 373
imp 374 89
all 375
imp 376 89
* 218 17
+ 378 1
= 379 373
imp 380 89
imp 377 381
imp 382 89
imp 383 89
all 384
imp 385 89
imp 370 386
imp 387 89
imp 372 388
imp 389 89
= 1 218
imp 371 391
* 218 1
+ 393 5
= 394 373
imp 395 89
all 396
imp 397 89
imp 398 89
imp 254 399
imp 400 89
imp 370 401
imp 402 89
imp 392 403
imp 404 89
imp 405 260
imp 390 406
imp 370 407
all 408
v n7
= 286 410
imp 411 89
imp 284 412
imp 413 89
imp 414 89
all 415
imp 416 89
imp 277 417
imp 418 89
imp 280 419
imp 420 89
= 1 373
imp 278 422
= 305 410
imp 424 89
all 425
imp 426 89
imp 427 89
imp 303 428
imp 429 89
imp 277 430
imp 431 89
imp 423 432
imp 433 89
= 317 373
imp 435 89
imp 303 436
imp 437 89
imp 434 438
imp 421 439
imp 277 440
all 441
all 442
spec 327 107 330
spec 443 17 444
spec 409 5 445
spec 366 1 446
= 0 17
imp 448 89
= 2 107
imp 450 89
all 451
imp 452 89
= 0 1
imp 454 89
imp 455 206
imp 97 456
spec 196 0 330
spec 457 17 458
spec 97 17 330
mp 453 459 460
refl 0
law 462
subst 177 0 17 330 463
mp 278 330 464
intro 465
mp 449 461 466
mp 277 447 467
mp 297 468 330
mp 316 469 330
mp 318 330 330
intro 471
intro 472
mp 320 470 473
intro 474
dne 475
mp 318 330 476
intro 477
+ 285 5
= 479 1
mp 299 330 330
intro 481
intro 482
mp 315 330 483
intro 484
dne 485
mp 278 486 330
spec 3 1 330
= 479 13
= 285 1
* 0 5
spec 49 5 330
* 1 17
= 285 493
refl 69
law 495
subst 494 17 0 330 496
subst 490 491 0 492 497
refl 317
law 499
subst 489 69 0 498 500
subst 480 2 1 488 501
subst 480 1 107 487 502
mp 318 330 503
intro 504
mp 329 478 505
intro 506
dne 507
intro 508
intro 509
gen 510
gen 511
gen 512
gen 513
intro 514
mp 294 330 330
intro 516
intro 517
mp 296 330 518
intro 519
dne 520
mp 277 521 330
= 155 122
imp 523 89
all 524
imp 525 89
= 479 122
imp 527 89
imp 526 528
imp 529 89
+ 351 17
= 531 218
imp 532 89
all 533
imp 534 89
imp 535 89
imp 526 536
imp 537 89
imp 244 533
imp 539 89
* 218 122
+ 541 1
= 542 373
imp 543 89
imp 377 544
imp 545 89
= 107 1
= 5 17
imp 548 89
imp 547 549
= 155 218
imp 551 89
all 552
imp 553 89
+ 245 5
= 555 218
imp 556 89
imp 554 557
imp 558 89
= 240 373
imp 560 89
all 561
imp 562 89
+ 541 17
= 564 373
imp 565 89
imp 563 566
imp 567 89
* 218 5
+ 569 1
= 570 373
imp 571 89
imp 377 572
imp 573 89
= 122 5
imp 575 263
imp 576 89
imp 574 577
imp 568 578
= 217 410
imp 580 89
all 581
imp 582 89
* 373 218
+ 584 107
= 585 410
imp 586 89
imp 583 587
imp 588 89
= 7 410
imp 590 89
all 591
imp 592 89
* 373 5
+ 594 1
= 595 410
imp 596 89
imp 593 597
imp 598 89
= 218 5
imp 547 89
imp 600 601
imp 602 89
imp 599 603
imp 589 604
all 605
v n8
= 240 607
imp 608 89
all 609
imp 610 89
* 410 373
+ 612 17
= 613 607
imp 614 89
imp 611 615
imp 616 89
= 7 607
imp 618 89
all 619
imp 620 89
* 410 5
+ 622 1
= 623 607
imp 624 89
imp 621 625
imp 626 89
= 373 5
imp 628 263
imp 629 89
imp 627 630
imp 617 631
all 632
all 633
v n9
= 240 635
imp 636 89
all 637
imp 638 89
* 607 107
+ 640 17
= 641 635
imp 642 89
imp 639 643
imp 644 89
= 7 635
imp 646 89
all 647
imp 648 89
* 607 5
+ 650 1
= 651 635
imp 652 89
imp 649 653
imp 654 89
imp 655 265
imp 645 656
all 657
all 658
all 659
v n10
= 246 661
imp 662 89
imp 244 663
imp 664 89
= 256 661
imp 666 89
imp 254 667
imp 668 89
imp 669 265
imp 665 670
all 671
all 672
all 673
all 674
spec 272 218 330
spec 675 122 676
spec 660 107 677
spec 634 5 678
spec 606 1 679
spec 579 17 680
mp 559 681 330
mp 540 682 330
mp 548 330 330
intro 684
intro 685
mp 550 683 686
intro 687
dne 688
subst 546 5 17 689 330
intro 690
mp 244 330 330
mp 532 692 330
intro 693
mp 540 691 694
mp 250 330 695
intro 696
gen 697
mp 534 330 698
intro 699
dne 700
intro 701
mp 535 330 330
intro 703
intro 704
mp 537 330 705
intro 706
dne 707
mp 535 702 708
intro 709
mp 526 330 330
intro 711
intro 712
mp 537 330 713
intro 714
dne 715
mp 526 710 716
intro 717
= 5 122
imp 335 719
imp 334 538
imp 721 89
imp 720 722
mp 721 330 330
intro 724
intro 725
mp 723 330 726
intro 727
dne 728
mp 334 729 330
mp 538 718 730
intro 731
mp 287 330 330
intro 733
intro 734
mp 289 330 735
intro 736
dne 737
mp 287 732 738
intro 739
mp 284 330 330
intro 741
intro 742
mp 289 330 743
intro 744
dne 745
mp 284 740 746
intro 747
mp 290 748 330
mp 530 330 749
intro 750
gen 751
mp 292 522 752
intro 753
dne 754
intro 755
intro 756
intro 757
gen 758
gen 759
gen 760
gen 761
mp 328 515 762
intro 763
= 218 179
imp 765 89
all 766
spec 207 122 330
= 202 239
imp 769 89
all 770
imp 771 89
= 202 216
imp 773 89
all 774
imp 775 89
= 217 5
imp 777 89
all 778
imp 779 89
imp 780 206
imp 776 781
= 202 17
imp 783 89
all 784
imp 785 89
imp 103 206
imp 786 787
all 788
spec 120 51 330
spec 789 154 790
spec 782 122 791
= 202 6
imp 793 89
all 794
imp 795 89
imp 97 796
spec 161 0 330
spec 797 17 798
mp 453 799 460
mp 772 792 800
intro 692
intro 802
mp 249 330 803
intro 804
dne 805
mp 244 801 806
mp 370 768 807
= 122 17
imp 261 89
imp 809 810
imp 811 89
= 217 6
imp 813 89
all 814
imp 815 89
* 179 122
+ 817 107
= 818 373
imp 819 89
imp 816 820
imp 821 89
* 179 17
+ 823 5
= 824 373
imp 825 89
imp 159 826
imp 827 89
= 108 218
imp 829 89
all 830
imp 831 89
+ 218 1
= 833 107
imp 834 89
all 835
imp 836 89
+ 373 1
= 838 5
imp 839 89
all 840
imp 841 89
= 8 373
imp 843 89
all 844
imp 845 89
= 218 1
imp 846 847
imp 842 848
spec 200 122 330
spec 849 17 850
= 240 154
imp 852 89
all 853
imp 854 89
* 6 107
+ 856 17
= 857 410
+ 58 122
= 859 410
= 8 122
imp 861 89
all 862
imp 863 89
imp 860 864
imp 858 865
imp 855 866
= 217 239
imp 868 89
all 869
imp 870 89
* 154 5
+ 872 107
= 873 607
* 154 1
+ 875 218
= 876 607
imp 877 190
imp 874 878
imp 871 879
all 880
+ 219 1
= 882 216
imp 883 89
all 884
imp 885 89
* 239 5
+ 887 122
= 888 635
* 239 1
+ 890 17
= 891 635
imp 892 190
imp 889 893
imp 886 894
all 895
all 896
= 225 661
= 228 661
imp 899 190
imp 898 900
imp 223 901
all 902
all 903
all 904
v n11
= 225 906
= 228 906
imp 908 190
imp 907 909
imp 223 910
all 911
all 912
all 913
all 914
spec 237 373 330
spec 915 1 916
spec 905 5 917
spec 897 107 918
spec 881 17 919
spec 867 122 920
mp 159 921 330
mp 825 922 330
mp 819 923 330
mp 837 851 924
= 882 154
imp 926 89
all 927
imp 928 89
* 6 218
+ 930 122
= 931 410
+ 58 17
= 933 410
imp 934 846
imp 932 935
imp 929 936
s 373
+ 938 1
= 939 239
imp 940 89
all 941
imp 942 89
+ 872 218
= 944 607
+ 875 107
= 946 607
imp 947 190
imp 945 948
imp 943 949
all 950
s 410
+ 952 1
= 953 216
imp 954 89
all 955
imp 956 89
+ 887 373
= 958 635
imp 959 893
imp 957 960
all 961
all 962
spec 905 107 917
spec 963 5 964
spec 951 122 965
spec 937 17 966
mp 816 967 330
mp 819 968 330
mp 825 969 330
mp 832 925 970
mp 809 330 971
+ 817 5
= 818 973
+ 1 122
= 975 42
imp 976 809
+ 1 218
= 978 13
imp 979 600
all 980
spec 46 107 330
spec 981 5 982
spec 977 817 983
= 931 1
= 410 1
= 857 933
refl 122
law 988
subst 391 122 17 971 989
refl 824
law 991
subst 987 17 122 990 992
= 1 857
subst 994 824 373 330 992
subst 986 824 973 993 995
subst 985 373 973 996 330
mp 974 984 997
mp 261 972 998
intro 999
intro 1000
mp 825 330 330
intro 1002
intro 1003
mp 827 330 1004
intro 1005
dne 1006
mp 825 1001 1007
intro 1008
mp 159 330 330
intro 1010
intro 1011
mp 827 330 1012
intro 1013
dne 1014
mp 159 1009 1015
intro 1016
= 240 5
imp 1018 89
all 1019
imp 1020 89
* 1 107
+ 1022 17
= 1023 410
imp 1024 89
imp 1021 1025
imp 1026 89
subst 1027 218 179 330 330
mp 828 1017 1028
intro 1029
mp 819 330 330
intro 1031
intro 1032
mp 821 330 1033
intro 1034
dne 1035
mp 819 1030 1036
intro 1037
mp 816 330 330
intro 1039
intro 1040
mp 821 330 1041
intro 1042
dne 1043
mp 816 1038 1044
intro 1045
= 882 5
imp 1047 89
all 1048
imp 1049 89
* 1 218
+ 1051 122
= 1052 410
imp 1053 89
imp 1050 1054
imp 1055 89
subst 1056 218 179 330 330
mp 822 1046 1057
mp 812 330 1058
intro 1059
gen 1060
mp 767 808 1061
intro 1062
dne 1063
intro 1064
intro 1065
gen 1066
gen 1067
gen 1068
gen 1069
gen 1070
gen 1071
mp 273 764 1072
intro 1073
* 219 17
+ 1075 122
s 1076
+ 1077 1
= 1078 1076
imp 1079 89
all 1080
imp 1081 89
spec 167 225 330
* 219 5
+ 1084 107
+ 1085 1
= 1086 1076
imp 1087 89
all 1088
imp 1089 89
= 1078 1085
imp 1091 89
all 1092
imp 1093 89
* 938 107
+ 1095 218
s 1096
+ 1097 1
* 938 17
+ 1099 122
= 1098 1100
imp 1101 89
all 1102
imp 1103 89
+ 1100 1
= 1105 5
imp 1106 89
all 1107
imp 1108 89
= 1098 5
imp 1110 89
all 1111
imp 1112 89
imp 1109 1113
imp 1104 1114
* 952 122
+ 1116 373
s 1117
+ 1118 1
= 1119 17
imp 1120 89
all 1121
imp 1122 89
= 1119 5
imp 1124 89
all 1125
imp 1126 89
imp 103 1127
imp 1123 1128
all 1129
s 225
spec 120 1131 330
spec 1130 228 1132
spec 1115 225 1133
+ 1075 219
+ 1135 1
= 1136 1085
imp 1137 89
all 1138
imp 1139 89
= 1078 1135
imp 1141 89
all 1142
imp 1143 89
+ 1095 938
= 1098 1145
imp 1146 89
all 1147
imp 1148 89
+ 1145 1
= 1150 5
imp 1151 89
all 1152
imp 1153 89
imp 1154 1113
imp 1149 1155
+ 224 216
spec 1130 1157 1132
spec 1156 228 1158
+ 1075 216
+ 1160 1
= 1161 1135
imp 1162 89
all 1163
imp 1164 89
= 1078 1160
imp 1166 89
all 1167
imp 1168 89
+ 1095 219
= 1098 1170
imp 1171 89
all 1172
imp 1173 89
+ 1170 1
= 1175 5
imp 1176 89
all 1177
imp 1178 89
imp 1179 1113
imp 1174 1180
+ 224 239
spec 1130 1182 1132
spec 1181 1157 1183
= 1131 1182
= 1077 1
imp 1186 1113
spec 105 1131 330
spec 1187 1182 1188
= 1 1160
addS 224 107
law 1191
refl 1182
law 1193
subst 1190 1182 1131 1192 1194
mp 1185 1189 1195
mp 1169 1184 1196
+ 1075 1
= 1198 1075
imp 1199 89
all 1200
imp 1201 89
+ 1095 1
= 1203 1095
imp 1204 89
all 1205
imp 1206 89
+ 1095 5
= 1175 1208
imp 1209 89
all 1210
imp 1211 89
imp 1050 1212
imp 1207 1213
+ 1116 1
= 1215 1116
imp 1216 89
all 1217
imp 1218 89
+ 1116 17
+ 1220 1
+ 1116 5
= 1221 1222
imp 1223 89
all 1224
imp 1225 89
imp 103 1226
imp 1219 1227
all 1228
s 607
* 1230 218
+ 1231 1
= 1232 107
imp 1233 89
all 1234
imp 1235 89
+ 1231 17
+ 1237 1
= 1238 130
imp 1239 89
all 1240
imp 1241 89
imp 103 1242
imp 1236 1243
all 1244
all 1245
spec 139 224 330
spec 1246 224 1247
spec 1229 239 1248
spec 1214 216 1249
spec 92 224 330
mp 1202 1250 1251
mp 223 1252 330
mp 1165 1197 1253
mp 1144 1159 1254
+ 1084 1
= 1256 1085
imp 1257 89
all 1258
imp 1259 89
= 1136 1084
imp 1261 89
all 1262
imp 1263 89
= 1150 1099
imp 1265 89
all 1266
imp 1267 89
+ 1099 1
= 1269 5
imp 1270 89
all 1271
imp 1272 89
imp 1273 1154
imp 1268 1274
+ 1116 952
+ 1276 1
= 1277 17
imp 1278 89
all 1279
imp 1280 89
= 1277 5
imp 1282 89
all 1283
imp 1284 89
imp 103 1285
imp 1281 1286
all 1287
spec 120 1157 330
spec 1288 227 1289
spec 1275 228 1290
* 219 154
+ 1292 1
= 1293 1084
imp 1294 89
all 1295
imp 1296 89
= 1136 1292
imp 1298 89
all 1299
imp 1300 89
* 938 239
= 1150 1302
imp 1303 89
all 1304
imp 1305 89
+ 1302 1
= 1307 5
imp 1308 89
all 1309
imp 1310 89
imp 1311 1154
imp 1306 1312
* 216 6
spec 1288 1314 1289
spec 1313 227 1315
= 1157 1314
= 1135 1
imp 1318 1154
spec 105 1157 330
spec 1319 1314 1320
= 1 1292
mulS 216 5
law 1323
refl 1314
law 1325
subst 1322 1314 1157 1324 1326
mp 1317 1321 1327
mp 1301 1316 1328
= 882 219
imp 1330 89
all 1331
imp 1332 89
= 939 938
imp 1334 89
all 1335
imp 1336 89
* 938 5
= 1307 1338
imp 1339 89
all 1340
imp 1341 89
imp 1021 1342
imp 1337 1343
= 953 952
imp 1345 89
all 1346
imp 1347 89
* 952 17
+ 1349 1
* 952 5
= 1350 1351
imp 1352 89
all 1353
imp 1354 89
imp 103 1355
imp 1348 1356
all 1357
+ 1230 1
= 1359 107
imp 1360 89
all 1361
imp 1362 89
* 1230 17
+ 1364 1
= 1365 143
imp 1366 89
all 1367
imp 1368 89
imp 103 1369
imp 1363 1370
all 1371
all 1372
spec 152 216 330
spec 1373 216 1374
spec 1358 6 1375
spec 1344 1 1376
spec 92 216 330
mp 1333 1377 1378
mp 172 1379 330
mp 1297 1329 1380
mp 1264 1291 1381
= 228 228
spec 1258 17 330
refl 228
law 1385
mp 1383 1384 1386
intro 1387
mp 1260 1382 1388
mp 1140 1255 1389
mp 1094 1134 1390
= 228 225
= 1085 1
imp 1393 1109
spec 105 228 330
spec 1394 225 1395
= 1 1076
refl 225
law 1398
subst 1397 225 218 330 1399
subst 1393 218 225 1400 330
mp 1392 1396 1401
mp 1090 1391 1402
mp 1082 1083 1403
intro 1404
imp 190 89
spec 214 1 330
spec 213 5 1407
mp 1406 1408 330
mp 172 1405 1409
intro 1410
dne 1411
intro 1412
intro 1413
intro 1414
gen 1415
gen 1416
gen 1417
gen 1418
gen 1419
gen 1420
mp 238 1074 1421
intro 1422
= 1 5
imp 1424 89
spec 196 1 330
spec 195 5 1426
imp 116 89
= 8 107
imp 1429 89
all 1430
imp 1431 89
imp 1428 1432
spec 192 5 330
spec 1433 1 1434
mp 186 1435 330
mp 190 1427 1436
imp 262 116
spec 105 5 330
spec 1438 1 1439
refl 1
law 1441
subst 1424 1 5 330 1442
mp 99 1440 1443
mp 103 330 1444
intro 1445
mp 1425 1437 1446
intro 1447
gen 1448
gen 1449
mp 215 1423 1450
intro 1451
spec 184 1 330
imp 206 455
spec 175 0 330
spec 1454 1 1455
mp 206 1456 330
subst 1424 1 0 330 1442
mp 454 1457 1458
intro 1459
mp 178 1453 1460
intro 1461
gen 1462
mp 208 1452 1463
intro 1464
= 155 17
imp 1466 89
all 1467
imp 1468 89
spec 167 5 330
= 240 17
imp 1471 89
all 1472
imp 1473 89
imp 103 1021
imp 1474 1475
= 217 17
imp 1477 89
all 1478
imp 1479 89
imp 103 780
imp 1480 1481
all 1482
spec 120 6 330
spec 1483 1 1484
spec 1476 5 1485
imp 263 1021
imp 116 1487
spec 196 5 330
spec 1488 1 1489
mp 103 1490 330
mp 173 1491 330
mp 172 1486 1492
mp 190 1493 330
mp 1469 1470 1494
intro 1495
dne 1496
intro 1497
intro 1498
gen 1499
gen 1500
mp 201 1465 1501
intro 1502
mp 178 1453 330
= 217 107
imp 1505 89
all 1506
imp 1507 89
spec 1506 1 330
+ 216 5
= 1510 1
= 1 128
refl 130
law 1513
subst 1512 130 17 330 1514
refl 17
law 1516
subst 298 17 130 1515 1517
= 1510 123
= 1 17
refl 5
law 1521
subst 1520 5 179 330 1522
+ 1 107
+ 51 1524
+ 107 179
+ 122 6
= 1 1527
= 1527 1
+ 107 202
+ 51 5
+ 122 1531
= 1532 1
+ 51 108
+ 122 5
+ 51 1535
= 1536 202
= 123 975
spec 15 107 330
spec 1538 1 1539
refl 1534
law 1541
subst 1537 108 1524 1540 1542
+ 122 202
+ 51 123
= 1544 1545
+ 218 8
+ 5 833
= 1547 1548
all 1549
spec 34 107 330
spec 1550 51 1551
spec 1546 1 1552
subst 1533 1534 1525 1543 1553
= 1527 123
= 6 1
+ 1 51
spec 15 1 330
spec 14 51 1558
+ 5 51
= 1 1560
= 1560 1
+ 1 0
s 1563
+ 5 0
s 1565
= 1566 179
add0 1
law 1568
refl 1564
law 1570
subst 1567 1563 1 1569 1571
addS 1 0
law 1573
subst 1562 1564 179 1572 1574
refl 1557
law 1576
subst 1561 1557 179 1575 1577
subst 1556 1557 202 1559 1578
refl 1526
law 1580
subst 1555 179 202 1579 1581
subst 1529 1530 1525 1554 1582
subst 1528 1526 1525 1583 1581
+ 51 107
+ 1585 1
+ 51 122
+ 1587 5
= 1588 1
+ 1587 1
= 1590 1545
+ 1531 1
+ 51 8
= 1592 1593
all 1594
spec 23 51 330
spec 1595 107 1596
spec 1591 1 1597
subst 1589 1534 1525 1543 1598
= 1510 13
= 216 1
+ 107 51
spec 1538 51 1539
+ 122 51
= 1 1604
= 1604 1
+ 107 0
s 1607
+ 122 0
s 1609
= 1610 179
add0 107
law 1612
refl 1608
law 1614
subst 1611 1607 107 1613 1615
addS 107 0
law 1617
subst 1606 1608 239 1616 1618
refl 1602
law 1620
subst 1605 1602 239 1619 1621
subst 1601 1602 1585 1603 1622
refl 240
law 1624
subst 1600 239 1585 1623 1625
subst 1511 1586 1525 1599 1626
subst 1511 1525 1526 1584 1627
subst 1519 179 5 1523 1628
subst 1511 130 17 1518 1629
mp 1471 1509 1630
intro 1631
mp 1508 330 1632
intro 1633
gen 1634
mp 182 1504 1635
intro 1636
dne 1637
mp 1474 330 1638
intro 1639
= 107 108
= 1 1607
+ 17 0
add0 17
law 1644
refl 1643
law 1646
subst 1642 1643 17 1645 1647
subst 1641 0 1 1458 1648
subst 547 25 5 330 1649
mp 37 330 1650
intro 1651
dne 1652
mp 1474 330 1653
intro 1654
mp 178 1640 1655
intro 1656
dne 1657
mp 1474 330 1658
intro 1659
gen 1660
mp 102 330 1661
intro 1662
dne 1663
intro 1664
intro 1665
gen 1666
gen 1667
mp 197 1503 1668
intro 1669
imp 172 89
= 8 154
imp 1672 89
all 1673
imp 1674 89
imp 1671 1675
all 1676
imp 192 1677
all 1678
imp 97 89
= 8 0
imp 1681 89
all 1682
imp 1683 89
imp 1680 1684
all 1685
ind 192
spec 97 1 330
mp 97 330 1688
intro 1689
dne 1690
intro 1691
gen 1692
mp 1686 1687 1693
= 25 239
imp 1695 89
all 1696
imp 1697 89
= 8 216
imp 1699 89
all 1700
imp 1701 89
spec 161 1 330
spec 160 17 1703
= 123 5
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1709 864
spec 1710 1 330
imp 1708 816
spec 161 17 330
spec 1712 1 1713
mp 116 1714 330
subst 780 179 5 1523 1715
mp 1474 330 1716
intro 1717
mp 1428 1711 1718
mp 1432 1704 1719
subst 1702 179 5 1523 1720
mp 1698 330 1721
intro 1722
gen 1723
mp 182 1504 1724
intro 1725
dne 1726
mp 1675 330 1727
intro 1728
= 8 239
imp 1730 89
all 1731
imp 1732 89
spec 97 6 330
subst 1733 0 1 1458 1734
mp 1675 330 1735
intro 1736
mp 178 1729 1737
intro 1738
dne 1739
intro 1740
gen 1741
intro 1742
gen 1743
mp 1679 1694 1744
mp 193 1670 1745
intro 1746
= 179 0
imp 1748 89
= 6 179
imp 1750 89
all 1751
imp 1752 89
imp 1749 1753
imp 184 1754
all 1755
= 0 0
imp 1757 89
= 0 179
imp 1759 89
all 1760
imp 1761 89
imp 1758 1762
ind 184
mp 1757 330 463
intro 1765
dne 1766
intro 1767
mp 1763 1764 1768
= 179 179
spec 1751 1 330
refl 179
law 1772
mp 1770 1771 1773
intro 1774
intro 1775
intro 1776
gen 1777
mp 1756 1769 1778
mp 185 1747 1779
intro 1780
mp 172 1486 330
spec 105 1 330
spec 104 5 1783
subst 1520 5 1 330 1522
mp 1424 1784 1785
mp 190 1782 1786
mp 1469 1470 1787
intro 1788
intro 1789
gen 1790
gen 1791
mp 176 1781 1792
intro 1793
nz 1
law 1795
+ 5 179
= 1797 1565
+ 1 6
= 1799 1563
= 6 0
imp 1800 1801
+ 1 154
= 1803 13
= 154 5
imp 1804 1805
all 1806
spec 46 179 330
spec 1807 0 1808
spec 1802 5 1809
+ 17 6
= 1811 1
+ 154 5
= 1813 1
= 1 1643
add0 5
law 1816
refl 1565
law 1818
subst 1815 1565 5 1817 1819
subst 1814 5 1565 1820 330
+ 51 13
= 1 1813
+ 51 17
+ 1824 5
= 1825 1
+ 51 18
= 1827 202
= 25 42
spec 15 5 330
spec 1829 1 1830
refl 1593
law 1832
subst 1828 8 13 1831 1833
+ 1824 1
+ 51 25
= 1835 1836
spec 1595 5 1596
spec 1837 1 1838
subst 1826 1593 1822 1834 1839
= 1813 13
= 154 1
spec 1829 51 1830
+ 17 51
= 1 1844
= 1844 1
s 1643
= 1847 179
refl 1566
law 1849
subst 1848 1565 5 1817 1850
addS 5 0
law 1852
subst 1846 1566 6 1851 1853
refl 1560
law 1855
subst 1845 1560 6 1854 1856
subst 1842 1560 1531 1843 1857
refl 7
law 1859
subst 1841 6 1531 1858 1860
subst 1814 1592 1822 1840 1861
subst 1823 7 1822 1862 1860
+ 5 202
+ 17 1531
= 1865 1
+ 17 202
= 1867 1836
+ 107 8
+ 5 108
= 1869 1870
all 1871
spec 34 5 330
spec 1872 51 1873
spec 1868 1 1874
subst 1866 1593 1822 1834 1875
= 1811 25
refl 1797
law 1878
subst 1877 179 202 1579 1879
subst 1812 1864 1822 1876 1880
subst 1812 1822 7 1863 1881
subst 1812 7 1565 1821 1882
mp 1798 1810 1883
mp 1748 1796 1884
mp 89 330 1885
intro 1886
gen 1887
mp 165 330 1888
intro 1889
dne 1890
intro 1891
gen 1892
mp 168 1794 1893
intro 1894
spec 853 1 330
+ 239 5
= 1897 179
= 1 130
refl 25
law 1900
subst 1899 25 5 330 1901
subst 1520 5 25 1902 1522
= 1897 1
+ 51 42
s 25
s 130
= 1 1907
= 1907 1
+ 42 51
+ 5 107
+ 1911 51
= 1912 1
+ 1 1824
= 1864 1593
spec 34 1 330
spec 33 51 1916
spec 1915 17 1917
+ 1 1844
+ 5 1602
= 1920 8
= 108 1524
spec 15 17 330
spec 1922 51 1923
refl 1919
law 1925
subst 1921 1844 1824 1924 1926
+ 1911 1
= 1928 1870
spec 23 1 330
spec 22 17 1930
spec 1929 51 1931
subst 1913 1919 1914 1927 1932
subst 1913 1914 1905 1918 1933
s 42
= 1 1912
+ 42 0
s 1937
+ 1911 0
s 1939
= 1940 179
add0 42
law 1942
refl 1938
law 1944
subst 1941 1937 42 1943 1945
addS 42 0
law 1947
subst 1913 1938 1935 1946 1948
refl 1910
law 1950
subst 1936 1910 1935 1949 1951
= 1907 179
spec 1922 1 1923
refl 1906
law 1955
subst 1953 25 42 1954 1956
subst 1909 1935 1910 1952 1957
subst 1909 1910 1905 1934 1958
subst 1908 1906 1905 1959 1956
+ 1585 5
= 1961 1
+ 51 130
= 1963 202
refl 1836
law 1965
subst 1964 25 42 1954 1966
= 1586 1534
spec 1595 17 1596
spec 1968 1 1969
subst 1962 1836 1905 1967 1970
= 1897 13
= 239 1
= 1 1602
= 1602 1
= 1608 179
refl 1847
law 1977
subst 1976 1643 17 1645 1978
addS 17 0
law 1980
subst 1975 1847 154 1979 1981
refl 1844
law 1983
subst 1974 1844 154 1982 1984
subst 1973 1844 1824 1924 1985
refl 155
law 1987
subst 1972 154 1824 1986 1988
subst 1904 1835 1905 1971 1989
subst 1904 1905 1906 1960 1990
subst 1898 25 5 1903 1991
mp 156 1896 1992
intro 1993
mp 855 330 1994
intro 1995
gen 1996
mp 102 330 1997
intro 1998
dne 1999
intro 2000
gen 2001
gen 2002
mp 162 1895 2003
intro 2004
* 218 107
+ 2006 1
= 2007 141
imp 2008 89
all 2009
imp 2010 89
* 373 122
+ 2012 1
= 2013 2006
imp 2014 89
all 2015
imp 2016 89
* 5 107
+ 2018 351
+ 2006 2019
= 2020 141
spec 2015 2019 330
* 17 122
+ 2023 64
+ 2012 2024
= 2025 1022
+ 218 5
+ 373 17
= 1 2028
refl 2027
law 2030
subst 2029 2027 122 330 2031
subst 391 122 2027 2032 989
* 2028 5
+ 2023 2034
+ 2012 2035
* 2028 1
= 2036 2037
= 1 1535
refl 108
law 2040
subst 2039 108 17 330 2041
subst 298 17 108 2042 1517
= 2036 1
* 107 218
+ 2018 2045
+ 1051 2046
+ 64 2047
* 2027 108
* 2028 1535
= 1 2050
= 2050 1
+ 5 218
* 2053 1524
+ 17 373
+ 5 122
* 2055 2056
= 2057 1
+ 64 2018
+ 1051 2045
+ 2059 2060
* 5 17
+ 2062 2023
* 5 373
* 122 373
+ 2064 2065
+ 2063 2066
= 2067 1
+ 2018 2060
+ 64 2069
+ 2023 2066
+ 2062 2071
+ 2062 1
= 2072 2073
+ 2064 1
+ 2023 2075
+ 2023 1
+ 2064 2077
= 2076 2078
+ 2045 8
+ 2045 1
+ 5 2081
= 2080 2082
all 2083
spec 34 2018 330
spec 2084 1051 2085
spec 2079 2045 2086
refl 2070
law 2088
subst 2074 2069 2047 2087 2089
+ 2063 1
+ 2062 2077
= 2091 2092
* 17 107
+ 2094 5
+ 2095 1
+ 2094 8
= 2096 2097
all 2098
spec 23 64 330
spec 2099 2018 2100
spec 2093 2060 2101
subst 2068 2070 2048 2090 2102
* 5 1524
* 218 1524
+ 2104 2105
* 17 2056
* 373 2056
+ 2107 2108
= 2109 1
+ 2059 2105
+ 2063 2108
= 2112 2091
= 2108 1
+ 393 2006
+ 594 2012
= 2116 1
+ 1051 2006
+ 2064 2012
= 2119 2075
* 373 1
* 1 373
= 2121 2122
spec 66 218 330
spec 2123 107 2124
refl 2118
law 2126
subst 2120 2006 2045 2125 2127
+ 1 2012
= 2116 2129
spec 2123 1 2124
refl 2115
law 2132
subst 2130 393 1051 2131 2133
subst 2117 2118 2060 2128 2134
* 373 8
+ 594 2121
= 2136 2137
* 410 8
* 410 1
+ 622 2140
= 2139 2141
all 2142
spec 74 218 330
spec 2143 1 2144
spec 2138 107 2145
subst 2114 2115 2060 2135 2146
refl 2111
law 2148
subst 2113 2105 2060 2147 2149
+ 1 2108
= 2109 2151
= 2107 1
+ 59 2018
+ 69 2023
+ 1 2023
= 2155 2156
= 70 493
spec 66 5 330
spec 2158 1 2159
refl 2154
law 2161
subst 2157 59 64 2160 2162
* 107 8
+ 143 304
= 2164 2165
all 2166
spec 74 5 330
spec 2167 1 2168
spec 72 107 2169
subst 2153 2154 2059 2163 2170
refl 2106
law 2172
subst 2152 2104 2059 2171 2173
subst 2110 2111 2061 2150 2174
* 2055 1
+ 70 2121
= 2176 2177
* 130 1
+ 304 59
= 2179 2180
all 2181
spec 80 5 330
spec 2182 218 2183
spec 2178 1524 2184
subst 2058 2106 2061 2175 2185
subst 2058 2061 2048 2103 2186
* 2053 108
* 2055 1535
= 2189 2176
refl 2188
law 2191
subst 2190 108 1524 1540 2192
* 1 1535
= 2050 2194
+ 1 373
= 838 2196
spec 15 218 330
spec 2197 5 2198
refl 2049
law 2200
subst 2195 2027 2053 2199 2201
subst 2052 2188 2054 2193 2202
subst 2052 2054 2048 2187 2203
subst 2051 2049 2048 2204 2201
+ 1051 2018
+ 64 2206
+ 2045 2207
+ 2064 2023
+ 2062 2209
+ 2065 2210
= 2211 1
+ 2045 2206
+ 64 2213
+ 2065 2209
+ 2062 2215
= 2216 2073
= 2215 1
+ 2045 2018
+ 1051 2219
+ 2065 2023
+ 2064 2221
= 2222 2075
+ 2065 1
+ 1 2065
= 2224 2225
spec 15 2045 330
spec 2226 2018 2227
refl 2220
law 2229
subst 2223 2219 2046 2228 2230
+ 2065 2075
+ 2064 2224
= 2232 2233
* 218 410
+ 2235 8
+ 2235 1
+ 5 2237
= 2236 2238
all 2239
spec 34 2045 330
spec 2240 1051 2241
spec 2234 2018 2242
subst 2218 2220 2047 2231 2243
refl 2214
law 2245
subst 2217 2213 2047 2244 2246
+ 2065 2073
+ 2062 2224
= 2248 2249
spec 2240 64 2241
spec 2250 2206 2251
subst 2212 2214 2048 2247 2252
* 2027 1
+ 2018 2254
+ 2045 2255
+ 2065 2035
= 2257 2224
= 2035 1
+ 64 1051
+ 2018 2260
+ 2062 2064
+ 2023 2262
= 2263 1
+ 2018 1051
+ 64 2265
+ 2023 2064
+ 2062 2267
= 2268 2073
= 2077 2156
spec 15 2018 330
spec 2270 1051 2271
refl 2266
law 2273
subst 2269 2265 2206 2272 2274
+ 2023 2073
= 2276 2092
spec 2084 64 2085
spec 2277 1051 2278
subst 2264 2266 2207 2275 2279
= 2035 2077
= 2034 1
* 2053 1
* 2055 5
= 2284 1
+ 59 393
+ 69 594
= 2287 1
+ 64 393
+ 2062 594
= 2290 2073
refl 2289
law 2292
subst 2291 393 1051 2131 2293
+ 1 594
= 2287 2295
refl 2286
law 2297
subst 2296 59 64 2160 2298
subst 2288 2289 2260 2294 2299
spec 2178 1 2184
subst 2285 2286 2260 2300 2301
= 2034 64
refl 2254
law 2304
subst 2303 2027 2053 2199 2305
subst 2282 2283 2260 2302 2306
refl 2255
law 2308
subst 2281 2254 2260 2307 2309
subst 2259 2261 2207 2280 2310
refl 2256
law 2312
subst 2258 2255 2207 2311 2313
+ 1 2035
= 2036 2315
+ 2006 2255
refl 2317
law 2318
subst 2316 2006 2045 2125 2319
subst 2044 2256 2208 2314 2320
subst 2044 2208 2048 2253 2321
subst 2044 2048 2049 2205 2322
subst 2038 108 17 2043 2323
subst 2026 2027 122 2033 2324
mp 2021 2022 2325
intro 2326
mp 2017 330 2327
intro 2328
gen 2329
mp 111 330 2330
intro 2331
dne 2332
mp 2011 330 2333
intro 2334
gen 2335
mp 126 330 2336
intro 2337
dne 2338
intro 2339
intro 2340
gen 2341
gen 2342
gen 2343
gen 2344
mp 153 2005 2345
intro 2346
+ 218 107
+ 2348 1
= 2349 128
imp 2350 89
all 2351
imp 2352 89
+ 373 122
+ 2354 1
= 2355 2348
imp 2356 89
all 2357
imp 2358 89
+ 2348 8
= 2360 128
spec 2357 8 330
+ 2354 18
= 2363 1524
+ 2028 1
= 2363 2365
= 2363 1
+ 107 218
+ 5 2368
+ 1 2369
+ 2027 108
+ 2028 1535
= 1 2372
= 2372 1
+ 2053 1524
+ 2055 2056
= 2376 1
+ 1 2368
+ 5 2378
spec 1872 1 1873
spec 32 2368 2380
+ 218 1524
+ 5 2382
+ 373 2056
+ 17 2384
= 2385 25
= 2384 1
+ 1 2348
+ 5 2354
= 2389 8
spec 2197 107 2198
refl 2388
law 2392
subst 2390 2348 2368 2391 2393
+ 373 8
+ 5 838
= 2395 2396
+ 410 8
+ 410 1
+ 5 2399
= 2398 2400
all 2401
spec 34 218 330
spec 2402 1 2403
spec 2397 107 2404
subst 2387 2388 2378 2394 2405
refl 2383
law 2407
subst 2386 2382 2378 2406 2408
+ 2055 1
+ 17 838
= 2410 2411
+ 130 1
= 2413 1869
all 2414
spec 23 5 330
spec 2415 218 2416
spec 2412 1524 2417
subst 2377 2383 2379 2409 2418
subst 2377 2379 2370 2381 2419
+ 2053 108
+ 2055 1535
= 2422 2410
refl 2421
law 2424
subst 2423 108 1524 1540 2425
+ 1 1535
= 2372 2427
refl 2371
law 2429
subst 2428 2027 2053 2199 2430
subst 2374 2421 2375 2426 2431
subst 2374 2375 2370 2420 2432
subst 2373 2371 2370 2433 2430
+ 2368 13
+ 122 373
+ 5 17
+ 2436 2437
= 2438 1
+ 1 2053
+ 107 2440
+ 5 2055
+ 122 2442
= 2443 1
+ 107 2053
+ 1 2445
+ 122 2055
+ 5 2447
= 2448 8
+ 122 25
+ 17 123
= 2450 2451
spec 1550 5 1551
spec 2452 218 2453
refl 2446
law 2455
subst 2449 2445 2369 2454 2456
+ 122 8
+ 5 123
= 2458 2459
spec 1550 1 1551
spec 2460 2053 2461
subst 2444 2446 2370 2457 2462
+ 218 13
+ 107 2464
+ 373 2437
+ 122 2466
= 2467 123
= 2466 1
+ 1 2027
+ 5 2028
= 2471 8
refl 2470
law 2473
subst 2472 2027 2053 2199 2474
spec 2397 5 2404
subst 2469 2470 2440 2475 2476
refl 2465
law 2478
subst 2468 2464 2440 2477 2479
+ 2436 1
+ 122 838
= 2481 2482
+ 2027 1
= 2484 1547
all 2485
spec 23 107 330
spec 2486 218 2487
spec 2483 13 2488
subst 2439 2465 2441 2480 2489
subst 2439 2441 2370 2463 2490
+ 2368 8
+ 2436 18
= 2493 2481
refl 2492
law 2495
subst 2494 8 13 1831 2496
+ 1 18
= 2363 2498
refl 2360
law 2500
subst 2499 2348 2368 2391 2501
subst 2367 2492 2435 2497 2502
subst 2367 2435 2370 2491 2503
subst 2367 2370 2371 2434 2504
subst 2366 108 17 2043 2505
subst 2364 2027 122 2033 2506
mp 2361 2362 2507
intro 2508
mp 2359 330 2509
intro 2510
gen 2511
mp 111 330 2512
intro 2513
dne 2514
mp 2353 330 2515
intro 2516
gen 2517
mp 126 330 2518
intro 2519
dne 2520
intro 2521
intro 2522
gen 2523
gen 2524
gen 2525
gen 2526
mp 140 2347 2527
intro 2528
= 123 17
imp 2530 89
all 2531
imp 2532 89
= 2458 17
spec 835 8 330
+ 218 18
= 2536 1
= 2536 13
+ 218 17
= 1 2539
refl 1535
law 2541
subst 2540 1535 107 330 2542
refl 107
law 2544
subst 349 107 1535 2543 2545
+ 1 2056
+ 1535 1
+ 2539 5
= 1 2549
= 2549 1
+ 2056 1
+ 17 218
+ 2553 5
= 2554 1
+ 5 975
spec 32 122 2380
+ 17 2027
= 2558 25
= 833 978
spec 15 122 330
spec 2560 1 2561
refl 2459
law 2563
subst 2559 123 975 2562 2564
+ 2553 1
+ 17 833
= 2566 2567
spec 2415 122 2416
spec 2568 1 2569
subst 2555 2459 2556 2565 2570
subst 2555 2556 2547 2557 2571
= 2549 13
spec 2560 5 2561
refl 2548
law 2575
subst 2573 1535 2056 2574 2576
subst 2551 2552 2547 2572 2577
subst 2550 2548 2547 2578 2576
+ 122 13
+ 218 2437
= 2581 1
+ 5 2539
= 2583 8
refl 2427
law 2585
subst 2584 1535 2056 2574 2586
all 2397
spec 34 122 330
spec 2588 1 2589
spec 1549 5 2590
subst 2582 2427 2547 2587 2591
= 2536 833
refl 2458
law 2594
subst 2593 8 13 1831 2595
subst 2537 2580 2547 2592 2596
subst 2537 2547 2548 2579 2597
subst 2538 1535 107 2546 2598
subst 2537 108 17 2043 2599
mp 2534 2535 2600
intro 2601
mp 837 330 2602
intro 2603
gen 2604
mp 111 330 2605
intro 2606
dne 2607
mp 2533 330 2608
intro 2609
gen 2610
mp 111 330 2611
intro 2612
dne 2613
intro 2614
intro 2615
gen 2616
gen 2617
gen 2618
mp 121 2529 2619
intro 2620
= 1565 1
spec 101 0 330
= 1643 1
subst 2624 5 1 330 1817
mp 2622 2623 2625
intro 2626
intro 2627
gen 2628
gen 2629
mp 106 2621 2630
intro 2631
spec 95 1 330
mp 3 2633 488
intro 2634
gen 2635
mp 98 2632 2636
intro 2637
= 1563 1
spec 90 0 330
mp 2639 2640 1569
intro 2641
gen 2642
mp 93 2638 2643
intro 2644
* 69 179
* 5 179
* 17 2647
= 2646 2648
imp 84 2649
all 2650
* 59 0
* 1 0
* 5 2653
= 2652 2654
ind 84
* 69 0
= 2657 1
* 5 0
* 17 0
= 2660 70
= 1 2659
mul0 1
law 2663
refl 2653
law 2665
subst 2662 2653 0 2664 2666
refl 2659
law 2668
subst 2661 0 2653 2667 2669
= 1 2660
mul0 5
law 2672
subst 2671 2659 0 2673 2669
subst 454 2659 2654 2670 2674
mul0 59
law 2676
subst 2658 0 2654 2675 2677
mp 2655 2656 2678
* 285 6
= 2680 1
+ 82 69
* 285 5
+ 2683 285
= 2684 1
+ 83 69
* 107 69
+ 2687 285
= 2688 1
+ 59 5
* 17 2690
+ 69 17
* 107 2692
= 2693 304
* 17 6
= 1 2695
mulS 5 1
law 2697
refl 2647
law 2699
subst 2696 2647 2690 2698 2700
refl 2691
law 2702
subst 2694 2690 2647 2701 2703
= 1 2693
* 107 317
+ 2687 304
= 2706 2707
* 122 8
+ 255 351
= 2709 2710
all 2711
spec 74 17 330
spec 2712 59 2713
spec 2708 5 2714
subst 2705 2691 2686 2715 2703
subst 2689 2691 2648 2704 2716
+ 1 285
= 2684 2718
refl 2682
law 2720
subst 2719 82 83 330 2721
subst 2685 2686 2648 2717 2722
mulS 69 1
law 2724
subst 2681 2682 2648 2723 2725
intro 2726
gen 2727
mp 2651 2679 2728
gen 2729
gen 2730
mp 87 2645 2731
intro 2732
+ 107 17
* 2734 5
= 2735 1
* 1 18
* 5 2734
= 2738 1
+ 493 64
+ 2018 2062
= 2741 1
+ 70 64
+ 143 2062
+ 143 1
= 2744 2745
spec 66 1 330
spec 65 5 2747
refl 2743
law 2749
subst 2746 64 59 2748 2750
+ 1 2062
= 2741 2752
spec 65 17 2747
refl 2740
law 2755
subst 2753 493 70 2754 2756
subst 2742 2743 77 2751 2757
* 5 108
+ 2018 59
= 2759 2760
spec 74 1 330
spec 73 17 2762
spec 2761 5 2763
subst 2739 2740 77 2758 2764
* 2734 1
* 1 2734
= 2766 2767
spec 66 18 330
spec 2768 1 2769
subst 2736 2737 77 2765 2770
gen 2771
gen 2772
gen 2773
mp 81 2733 2774
intro 2775
* 17 1797
* 17 179
+ 69 2778
= 2777 2779
imp 72 2780
all 2781
* 5 1563
+ 59 2659
= 2783 2784
ind 72
* 17 1565
= 2787 1
= 69 1
+ 59 0
+ 69 0
= 2791 317
refl 2790
law 2793
subst 2792 0 2659 2674 2794
= 1 2791
add0 59
law 2797
subst 2796 2790 59 2798 2794
subst 2789 2790 2784 2795 2799
= 2787 70
refl 2783
law 2802
subst 2801 1563 1 1569 2803
subst 2788 59 2784 2800 2804
mp 2785 2786 2805
* 107 1811
= 2807 1
* 17 9
s 18
* 107 2810
= 2811 1
+ 68 17
* 107 18
+ 2814 107
= 2815 1
+ 71 17
+ 285 143
+ 2818 107
= 2819 1
+ 70 17
+ 69 2821
+ 143 107
+ 285 2823
= 2824 286
* 107 6
= 1 2826
mulS 17 1
law 2828
refl 2778
law 2830
subst 2827 2778 2821 2829 2831
refl 2822
law 2833
subst 2825 2821 2778 2832 2834
+ 2818 1
+ 285 2745
= 2836 2837
+ 555 1
+ 245 8
= 2839 2840
all 2841
spec 23 69 330
spec 2842 70 2843
spec 2838 17 2844
subst 2820 2822 2779 2835 2845
= 2815 1524
refl 2813
law 2848
subst 2847 68 71 330 2849
subst 2816 2817 2779 2846 2850
mulS 17 8
law 2852
subst 2812 2813 2779 2851 2853
= 2807 304
addS 5 1
law 2856
refl 2777
law 2858
subst 2855 1797 9 2857 2859
subst 2808 2809 2779 2854 2860
intro 2861
gen 2862
mp 2782 2806 2863
gen 2864
gen 2865
mp 75 2776 2866
intro 2867
* 179 5
= 2647 2869
imp 65 2870
all 2871
= 2653 48
ind 65
= 2659 1
= 1 491
spec 49 1 330
refl 48
law 2878
subst 2876 48 0 2877 2879
subst 2875 0 48 2880 2664
mp 2873 2874 2881
= 2695 1
= 2692 1
+ 64 5
* 6 17
= 1 2886
spec 62 1 330
spec 61 5 2888
refl 2869
law 2890
subst 2887 2869 2885 2889 2891
= 2692 42
refl 2690
law 2894
subst 2893 59 64 330 2895
subst 2884 2885 2869 2892 2896
subst 2883 2690 2869 2897 2698
intro 2898
gen 2899
mp 2872 2882 2900
gen 2901
mp 67 2868 2902
intro 2903
* 6 179
+ 2647 179
= 2905 2906
imp 61 2907
all 2908
* 179 0
+ 2653 0
= 2910 2911
ind 61
* 6 0
= 2914 1
+ 2659 0
= 1 2916
add0 2653
law 2918
refl 2911
law 2920
subst 2917 2911 2653 2919 2921
subst 454 2653 2911 2922 2667
mul0 179
law 2924
subst 2915 0 2911 2923 2925
mp 2912 2913 2926
* 154 6
= 2928 1
+ 58 6
+ 872 154
= 2931 1
+ 60 6
+ 69 5
+ 2934 154
= 2935 1
+ 60 5
s 2937
+ 2934 17
s 2939
= 2940 1
+ 2690 1
s 2942
+ 2692 5
s 2944
= 2945 1
+ 2690 179
+ 2692 6
= 2948 1799
refl 2947
law 2950
subst 2949 2690 2647 2701 2951
= 1 2948
addS 2690 1
law 2954
subst 2953 2947 2943 2955 2951
subst 2946 2947 2906 2952 2956
= 2940 179
+ 2934 1
+ 317 5
= 2959 2960
+ 479 1
+ 286 5
= 2962 2963
all 2964
spec 29 59 330
spec 2965 1 2966
spec 2961 5 2967
refl 2938
law 2969
subst 2958 2937 2942 2968 2970
subst 2941 2943 2906 2957 2971
addS 60 5
law 2973
subst 2936 2938 2906 2972 2974
= 2931 1803
refl 2930
law 2977
subst 2976 58 60 330 2978
subst 2932 2933 2906 2975 2979
mulS 6 1
law 2981
subst 2929 2930 2906 2980 2982
intro 2983
gen 2984
mp 2909 2927 2985
gen 2986
mp 63 2904 2987
intro 2988
* 51 179
= 2990 179
imp 56 2991
all 2992
* 51 0
= 2994 0
ind 56
mul0 51
law 2997
mp 2995 2996 2998
* 51 6
= 3000 1
+ 55 51
* 51 5
+ 3003 51
= 3004 1
+ 55 0
s 3006
+ 3003 0
s 3008
= 3009 1
s 55
s 3003
= 3012 179
refl 3011
law 3014
subst 3013 55 1 330 3015
= 3009 179
add0 55
law 3018
refl 3007
law 3020
subst 3017 3006 55 3019 3021
subst 3010 3011 179 3016 3022
addS 55 0
law 3024
subst 3005 3007 179 3023 3025
mulS 51 1
law 3027
subst 3001 3002 179 3026 3028
intro 3029
gen 3030
mp 2993 2999 3031
mp 57 2989 3032
intro 3033
* 5 51
= 3035 1
+ 2653 1
+ 2659 5
= 3038 1
= 3038 13
refl 3037
law 3041
subst 3040 2653 0 2664 3042
subst 3039 2 1 488 3043
mulS 1 0
law 3045
subst 3036 3037 1 3044 3046
gen 3047
mp 54 3034 3048
intro 3049
* 0 179
= 3051 0
imp 49 3052
all 3053
* 0 0
= 3055 0
ind 49
mul0 0
law 3058
mp 3056 3057 3059
* 0 6
= 3061 1
+ 48 0
+ 491 0
= 3064 1
add0 48
law 3066
subst 3065 48 0 330 3067
mulS 0 1
law 3069
subst 3062 3063 0 3068 3070
intro 3071
gen 3072
mp 3054 3060 3073
mp 50 3050 3074
intro 3075
= 108 25
= 107 17
imp 3077 3078
= 123 8
imp 3080 575
all 3081
spec 40 17 330
spec 3082 5 3083
spec 3079 1 3084
= 130 1
= 1911 1
spec 14 5 1558
subst 3087 13 8 3088 330
subst 3086 42 8 3089 1954
mp 36 3085 3090
intro 3091
gen 3092
gen 3093
gen 3094
mp 47 3076 3095
intro 3096
+ 17 179
= 3098 1797
imp 3099 37
imp 38 3100
all 3101
= 1565 1563
imp 3103 99
ind 38
subst 2624 1563 1 1569 330
subst 262 1565 1 3106 1820
intro 3107
mp 3104 3105 3108
= 1906 9
inj 25 8
law 3111
+ 107 6
= 3113 1
subst 3114 1797 9 2857 330
= 1 3113
addS 17 1
law 3117
refl 3098
law 3119
subst 3116 3098 1906 3118 3120
subst 1909 3098 9 3115 3121
mp 3110 3112 3122
mp 36 330 3123
intro 3124
intro 3125
gen 3126
mp 3102 3109 3127
gen 3128
gen 3129
mp 41 3097 3130
intro 3131
+ 107 18
= 3133 1
+ 2734 5
= 3135 1
+ 2437 1
+ 17 107
+ 3138 1
+ 17 108
= 3139 3140
spec 2415 17 2416
spec 3141 1 3142
= 3135 13
spec 1922 5 1923
refl 19
law 3146
subst 3144 18 2437 3145 3147
subst 3136 3137 31 3143 3148
= 1 3135
+ 2734 1
+ 107 25
= 3151 3152
= 2548 2458
all 3154
spec 23 17 330
spec 3155 5 3156
spec 3153 1 3157
subst 3150 19 20 3158 3147
subst 3134 19 31 3149 3159
gen 3160
gen 3161
gen 3162
mp 35 3132 3163
intro 3164
+ 17 13
+ 130 17
= 1 3167
spec 3155 1 3156
spec 2414 5 3169
refl 26
law 3171
subst 3168 26 3166 3170 3172
= 3133 108
refl 20
law 3175
subst 3174 8 13 1831 3176
subst 3134 3166 26 3173 3177
subst 3136 20 26 3178 3158
gen 3179
gen 3180
gen 3181
mp 30 3165 3182
intro 3183
+ 18 179
+ 17 1797
= 3185 3186
imp 21 3187
all 3188
+ 8 0
+ 5 1563
= 3190 3191
ind 21
+ 18 0
= 3194 1
= 18 25
= 1 1565
refl 1563
law 3198
subst 3197 1563 1 1569 3199
refl 8
law 3201
subst 3196 1 1563 3200 3202
add0 8
law 3204
subst 3195 8 3191 3203 3205
mp 3192 3193 3206
+ 2734 6
= 3208 1
s 19
s 3135
= 3211 1
s 20
s 3133
= 3214 1
+ 17 9
+ 107 2810
= 3217 108
= 1 1811
subst 3219 1797 9 2857 1879
refl 3216
law 3221
subst 3218 9 1797 3220 3222
= 1 3217
addS 17 8
law 3225
subst 3224 3216 3213 3226 3222
subst 3215 3216 3186 3223 3227
= 3211 179
refl 3210
law 3230
subst 3229 19 20 330 3231
subst 3212 3213 3186 3228 3232
addS 18 1
law 3234
subst 3209 3210 3186 3233 3235
intro 3236
gen 3237
mp 3189 3207 3238
gen 3239
gen 3240
mp 24 3184 3241
intro 3242
+ 179 5
= 1797 3244
imp 14 3245
all 3246
= 1563 2
ind 14
+ 0 5
= 1 3250
refl 2
law 3252
subst 3251 2 1 488 3253
subst 2622 1 2 3254 1569
mp 3248 3249 3255
= 2810 1
s 13
+ 6 17
= 1 3259
spec 11 1 330
spec 10 5 3261
refl 3244
law 3263
subst 3260 3244 3258 3262 3264
= 2810 179
refl 9
law 3267
subst 3266 8 13 330 3268
subst 3257 3258 3244 3265 3269
subst 1812 9 3244 3270 2857
intro 3271
gen 3272
mp 3247 3256 3273
gen 3274
mp 16 3243 3275
intro 3276
+ 6 179
s 1797
= 3278 3279
imp 10 3280
all 3281
+ 179 0
= 3283 1564
ind 10
+ 6 0
= 3286 1
subst 1750 1 1563 3200 1773
add0 179
law 3289
subst 3287 179 1564 3288 3290
mp 3284 3285 3291
+ 154 6
= 3293 1
s 7
s 1813
= 3296 1
s 9
s 2810
= 3299 179
refl 3298
law 3301
subst 3300 9 1797 3220 3302
= 3296 179
refl 3295
law 3305
subst 3304 7 9 330 3306
subst 3297 3298 3279 3303 3307
addS 6 1
law 3309
subst 3294 3295 3279 3308 3310
intro 3311
gen 3312
mp 3282 3292 3313
gen 3314
mp 12 3277 3315
intro 3316
+ 0 179
= 3318 179
imp 3 3319
all 3320
+ 0 0
= 3322 0
ind 3
add0 0
law 3325
mp 3323 3324 3326
+ 0 6
= 3328 1
s 2
s 3250
= 3331 179
refl 3330
law 3333
subst 3332 2 1 330 3334
addS 0 1
law 3336
subst 3329 3330 179 3335 3337
intro 3338
gen 3339
mp 3321 3327 3340
mp 4 3317 3341"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((n1 * n2) + n3) = n0))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n2) + n4) = n0))))) → ((((n1 = 0) → (n3 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n3) = n0))))) → (((n1 * n2) + n3) = n0))))))) :=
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
