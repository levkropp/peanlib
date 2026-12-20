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


namespace Replay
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
= 10 0
= 2 0
imp 11 12
s 10
+ 14 2
v n3
= 15 16
imp 17 6
all 18
imp 19 6
* 4 10
+ 21 2
= 22 16
imp 23 6
imp 20 24
imp 25 6
imp 26 6
all 27
imp 28 6
imp 9 29
imp 30 6
imp 13 31
imp 32 6
s 16
+ 34 2
* 4 14
= 35 36
imp 37 6
all 38
imp 39 6
imp 33 40
imp 9 41
all 42
all 43
all 44"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
= 8 5
bot
imp 61 62
all 63
imp 64 62
all 65
= 5 1
= 25 5
imp 68 62
all 69
imp 70 62
imp 67 71
all 72
all 73
v n3
+ 75 1
= 76 17
imp 77 62
all 78
imp 79 62
= 76 5
imp 81 62
all 82
imp 83 62
imp 71 84
imp 80 85
all 86
all 87
all 88
v n4
+ 90 1
= 91 75
imp 92 62
all 93
imp 94 62
+ 90 17
+ 96 1
+ 75 5
= 97 98
imp 99 62
all 100
imp 101 62
imp 71 102
imp 95 103
all 104
all 105
all 106
all 107
s 90
+ 109 1
= 110 75
imp 111 62
all 112
imp 113 62
s 96
+ 115 1
= 116 98
imp 117 62
all 118
imp 119 62
imp 71 120
imp 114 121
all 122
all 123
all 124
all 125
= 7 75
imp 127 62
all 128
imp 129 62
+ 54 1
= 131 75
imp 132 62
imp 130 133
imp 134 62
imp 135 62
all 136
+ 39 1
= 138 17
imp 139 62
all 140
imp 141 62
= 5 0
= 1 0
imp 143 144
imp 137 62
imp 142 146
imp 147 62
imp 145 148
hyp
mp 147 150 150
intro 151
intro 152
mp 149 150 153
intro 154
dne 155
mp 142 156 150
s 17
* 75 158
= 110 159
imp 160 62
all 161
imp 162 62
* 75 17
+ 5 164
s 165
+ 166 1
= 167 159
imp 168 62
all 169
imp 170 62
= 110 166
imp 172 62
all 173
imp 174 62
v n5
s 176
+ 177 1
* 90 75
+ 17 179
s 180
= 178 181
imp 182 62
all 183
imp 184 62
+ 181 1
= 186 5
imp 187 62
all 188
imp 189 62
= 178 5
imp 191 62
all 192
imp 193 62
imp 190 194
imp 185 195
* 17 6
v n6
s 198
+ 199 1
= 200 17
imp 201 62
all 202
imp 203 62
= 200 5
imp 205 62
all 206
imp 207 62
imp 71 208
imp 204 209
all 210
+ 1 54
s 212
s 75
spec 88 214 150
spec 211 213 215
spec 196 197 216
= 214 213
= 109 1
imp 219 194
spec 73 214 150
spec 220 213 221
s 1
= 109 223
= 90 1
+ 164 5
= 226 1
* 5 17
+ 1 228
= 1 165
= 165 8
* 75 1
* 1 75
= 232 233
spec 51 17 150
spec 234 5 235
refl 212
law 237
subst 231 54 228 236 238
subst 230 212 229 239 238
+ 228 1
* 17 75
+ 242 1
+ 1 242
= 243 244
spec 15 228 150
spec 245 1 246
= 226 13
refl 131
law 249
subst 248 54 228 236 250
subst 227 241 229 247 251
subst 227 229 212 240 252
= 1 226
subst 254 131 75 150 250
subst 225 131 212 253 255
refl 214
law 257
subst 224 75 212 256 258
mp 218 222 259
mp 175 217 260
+ 75 164
+ 262 1
= 263 159
imp 264 62
all 265
imp 266 62
= 167 262
imp 268 62
all 269
imp 270 62
+ 90 179
= 186 272
imp 273 62
all 274
imp 275 62
+ 272 1
= 277 5
imp 278 62
all 279
imp 280 62
imp 281 190
imp 276 282
* 176 90
+ 75 284
s 285
+ 286 1
= 287 17
imp 288 62
all 289
imp 290 62
= 287 5
imp 292 62
all 293
imp 294 62
imp 71 295
imp 291 296
all 297
+ 17 54
spec 88 213 150
spec 298 299 300
spec 283 197 301
+ 164 1
= 303 164
imp 304 62
all 305
imp 306 62
+ 158 1
= 308 90
imp 309 62
all 310
imp 311 62
+ 179 1
= 313 5
imp 314 62
all 315
imp 316 62
+ 90 5
= 186 318
imp 319 62
all 320
imp 321 62
imp 317 322
imp 312 323
+ 214 1
= 325 176
imp 326 62
all 327
imp 328 62
+ 75 17
s 330
+ 331 1
+ 176 5
= 332 333
imp 334 62
all 335
imp 336 62
imp 71 337
imp 329 338
all 339
spec 125 1 150
spec 124 17 341
spec 340 54 342
spec 324 54 343
mp 130 344 150
spec 65 54 150
mp 307 345 346
mp 271 302 347
= 299 197
= 262 1
imp 350 281
spec 73 299 150
spec 351 197 352
+ 228 17
= 1 159
= 159 1
+ 39 5
* 17 357
+ 39 17
* 75 359
= 360 1
+ 17 228
+ 1 75
= 76 363
spec 15 17 150
spec 364 228 365
* 17 39
+ 367 54
* 75 39
+ 369 164
= 370 1
= 262 76
refl 299
law 373
subst 372 54 228 236 374
+ 1 164
= 370 376
spec 41 17 150
refl 368
law 379
subst 377 367 17 378 380
subst 371 299 362 375 381
* 75 138
+ 369 232
= 383 384
* 90 8
* 90 5
* 90 1
+ 387 388
= 386 389
all 390
spec 59 17 150
spec 391 39 392
spec 385 5 393
subst 361 368 362 382 394
subst 361 362 354 366 395
= 159 232
= 158 1
+ 5 39
+ 1 17
= 25 400
spec 15 5 150
spec 401 39 402
+ 17 39
= 1 404
= 404 1
+ 5 0
s 407
+ 17 0
s 409
= 410 223
add0 5
law 412
refl 408
law 414
subst 411 407 5 413 415
addS 5 0
law 417
subst 406 408 6 416 418
refl 399
law 420
subst 405 399 6 419 421
subst 398 399 357 403 422
refl 197
law 424
subst 397 6 357 423 425
subst 356 358 354 396 426
subst 355 197 354 427 425
subst 350 362 354 366 375
subst 350 354 197 428 429
mp 349 353 430
mp 267 348 431
mp 171 261 432
intro 433
mp 132 150 150
intro 435
intro 436
mp 134 150 437
intro 438
dne 439
mp 132 434 440
intro 441
mp 130 150 150
intro 443
intro 444
mp 134 150 445
intro 446
dne 447
mp 130 442 448
intro 449
mp 135 450 150
mp 163 150 451
intro 452
gen 453
mp 137 157 454
intro 455
dne 456
intro 457
intro 458
gen 459
gen 460
gen 461
intro 462
+ 109 17
+ 464 1
= 465 98
imp 466 62
all 467
imp 468 62
= 116 464
imp 470 62
all 471
imp 472 62
+ 176 75
s 474
+ 475 1
+ 177 75
= 476 477
imp 478 62
all 479
imp 480 62
+ 477 1
= 482 5
imp 483 62
all 484
imp 485 62
= 476 5
imp 487 62
all 488
imp 489 62
imp 486 490
imp 481 491
+ 198 90
s 493
+ 494 1
= 495 17
imp 496 62
all 497
imp 498 62
= 495 5
imp 500 62
all 501
imp 502 62
imp 71 503
imp 499 504
all 505
+ 214 5
s 98
spec 88 508 150
spec 506 507 509
spec 492 25 510
= 508 507
= 115 1
imp 513 490
spec 73 508 150
spec 514 507 515
= 1 464
s 91
= 110 518
spec 11 75 150
spec 519 5 520
refl 507
law 522
subst 517 507 508 521 523
mp 512 516 524
mp 473 511 525
= 178 90
imp 527 62
all 528
imp 529 62
= 482 318
imp 531 62
all 532
imp 533 62
imp 84 534
imp 530 535
= 200 176
imp 537 62
all 538
imp 539 62
+ 199 17
+ 541 1
= 542 333
imp 543 62
all 544
imp 545 62
imp 71 546
imp 540 547
all 548
v n7
s 550
+ 551 1
= 552 75
imp 553 62
all 554
imp 555 62
+ 551 17
+ 557 1
= 558 98
imp 559 62
all 560
imp 561 62
imp 71 562
imp 556 563
all 564
all 565
spec 107 214 150
spec 566 17 567
spec 549 5 568
spec 536 1 569
mp 114 570 150
mp 71 571 150
mp 469 526 572
intro 573
intro 574
gen 575
gen 576
gen 577
gen 578
mp 126 463 579
intro 580
+ 474 1
= 582 96
imp 583 62
all 584
imp 585 62
+ 493 1
= 587 474
imp 588 62
all 589
imp 590 62
+ 474 8
= 592 96
spec 589 8 150
+ 493 18
= 595 363
= 1 176
+ 198 17
= 1 598
refl 333
law 600
subst 599 333 90 150 601
refl 90
law 603
subst 597 90 333 602 604
+ 598 1
= 595 606
= 1 75
= 1 318
refl 76
law 610
subst 609 76 17 150 611
refl 17
law 613
subst 608 17 76 612 614
= 595 1
+ 75 176
+ 5 617
+ 1 618
+ 333 76
+ 598 318
= 1 621
= 621 1
+ 5 176
+ 624 363
+ 17 198
+ 5 90
+ 626 627
= 628 1
+ 1 617
+ 5 630
+ 75 8
+ 5 76
= 632 633
all 634
spec 34 5 150
spec 635 1 636
spec 32 617 637
+ 176 363
+ 5 639
+ 198 627
+ 17 641
= 642 25
= 641 1
+ 1 474
+ 5 493
= 646 8
+ 198 1
+ 1 198
= 648 649
spec 15 176 150
spec 650 75 651
refl 645
law 653
subst 647 474 617 652 654
+ 198 8
+ 5 648
= 656 657
+ 550 8
+ 550 1
+ 5 660
= 659 661
all 662
spec 34 176 150
spec 663 1 664
spec 658 75 665
subst 644 645 630 655 666
refl 640
law 668
subst 643 639 630 667 669
+ 626 1
+ 17 648
= 671 672
+ 98 1
= 674 632
all 675
spec 23 5 150
spec 676 176 677
spec 673 363 678
subst 629 640 631 670 679
subst 629 631 619 638 680
+ 624 76
+ 626 318
= 683 671
+ 1 90
= 91 685
spec 15 75 150
spec 686 1 687
refl 682
law 689
subst 684 76 363 688 690
+ 1 318
= 621 692
spec 650 5 651
refl 620
law 695
subst 693 333 624 694 696
subst 623 682 625 691 697
subst 623 625 619 681 698
subst 622 620 619 699 696
+ 617 13
+ 90 198
+ 5 17
+ 702 703
= 704 1
+ 1 624
+ 75 706
+ 5 626
+ 90 708
= 709 1
+ 75 624
+ 1 711
+ 90 626
+ 5 713
= 714 8
+ 90 25
+ 17 91
= 716 717
+ 176 8
+ 176 1
+ 5 720
= 719 721
all 722
spec 34 75 150
spec 723 5 724
spec 718 176 725
refl 712
law 727
subst 715 711 618 726 728
+ 90 8
+ 5 91
= 730 731
spec 723 1 724
spec 732 624 733
subst 710 712 619 729 734
+ 176 13
+ 75 736
+ 198 703
+ 90 738
= 739 91
= 738 1
+ 1 333
+ 5 598
= 743 8
refl 742
law 745
subst 744 333 624 694 746
spec 658 5 665
subst 741 742 706 747 748
refl 737
law 750
subst 740 736 706 749 751
+ 702 1
+ 90 648
= 753 754
+ 333 1
= 756 719
all 757
spec 23 75 150
spec 758 176 759
spec 755 13 760
subst 705 737 707 752 761
subst 705 707 619 735 762
+ 617 8
+ 702 18
= 765 753
spec 401 1 402
refl 764
law 768
subst 766 8 13 767 769
+ 1 18
= 595 771
refl 592
law 773
subst 772 474 617 652 774
subst 616 764 701 770 775
subst 616 701 619 763 776
subst 616 619 620 700 777
subst 607 76 17 615 778
subst 596 333 90 605 779
mp 593 594 780
intro 781
mp 591 150 782
intro 783
gen 784
mp 79 150 785
intro 786
dne 787
mp 586 150 788
intro 789
gen 790
mp 94 150 791
intro 792
dne 793
intro 794
intro 795
gen 796
gen 797
gen 798
gen 799
mp 108 581 800
intro 801
= 91 17
imp 803 62
all 804
imp 805 62
= 720 75
imp 807 62
all 808
imp 809 62
= 730 17
spec 808 8 150
+ 176 18
= 813 1
= 813 13
= 1 90
+ 176 17
= 1 817
refl 318
law 819
subst 818 318 75 150 820
refl 75
law 822
subst 816 75 318 821 823
+ 1 627
+ 318 1
+ 817 5
= 1 827
= 827 1
+ 627 1
+ 17 176
+ 831 5
= 832 1
+ 5 685
spec 32 90 637
+ 17 333
= 836 25
+ 1 176
= 720 838
spec 15 90 150
spec 839 1 840
refl 731
law 842
subst 837 91 685 841 843
+ 831 1
+ 17 720
= 845 846
spec 676 90 677
spec 847 1 848
subst 833 731 834 844 849
subst 833 834 825 835 850
= 827 13
spec 839 5 840
refl 826
law 854
subst 852 318 627 853 855
subst 829 830 825 851 856
subst 828 826 825 857 855
+ 90 13
+ 176 703
= 860 1
+ 5 817
= 862 8
refl 692
law 864
subst 863 318 627 853 865
all 658
spec 34 90 150
spec 867 1 868
spec 722 5 869
subst 861 692 825 866 870
= 813 720
refl 730
law 873
subst 872 8 13 767 874
subst 814 859 825 871 875
subst 814 825 826 858 876
subst 815 318 75 824 877
subst 814 76 17 615 878
mp 811 812 879
intro 880
mp 810 150 881
intro 882
gen 883
mp 79 150 884
intro 885
dne 886
mp 806 150 887
intro 888
gen 889
mp 79 150 890
intro 891
dne 892
intro 893
intro 894
gen 895
gen 896
gen 897
mp 89 802 898
intro 899
= 407 1
spec 69 0 150
= 409 1
subst 903 5 1 150 413
mp 901 902 904
intro 905
intro 906
gen 907
gen 908
mp 74 900 909
intro 910
+ 1 0
= 912 1
spec 63 0 150
add0 1
law 915
mp 913 914 916
intro 917
gen 918
mp 66 911 919
intro 920
+ 5 223
* 17 922
* 17 223
+ 54 924
= 923 925
imp 57 926
all 927
* 5 912
* 5 0
+ 44 930
= 929 931
ind 57
* 17 407
= 934 1
= 54 1
+ 44 0
+ 54 0
= 938 131
* 17 0
= 1 940
mul0 5
law 942
refl 930
law 944
subst 941 930 0 943 945
refl 937
law 947
subst 939 0 930 946 948
= 1 938
add0 44
law 951
subst 950 937 44 952 948
subst 936 937 931 949 953
= 934 55
refl 929
law 956
subst 955 912 1 916 957
subst 935 44 931 954 958
mp 932 933 959
+ 17 6
* 75 961
= 962 1
* 17 9
s 18
* 75 965
= 966 1
+ 53 17
* 75 18
+ 969 75
= 970 1
+ 56 17
* 75 5
+ 164 973
+ 974 75
= 975 1
+ 55 17
+ 54 977
+ 973 75
+ 164 979
= 980 303
* 75 6
= 1 982
mulS 17 1
law 984
refl 924
law 986
subst 983 924 977 985 987
refl 978
law 989
subst 981 977 924 988 990
+ 974 1
+ 973 1
+ 164 993
= 992 994
+ 179 5
+ 996 1
+ 179 8
= 997 998
all 999
spec 23 54 150
spec 1000 55 1001
spec 995 17 1002
subst 976 978 925 991 1003
= 970 363
refl 968
law 1006
subst 1005 53 56 150 1007
subst 971 972 925 1004 1008
mulS 17 8
law 1010
subst 967 968 925 1009 1011
= 962 232
addS 5 1
law 1014
refl 923
law 1016
subst 1013 922 9 1015 1017
subst 963 964 925 1012 1018
intro 1019
gen 1020
mp 928 960 1021
gen 1022
gen 1023
mp 60 921 1024
intro 1025
* 5 223
* 223 5
= 1027 1028
imp 50 1029
all 1030
* 1 0
= 1032 36
ind 50
= 930 1
* 0 5
= 1 1036
spec 37 1 150
refl 36
law 1039
subst 1037 36 0 1038 1040
mul0 1
law 1042
subst 1035 0 36 1041 1043
mp 1033 1034 1044
= 197 1
+ 44 5
+ 54 17
= 1048 1
+ 49 5
* 6 17
= 1 1051
spec 47 1 150
spec 46 5 1053
refl 1028
law 1055
subst 1052 1028 1050 1054 1056
= 1048 400
refl 1047
law 1059
subst 1058 44 49 150 1060
subst 1049 1050 1028 1057 1061
mulS 5 1
law 1063
subst 1046 1047 1028 1062 1064
intro 1065
gen 1066
mp 1031 1045 1067
gen 1068
mp 52 1026 1069
intro 1070
* 6 223
+ 1027 223
= 1072 1073
imp 46 1074
all 1075
* 223 0
+ 1032 0
= 1077 1078
ind 46
* 6 0
= 1081 1
= 0 1
+ 930 0
= 1 1084
add0 1032
law 1086
refl 1078
law 1088
subst 1085 1078 1032 1087 1089
= 1 930
refl 1032
law 1092
subst 1091 1032 0 1043 1093
subst 1083 1032 1078 1090 1094
mul0 223
law 1096
subst 1082 0 1078 1095 1097
mp 1079 1080 1098
* 158 6
= 1100 1
+ 43 6
* 158 5
+ 1103 158
= 1104 1
+ 45 6
+ 54 5
+ 1107 158
= 1108 1
+ 45 5
s 1110
+ 1107 17
s 1112
= 1113 1
+ 1047 1
s 1115
+ 1048 5
s 1117
= 1118 1
+ 1047 223
+ 1048 6
+ 1 6
= 1121 1122
= 1 197
refl 1027
law 1125
subst 1124 1027 1047 1064 1126
refl 1120
law 1128
subst 1123 1047 1027 1127 1129
= 1 1121
addS 1047 1
law 1132
subst 1131 1120 1116 1133 1129
subst 1119 1120 1073 1130 1134
= 1113 223
+ 1107 1
+ 131 5
= 1137 1138
+ 226 1
+ 303 5
= 1140 1141
all 1142
spec 29 44 150
spec 1143 1 1144
spec 1139 5 1145
refl 1111
law 1147
subst 1136 1110 1115 1146 1148
subst 1114 1116 1073 1135 1149
addS 45 5
law 1151
subst 1109 1111 1073 1150 1152
+ 1 158
= 1104 1154
refl 1102
law 1156
subst 1155 43 45 150 1157
subst 1105 1106 1073 1153 1158
mulS 6 1
law 1160
subst 1101 1102 1073 1159 1161
intro 1162
gen 1163
mp 1076 1099 1164
gen 1165
mp 48 1071 1166
intro 1167
* 5 39
= 1169 1
+ 1032 1
+ 930 5
= 1172 1
spec 3 1 150
= 1172 13
refl 1171
law 1176
subst 1175 1032 0 1043 1177
subst 1173 2 1 1174 1178
mulS 1 0
law 1180
subst 1170 1171 1 1179 1181
gen 1182
mp 42 1168 1183
intro 1184
* 0 223
= 1186 0
imp 37 1187
all 1188
* 0 0
= 1190 0
ind 37
mul0 0
law 1193
mp 1191 1192 1194
* 0 6
= 1196 1
+ 36 0
+ 1036 0
= 1199 1
add0 36
law 1201
subst 1200 36 0 150 1202
mulS 0 1
law 1204
subst 1197 1198 0 1203 1205
intro 1206
gen 1207
mp 1189 1195 1208
mp 38 1185 1209
intro 1210
+ 75 18
= 1212 1
+ 330 5
= 1214 1
+ 703 1
+ 17 75
+ 1217 1
+ 17 76
= 1218 1219
spec 676 17 677
spec 1220 1 1221
= 1214 13
spec 364 5 365
refl 19
law 1225
subst 1223 18 703 1224 1226
subst 1215 1216 31 1222 1227
= 1 1214
+ 330 1
+ 75 25
= 1230 1231
= 826 730
all 1233
spec 23 17 150
spec 1234 5 1235
spec 1232 1 1236
subst 1229 19 20 1237 1226
subst 1213 19 31 1228 1238
gen 1239
gen 1240
gen 1241
mp 35 1211 1242
intro 1243
+ 17 13
+ 98 17
= 1 1246
spec 1234 1 1235
spec 675 5 1248
refl 26
law 1250
subst 1247 26 1245 1249 1251
= 1212 76
refl 20
law 1254
subst 1253 8 13 767 1255
subst 1213 1245 26 1252 1256
subst 1215 20 26 1257 1237
gen 1258
gen 1259
gen 1260
mp 30 1244 1261
intro 1262
+ 18 223
+ 17 922
= 1264 1265
imp 21 1266
all 1267
+ 8 0
+ 5 912
= 1269 1270
ind 21
+ 18 0
= 1273 1
= 18 25
= 1 407
refl 912
law 1277
subst 1276 912 1 916 1278
refl 8
law 1280
subst 1275 1 912 1279 1281
add0 8
law 1283
subst 1274 8 1270 1282 1284
mp 1271 1272 1285
+ 330 6
= 1287 1
s 19
s 1214
= 1290 1
s 20
s 1212
= 1293 1
+ 17 9
+ 75 965
= 1296 76
= 1 961
refl 922
law 1299
subst 1298 922 9 1015 1300
refl 1295
law 1302
subst 1297 9 922 1301 1303
= 1 1296
addS 17 8
law 1306
subst 1305 1295 1292 1307 1303
subst 1294 1295 1265 1304 1308
= 1290 223
refl 1289
law 1311
subst 1310 19 20 150 1312
subst 1291 1292 1265 1309 1313
addS 18 1
law 1315
subst 1288 1289 1265 1314 1316
intro 1317
gen 1318
mp 1268 1286 1319
gen 1320
gen 1321
mp 24 1263 1322
intro 1323
+ 223 5
= 922 1325
imp 14 1326
all 1327
= 912 2
ind 14
+ 0 5
= 1 1331
refl 2
law 1333
subst 1332 2 1 1174 1334
subst 901 1 2 1335 916
mp 1329 1330 1336
= 961 1
= 965 1
s 13
+ 6 17
= 1 1341
spec 11 1 150
spec 10 5 1343
refl 1325
law 1345
subst 1342 1325 1340 1344 1346
= 965 223
refl 9
law 1349
subst 1348 8 13 150 1350
subst 1339 1340 1325 1347 1351
subst 1338 9 1325 1352 1015
intro 1353
gen 1354
mp 1328 1337 1355
gen 1356
mp 16 1324 1357
intro 1358
+ 6 223
s 922
= 1360 1361
imp 10 1362
all 1363
+ 223 0
s 912
= 1365 1366
ind 10
+ 6 0
= 1369 1
= 6 223
refl 223
law 1372
subst 1371 1 912 1279 1373
add0 223
law 1375
subst 1370 223 1366 1374 1376
mp 1367 1368 1377
+ 158 6
= 1379 1
s 7
+ 158 5
s 1382
= 1383 1
s 9
s 965
= 1386 223
refl 1385
law 1388
subst 1387 9 922 1301 1389
= 1383 223
refl 1381
law 1392
subst 1391 7 9 150 1393
subst 1384 1385 1361 1390 1394
addS 6 1
law 1396
subst 1380 1381 1361 1395 1397
intro 1398
gen 1399
mp 1364 1378 1400
gen 1401
mp 12 1359 1402
intro 1403
+ 0 223
= 1405 223
imp 3 1406
all 1407
+ 0 0
= 1409 0
ind 3
add0 0
law 1412
mp 1410 1411 1413
+ 0 6
= 1415 1
s 2
s 1331
= 1418 223
refl 1417
law 1420
subst 1419 2 1 150 1421
addS 0 1
law 1423
subst 1416 1417 223 1422 1424
intro 1425
gen 1426
mp 1408 1414 1427
mp 4 1404 1428"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (n1 * (Nat.succ n2))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = (n1 * (Nat.succ n2))))))))) :=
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
