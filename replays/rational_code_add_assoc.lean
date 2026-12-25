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
  peanis_table% "v n8
v n3
s 1
* 0 2
v n5
v n6
s 5
* 4 6
+ 3 7
v n0
s 9
* 8 10
v n2
* 6 2
* 12 13
+ 11 14
* 2 10
* 6 16
* 15 17
v n7
* 19 16
v n4
* 21 10
v n1
* 23 2
+ 22 24
* 25 6
+ 20 26
* 13 10
* 27 28
+ 18 29
* 19 2
* 21 6
+ 31 32
* 33 10
* 23 13
+ 34 35
* 36 17
* 0 16
* 4 10
* 12 2
+ 39 40
* 41 6
+ 38 42
* 43 28
+ 37 44
= 30 45
all 46
all 47
all 48
all 49
all 50
all 51
all 52
all 53
all 54"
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
* 0 1
= 31 0
all 32
* 6 1
* 5 1
+ 35 1
= 34 36
all 37
all 38
* 1 5
= 35 40
all 41
all 42
* 17 8
* 17 5
* 17 1
+ 45 46
= 44 47
all 48
all 49
all 50
* 18 1
+ 46 35
= 52 53
all 54
all 55
all 56
* 45 1
* 17 35
= 58 59
all 60
all 61
all 62
v n5
* 64 5
v n4
* 66 17
+ 65 67
* 68 1
v n3
* 70 45
+ 69 71
* 64 35
* 66 1
* 70 5
+ 74 75
* 76 17
+ 73 77
= 72 78
all 79
all 80
all 81
all 82
all 83
all 84
v n7
s 86
s 66
* 88 6
* 87 89
* 1 90
v n8
* 92 89
* 64 6
* 17 88
+ 94 95
* 96 87
+ 93 97
* 87 88
* 99 6
* 98 100
+ 91 101
* 92 88
* 64 87
+ 103 104
* 105 6
* 17 99
+ 106 107
* 108 90
v n9
* 110 89
v n6
* 112 6
* 70 88
+ 113 114
* 115 87
+ 111 116
* 117 100
+ 109 118
= 102 119
s 70
s 1
* 121 122
* 92 123
* 64 122
* 17 121
+ 125 126
s 112
* 127 128
+ 124 129
* 92 121
* 64 128
+ 131 132
* 133 122
* 128 121
* 17 135
+ 134 136
* 110 88
* 112 87
+ 138 139
* 140 6
* 70 99
+ 141 142
= 1 143
* 140 1
+ 145 142
* 88 1
* 110 147
* 112 1
+ 149 114
* 150 87
+ 148 151
= 146 152
v n10
* 154 5
s 92
* 86 156
+ 155 157
* 158 1
* 156 5
* 66 160
+ 159 161
* 154 35
* 86 1
* 66 5
+ 164 165
* 166 156
+ 163 167
= 162 168
all 169
v n11
* 171 5
* 92 17
+ 172 173
* 174 1
* 64 45
+ 175 176
* 171 35
* 92 1
+ 179 65
* 180 17
+ 178 181
= 177 182
all 183
all 184
v n12
* 186 5
* 110 17
+ 187 188
* 189 1
+ 190 71
* 186 35
* 110 1
+ 193 75
* 194 17
+ 192 195
= 191 196
all 197
all 198
all 199
v n13
* 201 5
+ 202 67
* 203 1
+ 204 71
* 201 35
+ 206 77
= 205 207
all 208
all 209
all 210
all 211
hyp
spec 84 92 213
spec 212 64 214
spec 200 17 215
spec 185 128 216
spec 170 121 217
spec 153 122 218
refl 137
law 220
subst 144 137 130 219 221
* 117 90
+ 223 101
+ 91 118
= 224 225
* 86 123
* 66 122
* 5 121
+ 228 229
* 230 128
+ 227 231
* 86 121
* 66 128
+ 233 234
* 235 122
* 5 135
+ 236 237
= 1 108
* 105 1
+ 240 107
* 92 147
* 64 1
+ 243 95
* 244 87
+ 242 245
= 241 246
* 110 5
* 112 156
+ 248 249
* 250 1
* 70 160
+ 251 252
* 110 35
+ 149 75
* 255 156
+ 254 256
= 253 257
all 258
* 86 17
+ 155 260
* 261 1
* 66 45
+ 262 263
* 166 17
+ 163 265
= 264 266
all 267
all 268
+ 175 71
+ 179 75
* 271 17
+ 178 272
= 270 273
all 274
all 275
all 276
+ 187 67
* 278 1
+ 279 71
+ 192 77
= 280 281
all 282
all 283
all 284
all 285
spec 84 86 213
spec 286 66 287
spec 277 5 288
spec 269 128 289
spec 259 121 290
spec 247 122 291
refl 238
law 293
subst 239 238 232 292 294
* 98 1
+ 223 296
* 98 90
* 117 1
+ 298 299
= 297 300
* 128 123
* 135 122
= 1 100
* 99 1
* 87 147
= 305 306
* 160 1
* 156 35
= 308 309
all 310
spec 62 128 213
spec 311 121 312
spec 307 122 313
refl 303
law 315
subst 304 303 302 314 316
+ 223 1
+ 1 223
= 318 319
* 232 302
* 130 302
spec 15 322 213
spec 320 321 323
subst 301 302 303 317 324
subst 226 232 238 295 325
subst 120 130 137 222 326
gen 327
gen 328
gen 329
gen 330
gen 331
gen 332
gen 333
gen 334
gen 335
intro 336
* 112 17
* 64 70
+ 338 339
* 340 5
* 70 17
* 66 342
+ 341 343
= 344 1
* 5 64
* 1 346
* 17 66
* 1 348
* 17 70
* 5 350
+ 349 351
+ 347 352
* 112 45
* 68 70
+ 354 355
= 1 356
= 356 1
+ 347 77
* 17 112
* 5 360
+ 361 355
+ 361 1
= 362 363
= 355 1
* 1 66
* 5 70
+ 366 367
* 368 17
+ 346 348
* 370 70
= 371 1
* 366 17
* 367 17
+ 373 374
* 346 70
* 348 70
+ 376 377
= 378 1
+ 349 374
* 70 64
* 5 381
+ 382 377
+ 382 1
= 383 384
= 377 1
* 5 342
* 66 70
* 17 388
= 389 46
= 74 366
spec 42 70 213
spec 391 17 392
refl 387
law 394
subst 390 342 350 393 395
* 348 1
* 17 74
= 397 398
* 75 1
* 70 35
= 400 401
all 402
spec 62 5 213
spec 403 70 404
spec 399 17 405
subst 386 387 351 396 406
refl 380
law 408
subst 385 374 351 407 409
+ 1 377
= 378 411
= 376 1
* 1 67
* 5 339
= 415 35
* 1 64
= 243 417
spec 42 66 213
spec 418 17 419
refl 414
law 421
subst 416 67 348 420 422
* 346 1
* 5 243
= 424 425
spec 62 1 213
spec 61 66 427
spec 426 17 428
subst 413 414 349 423 429
refl 375
law 431
subst 412 373 349 430 432
subst 379 380 352 410 433
* 370 1
+ 424 397
= 435 436
+ 360 5
* 438 1
* 360 1
+ 440 35
= 439 441
all 442
spec 56 366 213
spec 443 367 444
spec 437 17 445
subst 372 375 352 434 446
* 1 70
= 355 448
= 68 1
+ 366 75
+ 346 67
+ 346 1
= 452 453
spec 391 5 392
refl 451
law 456
subst 454 75 367 455 457
+ 1 67
= 68 459
spec 418 1 419
refl 76
law 462
subst 460 74 366 461 463
subst 450 451 368 458 464
refl 77
law 466
subst 449 76 368 465 467
subst 365 369 352 447 468
refl 359
law 470
subst 364 77 352 469 471
+ 1 355
= 356 473
= 354 1
* 64 40
* 5 17
* 112 477
= 478 1
* 1 65
* 5 338
= 481 35
* 1 112
= 149 483
spec 42 64 213
spec 484 5 485
refl 480
law 487
subst 482 65 346 486 488
* 417 5
* 5 112
* 491 1
* 5 149
= 492 493
spec 61 64 427
spec 494 5 495
* 243 5
* 112 5
* 498 17
* 1 17
= 499 500
spec 484 1 485
refl 497
law 503
subst 501 243 417 502 504
= 1 499
* 498 1
* 112 35
= 507 508
* 86 5
* 510 1
* 86 35
= 511 512
all 513
spec 62 64 213
spec 514 1 515
spec 509 5 516
subst 506 497 476 517 504
subst 479 497 490 505 518
subst 479 490 480 496 519
subst 479 480 347 489 520
= 354 149
= 46 500
spec 42 5 213
spec 523 1 524
refl 73
law 526
subst 522 35 40 525 527
subst 475 476 347 521 528
refl 78
law 530
subst 474 73 347 529 531
subst 358 359 353 472 532
subst 357 78 353 533 531
+ 347 349
+ 535 351
+ 361 382
+ 537 1
+ 361 384
= 538 539
* 70 86
* 17 541
+ 542 5
+ 543 1
+ 542 8
= 544 545
all 546
spec 23 347 213
spec 547 349 548
spec 540 351 549
+ 535 71
+ 537 343
= 552 538
= 343 1
* 70 477
* 66 350
= 556 1
* 75 17
* 67 70
= 559 448
refl 558
law 561
subst 560 75 367 455 562
= 1 559
* 67 1
* 66 46
= 565 566
* 65 1
= 568 73
all 569
spec 62 70 213
spec 570 5 571
spec 567 17 572
subst 564 558 555 573 562
subst 557 558 374 563 574
subst 557 374 387 406 575
subst 557 387 351 396 576
= 343 74
* 70 1
= 579 448
spec 42 17 213
spec 580 5 581
refl 71
law 583
subst 578 45 477 582 584
subst 554 555 351 577 585
refl 551
law 587
subst 553 71 351 586 588
+ 1 343
= 344 590
= 341 1
+ 360 381
* 593 5
= 594 1
* 360 5
* 381 5
+ 596 597
= 598 1
+ 347 397
+ 361 597
= 601 363
= 597 1
* 17 366
* 70 346
= 605 1
* 500 66
* 367 1
* 5 579
= 608 609
spec 61 17 427
spec 610 66 611
* 46 66
* 75 64
= 614 417
spec 580 1 581
refl 613
law 617
subst 615 46 500 616 618
= 1 614
* 165 1
* 66 35
= 621 622
all 623
spec 62 17 213
spec 624 1 625
spec 402 66 626
subst 620 613 604 627 618
subst 606 613 607 619 628
subst 606 607 349 612 629
* 70 65
= 631 579
refl 398
law 633
subst 632 74 366 461 634
* 381 1
* 70 243
= 636 637
spec 624 66 625
spec 638 1 639
subst 603 398 604 635 640
subst 603 604 349 630 641
refl 600
law 643
subst 602 397 349 642 644
+ 1 597
= 598 646
= 596 1
* 5 417
* 17 491
= 650 1
* 40 64
* 477 1
* 5 46
= 653 654
spec 61 5 427
spec 655 64 656
* 35 64
* 45 112
= 659 483
refl 658
law 661
subst 660 35 40 525 662
= 1 659
spec 403 1 404
spec 60 64 665
subst 664 658 649 666 662
subst 651 658 652 663 667
subst 651 652 347 657 668
* 17 498
= 670 46
refl 425
law 672
subst 671 243 417 502 673
* 17 149
= 440 675
spec 403 64 404
spec 676 1 677
subst 648 425 649 674 678
subst 648 649 347 669 679
refl 436
law 681
subst 647 424 347 680 682
subst 599 600 535 645 683
* 593 1
+ 440 636
= 685 686
+ 541 5
* 688 1
* 541 1
+ 690 35
= 689 691
all 692
spec 56 346 213
spec 693 348 694
spec 687 1 695
subst 595 436 535 684 696
= 341 40
= 340 1
+ 360 339
+ 360 1
= 700 701
refl 452
law 703
subst 702 67 348 420 704
+ 1 339
= 340 706
refl 68
law 708
subst 707 65 346 486 709
subst 699 452 370 705 710
refl 69
law 712
subst 698 68 370 711 713
subst 592 435 535 697 714
refl 72
law 716
subst 591 69 535 715 717
subst 345 551 536 589 718
subst 345 536 353 550 719
subst 345 353 78 534 720
gen 721
gen 722
gen 723
gen 724
gen 725
gen 726
mp 85 337 727
intro 728
* 45 122
* 5 122
* 17 731
= 730 732
imp 60 733
all 734
* 35 0
* 1 0
* 5 737
= 736 738
ind 60
* 45 0
= 741 1
= 0 1
* 5 0
* 17 0
= 745 46
= 1 744
mul0 1
law 748
refl 737
law 750
subst 747 737 0 749 751
refl 744
law 753
subst 746 0 737 752 754
= 1 745
mul0 5
law 757
subst 756 744 0 758 754
subst 743 744 738 755 759
mul0 35
law 761
subst 742 0 738 760 762
mp 739 740 763
* 342 6
= 765 1
+ 58 45
* 342 5
+ 768 342
= 769 1
+ 59 45
+ 71 342
= 772 1
+ 35 5
* 17 774
+ 45 17
* 70 776
= 777 579
* 17 6
= 1 779
mulS 5 1
law 781
refl 731
law 783
subst 780 731 774 782 784
refl 775
law 786
subst 778 774 731 785 787
= 1 777
+ 45 1
* 70 790
+ 71 579
= 791 792
* 66 8
+ 165 74
= 794 795
all 796
spec 50 17 213
spec 797 35 798
spec 793 5 799
subst 789 775 771 800 787
subst 773 775 732 788 801
+ 1 342
= 769 803
refl 767
law 805
subst 804 58 59 213 806
subst 770 771 732 802 807
mulS 45 1
law 809
subst 766 767 732 808 810
intro 811
gen 812
mp 735 764 813
gen 814
gen 815
mp 63 729 816
intro 817
+ 70 17
* 819 5
= 820 1
* 1 18
* 5 819
= 823 1
+ 500 40
+ 367 477
= 826 1
+ 46 40
+ 75 477
+ 75 1
= 829 830
spec 42 1 213
spec 41 5 832
refl 828
law 834
subst 831 40 35 833 835
+ 1 477
= 826 837
spec 41 17 832
refl 825
law 840
subst 838 500 46 839 841
subst 827 828 53 836 842
+ 70 1
* 5 844
+ 367 35
= 845 846
spec 50 1 213
spec 49 17 848
spec 847 5 849
subst 824 825 53 843 850
* 819 1
* 1 819
= 852 853
spec 42 18 213
spec 854 1 855
subst 821 822 53 851 856
gen 857
gen 858
gen 859
mp 57 818 860
intro 861
+ 5 122
* 17 863
* 17 122
+ 45 865
= 864 866
imp 48 867
all 868
+ 1 0
* 5 870
+ 35 744
= 871 872
ind 48
+ 5 0
* 17 875
= 876 1
= 45 1
+ 35 0
+ 45 0
= 880 790
refl 879
law 882
subst 881 0 744 759 883
= 1 880
add0 35
law 886
subst 885 879 35 887 883
subst 878 879 872 884 888
= 876 46
add0 1
law 891
refl 871
law 893
subst 890 870 1 892 894
subst 877 35 872 889 895
mp 873 874 896
+ 17 6
* 70 898
= 899 1
* 17 9
s 18
* 70 902
= 903 1
+ 44 17
* 70 18
+ 906 70
= 907 1
+ 47 17
+ 342 75
+ 910 70
= 911 1
+ 46 17
+ 45 913
+ 75 70
+ 342 915
+ 342 1
= 916 917
* 70 6
= 1 919
mulS 17 1
law 921
refl 865
law 923
subst 920 865 913 922 924
refl 914
law 926
subst 918 913 865 925 927
+ 910 1
+ 342 830
= 929 930
+ 388 5
+ 932 1
+ 388 8
= 933 934
all 935
spec 23 45 213
spec 936 46 937
spec 931 17 938
subst 912 914 866 928 939
+ 1 70
= 907 941
refl 905
law 943
subst 942 44 47 213 944
subst 908 909 866 940 945
mulS 17 8
law 947
subst 904 905 866 946 948
= 899 579
addS 5 1
law 951
refl 864
law 953
subst 950 863 9 952 954
subst 900 901 866 949 955
intro 956
gen 957
mp 869 897 958
gen 959
gen 960
mp 51 862 961
intro 962
* 122 5
= 731 964
imp 41 965
all 966
= 737 31
ind 41
= 744 1
* 0 5
= 1 971
spec 32 1 213
refl 31
law 974
subst 972 31 0 973 975
subst 970 0 31 976 749
mp 968 969 977
= 779 1
= 776 1
+ 40 5
* 6 17
= 1 982
spec 38 1 213
spec 37 5 984
refl 964
law 986
subst 983 964 981 985 987
+ 1 17
= 776 989
refl 774
law 991
subst 990 35 40 213 992
subst 980 981 964 988 993
subst 979 774 964 994 782
intro 995
gen 996
mp 967 978 997
gen 998
mp 43 963 999
intro 1000
* 6 122
+ 731 122
= 1002 1003
imp 37 1004
all 1005
* 122 0
+ 737 0
= 1007 1008
ind 37
* 6 0
= 1011 1
+ 744 0
= 1 1013
add0 737
law 1015
refl 1008
law 1017
subst 1014 1008 737 1016 1018
subst 743 737 1008 1019 752
mul0 122
law 1021
subst 1012 0 1008 1020 1022
mp 1009 1010 1023
s 17
* 1025 6
= 1026 1
+ 34 6
* 1025 5
+ 1029 1025
= 1030 1
+ 36 6
+ 45 5
+ 1033 1025
= 1034 1
+ 36 5
s 1036
+ 1033 17
s 1038
= 1039 1
+ 774 1
s 1041
+ 776 5
s 1043
= 1044 1
+ 774 122
+ 776 6
+ 1 6
= 1047 1048
refl 1046
law 1050
subst 1049 774 731 785 1051
= 1 1047
addS 774 1
law 1054
subst 1053 1046 1042 1055 1051
subst 1045 1046 1003 1052 1056
= 1039 122
+ 1033 1
+ 790 5
= 1059 1060
+ 342 5
+ 1062 1
+ 917 5
= 1063 1064
all 1065
spec 29 35 213
spec 1066 1 1067
spec 1061 5 1068
refl 1037
law 1070
subst 1058 1036 1041 1069 1071
subst 1040 1042 1003 1057 1072
addS 36 5
law 1074
subst 1035 1037 1003 1073 1075
+ 1 1025
= 1030 1077
refl 1028
law 1079
subst 1078 34 36 213 1080
subst 1031 1032 1003 1076 1081
mulS 6 1
law 1083
subst 1027 1028 1003 1082 1084
intro 1085
gen 1086
mp 1006 1024 1087
gen 1088
mp 39 1001 1089
intro 1090
* 0 122
= 1092 0
imp 32 1093
all 1094
* 0 0
= 1096 0
ind 32
mul0 0
law 1099
mp 1097 1098 1100
* 0 6
= 1102 1
+ 31 0
+ 971 0
= 1105 1
add0 31
law 1107
subst 1106 31 0 213 1108
mulS 0 1
law 1110
subst 1103 1104 0 1109 1111
intro 1112
gen 1113
mp 1095 1101 1114
mp 33 1091 1115
intro 1116
+ 819 5
= 1118 1
+ 70 18
= 1120 1
+ 17 13
+ 70 5
+ 1123 17
= 1 1124
+ 1123 1
+ 70 8
= 1126 1127
+ 66 5
+ 1129 1
+ 66 8
= 1130 1131
all 1132
spec 23 17 213
spec 1133 1 1134
spec 1128 5 1135
refl 26
law 1137
subst 1125 26 1122 1136 1138
= 1120 844
= 25 989
spec 15 5 213
spec 1141 1 1142
refl 20
law 1144
subst 1140 8 13 1143 1145
subst 1121 1122 26 1139 1146
+ 819 1
+ 70 25
= 1148 1149
spec 1133 5 1134
spec 1150 1 1151
subst 1119 20 26 1147 1152
gen 1153
gen 1154
gen 1155
mp 30 1117 1156
intro 1157
+ 18 122
+ 17 863
= 1159 1160
imp 21 1161
all 1162
+ 8 0
+ 5 870
= 1164 1165
ind 21
+ 18 0
= 1168 1
= 18 25
= 1 875
refl 870
law 1172
subst 1171 870 1 892 1173
refl 8
law 1175
subst 1170 1 870 1174 1176
add0 8
law 1178
subst 1169 8 1165 1177 1179
mp 1166 1167 1180
+ 819 6
= 1182 1
s 19
s 1118
= 1185 1
s 20
s 1120
= 1188 1
+ 17 9
+ 70 902
= 1191 844
= 1 898
refl 863
law 1194
subst 1193 863 9 952 1195
refl 1190
law 1197
subst 1192 9 863 1196 1198
= 1 1191
addS 17 8
law 1201
subst 1200 1190 1187 1202 1198
subst 1189 1190 1160 1199 1203
= 1185 122
refl 1184
law 1206
subst 1205 19 20 213 1207
subst 1186 1187 1160 1204 1208
addS 18 1
law 1210
subst 1183 1184 1160 1209 1211
intro 1212
gen 1213
mp 1163 1181 1214
gen 1215
gen 1216
mp 24 1158 1217
intro 1218
+ 122 5
= 863 1220
imp 14 1221
all 1222
= 870 2
ind 14
= 875 1
+ 0 5
= 1 1227
spec 3 1 213
refl 2
law 1230
subst 1228 2 1 1229 1231
subst 1226 1 2 1232 892
mp 1224 1225 1233
= 898 1
= 902 1
s 13
+ 6 17
= 1 1238
spec 11 1 213
spec 10 5 1240
refl 1220
law 1242
subst 1239 1220 1237 1241 1243
= 902 122
refl 9
law 1246
subst 1245 8 13 213 1247
subst 1236 1237 1220 1244 1248
subst 1235 9 1220 1249 952
intro 1250
gen 1251
mp 1223 1234 1252
gen 1253
mp 16 1219 1254
intro 1255
+ 6 122
s 863
= 1257 1258
imp 10 1259
all 1260
+ 122 0
s 870
= 1262 1263
ind 10
+ 6 0
= 1266 1
= 6 122
refl 122
law 1269
subst 1268 1 870 1174 1270
add0 122
law 1272
subst 1267 122 1263 1271 1273
mp 1264 1265 1274
+ 1025 6
= 1276 1
s 7
+ 1025 5
s 1279
= 1280 1
s 9
s 902
= 1283 122
refl 1282
law 1285
subst 1284 9 863 1196 1286
= 1280 122
refl 1278
law 1289
subst 1288 7 9 213 1290
subst 1281 1282 1258 1287 1291
addS 6 1
law 1293
subst 1277 1278 1258 1292 1294
intro 1295
gen 1296
mp 1261 1275 1297
gen 1298
mp 12 1256 1299
intro 1300
+ 0 122
= 1302 122
imp 3 1303
all 1304
+ 0 0
= 1306 0
ind 3
add0 0
law 1309
mp 1307 1308 1310
+ 0 6
= 1312 1
s 2
s 1227
= 1315 122
refl 1314
law 1317
subst 1316 2 1 213 1318
addS 0 1
law 1320
subst 1313 1314 122 1319 1321
intro 1322
gen 1323
mp 1305 1311 1324
mp 4 1301 1325"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((((n0 * (Nat.succ n5)) + (n3 * (Nat.succ n2))) * (Nat.succ n8)) + (n6 * ((Nat.succ n2) * (Nat.succ n5)))) * ((Nat.succ n2) * ((Nat.succ n5) * (Nat.succ n8)))) + (((n1 * ((Nat.succ n5) * (Nat.succ n8))) + (((n4 * (Nat.succ n8)) + (n7 * (Nat.succ n5))) * (Nat.succ n2))) * (((Nat.succ n2) * (Nat.succ n5)) * (Nat.succ n8)))) = ((((((n1 * (Nat.succ n5)) + (n4 * (Nat.succ n2))) * (Nat.succ n8)) + (n7 * ((Nat.succ n2) * (Nat.succ n5)))) * ((Nat.succ n2) * ((Nat.succ n5) * (Nat.succ n8)))) + (((n0 * ((Nat.succ n5) * (Nat.succ n8))) + (((n3 * (Nat.succ n8)) + (n6 * (Nat.succ n5))) * (Nat.succ n2))) * (((Nat.succ n2) * (Nat.succ n5)) * (Nat.succ n8)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((((n0 * (Nat.succ n5)) + (n3 * (Nat.succ n2))) * (Nat.succ n8)) + (n6 * ((Nat.succ n2) * (Nat.succ n5)))) * ((Nat.succ n2) * ((Nat.succ n5) * (Nat.succ n8)))) + (((n1 * ((Nat.succ n5) * (Nat.succ n8))) + (((n4 * (Nat.succ n8)) + (n7 * (Nat.succ n5))) * (Nat.succ n2))) * (((Nat.succ n2) * (Nat.succ n5)) * (Nat.succ n8)))) = ((((((n1 * (Nat.succ n5)) + (n4 * (Nat.succ n2))) * (Nat.succ n8)) + (n7 * ((Nat.succ n2) * (Nat.succ n5)))) * ((Nat.succ n2) * ((Nat.succ n5) * (Nat.succ n8)))) + (((n0 * ((Nat.succ n5) * (Nat.succ n8))) + (((n3 * (Nat.succ n8)) + (n6 * (Nat.succ n5))) * (Nat.succ n2))) * (((Nat.succ n2) * (Nat.succ n5)) * (Nat.succ n8)))))))))))))) :=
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
