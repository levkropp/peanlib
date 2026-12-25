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
  peanis_table% "v n2
z
s 1
* 0 2
v n0
s 4
* 1 5
+ 3 6
* 7 5
v n1
* 5 2
* 9 10
+ 8 11
* 9 2
+ 13 6
* 14 5
* 0 10
+ 15 16
= 12 17
all 18
all 19
all 20"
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
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
v n3
* 70 39
* 0 6
+ 71 72
* 73 6
* 6 39
* 17 75
+ 74 76
= 77 1
* 1 17
+ 5 17
+ 79 80
+ 52 81
* 5 39
s 1
* 0 84
+ 83 85
* 86 84
* 84 39
* 17 88
+ 87 89
* 17 39
+ 91 72
* 92 6
* 70 75
+ 93 94
= 1 95
= 95 1
+ 52 5
+ 79 17
+ 98 99
* 5 17
+ 101 17
* 5 70
+ 103 70
+ 102 104
= 105 1
+ 5 99
+ 52 107
+ 17 104
+ 101 109
+ 101 1
= 110 111
+ 103 1
+ 17 113
+ 103 25
= 114 115
+ 70 8
+ 70 1
+ 5 118
= 117 119
all 120
hyp
spec 34 5 122
spec 121 79 123
spec 116 17 124
refl 108
law 126
subst 112 107 81 125 127
+ 102 1
+ 101 25
= 129 130
* 17 70
+ 132 5
+ 133 1
+ 132 8
= 134 135
all 136
spec 23 52 122
spec 137 5 138
spec 131 99 139
subst 106 108 82 128 140
+ 98 89
+ 102 94
= 143 129
= 94 1
+ 39 1
* 17 146
+ 39 5
* 70 148
= 149 1
+ 17 79
+ 1 70
= 118 152
spec 15 17 122
spec 153 79 154
+ 91 58
* 70 5
+ 71 157
= 158 1
+ 17 58
+ 70 157
= 161 118
* 70 1
* 1 70
= 163 164
spec 54 17 122
spec 165 1 166
refl 160
law 168
subst 162 58 79 167 169
+ 1 157
= 158 171
spec 41 17 122
refl 156
law 174
subst 172 91 17 173 175
subst 159 160 151 170 176
* 70 146
+ 71 163
= 178 179
v n4
* 181 8
* 181 5
* 181 1
+ 183 184
= 182 185
all 186
spec 62 17 122
spec 187 39 188
spec 180 1 189
subst 150 156 151 177 190
subst 150 151 99 155 191
= 94 163
= 75 1
* 146 39
* 148 39
= 196 1
* 39 39
+ 198 40
+ 198 83
= 200 1
+ 39 40
+ 39 83
= 203 146
spec 41 1 122
refl 202
law 206
subst 204 40 1 205 207
+ 1 83
= 200 209
spec 44 39 122
refl 199
law 212
subst 210 198 39 211 213
subst 201 202 146 208 214
* 148 1
+ 43 47
= 216 217
all 218
spec 68 39 122
spec 219 1 220
spec 218 39 221
subst 197 199 146 215 222
= 75 40
= 6 1
+ 1 39
spec 15 1 122
spec 14 39 227
+ 5 39
= 1 229
= 229 1
+ 1 0
s 232
+ 5 0
s 234
= 235 84
add0 1
law 237
refl 233
law 239
subst 236 232 1 238 240
addS 1 0
law 242
subst 231 233 84 241 243
refl 226
law 245
subst 230 226 84 244 246
subst 225 226 146 228 247
refl 88
law 249
subst 224 84 146 248 250
subst 194 195 146 223 251
refl 89
law 253
subst 193 88 146 252 254
subst 145 147 99 192 255
refl 142
law 257
subst 144 89 99 256 258
+ 1 94
= 95 260
= 93 1
* 5 146
* 17 148
= 264 1
+ 5 52
+ 1 17
= 25 267
spec 15 5 122
spec 268 52 269
+ 83 47
+ 91 57
= 272 1
+ 5 47
+ 17 57
= 275 25
= 58 79
spec 54 5 122
spec 277 1 278
refl 274
law 280
subst 276 47 52 279 281
+ 1 57
= 272 283
spec 41 5 122
refl 271
law 286
subst 284 83 5 285 287
subst 273 274 266 282 288
= 147 156
* 70 8
+ 157 163
= 291 292
all 293
spec 62 5 122
spec 294 39 295
spec 290 1 296
subst 265 271 266 289 297
subst 265 266 98 270 298
* 5 84
* 17 6
= 301 58
refl 300
law 303
subst 302 84 146 248 304
* 1 6
= 93 306
= 92 1
add0 5
law 309
+ 5 85
+ 17 72
= 312 25
= 72 1
* 0 146
spec 37 146 122
= 72 36
refl 85
law 318
subst 317 84 146 248 319
subst 314 315 0 316 320
refl 311
law 322
subst 313 85 0 321 323
+ 1 72
= 92 325
refl 86
law 327
subst 326 83 5 285 328
subst 308 311 234 324 329
subst 308 234 5 310 330
refl 87
law 332
subst 307 86 5 331 333
subst 262 300 263 305 334
subst 262 263 98 299 335
refl 90
law 337
subst 261 87 98 336 338
subst 97 142 100 259 339
subst 97 100 82 141 340
subst 96 90 82 341 338
+ 99 98
+ 104 102
= 344 1
+ 52 80
+ 79 346
+ 103 111
+ 101 113
= 348 349
* 17 181
+ 351 8
+ 351 1
+ 5 353
= 352 354
all 355
spec 34 79 122
spec 356 52 357
spec 350 80 358
+ 17 98
+ 79 360
+ 70 102
+ 103 362
= 363 113
= 362 1
+ 52 18
+ 70 17
+ 101 367
= 368 111
spec 153 5 154
refl 366
law 371
subst 369 18 80 370 372
+ 70 111
+ 101 118
= 374 375
+ 181 8
+ 181 1
+ 5 378
= 377 379
all 380
spec 34 17 122
spec 381 52 382
spec 376 5 383
subst 365 366 346 373 384
refl 361
law 386
subst 364 360 346 385 387
+ 104 1
+ 103 118
= 389 390
+ 351 5
+ 392 1
= 393 352
all 394
spec 23 79 122
spec 395 17 396
spec 391 98 397
subst 345 361 347 388 398
subst 345 347 82 359 399
* 5 88
+ 99 401
+ 104 76
= 403 389
= 76 1
= 76 58
refl 401
law 407
subst 406 88 146 252 408
subst 405 263 98 299 409
refl 402
law 411
subst 404 401 98 410 412
+ 1 76
= 77 414
+ 91 85
* 416 84
= 74 1
* 17 84
* 70 6
= 420 163
refl 419
law 422
subst 421 84 146 248 423
= 74 306
= 73 1
+ 17 0
add0 17
law 428
+ 17 85
+ 70 72
= 431 118
refl 430
law 433
subst 432 85 0 321 434
= 73 325
refl 416
law 437
subst 436 91 17 173 438
subst 426 430 427 435 439
subst 426 427 17 429 440
refl 417
law 442
subst 425 416 17 441 443
subst 418 419 147 424 444
subst 418 147 99 192 445
+ 417 401
refl 447
law 448
subst 415 417 99 446 449
subst 78 402 343 413 450
subst 78 343 82 400 451
subst 78 82 90 342 452
gen 453
gen 454
gen 455
intro 456
* 367 5
= 458 1
* 1 18
* 5 367
= 461 1
+ 79 52
+ 103 101
= 464 1
+ 58 52
+ 157 101
+ 157 1
= 467 468
spec 54 1 122
spec 53 5 470
refl 466
law 472
subst 469 52 47 471 473
+ 1 101
= 464 475
spec 53 17 470
refl 463
law 478
subst 476 79 58 477 479
subst 465 466 65 474 480
* 5 118
+ 103 47
= 482 483
spec 62 1 122
spec 61 17 485
spec 484 5 486
subst 462 463 65 481 487
* 367 1
* 1 367
= 489 490
spec 54 18 122
spec 491 1 492
subst 459 460 65 488 493
gen 494
gen 495
gen 496
mp 69 457 497
intro 498
+ 5 84
* 17 500
+ 57 419
= 501 502
imp 60 503
all 504
* 5 232
* 5 0
+ 47 507
= 506 508
ind 60
* 17 234
= 511 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 515 516
* 17 0
= 1 518
mul0 5
law 520
refl 507
law 522
subst 519 507 0 521 523
refl 514
law 525
subst 517 0 507 524 526
= 1 515
add0 47
law 529
subst 528 514 47 530 526
subst 513 514 508 527 531
= 511 58
refl 506
law 534
subst 533 232 1 238 535
subst 512 47 508 532 536
mp 509 510 537
+ 17 6
* 70 539
= 540 1
* 17 9
s 18
* 70 543
= 544 1
+ 56 17
* 70 18
+ 547 70
= 548 1
+ 59 17
* 70 17
+ 551 157
+ 552 70
= 553 1
+ 58 17
+ 57 555
+ 157 70
+ 551 557
+ 551 1
= 558 559
= 1 420
mulS 17 1
law 562
subst 561 419 555 563 423
refl 556
law 565
subst 560 555 419 564 566
+ 552 1
+ 551 468
= 568 569
* 181 70
+ 571 5
+ 572 1
+ 571 8
= 573 574
all 575
spec 23 57 122
spec 576 58 577
spec 570 17 578
subst 554 556 502 567 579
= 548 152
refl 546
law 582
subst 581 56 59 122 583
subst 549 550 502 580 584
mulS 17 8
law 586
subst 545 546 502 585 587
= 540 163
addS 5 1
law 590
refl 501
law 592
subst 589 500 9 591 593
subst 541 542 502 588 594
intro 595
gen 596
mp 505 538 597
gen 598
gen 599
mp 63 499 600
intro 601
* 84 5
= 300 603
imp 53 604
all 605
* 1 0
= 607 36
ind 53
= 507 1
* 0 5
= 1 611
spec 37 1 122
refl 36
law 614
subst 612 36 0 613 615
mul0 1
law 617
subst 610 0 36 616 618
mp 608 609 619
= 301 1
+ 47 5
+ 57 17
= 623 1
* 6 17
= 1 625
spec 50 1 122
spec 49 5 627
refl 603
law 629
subst 626 603 98 628 630
= 623 267
refl 622
law 633
subst 632 47 52 122 634
subst 624 98 603 631 635
mulS 5 1
law 637
subst 621 622 603 636 638
intro 639
gen 640
mp 606 620 641
gen 642
mp 55 602 643
intro 644
* 6 84
+ 300 84
= 646 647
imp 49 648
all 649
* 84 0
+ 607 0
= 651 652
ind 49
* 6 0
= 655 1
= 0 1
+ 507 0
= 1 658
add0 607
law 660
refl 652
law 662
subst 659 652 607 661 663
= 1 507
refl 607
law 666
subst 665 607 0 618 667
subst 657 607 652 664 668
mul0 84
law 670
subst 656 0 652 669 671
mp 653 654 672
s 17
* 674 6
= 675 1
+ 46 6
* 674 5
+ 678 674
= 679 1
+ 48 6
+ 57 5
+ 682 674
= 683 1
+ 48 5
s 685
+ 682 17
s 687
= 688 1
+ 622 1
s 690
+ 623 5
s 692
= 693 1
+ 622 84
+ 623 6
+ 1 6
= 696 697
= 1 301
subst 699 300 622 638 304
refl 695
law 701
subst 698 622 300 700 702
= 1 696
addS 622 1
law 705
subst 704 695 691 706 702
subst 694 695 647 703 707
= 688 84
+ 682 1
+ 516 5
= 710 711
+ 551 5
+ 713 1
+ 559 5
= 714 715
all 716
spec 29 47 122
spec 717 1 718
spec 712 5 719
refl 686
law 721
subst 709 685 690 720 722
subst 689 691 647 708 723
addS 48 5
law 725
subst 684 686 647 724 726
+ 1 674
= 679 728
refl 677
law 730
subst 729 46 48 122 731
subst 680 681 647 727 732
mulS 6 1
law 734
subst 676 677 647 733 735
intro 736
gen 737
mp 650 673 738
gen 739
mp 51 645 740
intro 741
* 39 84
= 743 84
imp 44 744
all 745
* 39 0
= 747 0
ind 44
mul0 39
law 750
mp 748 749 751
* 39 6
= 753 1
+ 43 39
* 39 5
+ 756 39
= 757 1
+ 43 0
s 759
+ 756 0
s 761
= 762 1
s 43
s 756
= 765 84
refl 764
law 767
subst 766 43 1 122 768
= 762 84
add0 43
law 771
refl 760
law 773
subst 770 759 43 772 774
subst 763 764 84 769 775
addS 43 0
law 777
subst 758 760 84 776 778
mulS 39 1
law 780
subst 754 755 84 779 781
intro 782
gen 783
mp 746 752 784
mp 45 742 785
intro 786
= 83 1
+ 607 1
+ 507 5
= 790 1
spec 3 1 122
= 790 13
refl 789
law 794
subst 793 607 0 618 795
subst 791 2 1 792 796
mulS 1 0
law 798
subst 788 789 1 797 799
gen 800
mp 42 787 801
intro 802
= 85 0
imp 37 804
all 805
* 0 0
= 807 0
ind 37
mul0 0
law 810
mp 808 809 811
+ 36 0
+ 611 0
= 814 1
add0 36
law 816
subst 815 36 0 122 817
mulS 0 1
law 819
subst 314 813 0 818 820
intro 821
gen 822
mp 806 812 823
mp 38 803 824
intro 825
+ 70 18
= 827 1
+ 367 5
= 829 1
+ 80 1
+ 17 70
+ 832 1
+ 17 118
= 833 834
+ 70 5
+ 836 1
= 837 117
all 838
spec 23 5 122
spec 839 17 840
spec 835 1 841
= 829 13
refl 19
law 844
subst 843 18 80 370 845
subst 830 831 31 842 846
= 1 829
+ 367 1
+ 70 25
= 849 850
+ 181 5
+ 852 1
= 853 377
all 854
spec 23 17 122
spec 855 5 856
spec 851 1 857
subst 848 19 20 858 845
subst 828 19 31 847 859
gen 860
gen 861
gen 862
mp 35 826 863
intro 864
+ 17 13
+ 836 17
= 1 867
spec 855 1 856
spec 838 5 869
refl 26
law 871
subst 868 26 866 870 872
= 827 118
spec 268 1 269
refl 20
law 876
subst 874 8 13 875 877
subst 828 866 26 873 878
subst 830 20 26 879 858
gen 880
gen 881
gen 882
mp 30 865 883
intro 884
+ 18 84
+ 17 500
= 886 887
imp 21 888
all 889
+ 8 0
+ 5 232
= 891 892
ind 21
+ 18 0
= 895 1
= 18 25
= 1 234
refl 232
law 899
subst 898 232 1 238 900
refl 8
law 902
subst 897 1 232 901 903
add0 8
law 905
subst 896 8 892 904 906
mp 893 894 907
+ 367 6
= 909 1
s 19
s 829
= 912 1
s 20
s 827
= 915 1
+ 17 9
+ 70 543
= 918 118
= 1 539
refl 500
law 921
subst 920 500 9 591 922
refl 917
law 924
subst 919 9 500 923 925
= 1 918
addS 17 8
law 928
subst 927 917 914 929 925
subst 916 917 887 926 930
= 912 84
refl 911
law 933
subst 932 19 20 122 934
subst 913 914 887 931 935
addS 18 1
law 937
subst 910 911 887 936 938
intro 939
gen 940
mp 890 908 941
gen 942
gen 943
mp 24 885 944
intro 945
+ 84 5
= 500 947
imp 14 948
all 949
= 232 2
ind 14
= 234 1
+ 0 5
= 1 954
refl 2
law 956
subst 955 2 1 792 957
subst 953 1 2 958 238
mp 951 952 959
= 539 1
= 543 1
s 13
+ 6 17
= 1 964
spec 11 1 122
spec 10 5 966
refl 947
law 968
subst 965 947 963 967 969
= 543 84
refl 9
law 972
subst 971 8 13 122 973
subst 962 963 947 970 974
subst 961 9 947 975 591
intro 976
gen 977
mp 950 960 978
gen 979
mp 16 946 980
intro 981
+ 6 84
s 500
= 983 984
imp 10 985
all 986
+ 84 0
= 988 233
ind 10
+ 6 0
= 991 1
= 6 84
refl 84
law 994
subst 993 1 232 901 995
add0 84
law 997
subst 992 84 233 996 998
mp 989 990 999
+ 674 6
= 1001 1
s 7
+ 674 5
s 1004
= 1005 1
s 9
s 543
= 1008 84
refl 1007
law 1010
subst 1009 9 500 923 1011
= 1005 84
refl 1003
law 1014
subst 1013 7 9 122 1015
subst 1006 1007 984 1012 1016
addS 6 1
law 1018
subst 1002 1003 984 1017 1019
intro 1020
gen 1021
mp 987 1000 1022
gen 1023
mp 12 982 1024
intro 1025
+ 0 84
= 1027 84
imp 3 1028
all 1029
+ 0 0
= 1031 0
ind 3
add0 0
law 1034
mp 1032 1033 1035
+ 0 6
= 1037 1
s 2
s 954
= 1040 84
refl 1039
law 1042
subst 1041 2 1 122 1043
addS 0 1
law 1045
subst 1038 1039 84 1044 1046
intro 1047
gen 1048
mp 1030 1036 1049
mp 4 1026 1050"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 * (Nat.succ 0)) + (0 * (Nat.succ n2))) * (Nat.succ n2)) + (n1 * ((Nat.succ n2) * (Nat.succ 0)))) = ((((n1 * (Nat.succ 0)) + (0 * (Nat.succ n2))) * (Nat.succ n2)) + (n0 * ((Nat.succ n2) * (Nat.succ 0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 * (Nat.succ 0)) + (0 * (Nat.succ n2))) * (Nat.succ n2)) + (n1 * ((Nat.succ n2) * (Nat.succ 0)))) = ((((n1 * (Nat.succ 0)) + (0 * (Nat.succ n2))) * (Nat.succ n2)) + (n0 * ((Nat.succ n2) * (Nat.succ 0)))))))) :=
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
