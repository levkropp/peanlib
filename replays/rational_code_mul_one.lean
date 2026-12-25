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
v n1
* 4 1
+ 3 5
v n0
s 7
* 6 8
* 8 2
* 4 10
+ 9 11
* 4 2
* 0 1
+ 13 14
* 15 8
* 0 10
+ 16 17
= 12 18
all 19
all 20
all 21"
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
* 17 0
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
+ 83 72
s 1
* 84 85
* 85 39
* 17 87
+ 86 88
* 17 39
* 70 0
+ 90 91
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
+ 98 88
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
+ 90 58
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
subst 172 90 17 173 175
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
= 235 85
add0 1
law 237
refl 233
law 239
subst 236 232 1 238 240
addS 1 0
law 242
subst 231 233 85 241 243
refl 226
law 245
subst 230 226 85 244 246
subst 225 226 146 228 247
refl 87
law 249
subst 224 85 146 248 250
subst 194 195 146 223 251
refl 88
law 253
subst 193 87 146 252 254
subst 145 147 99 192 255
refl 142
law 257
subst 144 88 99 256 258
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
+ 90 57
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
* 5 85
* 17 6
= 301 58
refl 300
law 303
subst 302 85 146 248 304
* 1 6
= 93 306
= 92 1
add0 5
law 309
+ 5 72
+ 17 91
= 312 25
mul0 17
law 314
refl 311
law 316
subst 313 72 0 315 317
+ 1 91
= 92 319
refl 84
law 321
subst 320 83 5 285 322
subst 308 311 234 318 323
subst 308 234 5 310 324
refl 86
law 326
subst 307 84 5 325 327
subst 262 300 263 305 328
subst 262 263 98 299 329
refl 89
law 331
subst 261 86 98 330 332
subst 97 142 100 259 333
subst 97 100 82 141 334
subst 96 89 82 335 332
+ 99 98
+ 104 102
= 338 1
+ 52 80
+ 79 340
+ 103 111
+ 101 113
= 342 343
* 17 181
+ 345 8
+ 345 1
+ 5 347
= 346 348
all 349
spec 34 79 122
spec 350 52 351
spec 344 80 352
+ 17 98
+ 79 354
+ 70 102
+ 103 356
= 357 113
= 356 1
+ 52 18
+ 70 17
+ 101 361
= 362 111
spec 153 5 154
refl 360
law 365
subst 363 18 80 364 366
+ 70 111
+ 101 118
= 368 369
+ 181 8
+ 181 1
+ 5 372
= 371 373
all 374
spec 34 17 122
spec 375 52 376
spec 370 5 377
subst 359 360 340 367 378
refl 355
law 380
subst 358 354 340 379 381
+ 104 1
+ 103 118
= 383 384
+ 345 5
+ 386 1
= 387 346
all 388
spec 23 79 122
spec 389 17 390
spec 385 98 391
subst 339 355 341 382 392
subst 339 341 82 353 393
* 5 87
+ 99 395
+ 104 76
= 397 383
= 76 1
= 76 58
refl 395
law 401
subst 400 87 146 252 402
subst 399 263 98 299 403
refl 396
law 405
subst 398 395 98 404 406
+ 1 76
= 77 408
* 5 0
+ 90 410
* 411 85
= 74 1
* 17 85
* 70 6
= 415 163
refl 414
law 417
subst 416 85 146 248 418
= 74 306
= 73 1
+ 17 0
add0 17
law 423
+ 17 410
+ 70 72
= 426 118
mul0 5
law 428
refl 425
law 430
subst 427 410 0 429 431
+ 1 72
= 73 433
refl 411
law 435
subst 434 90 17 173 436
subst 421 425 422 432 437
subst 421 422 17 424 438
refl 412
law 440
subst 420 411 17 439 441
subst 413 414 147 419 442
subst 413 147 99 192 443
+ 412 395
refl 445
law 446
subst 409 412 99 444 447
subst 78 396 337 407 448
subst 78 337 82 394 449
subst 78 82 89 336 450
gen 451
gen 452
gen 453
intro 454
* 361 5
= 456 1
* 1 18
* 5 361
= 459 1
+ 79 52
+ 103 101
= 462 1
+ 58 52
+ 157 101
+ 157 1
= 465 466
spec 54 1 122
spec 53 5 468
refl 464
law 470
subst 467 52 47 469 471
+ 1 101
= 462 473
spec 53 17 468
refl 461
law 476
subst 474 79 58 475 477
subst 463 464 65 472 478
* 5 118
+ 103 47
= 480 481
spec 62 1 122
spec 61 17 483
spec 482 5 484
subst 460 461 65 479 485
* 361 1
* 1 361
= 487 488
spec 54 18 122
spec 489 1 490
subst 457 458 65 486 491
gen 492
gen 493
gen 494
mp 69 455 495
intro 496
+ 5 85
* 17 498
+ 57 414
= 499 500
imp 60 501
all 502
* 5 232
+ 47 410
= 504 505
ind 60
* 17 234
= 508 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 512 513
= 1 72
refl 410
law 516
subst 515 410 0 429 517
refl 511
law 519
subst 514 0 410 518 520
= 1 512
add0 47
law 523
subst 522 511 47 524 520
subst 510 511 505 521 525
= 508 58
refl 504
law 528
subst 527 232 1 238 529
subst 509 47 505 526 530
mp 506 507 531
+ 17 6
* 70 533
= 534 1
* 17 9
s 18
* 70 537
= 538 1
+ 56 17
* 70 18
+ 541 70
= 542 1
+ 59 17
* 70 17
+ 545 157
+ 546 70
= 547 1
+ 58 17
+ 57 549
+ 157 70
+ 545 551
+ 545 1
= 552 553
= 1 415
mulS 17 1
law 556
subst 555 414 549 557 418
refl 550
law 559
subst 554 549 414 558 560
+ 546 1
+ 545 466
= 562 563
* 181 70
+ 565 5
+ 566 1
+ 565 8
= 567 568
all 569
spec 23 57 122
spec 570 58 571
spec 564 17 572
subst 548 550 500 561 573
= 542 152
refl 540
law 576
subst 575 56 59 122 577
subst 543 544 500 574 578
mulS 17 8
law 580
subst 539 540 500 579 581
= 534 163
addS 5 1
law 584
refl 499
law 586
subst 583 498 9 585 587
subst 535 536 500 582 588
intro 589
gen 590
mp 503 532 591
gen 592
gen 593
mp 63 497 594
intro 595
* 85 5
= 300 597
imp 53 598
all 599
* 1 0
= 601 36
ind 53
= 410 1
* 0 5
= 1 605
spec 37 1 122
refl 36
law 608
subst 606 36 0 607 609
mul0 1
law 611
subst 604 0 36 610 612
mp 602 603 613
= 301 1
+ 47 5
+ 57 17
= 617 1
* 6 17
= 1 619
spec 50 1 122
spec 49 5 621
refl 597
law 623
subst 620 597 98 622 624
= 617 267
refl 616
law 627
subst 626 47 52 122 628
subst 618 98 597 625 629
mulS 5 1
law 631
subst 615 616 597 630 632
intro 633
gen 634
mp 600 614 635
gen 636
mp 55 596 637
intro 638
* 6 85
+ 300 85
= 640 641
imp 49 642
all 643
* 85 0
+ 601 0
= 645 646
ind 49
* 6 0
= 649 1
= 0 1
+ 410 0
= 1 652
add0 601
law 654
refl 646
law 656
subst 653 646 601 655 657
= 1 410
refl 601
law 660
subst 659 601 0 612 661
subst 651 601 646 658 662
mul0 85
law 664
subst 650 0 646 663 665
mp 647 648 666
s 17
* 668 6
= 669 1
+ 46 6
* 668 5
+ 672 668
= 673 1
+ 48 6
+ 57 5
+ 676 668
= 677 1
+ 48 5
s 679
+ 676 17
s 681
= 682 1
+ 616 1
s 684
+ 617 5
s 686
= 687 1
+ 616 85
+ 617 6
+ 1 6
= 690 691
= 1 301
subst 693 300 616 632 304
refl 689
law 695
subst 692 616 300 694 696
= 1 690
addS 616 1
law 699
subst 698 689 685 700 696
subst 688 689 641 697 701
= 682 85
+ 676 1
+ 513 5
= 704 705
+ 545 5
+ 707 1
+ 553 5
= 708 709
all 710
spec 29 47 122
spec 711 1 712
spec 706 5 713
refl 680
law 715
subst 703 679 684 714 716
subst 683 685 641 702 717
addS 48 5
law 719
subst 678 680 641 718 720
+ 1 668
= 673 722
refl 671
law 724
subst 723 46 48 122 725
subst 674 675 641 721 726
mulS 6 1
law 728
subst 670 671 641 727 729
intro 730
gen 731
mp 644 667 732
gen 733
mp 51 639 734
intro 735
* 39 85
= 737 85
imp 44 738
all 739
* 39 0
= 741 0
ind 44
mul0 39
law 744
mp 742 743 745
* 39 6
= 747 1
+ 43 39
* 39 5
+ 750 39
= 751 1
+ 43 0
s 753
+ 750 0
s 755
= 756 1
s 43
s 750
= 759 85
refl 758
law 761
subst 760 43 1 122 762
= 756 85
add0 43
law 765
refl 754
law 767
subst 764 753 43 766 768
subst 757 758 85 763 769
addS 43 0
law 771
subst 752 754 85 770 772
mulS 39 1
law 774
subst 748 749 85 773 775
intro 776
gen 777
mp 740 746 778
mp 45 736 779
intro 780
= 83 1
+ 601 1
+ 410 5
= 784 1
spec 3 1 122
= 784 13
refl 783
law 788
subst 787 601 0 612 789
subst 785 2 1 786 790
mulS 1 0
law 792
subst 782 783 1 791 793
gen 794
mp 42 781 795
intro 796
* 0 85
= 798 0
imp 37 799
all 800
* 0 0
= 802 0
ind 37
mul0 0
law 805
mp 803 804 806
* 0 6
= 808 1
+ 36 0
+ 605 0
= 811 1
add0 36
law 813
subst 812 36 0 122 814
mulS 0 1
law 816
subst 809 810 0 815 817
intro 818
gen 819
mp 801 807 820
mp 38 797 821
intro 822
+ 70 18
= 824 1
+ 361 5
= 826 1
+ 80 1
+ 17 70
+ 829 1
+ 17 118
= 830 831
+ 70 5
+ 833 1
= 834 117
all 835
spec 23 5 122
spec 836 17 837
spec 832 1 838
= 826 13
refl 19
law 841
subst 840 18 80 364 842
subst 827 828 31 839 843
= 1 826
+ 361 1
+ 70 25
= 846 847
+ 181 5
+ 849 1
= 850 371
all 851
spec 23 17 122
spec 852 5 853
spec 848 1 854
subst 845 19 20 855 842
subst 825 19 31 844 856
gen 857
gen 858
gen 859
mp 35 823 860
intro 861
+ 17 13
+ 833 17
= 1 864
spec 852 1 853
spec 835 5 866
refl 26
law 868
subst 865 26 863 867 869
= 824 118
spec 268 1 269
refl 20
law 873
subst 871 8 13 872 874
subst 825 863 26 870 875
subst 827 20 26 876 855
gen 877
gen 878
gen 879
mp 30 862 880
intro 881
+ 18 85
+ 17 498
= 883 884
imp 21 885
all 886
+ 8 0
+ 5 232
= 888 889
ind 21
+ 18 0
= 892 1
= 18 25
= 1 234
refl 232
law 896
subst 895 232 1 238 897
refl 8
law 899
subst 894 1 232 898 900
add0 8
law 902
subst 893 8 889 901 903
mp 890 891 904
+ 361 6
= 906 1
s 19
s 826
= 909 1
s 20
s 824
= 912 1
+ 17 9
+ 70 537
= 915 118
= 1 533
refl 498
law 918
subst 917 498 9 585 919
refl 914
law 921
subst 916 9 498 920 922
= 1 915
addS 17 8
law 925
subst 924 914 911 926 922
subst 913 914 884 923 927
= 909 85
refl 908
law 930
subst 929 19 20 122 931
subst 910 911 884 928 932
addS 18 1
law 934
subst 907 908 884 933 935
intro 936
gen 937
mp 887 905 938
gen 939
gen 940
mp 24 882 941
intro 942
+ 85 5
= 498 944
imp 14 945
all 946
= 232 2
ind 14
= 234 1
+ 0 5
= 1 951
refl 2
law 953
subst 952 2 1 786 954
subst 950 1 2 955 238
mp 948 949 956
= 533 1
= 537 1
s 13
+ 6 17
= 1 961
spec 11 1 122
spec 10 5 963
refl 944
law 965
subst 962 944 960 964 966
= 537 85
refl 9
law 969
subst 968 8 13 122 970
subst 959 960 944 967 971
subst 958 9 944 972 585
intro 973
gen 974
mp 947 957 975
gen 976
mp 16 943 977
intro 978
+ 6 85
s 498
= 980 981
imp 10 982
all 983
+ 85 0
= 985 233
ind 10
+ 6 0
= 988 1
= 6 85
refl 85
law 991
subst 990 1 232 898 992
add0 85
law 994
subst 989 85 233 993 995
mp 986 987 996
+ 668 6
= 998 1
s 7
+ 668 5
s 1001
= 1002 1
s 9
s 537
= 1005 85
refl 1004
law 1007
subst 1006 9 498 920 1008
= 1002 85
refl 1000
law 1011
subst 1010 7 9 122 1012
subst 1003 1004 981 1009 1013
addS 6 1
law 1015
subst 999 1000 981 1014 1016
intro 1017
gen 1018
mp 984 997 1019
gen 1020
mp 12 979 1021
intro 1022
+ 0 85
= 1024 85
imp 3 1025
all 1026
+ 0 0
= 1028 0
ind 3
add0 0
law 1031
mp 1029 1030 1032
+ 0 6
= 1034 1
s 2
s 951
= 1037 85
refl 1036
law 1039
subst 1038 2 1 122 1040
addS 0 1
law 1042
subst 1035 1036 85 1041 1043
intro 1044
gen 1045
mp 1027 1033 1046
mp 4 1023 1047"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 * (Nat.succ 0)) + (n1 * 0)) * (Nat.succ n2)) + (n1 * ((Nat.succ n2) * (Nat.succ 0)))) = ((((n1 * (Nat.succ 0)) + (n0 * 0)) * (Nat.succ n2)) + (n0 * ((Nat.succ n2) * (Nat.succ 0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 * (Nat.succ 0)) + (n1 * 0)) * (Nat.succ n2)) + (n1 * ((Nat.succ n2) * (Nat.succ 0)))) = ((((n1 * (Nat.succ 0)) + (n0 * 0)) * (Nat.succ n2)) + (n0 * ((Nat.succ n2) * (Nat.succ 0)))))))) :=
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
