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
v n0
v n2
= 3 4
imp 2 5
s 1
+ 7 3
= 8 4
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 3
= 15 4
imp 16 10
all 17
imp 18 10
* 4 3
+ 20 0
v n3
= 21 22
imp 23 10
all 24
imp 25 10
imp 26 10
imp 19 27
imp 28 10
imp 13 29
imp 30 10
imp 6 31
imp 32 10
= 3 1
= 20 22
imp 35 10
all 36
imp 37 10
imp 34 38
imp 38 34
imp 40 10
imp 39 41
imp 42 10
imp 33 43
all 44
all 45
all 46"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
= 8 0
imp 212 80
all 213
imp 214 80
imp 215 187
all 216
* 108 1
= 218 17
imp 219 80
all 220
imp 221 80
= 218 18
imp 223 80
all 224
imp 225 80
= 218 5
imp 227 80
all 228
imp 229 80
imp 226 230
imp 222 231
all 232
all 233
all 234
imp 226 222
imp 230 236
all 237
all 238
all 239
+ 17 144
+ 0 218
= 241 242
imp 243 80
all 244
imp 245 80
imp 246 80
all 247
imp 248 80
= 67 5
imp 250 80
all 251
imp 252 80
imp 249 253
all 254
all 255
* 123 5
+ 108 257
* 123 1
+ 17 259
= 258 260
imp 261 80
all 262
imp 263 80
imp 264 80
all 265
imp 266 80
+ 17 257
+ 108 259
= 268 269
imp 270 80
all 271
imp 272 80
imp 273 80
all 274
imp 275 80
imp 267 276
all 277
all 278
all 279
+ 51 1
= 281 5
imp 282 80
all 283
imp 284 80
imp 285 193
all 286
= 281 6
imp 288 80
all 289
imp 290 80
all 291
s 108
= 7 293
imp 294 80
all 295
imp 296 80
* 293 1
+ 298 5
= 299 17
imp 300 80
all 301
imp 302 80
imp 303 80
imp 297 304
imp 305 80
imp 306 80
all 307
imp 308 80
all 309
all 310
= 7 108
imp 312 80
all 313
imp 314 80
+ 66 1
= 316 108
imp 317 80
imp 315 318
imp 319 80
imp 320 80
all 321
imp 322 80
imp 323 80
all 324
imp 325 80
imp 285 326
all 327
all 328
= 17 0
= 5 0
imp 330 331
= 281 108
imp 333 80
all 334
imp 335 80
= 7 123
imp 337 80
all 338
imp 339 80
* 108 17
+ 341 1
= 342 123
imp 343 80
imp 340 344
imp 345 80
imp 346 80
all 347
imp 348 80
imp 336 349
imp 350 80
imp 332 351
imp 352 80
imp 320 353
all 354
all 355
all 356
all 357
imp 331 187
= 281 17
imp 360 80
all 361
imp 362 80
imp 363 323
imp 364 80
imp 359 365
imp 366 80
imp 367 80
all 368
imp 369 80
all 370
all 371
= 7 17
imp 373 80
all 374
imp 375 80
imp 196 376
all 377
all 378
s 123
+ 380 1
v n5
s 382
= 381 383
imp 384 80
all 385
imp 386 80
* 380 5
+ 388 108
= 389 382
* 380 1
+ 391 17
= 392 382
imp 393 200
imp 390 394
imp 387 395
all 396
all 397
all 398
all 399
all 400
all 401
+ 293 1
= 403 382
imp 404 80
all 405
imp 406 80
* 123 108
+ 408 17
= 409 382
imp 410 80
imp 407 411
imp 412 80
= 7 382
imp 414 80
all 415
imp 416 80
+ 257 1
= 418 382
imp 419 80
imp 417 420
imp 421 80
= 108 5
= 17 1
imp 424 80
imp 423 425
imp 426 80
imp 422 427
imp 413 428
all 429
all 430
all 431
all 432
all 433
all 434
= 1 108
imp 330 436
+ 218 5
= 438 123
imp 439 80
all 440
imp 441 80
imp 442 80
imp 315 443
imp 444 80
imp 336 445
imp 446 80
imp 437 447
imp 448 80
imp 449 320
imp 353 450
imp 336 451
all 452
all 453
all 454
all 455
imp 449 317
imp 353 457
all 458
all 459
all 460
all 461
= 1 17
imp 331 463
+ 67 5
= 465 108
imp 466 80
all 467
imp 468 80
imp 469 80
imp 376 470
imp 471 80
imp 363 472
imp 473 80
imp 464 474
imp 475 80
+ 123 218
= 241 477
imp 478 80
all 479
imp 480 80
imp 481 80
all 482
imp 483 80
imp 476 484
all 485
all 486
all 487
imp 320 449
all 489
all 490
all 491
all 492
imp 476 80
all 494
imp 495 80
all 496
all 497
= 25 66
imp 499 80
all 500
imp 501 80
imp 285 502
all 503
all 504
imp 188 104
imp 253 506
all 507
all 508
+ 17 123
* 382 5
+ 510 511
+ 17 108
* 382 1
+ 513 514
= 512 515
imp 516 80
all 517
imp 518 80
imp 519 80
all 520
imp 521 80
+ 123 511
+ 108 514
= 523 524
imp 525 80
all 526
imp 527 80
imp 528 80
all 529
imp 530 80
imp 522 531
all 532
all 533
all 534
all 535
imp 531 522
all 537
all 538
all 539
all 540
imp 253 249
all 542
all 543
+ 108 17
+ 545 259
= 258 546
imp 547 80
all 548
imp 549 80
imp 550 80
all 551
imp 552 80
imp 553 230
imp 230 553
imp 555 80
imp 554 556
imp 557 80
all 558
all 559
all 560
+ 513 1
= 562 5
imp 563 80
all 564
imp 565 80
imp 182 566
imp 267 567
all 568
all 569
all 570
+ 5 108
= 165 572
imp 573 80
all 574
imp 575 80
imp 576 104
imp 267 577
all 578
all 579
all 580
= 165 108
imp 582 80
all 583
imp 584 80
imp 315 100
imp 585 586
imp 267 587
all 588
all 589
all 590
+ 108 511
+ 17 514
= 592 593
imp 594 80
all 595
imp 596 80
imp 597 80
all 598
imp 599 80
= 523 593
imp 601 80
all 602
imp 603 80
imp 604 80
all 605
imp 606 80
imp 600 607
imp 531 608
all 609
all 610
all 611
all 612
+ 17 218
= 241 614
imp 615 80
all 616
imp 617 80
imp 618 80
all 619
imp 620 80
all 621
all 622
* 0 5
+ 108 624
+ 17 48
= 625 626
imp 627 80
all 628
imp 629 80
imp 630 80
all 631
imp 632 80
imp 633 100
imp 100 633
imp 635 80
imp 634 636
imp 637 80
all 638
all 639
= 123 0
= 5 108
imp 641 642
= 281 382
imp 644 80
all 645
imp 646 80
= 165 382
imp 648 80
all 649
imp 650 80
+ 514 17
= 652 123
imp 653 80
all 654
imp 655 80
imp 656 80
imp 651 657
imp 658 80
imp 647 659
imp 660 80
imp 643 661
imp 662 80
imp 641 463
+ 514 5
= 665 108
imp 666 80
all 667
imp 668 80
imp 669 80
imp 417 670
imp 671 80
imp 647 672
imp 673 80
imp 664 674
imp 675 80
v n6
* 677 5
+ 382 678
* 677 1
+ 123 680
= 679 681
imp 682 80
all 683
imp 684 80
imp 685 80
all 686
imp 687 80
imp 688 100
imp 100 688
imp 690 80
imp 689 691
imp 692 80
imp 676 693
imp 663 694
all 695
all 696
all 697
all 698
all 699
imp 330 642
+ 218 17
= 702 123
imp 703 80
all 704
imp 705 80
imp 706 80
imp 585 707
imp 708 80
imp 336 709
imp 710 80
imp 701 711
imp 712 80
imp 449 100
imp 713 714
all 715
all 716
all 717
all 718
= 465 0
imp 720 80
all 721
imp 722 80
imp 723 80
imp 376 724
imp 725 80
imp 363 726
imp 727 80
imp 359 728
imp 729 80
imp 730 187
all 731
all 732
= 67 108
imp 734 80
all 735
imp 736 80
imp 737 187
imp 187 737
hyp
+ 123 144
= 741 242
imp 742 80
all 743
imp 744 80
imp 745 80
all 746
imp 747 80
+ 0 259
= 268 749
imp 750 80
all 751
imp 752 80
imp 753 80
all 754
imp 755 80
imp 756 230
spec 255 5 740
spec 757 17 758
+ 382 257
= 760 260
imp 761 80
all 762
imp 763 80
imp 764 80
all 765
imp 766 80
+ 17 511
= 768 524
imp 769 80
all 770
imp 771 80
imp 772 80
all 773
imp 774 80
imp 600 775
all 776
spec 279 5 740
spec 777 1 778
spec 277 17 779
+ 382 259
= 268 781
imp 782 80
all 783
imp 784 80
imp 785 80
all 786
imp 787 80
imp 449 788
= 1 123
imp 331 790
= 465 382
imp 792 80
all 793
imp 794 80
imp 795 80
imp 376 796
imp 797 80
imp 363 798
imp 799 80
imp 791 800
imp 801 80
+ 677 218
= 241 803
imp 804 80
all 805
imp 806 80
imp 807 80
all 808
imp 809 80
imp 802 810
all 811
spec 487 17 740
spec 812 5 813
spec 789 1 814
mp 476 815 740
mp 484 780 816
subst 767 1 0 740 817
mp 748 759 818
intro 819
mp 739 740 820
imp 330 187
= 438 0
imp 823 80
all 824
imp 825 80
imp 826 80
imp 315 827
imp 828 80
imp 336 829
imp 830 80
imp 822 831
imp 832 80
imp 833 80
all 834
imp 730 80
all 836
imp 837 80
spec 497 0 740
spec 838 5 839
= 108 0
imp 841 187
= 281 123
imp 843 80
all 844
imp 845 80
+ 259 5
= 847 0
imp 848 80
all 849
imp 850 80
imp 851 80
imp 340 852
imp 853 80
imp 846 854
imp 855 80
imp 842 856
imp 857 80
imp 858 187
spec 732 17 740
spec 859 1 860
mp 833 861 740
= 760 749
imp 863 80
all 864
imp 865 80
imp 866 80
all 867
imp 868 80
imp 869 100
imp 100 869
imp 871 80
imp 870 872
= 17 123
imp 841 874
= 403 123
imp 876 80
all 877
imp 878 80
+ 259 108
= 880 382
imp 881 80
all 882
imp 883 80
imp 884 80
imp 879 885
imp 886 80
imp 846 887
imp 888 80
imp 875 889
imp 890 80
+ 677 511
+ 0 514
= 892 893
imp 894 80
all 895
imp 896 80
imp 897 80
all 898
imp 899 80
imp 900 424
imp 424 900
imp 902 80
imp 901 903
imp 904 80
imp 858 905
imp 891 906
= 5 382
imp 641 908
= 652 677
imp 910 80
all 911
imp 912 80
imp 913 80
imp 651 914
imp 915 80
imp 647 916
imp 917 80
imp 909 918
imp 919 80
imp 641 187
= 665 0
imp 922 80
all 923
imp 924 80
imp 925 80
imp 417 926
imp 927 80
imp 647 928
imp 929 80
imp 921 930
imp 931 80
v n7
+ 933 678
+ 0 680
= 934 935
imp 936 80
all 937
imp 938 80
imp 939 80
all 940
imp 941 80
imp 942 100
imp 100 942
imp 944 80
imp 943 945
imp 946 80
imp 932 947
imp 920 948
all 949
= 382 0
= 5 677
imp 951 952
= 281 677
imp 954 80
all 955
imp 956 80
= 165 677
imp 958 80
all 959
imp 960 80
+ 680 17
= 962 933
imp 963 80
all 964
imp 965 80
imp 966 80
imp 961 967
imp 968 80
imp 957 969
imp 970 80
imp 953 971
imp 972 80
imp 951 463
= 7 677
imp 975 80
all 976
imp 977 80
+ 680 5
= 979 108
imp 980 80
all 981
imp 982 80
imp 983 80
imp 978 984
imp 985 80
imp 957 986
imp 987 80
imp 974 988
imp 989 80
v n8
* 933 5
+ 991 992
* 933 1
+ 123 994
= 993 995
imp 996 80
all 997
imp 998 80
imp 999 80
all 1000
imp 1001 80
imp 1002 100
imp 100 1002
imp 1004 80
imp 1003 1005
imp 1006 80
imp 990 1007
imp 973 1008
all 1009
all 1010
= 677 0
imp 1012 642
= 281 933
imp 1014 80
all 1015
imp 1016 80
= 165 933
imp 1018 80
all 1019
imp 1020 80
+ 994 17
= 1022 123
imp 1023 80
all 1024
imp 1025 80
imp 1026 80
imp 1021 1027
imp 1028 80
imp 1017 1029
imp 1030 80
imp 1013 1031
imp 1032 80
imp 1012 463
= 7 933
imp 1035 80
all 1036
imp 1037 80
+ 994 5
= 1039 108
imp 1040 80
all 1041
imp 1042 80
imp 1043 80
imp 1038 1044
imp 1045 80
imp 1017 1046
imp 1047 80
imp 1034 1048
imp 1049 80
* 991 5
+ 382 1051
* 991 1
+ 123 1053
= 1052 1054
imp 1055 80
all 1056
imp 1057 80
imp 1058 80
all 1059
imp 1060 80
imp 1061 100
imp 100 1061
imp 1063 80
imp 1062 1064
imp 1065 80
imp 1050 1066
imp 1033 1067
all 1068
all 1069
all 1070
spec 699 17 740
spec 1071 108 1072
spec 1011 0 1073
spec 950 5 1074
spec 907 1 1075
mp 713 1076 740
mp 833 1077 740
mp 870 740 740
intro 1079
intro 1080
mp 873 1078 1081
intro 1082
dne 1083
= 218 123
imp 1085 80
all 1086
imp 1087 80
= 259 5
imp 1089 80
all 1090
imp 1091 80
= 768 893
imp 1093 80
all 1094
imp 1095 80
imp 1096 80
all 1097
imp 1098 80
imp 1092 1099
spec 543 17 740
spec 1100 108 1101
mp 1088 1102 740
mp 869 1084 1103
subst 424 1 0 862 1104
mp 331 740 1105
intro 1106
gen 1107
mp 835 840 1108
intro 1109
dne 1110
intro 1111
mp 738 821 1112
intro 1113
intro 1114
gen 1115
gen 1116
gen 1117
intro 1118
= 0 0
imp 331 1120
+ 67 0
= 1122 0
imp 1123 80
all 1124
imp 1125 80
imp 1126 80
imp 363 1127
imp 1128 80
imp 363 1129
imp 1130 80
imp 1121 1131
imp 1132 80
= 702 0
imp 1134 80
all 1135
imp 1136 80
imp 1137 80
imp 585 1138
imp 1139 80
imp 336 1140
imp 1141 80
imp 332 1142
imp 1143 80
imp 833 100
imp 1144 1145
imp 841 331
= 165 123
imp 1148 80
all 1149
imp 1150 80
+ 259 17
= 1152 0
imp 1153 80
all 1154
imp 1155 80
imp 1156 80
imp 1151 1157
imp 1158 80
imp 846 1159
imp 1160 80
imp 1147 1161
imp 1162 80
imp 858 100
imp 1163 1164
all 1165
all 1146
all 1167
spec 718 0 740
spec 1168 5 1169
spec 1166 1 1170
spec 1146 0 1171
mp 730 1172 740
refl 0
law 1174
intro 1175
mp 1121 740 1176
mp 363 740 740
* 5 0
+ 1179 0
= 1180 0
spec 1124 0 740
* 17 0
+ 1183 0
= 1184 1
+ 0 0
add0 0
law 1187
+ 1 0
= 1184 1189
mul0 5
law 1191
refl 1180
law 1193
subst 1190 1179 0 1192 1194
subst 1185 1186 0 1188 1195
mp 1181 1182 1196
intro 1197
mp 1126 1178 1198
intro 1199
intro 1200
mp 1130 1177 1201
intro 1202
mp 1133 1173 1203
intro 1204
gen 1205
gen 1206
mp 733 1119 1207
intro 1208
imp 330 80
imp 879 704
imp 1211 80
= 1152 382
imp 1213 80
all 1214
imp 1215 80
imp 1216 80
imp 1151 1217
imp 1218 80
= 108 17
imp 407 1214
imp 1221 80
imp 1220 80
imp 100 1223
= 381 382
imp 1225 80
all 1226
imp 1227 80
+ 257 108
= 1229 382
imp 1230 80
imp 1228 1231
imp 1232 80
+ 383 1
= 1234 677
imp 1235 80
all 1236
imp 1237 80
* 382 17
+ 1239 123
= 1240 677
imp 1241 80
imp 1238 1242
imp 1243 80
+ 511 1
= 1245 677
imp 1246 80
imp 978 1247
imp 1248 80
= 123 1
imp 1250 80
imp 37 1251
imp 1252 80
imp 1249 1253
imp 1244 1254
s 677
+ 1256 1
= 1257 933
imp 1258 80
all 1259
imp 1260 80
* 677 108
+ 1262 382
= 1263 933
imp 1264 80
imp 1261 1265
imp 1266 80
+ 678 1
= 1268 933
imp 1269 80
imp 1038 1270
imp 1271 80
= 382 1
imp 1273 80
imp 423 1274
imp 1275 80
imp 1272 1276
imp 1267 1277
all 1278
= 403 991
imp 1280 80
all 1281
imp 1282 80
* 933 123
+ 1284 17
= 1285 991
imp 1286 80
imp 1283 1287
imp 1288 80
= 7 991
imp 1290 80
all 1291
imp 1292 80
+ 992 1
= 1294 991
imp 1295 80
imp 1293 1296
imp 1297 80
= 123 5
imp 1299 425
imp 1300 80
imp 1298 1301
imp 1289 1302
all 1303
all 1304
v n9
= 403 1306
imp 1307 80
all 1308
imp 1309 80
* 991 108
+ 1311 17
= 1312 1306
imp 1313 80
imp 1310 1314
imp 1315 80
= 7 1306
imp 1317 80
all 1318
imp 1319 80
+ 1051 1
= 1321 1306
imp 1322 80
imp 1320 1323
imp 1324 80
imp 1325 427
imp 1316 1326
all 1327
all 1328
all 1329
v n10
= 409 1331
imp 1332 80
imp 407 1333
imp 1334 80
= 418 1331
imp 1336 80
imp 417 1337
imp 1338 80
imp 1339 427
imp 1335 1340
all 1341
all 1342
all 1343
all 1344
spec 434 382 740
spec 1345 123 1346
spec 1330 5 1347
spec 1305 108 1348
spec 1279 1 1349
spec 1255 17 1350
mp 1233 1351 740
mp 1222 1352 740
mp 1220 740 740
intro 1354
intro 1355
mp 1224 1353 1356
intro 1357
dne 1358
intro 1359
mp 407 740 740
mp 1213 1361 740
intro 1362
mp 1222 1360 1363
mp 1220 740 1364
intro 1365
gen 1366
mp 1215 740 1367
intro 1368
dne 1369
intro 1370
mp 1216 740 740
intro 1372
intro 1373
mp 1218 740 1374
intro 1375
dne 1376
mp 1216 1371 1377
intro 1378
mp 1151 740 740
intro 1380
intro 1381
mp 1218 740 1382
intro 1383
dne 1384
mp 1151 1379 1385
intro 1386
= 5 123
imp 841 1388
imp 846 1219
imp 1390 80
imp 1389 1391
mp 1390 740 740
intro 1393
intro 1394
mp 1392 740 1395
intro 1396
dne 1397
= 0 108
imp 1399 80
= 2 123
imp 1401 80
all 1402
imp 1403 80
= 0 1
imp 1405 80
imp 1406 285
imp 93 1407
spec 206 0 740
spec 1408 108 1409
spec 93 108 740
mp 1404 1410 1411
subst 187 0 108 740 1175
mp 841 740 1413
intro 1414
mp 1400 1412 1415
mp 846 1398 1416
mp 1219 1387 1417
intro 1418
mp 879 740 740
mp 703 1420 740
intro 1421
mp 1212 1419 1422
mp 37 740 1423
intro 1424
gen 1425
mp 705 740 1426
intro 1427
dne 1428
intro 1429
mp 706 740 740
intro 1431
intro 1432
mp 708 740 1433
intro 1434
dne 1435
mp 706 1430 1436
intro 1437
mp 585 740 740
intro 1439
intro 1440
mp 708 740 1441
intro 1442
dne 1443
mp 585 1438 1444
intro 1445
mp 710 740 740
intro 1447
intro 1448
mp 712 740 1449
intro 1450
dne 1451
= 0 17
imp 1453 80
= 2 108
imp 1455 80
all 1456
imp 1457 80
spec 1408 17 1409
spec 93 17 740
mp 1458 1459 1460
subst 187 0 17 740 1175
mp 330 740 1462
intro 1463
mp 1454 1461 1464
mp 336 1452 1465
mp 709 1446 1466
mp 100 740 1467
intro 1468
= 1 5
mp 437 740 740
intro 1471
intro 1472
mp 448 740 1473
intro 1474
dne 1475
mp 330 1476 740
refl 1
law 1478
subst 1470 1 108 1477 1479
mp 701 740 740
intro 1481
intro 1482
mp 712 740 1483
intro 1484
dne 1485
mp 330 1486 740
subst 424 108 1 1480 1487
mp 100 740 1488
intro 1489
mp 1210 1469 1490
intro 1491
dne 1492
intro 1493
intro 1494
gen 1495
gen 1496
gen 1497
gen 1498
mp 719 1209 1499
intro 1500
imp 641 80
+ 108 678
+ 17 680
= 1503 1504
imp 1505 80
all 1506
imp 1507 80
imp 1508 80
all 1509
imp 1510 80
+ 123 992
+ 17 994
= 1512 1513
imp 1514 80
all 1515
imp 1516 80
imp 1517 80
all 1518
imp 1519 80
= 403 677
imp 1521 80
all 1522
imp 1523 80
imp 978 424
imp 1524 1525
imp 1520 1526
+ 108 1051
+ 17 1053
= 1528 1529
imp 1530 80
all 1531
imp 1532 80
imp 1533 80
all 1534
imp 1535 80
imp 1038 100
imp 1021 1537
imp 1536 1538
all 1539
spec 590 123 740
spec 1540 5 1541
spec 1527 1 1542
= 679 1504
imp 1544 80
all 1545
imp 1546 80
imp 1547 80
all 1548
imp 1549 80
+ 382 680
= 1503 1551
imp 1552 80
all 1553
imp 1554 80
imp 1555 80
all 1556
imp 1557 80
+ 677 994
= 1512 1559
imp 1560 80
all 1561
imp 1562 80
imp 1563 80
all 1564
imp 1565 80
+ 677 992
= 1567 1513
imp 1568 80
all 1569
imp 1570 80
imp 1571 80
all 1572
imp 1573 80
imp 1574 1520
imp 1566 1575
+ 108 1053
= 1052 1577
imp 1578 80
all 1579
imp 1580 80
imp 1581 80
all 1582
imp 1583 80
= 1052 1529
imp 1585 80
all 1586
imp 1587 80
imp 1588 80
all 1589
imp 1590 80
imp 1536 1591
imp 1584 1592
all 1593
* 1306 5
+ 123 1595
* 1306 1
+ 108 1597
= 1596 1598
imp 1599 80
all 1600
imp 1601 80
imp 1602 80
all 1603
imp 1604 80
+ 108 1595
+ 17 1597
= 1606 1607
imp 1608 80
all 1609
imp 1610 80
imp 1611 80
all 1612
imp 1613 80
= 1596 1607
imp 1615 80
all 1616
imp 1617 80
imp 1618 80
all 1619
imp 1620 80
imp 1614 1621
imp 1605 1622
all 1623
all 1624
spec 612 123 740
spec 1625 5 1626
spec 1594 108 1627
spec 1576 1 1628
imp 951 790
= 979 382
imp 1631 80
all 1632
imp 1633 80
imp 1634 80
imp 978 1635
imp 1636 80
imp 957 1637
imp 1638 80
imp 1630 1639
imp 1640 80
+ 17 992
= 1642 1559
imp 1643 80
all 1644
imp 1645 80
imp 1646 80
all 1647
imp 1648 80
imp 1641 1649
= 1 382
imp 331 1651
= 465 677
imp 1653 80
all 1654
imp 1655 80
imp 1656 80
imp 376 1657
imp 1658 80
imp 363 1659
imp 1660 80
imp 1652 1661
imp 1662 80
+ 933 218
= 241 1664
imp 1665 80
all 1666
imp 1667 80
imp 1668 80
all 1669
imp 1670 80
imp 1663 1671
all 1672
spec 487 108 740
spec 1673 123 1674
spec 1650 5 1675
mp 663 1676 740
mp 1558 1629 1677
+ 123 678
= 1679 1504
imp 1680 80
all 1681
imp 1682 80
imp 1683 80
all 1684
imp 1685 80
+ 382 994
= 1567 1687
imp 1688 80
all 1689
imp 1690 80
imp 1691 80
all 1692
imp 1693 80
+ 382 992
= 1695 1513
imp 1696 80
all 1697
imp 1698 80
imp 1699 80
all 1700
imp 1701 80
imp 1702 1574
imp 1694 1703
+ 933 1051
= 1705 1577
imp 1706 80
all 1707
imp 1708 80
imp 1709 80
all 1710
imp 1711 80
= 1705 1529
imp 1713 80
all 1714
imp 1715 80
imp 1716 80
all 1717
imp 1718 80
imp 1536 1719
imp 1712 1720
all 1721
spec 1625 108 1626
spec 1722 17 1723
spec 1704 1 1724
mp 688 1725 740
+ 17 678
= 1727 681
imp 1728 80
all 1729
imp 1730 80
imp 1731 80
all 1732
imp 1733 80
+ 108 992
= 1735 1513
imp 1736 80
all 1737
imp 1738 80
imp 1739 80
all 1740
imp 1741 80
+ 108 994
= 1642 1743
imp 1744 80
all 1745
imp 1746 80
imp 1747 80
all 1748
imp 1749 80
imp 1742 1750
+ 17 1051
= 1752 1577
imp 1753 80
all 1754
imp 1755 80
imp 1756 80
all 1757
imp 1758 80
imp 1536 1759
all 1760
spec 279 123 740
spec 1761 1 1762
spec 1751 17 1763
imp 951 436
= 979 123
imp 1766 80
all 1767
imp 1768 80
imp 1769 80
imp 978 1770
imp 1771 80
imp 957 1772
imp 1773 80
imp 1765 1774
imp 1775 80
= 1642 1687
imp 1777 80
all 1778
imp 1779 80
imp 1780 80
all 1781
imp 1782 80
imp 1776 1783
spec 812 123 813
spec 1784 1 1785
mp 676 1786 740
mp 1734 1764 1787
mp 1686 1726 1788
mp 1550 1678 1789
mp 1511 1543 1790
mp 660 740 740
intro 1792
intro 1793
mp 662 740 1794
intro 1795
dne 1796
= 0 123
imp 1798 80
= 2 382
imp 1800 80
all 1801
imp 1802 80
spec 1408 123 1409
spec 93 123 740
mp 1803 1804 1805
subst 187 0 123 740 1175
mp 641 740 1807
intro 1808
mp 1799 1806 1809
mp 647 1797 1810
mp 651 740 740
intro 1812
intro 1813
mp 658 1811 1814
intro 1815
dne 1816
mp 651 1791 1817
mp 673 740 740
intro 1819
intro 1820
mp 675 740 1821
intro 1822
dne 1823
mp 647 1824 1810
mp 417 740 740
intro 1826
intro 1827
mp 671 1825 1828
intro 1829
dne 1830
mp 417 1818 1831
mp 100 740 1832
intro 1833
mp 664 740 740
intro 1835
intro 1836
mp 675 740 1837
intro 1838
dne 1839
mp 641 1840 740
subst 1470 1 17 1841 1479
+ 382 624
+ 123 48
= 1843 1844
imp 1845 80
all 1846
imp 1847 80
imp 1848 80
all 1849
imp 1850 80
imp 1851 1220
imp 1220 1851
imp 1853 80
imp 1852 1854
+ 677 624
= 1856 626
imp 1857 80
all 1858
imp 1859 80
imp 1860 80
all 1861
imp 1862 80
imp 1863 1250
imp 1250 1863
imp 1865 80
imp 1864 1866
imp 1867 80
spec 639 108 740
spec 1868 17 1869
mp 1852 740 740
intro 1871
intro 1872
mp 1855 1870 1873
intro 1874
dne 1875
+ 677 66
+ 382 67
= 1877 1878
imp 1879 80
all 1880
imp 1881 80
imp 1882 80
all 1883
imp 1884 80
subst 1885 123 0 740 740
mp 1851 1876 1886
subst 1250 17 1 1842 1887
mp 643 740 740
intro 1889
intro 1890
mp 662 740 1891
intro 1892
dne 1893
mp 641 1894 740
subst 424 108 1 1888 1895
mp 100 740 1896
intro 1897
mp 1502 1834 1898
intro 1899
dne 1900
intro 1901
mp 689 740 1902
= 1503 681
imp 1904 80
all 1905
imp 1906 80
imp 1907 80
all 1908
imp 1909 80
+ 108 680
= 679 1911
imp 1912 80
all 1913
imp 1914 80
imp 1915 80
all 1916
imp 1917 80
= 1567 995
imp 1919 80
all 1920
imp 1921 80
imp 1922 80
all 1923
imp 1924 80
imp 1520 1574
imp 1925 1926
spec 1722 5 1723
spec 1927 17 1928
= 1642 995
imp 1930 80
all 1931
imp 1932 80
imp 1933 80
all 1934
imp 1935 80
imp 1520 1936
spec 1761 5 1762
spec 1937 108 1938
mp 1558 1939 1677
mp 1918 1929 1940
refl 5
law 1942
subst 463 5 1 740 1943
subst 1783 1 5 1944 1787
mp 1910 1941 1945
intro 1946
mp 690 1903 1947
intro 1948
intro 1949
intro 1950
gen 1951
gen 1952
gen 1953
gen 1954
gen 1955
mp 700 1501 1956
intro 1957
* 0 17
+ 123 1959
= 1960 1
= 625 1
+ 17 0
add0 17
law 1964
= 625 109
spec 49 1 740
refl 626
law 1968
subst 1966 48 0 1967 1969
subst 1962 1963 17 1965 1970
subst 1961 626 17 1971 740
= 1 1960
+ 108 0
add0 108
law 1975
= 1960 124
spec 49 5 740
refl 625
law 1979
subst 1977 624 0 1978 1980
subst 1961 1974 108 1976 1981
subst 1973 625 108 1982 1980
subst 1250 625 17 1972 1983
mp 1220 740 1984
intro 1985
gen 1986
mp 629 740 1987
intro 1988
dne 1989
mp 37 740 1990
intro 1991
gen 1992
mp 632 740 1993
intro 1994
dne 1995
intro 1996
mp 634 740 1997
+ 123 624
= 1999 626
imp 2000 80
all 2001
imp 2002 80
imp 2003 80
all 2004
imp 2005 80
+ 17 624
= 2007 626
imp 2008 80
all 2009
imp 2010 80
imp 2011 80
all 2012
imp 2013 80
spec 622 0 740
spec 2014 5 2015
subst 2006 5 1 740 2016
intro 2017
mp 635 1998 2018
intro 2019
gen 2020
gen 2021
mp 640 1958 2022
intro 2023
+ 5 1183
+ 5 67
= 2025 2026
imp 2027 80
all 2028
imp 2029 80
spec 619 0 740
+ 1 1179
= 2032 2032
spec 2028 0 740
refl 2032
law 2035
mp 2033 2034 2036
intro 2037
mp 2030 2031 2038
intro 2039
gen 2040
gen 2041
mp 623 2024 2042
intro 2043
= 1695 995
imp 2045 80
all 2046
imp 2047 80
imp 2048 80
all 2049
+ 382 1053
= 1705 2051
imp 2052 80
all 2053
imp 2054 80
imp 2055 80
all 2056
imp 2057 80
+ 991 1595
+ 677 1597
= 2059 2060
imp 2061 80
all 2062
imp 2063 80
imp 2064 80
all 2065
imp 2066 80
* 991 129
+ 933 2068
= 2069 2051
imp 2070 80
all 2071
imp 2072 80
spec 2065 131 740
* 933 131
+ 677 2075
* 933 25
+ 123 2077
= 2076 2078
spec 2071 25 740
= 2069 1
* 933 108
+ 677 2082
+ 2083 992
* 991 123
+ 933 2085
* 991 17
+ 2086 2087
= 2088 1
* 933 17
+ 382 2090
+ 2091 992
+ 677 1311
+ 2093 2087
= 2094 1
+ 1695 2090
+ 677 2087
+ 2097 1311
= 2098 1
+ 995 2090
+ 1052 1311
= 2101 1
* 1 933
* 17 933
+ 2104 123
+ 2103 2105
* 991 131
+ 382 2107
= 1 2108
= 2108 1
+ 2103 2104
+ 123 2111
* 5 991
* 108 991
+ 2113 2114
+ 382 2115
= 2116 1
+ 123 2104
+ 2103 2118
+ 382 2114
+ 2113 2120
+ 2113 1
= 2121 2122
+ 382 1
+ 1 382
= 2124 2125
spec 15 123 740
spec 2126 2104 2127
refl 2119
law 2129
subst 2123 2118 2105 2128 2130
+ 382 2122
+ 2113 2124
= 2132 2133
+ 677 8
+ 677 1
+ 5 2136
= 2135 2137
all 2138
spec 34 123 740
spec 2139 2103 2140
spec 2134 2104 2141
subst 2117 2119 2106 2131 2142
= 2108 2124
= 2107 1
* 933 42
* 991 572
= 2147 1
+ 994 2090
+ 1051 1311
= 2150 1
+ 2103 2090
+ 2113 1311
= 2153 2122
* 1 991
= 1053 2155
spec 63 933 740
spec 2156 17 2157
refl 2152
law 2159
subst 2154 2090 2104 2158 2160
+ 1 1311
= 2150 2162
spec 2156 1 2157
refl 2149
law 2165
subst 2163 994 2103 2164 2166
subst 2151 2152 2111 2161 2167
* 991 8
+ 1051 1053
= 2169 2170
* 1306 8
+ 1595 1597
= 2172 2173
all 2174
spec 71 933 740
spec 2175 1 2176
spec 2171 17 2177
subst 2148 2149 2111 2168 2178
= 2107 1053
+ 1 108
= 109 2181
spec 15 17 740
spec 2182 1 2183
refl 2077
law 2185
subst 2180 25 42 2184 2186
subst 2145 2146 2111 2179 2187
refl 2078
law 2189
subst 2144 2077 2111 2188 2190
subst 2110 2112 2106 2143 2191
subst 2109 2078 2106 2192 2190
+ 2103 123
+ 2194 2104
+ 2113 382
+ 2196 2114
= 2197 1
+ 2196 1
= 2199 2133
* 17 1306
+ 2201 5
+ 2202 1
+ 2201 8
= 2203 2204
all 2205
spec 23 2103 740
spec 2206 123 2207
spec 2200 2104 2208
subst 2198 2119 2106 2131 2209
+ 2194 2090
+ 2196 1311
= 2212 2199
refl 2211
law 2214
subst 2213 2090 2104 2158 2215
= 2101 2162
= 1052 1
+ 123 2103
spec 2126 2103 2127
= 1052 2124
refl 995
law 2222
subst 2221 994 2103 2164 2223
subst 2218 2219 2194 2220 2224
refl 2100
law 2226
subst 2217 995 2194 2225 2227
subst 2102 2211 2195 2216 2228
subst 2102 2195 2106 2210 2229
subst 2102 2106 2078 2193 2230
= 2098 2162
refl 2096
law 2233
subst 2232 1695 995 740 2234
subst 2099 2100 2078 2231 2235
* 5 933
+ 2104 382
+ 2237 2238
= 1 2098
+ 2237 382
+ 2241 2104
* 17 991
+ 2243 677
+ 2244 2114
= 2245 1
+ 382 2104
+ 2237 2247
+ 677 2114
+ 2243 2249
+ 2243 1
= 2250 2251
+ 1 677
= 2136 2253
spec 15 382 740
spec 2254 2104 2255
refl 2248
law 2257
subst 2252 2247 2238 2256 2258
+ 2244 1
+ 2243 2136
= 2260 2261
* 108 1306
+ 2263 5
+ 2264 1
+ 2263 8
= 2265 2266
all 2267
spec 23 2237 740
spec 2268 382 2269
spec 2262 2104 2270
subst 2246 2248 2239 2259 2271
+ 2241 2090
+ 2244 1311
= 2274 2260
refl 2273
law 2276
subst 2275 2090 2104 2158 2277
= 2097 1
+ 382 2237
spec 2254 2237 2255
= 2097 2136
spec 2156 5 2157
refl 1695
law 2284
subst 2282 992 2237 2283 2285
subst 2279 2280 2241 2281 2286
subst 2232 1695 2241 2287 2234
subst 2099 2273 2242 2278 2288
subst 2099 2242 2239 2272 2289
subst 2240 2096 2239 2290 2234
+ 2238 2237
+ 2114 677
+ 2293 2243
= 2294 1
+ 2104 2241
+ 2114 2251
+ 2114 1
+ 2243 2298
= 2297 2299
* 123 1306
+ 2301 8
+ 2301 1
+ 5 2303
= 2302 2304
all 2305
spec 34 2104 740
spec 2306 2237 2307
spec 2300 382 2308
+ 2104 2280
+ 677 2243
+ 2114 2311
= 2312 2298
refl 2310
law 2314
subst 2313 2280 2241 2281 2315
+ 2293 1
+ 2114 2136
= 2317 2318
+ 2301 5
+ 2320 1
= 2321 2302
all 2322
spec 23 2104 740
spec 2323 382 2324
spec 2319 2237 2325
subst 2295 2310 2296 2316 2326
subst 2295 2296 2239 2309 2327
+ 2238 992
+ 2293 2087
= 2330 2317
refl 2329
law 2332
subst 2331 992 2237 2283 2333
+ 1 2087
= 2094 2335
= 2093 1
= 2093 2136
refl 2091
law 2339
subst 2338 2090 2104 2158 2340
subst 2337 2247 2238 2256 2341
refl 2092
law 2343
subst 2336 2091 2238 2342 2344
subst 2095 2329 2292 2334 2345
subst 2095 2292 2239 2328 2346
subst 2095 2239 2096 2291 2347
subst 2095 2096 2078 2236 2348
= 2088 2335
refl 2084
law 2351
subst 2350 2083 2091 740 2352
subst 2089 2092 2078 2349 2353
* 108 933
+ 2355 677
+ 2237 2356
= 1 2088
+ 2356 2237
* 123 991
+ 2360 933
+ 2361 2243
= 2362 1
+ 2237 677
+ 2355 2364
+ 2360 2251
+ 2360 1
+ 2243 2367
= 2366 2368
* 382 1306
+ 2370 8
+ 2370 1
+ 5 2372
= 2371 2373
all 2374
spec 34 2355 740
spec 2375 2237 2376
spec 2369 677 2377
+ 677 2237
+ 2355 2379
+ 933 2243
+ 2360 2381
= 2382 2367
+ 933 1
+ 1 933
= 2384 2385
spec 15 677 740
spec 2386 2237 2387
refl 2380
law 2389
subst 2383 2379 2364 2388 2390
+ 2361 1
+ 2360 2384
= 2392 2393
+ 2370 5
+ 2395 1
= 2396 2371
all 2397
spec 23 2355 740
spec 2398 677 2399
spec 2394 2237 2400
subst 2363 2380 2365 2391 2401
subst 2363 2365 2357 2378 2402
+ 2356 992
+ 2361 2087
= 2405 2392
refl 2404
law 2407
subst 2406 992 2237 2283 2408
= 2086 1
+ 677 2355
spec 2386 2355 2387
= 2086 2384
spec 2156 108 2157
refl 2083
law 2415
subst 2413 2082 2355 2414 2416
subst 2410 2411 2356 2412 2417
subst 2350 2083 2356 2418 2352
subst 2089 2404 2359 2409 2419
subst 2089 2359 2357 2403 2420
subst 2358 2084 2357 2421 2352
+ 2237 2355
+ 677 2423
+ 2243 2360
+ 933 2425
= 2426 1
+ 2237 2411
+ 933 2360
+ 2243 2429
= 2430 2251
refl 2428
law 2432
subst 2431 2411 2356 2412 2433
+ 933 2251
+ 2243 2384
= 2435 2436
+ 991 8
+ 991 1
+ 5 2439
= 2438 2440
all 2441
spec 34 677 740
spec 2442 2237 2443
spec 2437 2355 2444
subst 2427 2428 2357 2434 2445
= 2069 2384
= 2068 1
* 933 572
* 991 510
= 2450 1
+ 992 2082
+ 2087 2085
= 2453 1
+ 2237 2082
+ 2243 2085
= 2456 2251
refl 2455
law 2458
subst 2457 2082 2355 2414 2459
+ 1 2085
= 2453 2461
refl 2452
law 2463
subst 2462 992 2237 2283 2464
subst 2454 2455 2423 2460 2465
* 991 25
+ 2087 1053
= 2467 2468
spec 2175 5 2176
spec 2469 108 2470
subst 2451 2452 2423 2466 2471
= 2068 1053
+ 1 123
= 124 2474
spec 15 108 740
spec 2475 5 2476
refl 2075
law 2478
subst 2473 131 572 2477 2479
subst 2448 2449 2423 2472 2480
refl 2076
law 2482
subst 2447 2075 2423 2481 2483
subst 2081 2424 2357 2446 2484
subst 2081 2357 2084 2422 2485
subst 2081 2084 2078 2354 2486
mp 2079 2080 2487
intro 2488
mp 2073 2074 2489
intro 2490
mp 2067 740 2491
intro 2492
gen 2493
mp 2047 740 2494
intro 2495
dne 2496
mp 2058 740 2497
intro 2498
gen 2499
mp 2050 740 2500
intro 2501
dne 2502
mp 1925 740 2503
intro 2504
gen 2505
mp 527 740 2506
intro 2507
dne 2508
mp 1918 740 2509
intro 2510
gen 2511
mp 530 740 2512
intro 2513
dne 2514
intro 2515
intro 2516
gen 2517
gen 2518
gen 2519
gen 2520
mp 613 2044 2521
intro 2522
= 8 108
imp 2524 80
all 2525
imp 2526 80
imp 2527 424
imp 117 2528
spec 210 5 740
spec 2529 1 2530
+ 5 123
= 403 2532
imp 2533 80
all 2534
imp 2535 80
imp 2536 117
imp 607 2537
+ 5 382
= 165 2539
imp 2540 80
all 2541
imp 2542 80
imp 2543 104
imp 1511 2544
all 2545
spec 580 17 740
spec 2546 5 2547
spec 2538 1 2548
mp 267 2549 740
= 109 572
imp 2551 80
all 2552
imp 2553 80
= 124 5
imp 2555 80
all 2556
imp 2557 80
= 403 5
imp 2559 80
all 2560
imp 2561 80
imp 2558 2562
imp 879 2563
= 381 17
imp 2565 80
all 2566
imp 2567 80
= 381 5
imp 2569 80
all 2570
imp 2571 80
imp 104 2572
imp 2568 2573
all 2574
spec 121 6 740
spec 2575 17 2576
spec 2564 42 2577
mp 585 2578 740
= 25 42
spec 2552 1 740
mp 2580 2581 2184
intro 2582
mp 2554 2579 2583
mp 576 2550 2584
mp 104 2531 2585
= 7 513
imp 2587 80
all 2588
imp 2589 80
= 165 2532
imp 2591 80
all 2592
imp 2593 80
imp 2594 104
imp 600 2595
spec 2546 1 2547
spec 2596 5 2597
+ 123 514
= 768 2599
imp 2600 80
all 2601
imp 2602 80
imp 2603 80
all 2604
imp 2605 80
imp 607 2606
= 1727 1911
imp 2608 80
all 2609
imp 2610 80
imp 2611 80
all 2612
imp 2613 80
imp 1511 2614
all 2615
spec 279 17 740
spec 2616 5 2617
spec 2607 1 2618
mp 267 2619 740
mp 276 2598 2620
= 109 513
imp 2622 80
all 2623
imp 2624 80
imp 2558 182
imp 1151 2626
+ 5 17
= 403 17
imp 2629 80
all 2630
imp 2631 80
imp 104 2562
imp 2632 2633
all 2634
spec 121 189 740
spec 2635 17 2636
spec 2627 2628 2637
mp 315 2638 740
= 18 2628
spec 2623 5 740
spec 2182 5 2183
mp 2640 2641 2642
intro 2643
mp 2625 2639 2644
mp 2590 2621 2645
mp 200 2586 2646
intro 2647
intro 2648
intro 2649
gen 2650
gen 2651
gen 2652
mp 591 2523 2653
intro 2654
= 165 17
imp 2656 80
all 2657
imp 2658 80
spec 177 5 740
+ 572 1
= 2661 17
imp 2662 80
all 2663
imp 2664 80
= 403 510
imp 2666 80
all 2667
imp 2668 80
+ 510 1
= 2670 5
imp 2671 80
all 2672
imp 2673 80
imp 2674 2562
imp 2669 2675
spec 2575 42 2576
spec 2676 5 2677
mp 576 2678 740
imp 182 2674
imp 600 2680
+ 17 382
+ 2682 1
= 2683 5
imp 2684 80
all 2685
imp 2686 80
imp 182 2687
imp 1511 2688
all 2689
spec 570 17 740
spec 2690 1 2691
spec 2681 5 2692
mp 276 2693 2620
imp 117 80
imp 2695 315
spec 378 5 740
spec 2696 1 2697
mp 196 2698 740
mp 376 2694 2699
mp 2665 2679 2700
mp 2659 2660 2701
intro 2702
dne 2703
intro 2704
intro 2705
gen 2706
gen 2707
gen 2708
mp 581 2655 2709
intro 2710
= 25 164
imp 2712 80
all 2713
imp 2714 80
= 109 293
imp 2716 80
all 2717
imp 2718 80
imp 2562 117
imp 2719 2720
= 124 17
imp 2722 80
all 2723
imp 2724 80
imp 104 2558
imp 2725 2726
all 2727
spec 121 5 740
spec 2728 6 2729
spec 2721 1 2730
spec 98 5 740
mp 2715 2731 2732
mp 182 2733 740
+ 108 123
+ 2735 1
= 2736 17
imp 2737 80
all 2738
imp 2739 80
= 155 17
imp 2741 80
all 2742
imp 2743 80
= 2736 131
imp 2745 80
all 2746
imp 2747 80
+ 123 382
+ 2749 1
= 2750 129
imp 2751 80
all 2752
imp 2753 80
= 130 5
imp 2755 80
all 2756
imp 2757 80
= 2750 5
imp 2759 80
all 2760
imp 2761 80
imp 2758 2762
imp 2754 2763
+ 382 677
+ 2765 1
= 2766 17
imp 2767 80
all 2768
imp 2769 80
= 2766 5
imp 2771 80
all 2772
imp 2773 80
imp 104 2774
imp 2770 2775
all 2776
spec 121 513 740
spec 2777 25 2778
spec 2764 5 2779
= 109 108
imp 2781 80
all 2782
imp 2783 80
= 124 123
imp 2785 80
all 2786
imp 2787 80
= 2124 5
imp 2789 80
all 2790
imp 2791 80
+ 123 5
= 2750 2793
imp 2794 80
all 2795
imp 2796 80
imp 2792 2797
imp 2788 2798
= 2124 382
imp 2800 80
all 2801
imp 2802 80
+ 382 17
+ 2804 1
+ 382 5
= 2805 2806
imp 2807 80
all 2808
imp 2809 80
imp 104 2810
imp 2803 2811
all 2812
= 2136 108
imp 2814 80
all 2815
imp 2816 80
+ 677 17
+ 2818 1
= 2819 131
imp 2820 80
all 2821
imp 2822 80
imp 104 2823
imp 2817 2824
all 2825
all 2826
spec 140 17 740
spec 2827 17 2828
spec 2813 108 2829
spec 2799 1 2830
spec 88 17 740
mp 2784 2831 2832
= 514 5
imp 2834 80
all 2835
imp 2836 80
imp 188 2792
imp 2837 2838
spec 508 108 740
spec 2839 1 2840
+ 129 514
= 523 2842
imp 2843 80
all 2844
imp 2845 80
imp 2846 80
all 2847
imp 2848 80
imp 2849 1092
imp 1092 2849
imp 2851 80
imp 2850 2852
+ 2804 680
= 679 2854
imp 2855 80
all 2856
imp 2857 80
imp 2858 80
all 2859
imp 2860 80
imp 2861 2837
imp 2837 2861
imp 2863 80
imp 2862 2864
imp 2865 80
+ 545 994
= 1735 2867
imp 2868 80
all 2869
imp 2870 80
imp 2871 80
all 2872
imp 2873 80
= 680 5
imp 2875 80
all 2876
imp 2877 80
imp 2874 2878
imp 2878 2874
imp 2880 80
imp 2879 2881
imp 2882 80
all 2883
spec 560 108 740
spec 2884 17 2885
spec 2866 1 2886
mp 2850 740 740
intro 2888
intro 2889
mp 2853 2887 2890
intro 2891
dne 2892
= 1 131
refl 25
law 2895
subst 2894 25 5 740 2896
subst 1550 5 25 2897 740
mp 2849 2893 2898
mp 1092 2841 2899
mp 188 2900 740
mp 2558 2833 2901
mp 2748 2780 2902
= 131 1
imp 2904 2758
spec 106 25 740
spec 2905 5 2906
mp 101 2907 740
mp 2744 2903 2908
intro 2909
= 108 1
imp 2911 80
imp 2572 2912
spec 185 17 740
spec 2913 5 2914
mp 2632 2915 740
= 1974 1
= 1974 109
subst 1470 1 0 740 1479
refl 1963
law 2920
subst 2918 0 1 2919 2921
subst 2917 25 5 740 2922
= 1 1974
subst 2924 1963 17 1965 2921
subst 2911 1963 5 2923 2925
mp 37 2916 2926
intro 2927
mp 188 2910 2928
mp 2740 740 2929
intro 2930
gen 2931
mp 103 2734 2932
intro 2933
dne 2934
intro 2935
intro 2936
gen 2937
gen 2938
gen 2939
mp 571 2711 2940
intro 2941
imp 1099 1092
spec 255 17 740
spec 2943 1 2944
+ 545 257
+ 1974 259
= 2946 2947
imp 2948 80
all 2949
imp 2950 80
imp 2951 80
all 2952
imp 2953 80
+ 513 511
+ 1963 514
= 2955 2956
imp 2957 80
all 2958
imp 2959 80
imp 2960 80
all 2961
imp 2962 80
= 592 893
imp 2964 80
all 2965
imp 2966 80
imp 2967 80
all 2968
imp 2969 80
imp 2963 2970
+ 510 678
+ 513 680
= 2972 2973
imp 2974 80
all 2975
imp 2976 80
imp 2977 80
all 2978
imp 2979 80
= 1679 1911
imp 2981 80
all 2982
imp 2983 80
imp 2984 80
all 2985
imp 2986 80
imp 2980 2987
all 2988
+ 510 992
+ 513 994
= 2990 2991
imp 2992 80
all 2993
imp 2994 80
imp 2995 80
all 2996
imp 2997 80
= 1512 1743
imp 2999 80
all 3000
imp 3001 80
imp 3002 80
all 3003
imp 3004 80
imp 2998 3005
all 3006
all 3007
spec 535 17 740
spec 3008 1 3009
spec 2989 0 3010
spec 2971 5 3011
+ 123 108
+ 3013 511
= 3014 593
imp 3015 80
all 3016
imp 3017 80
imp 3018 80
all 3019
imp 3020 80
+ 5 0
= 1 1963
add0 5
law 3024
refl 3022
law 3026
subst 3023 3022 5 3025 3027
refl 8
law 3029
spec 2607 8 2618
mp 553 3031 740
subst 2606 8 8 3030 3032
subst 3021 5 3022 3028 3033
mp 2954 3012 3034
mp 756 2945 3035
intro 3036
mp 554 740 3037
= 2946 269
imp 3039 80
all 3040
imp 3041 80
imp 3042 80
all 3043
imp 3044 80
+ 3013 514
= 768 3046
imp 3047 80
all 3048
imp 3049 80
imp 3050 80
all 3051
imp 3052 80
imp 3021 3053
spec 2616 8 2617
spec 3054 5 3055
+ 123 0
+ 3057 514
= 768 3058
imp 3059 80
all 3060
imp 3061 80
imp 3062 80
all 3063
imp 3064 80
imp 2970 2963
imp 2987 2980
all 3067
imp 3005 2998
all 3069
all 3070
spec 540 17 740
spec 3071 1 3072
spec 3068 0 3073
spec 3066 5 3074
spec 1100 1 1101
mp 230 3076 740
mp 756 3075 3077
subst 3065 8 8 3030 3078
subst 3021 3022 5 3025 3079
mp 3045 3056 3080
intro 3081
mp 555 3038 3082
intro 3083
gen 3084
gen 3085
gen 3086
mp 561 2942 3087
intro 3088
= 258 749
imp 3090 80
all 3091
imp 3092 80
imp 3093 80
all 3094
imp 3095 80
* 108 0
+ 17 3097
= 3098 242
imp 3099 80
all 3100
imp 3101 80
spec 3094 0 740
+ 0 67
= 2025 3104
spec 3100 1 740
= 3098 1
= 144 1
* 1 17
+ 0 144
= 1 3110
= 3110 1
+ 0 3109
spec 3 3109 740
= 3110 2
* 1 108
= 218 3116
spec 63 17 740
spec 3117 1 3118
refl 3104
law 3120
subst 3115 67 3109 3119 3121
subst 3112 3113 3109 3114 3122
subst 3111 3104 3109 3123 3121
subst 3108 3109 3104 3124 3119
= 1 144
refl 67
law 3127
subst 3126 67 5 740 3128
subst 424 67 3104 3125 3129
= 3098 25
mul0 17
law 3132
refl 2025
law 3134
subst 3131 1183 0 3133 3135
subst 3107 3022 5 3025 3136
subst 3107 5 3104 3130 3137
mp 3105 3106 3138
intro 3139
mp 3102 3103 3140
intro 3141
mp 3096 740 3142
intro 3143
gen 3144
mp 252 740 3145
intro 3146
dne 3147
intro 3148
gen 3149
gen 3150
mp 544 3089 3151
intro 3152
+ 108 382
+ 3154 678
+ 2735 680
= 3155 3156
imp 3157 80
all 3158
imp 3159 80
imp 3160 80
all 3161
imp 3162 80
+ 123 677
+ 3164 992
+ 2749 994
= 3165 3166
imp 3167 80
all 3168
imp 3169 80
imp 3170 80
all 3171
imp 3172 80
* 677 17
+ 3154 3174
= 3175 3156
imp 3176 80
all 3177
imp 3178 80
spec 3171 5 740
spec 3177 1 740
= 3175 1
+ 17 523
+ 382 3174
+ 108 3184
= 3185 1
+ 17 524
+ 108 1679
= 3188 1
* 1 382
+ 3190 513
+ 2735 678
= 1 3192
= 3192 1
+ 513 3190
* 5 677
+ 2735 3196
= 3197 1
+ 3190 108
+ 17 3199
+ 3196 1
+ 108 3201
+ 3196 109
= 3202 3203
+ 123 8
+ 5 124
= 3205 3206
all 3207
spec 34 17 740
spec 3208 3190 3209
spec 3204 108 3210
+ 108 3190
+ 17 3212
+ 123 3196
+ 108 3214
= 3215 109
spec 2475 3190 2476
refl 3213
law 3218
subst 3216 3212 3199 3217 3219
+ 108 124
= 2736 3221
+ 2793 1
= 3223 3205
all 3224
spec 23 17 740
spec 3225 108 3226
spec 3222 3190 3227
subst 3198 3213 3200 3220 3228
subst 3198 3200 3191 3211 3229
= 3192 2736
* 1 677
= 680 3232
spec 63 382 740
spec 3233 1 3234
refl 515
law 3236
subst 3231 514 3190 3235 3237
subst 3194 3195 3191 3230 3238
subst 3193 515 3191 3239 3237
= 3188 109
= 1679 1
= 1679 124
refl 524
law 3244
subst 3243 514 3190 3235 3245
subst 3242 3212 3199 3217 3246
refl 3187
law 3248
subst 3241 524 3199 3247 3249
subst 3189 3200 3191 3211 3250
subst 3189 3191 515 3240 3251
= 3185 109
refl 3183
law 3254
subst 3253 523 524 740 3255
subst 3186 3187 515 3252 3256
* 5 382
+ 3258 510
= 1 3185
+ 3258 123
+ 17 3261
* 17 677
+ 3263 1
+ 108 3264
+ 3263 109
= 3265 3266
spec 3208 3258 3209
spec 3267 123 3268
= 3184 1
+ 123 3258
spec 2126 3258 2127
= 3184 2124
spec 3233 5 3234
refl 523
law 3275
subst 3273 511 3258 3274 3276
subst 3270 3271 3261 3272 3277
subst 3253 523 3261 3278 3255
subst 3186 3262 3259 3269 3279
subst 3260 3183 3259 3280 3255
+ 510 3258
+ 3154 3263
= 3283 1
+ 17 3271
+ 382 3263
+ 108 3286
= 3287 109
refl 3285
law 3289
subst 3288 3271 3261 3272 3290
+ 3154 1
+ 108 2124
= 3292 3293
spec 3225 123 3226
spec 3294 3258 3295
subst 3284 3285 3262 3291 3296
subst 3284 3262 3259 3269 3297
= 3175 3292
refl 512
law 3300
subst 3299 511 3258 3274 3301
subst 3182 3282 3259 3298 3302
subst 3182 3259 3183 3281 3303
subst 3182 3183 515 3257 3304
mp 516 3181 3305
intro 3306
mp 3179 3180 3307
intro 3308
mp 3173 740 3309
intro 3310
gen 3311
mp 527 740 3312
intro 3313
dne 3314
mp 3163 740 3315
intro 3316
gen 3317
mp 530 740 3318
intro 3319
dne 3320
intro 3321
gen 3322
gen 3323
gen 3324
gen 3325
mp 541 3153 3326
intro 3327
= 3184 681
imp 3329 80
all 3330
imp 3331 80
spec 1692 5 740
spec 3330 1 740
= 3183 3187
+ 1 3184
+ 1 1679
= 3336 3337
= 3184 1679
imp 3338 3339
+ 1 2083
= 3341 13
= 2083 5
imp 3342 3343
all 3344
spec 46 523 740
spec 3345 524 3346
spec 3340 17 3347
= 1 3188
subst 3349 3187 3191 3251 3249
subst 3194 3191 3187 3350 3239
subst 3182 515 3187 3351 740
= 1 3175
subst 3353 512 3259 3303 3301
subst 3186 3259 512 3354 3280
subst 3186 512 3187 3352 3355
mp 3335 3348 3356
mp 525 3334 3357
intro 3358
mp 3332 3333 3359
intro 3360
mp 1694 740 3361
intro 3362
gen 3363
mp 518 740 3364
intro 3365
dne 3366
mp 688 740 3367
intro 3368
gen 3369
mp 521 740 3370
intro 3371
dne 3372
intro 3373
gen 3374
gen 3375
gen 3376
gen 3377
mp 536 3328 3378
intro 3379
+ 144 1
= 3381 17
imp 3382 80
all 3383
imp 3384 80
= 109 144
imp 3386 80
all 3387
imp 3388 80
= 124 142
imp 3390 80
all 3391
imp 3392 80
= 143 5
imp 3394 80
all 3395
imp 3396 80
imp 3397 2558
imp 3393 3398
= 2124 17
imp 3400 80
all 3401
imp 3402 80
imp 104 2792
imp 3403 3404
all 3405
spec 121 17 740
spec 3406 67 3407
spec 3399 5 3408
= 124 257
imp 3410 80
all 3411
imp 3412 80
imp 285 3413
spec 504 17 740
spec 3414 1 3415
spec 1408 1 1409
spec 93 1 740
mp 93 3417 3418
subst 187 0 1 740 1175
mp 187 740 3420
intro 3421
mp 1406 3419 3422
mp 285 3416 3423
mp 3389 3409 3424
imp 3108 3397
spec 106 67 740
spec 3426 5 3427
mp 250 3428 740
mp 3385 3425 3429
intro 3430
= 144 218
subst 3432 1 0 740 3128
subst 3108 1183 0 3133 3433
subst 424 67 0 3434 3129
mp 331 740 3435
intro 3436
mp 188 3431 3437
mp 113 740 3438
intro 3439
gen 3440
mp 252 740 3441
intro 3442
dne 3443
intro 3444
intro 3445
gen 3446
gen 3447
mp 509 3380 3448
intro 3449
* 17 51
+ 3451 1
= 3452 66
imp 3453 80
all 3454
imp 3455 80
= 25 3451
imp 3457 80
all 3458
imp 3459 80
* 108 51
= 109 3461
imp 3462 80
all 3463
imp 3464 80
+ 3461 1
= 3466 5
imp 3467 80
all 3468
imp 3469 80
imp 3470 117
imp 3465 3471
* 5 51
spec 2728 3473 2729
spec 3472 56 3474
= 5 3473
imp 424 117
spec 106 5 740
spec 3477 3473 3478
= 1 3451
spec 53 5 740
refl 3473
law 3482
subst 3480 3473 5 3481 3483
mp 3476 3479 3484
mp 3460 3475 3485
= 25 17
imp 3487 80
all 3488
imp 3489 80
= 3466 144
imp 3491 80
all 3492
imp 3493 80
imp 285 3494
imp 2784 3495
= 143 257
imp 3497 80
all 3498
imp 3499 80
imp 104 3500
imp 2788 3501
all 3502
= 2124 108
imp 3504 80
all 3505
imp 3506 80
+ 1239 1
= 3508 144
imp 3509 80
all 3510
imp 3511 80
imp 104 3512
imp 3507 3513
all 3514
all 3515
spec 153 5 740
spec 3516 5 3517
spec 3503 51 3518
spec 3496 1 3519
spec 88 5 740
mp 3490 3520 3521
mp 285 3522 740
mp 3456 3486 3523
intro 3524
gen 3525
gen 3526
mp 505 3450 3527
intro 3528
= 316 123
imp 3530 80
imp 315 3531
imp 3532 80
imp 3533 80
all 3534
imp 3535 80
imp 3536 80
all 3537
imp 3538 80
imp 285 3539
spec 328 5 740
spec 3540 1 3541
mp 285 3542 3423
imp 449 80
all 3544
imp 3545 80
imp 841 790
= 847 382
imp 3548 80
all 3549
imp 3550 80
imp 3551 80
imp 340 3552
imp 3553 80
imp 846 3554
imp 3555 80
imp 3547 3556
imp 3557 80
imp 3558 80
all 3559
imp 3560 80
spec 3559 1 740
imp 346 3558
imp 641 1651
= 665 677
imp 3565 80
all 3566
imp 3567 80
imp 3568 80
imp 417 3569
imp 3570 80
imp 647 3571
imp 3572 80
imp 3564 3573
imp 3574 80
imp 422 3575
all 3576
= 316 677
imp 3578 80
imp 315 3579
imp 3580 80
= 1 677
imp 330 3582
= 438 933
imp 3584 80
all 3585
imp 3586 80
imp 3587 80
imp 315 3588
imp 3589 80
imp 336 3590
imp 3591 80
imp 3583 3592
imp 3593 80
imp 3581 3594
all 3595
all 3596
spec 492 108 740
spec 3597 17 3598
spec 3577 5 3599
spec 3563 1 3600
mp 320 3601 740
mp 449 3562 3602
intro 3603
mp 3561 740 3604
intro 3605
gen 3606
mp 322 740 3607
intro 3608
dne 3609
mp 3546 740 3610
intro 3611
gen 3612
mp 325 3543 3613
intro 3614
dne 3615
mp 496 740 3616
intro 3617
= 5 5
imp 187 3619
+ 56 17
= 3621 17
imp 3622 80
all 3623
imp 3624 80
imp 3625 80
imp 182 3626
imp 3627 80
imp 285 3628
imp 3629 80
imp 3620 3630
imp 3631 80
spec 494 5 740
intro 1943
mp 3620 740 3634
imp 285 1406
spec 185 0 740
spec 3636 1 3637
mp 285 3638 740
mp 1405 3639 2919
intro 3640
dne 3641
intro 3642
mp 3629 3635 3643
intro 3644
mp 3632 3633 3645
intro 3646
mp 496 740 3647
intro 3648
mp 188 3618 3649
intro 3650
dne 3651
gen 3652
gen 3653
mp 498 3529 3654
intro 3655
spec 3636 17 3637
= 281 164
imp 3658 80
all 3659
imp 3660 80
imp 182 285
imp 3661 3662
imp 104 285
imp 363 3664
all 3665
spec 121 51 740
spec 3666 189 3667
spec 3663 17 3668
imp 93 291
spec 171 0 740
spec 3670 1 3671
mp 93 3672 3418
mp 291 3669 3673
mp 315 740 740
intro 3675
intro 3676
mp 319 740 3677
intro 3678
dne 3679
mp 315 3674 3680
mp 336 3657 3681
refl 17
law 3683
subst 436 17 0 740 3684
mp 1453 3682 3685
intro 3686
dne 3687
intro 3688
mp 437 740 3689
mp 315 740 3680
spec 440 5 740
mp 317 740 740
intro 3693
intro 3694
mp 319 740 3695
intro 3696
dne 3697
mp 317 3692 3698
intro 3699
mp 442 3691 3700
intro 3701
intro 3702
mp 446 3690 3703
intro 3704
intro 3705
gen 3706
gen 3707
gen 3708
gen 3709
mp 493 3656 3710
intro 3711
= 3381 123
imp 3713 80
imp 340 3714
imp 3715 80
imp 3716 80
all 3717
imp 3718 80
imp 336 3719
imp 3720 80
imp 822 3721
imp 3722 80
imp 3723 80
all 3724
= 316 382
imp 3726 80
imp 315 3727
imp 3728 80
imp 3729 80
all 3730
imp 3731 80
imp 363 3732
imp 3733 80
imp 359 3734
imp 3735 80
imp 3736 80
all 3737
imp 3738 80
spec 371 17 740
spec 3739 5 3740
= 258 781
imp 3742 80
all 3743
imp 3744 80
imp 3745 80
all 3746
imp 3747 80
spec 3746 1 740
+ 108 1183
= 2026 3750
spec 479 0 740
= 241 1
+ 144 17
= 3754 1
+ 123 3097
= 1 3756
= 3756 1
= 3756 124
refl 3750
law 3760
subst 3759 1183 0 3133 3761
subst 3758 1974 108 1976 3762
subst 3757 3750 108 3763 3761
= 143 382
imp 3765 80
imp 417 3766
imp 3767 80
imp 3768 80
all 3769
imp 3770 80
imp 846 3771
imp 3772 80
imp 1147 3773
imp 3774 80
imp 3558 3713
imp 3775 3776
imp 641 331
= 3508 677
imp 3779 80
imp 978 3780
imp 3781 80
imp 3782 80
all 3783
imp 3784 80
imp 647 3785
imp 3786 80
imp 3778 3787
imp 3788 80
imp 3575 419
imp 3789 3790
all 3791
= 342 933
imp 3793 80
imp 340 3794
imp 3795 80
imp 3796 80
all 3797
imp 3798 80
imp 336 3799
imp 3800 80
imp 332 3801
imp 3802 80
imp 3594 3578
imp 3803 3804
all 3805
all 3806
spec 461 108 740
spec 3807 17 3808
spec 3792 1 3809
spec 3777 5 3810
mp 3723 3811 740
mp 713 3812 740
subst 3755 108 3750 3764 3813
+ 3109 5
= 1 3754
= 3754 42
refl 465
law 3818
subst 3817 67 3109 3119 3819
subst 3816 465 3815 3820 3819
+ 5 3109
spec 15 5 740
spec 2580 3109 3823
= 241 25
refl 2026
law 3826
subst 3825 67 3109 3119 3827
subst 3753 3822 3815 3824 3828
subst 3753 3815 465 3821 3829
subst 3753 465 3750 3814 3830
mp 3751 3752 3831
intro 3832
mp 481 3749 3833
intro 3834
mp 3748 740 3835
intro 3836
gen 3837
mp 3725 3741 3838
intro 3839
dne 3840
intro 3841
gen 3842
gen 3843
gen 3844
mp 488 3712 3845
intro 3846
imp 841 330
+ 408 1
= 3849 382
imp 3850 80
imp 417 3851
imp 3852 80
imp 3853 80
all 3854
imp 3855 80
imp 846 3856
imp 3857 80
imp 3848 3858
imp 3859 80
imp 3558 346
imp 3860 3861
imp 846 3862
imp 3575 422
imp 3789 3864
imp 647 3865
all 3866
imp 3594 3581
imp 3803 3868
imp 336 3869
all 3870
all 3871
spec 455 108 740
spec 3872 17 3873
spec 3867 5 3874
spec 3863 1 3875
mp 336 3876 1465
mp 353 3877 740
mp 449 3878 740
mp 319 3879 3695
intro 3880
dne 3881
mp 317 740 3882
intro 3883
+ 341 5
= 3885 1
spec 3 1 740
= 3885 13
= 341 1
= 341 3109
refl 66
law 3891
subst 3890 17 0 740 3892
subst 3889 624 0 1978 3893
refl 316
law 3895
subst 3888 66 0 3894 3896
subst 3886 2 1 3887 3897
subst 3886 1 108 1477 3898
mp 317 740 3899
intro 3900
mp 1210 3884 3901
intro 3902
dne 3903
intro 3904
intro 3905
gen 3906
gen 3907
gen 3908
gen 3909
mp 462 3847 3910
intro 3911
mp 350 740 740
intro 3913
intro 3914
mp 352 740 3915
intro 3916
dne 3917
mp 336 3918 740
= 3885 123
imp 3920 80
imp 1151 3921
imp 3922 80
* 382 123
+ 3924 1
= 3925 677
imp 3926 80
imp 978 3927
imp 3928 80
= 5 17
imp 3930 80
imp 2911 3931
+ 408 5
= 3933 382
imp 3934 80
imp 651 3935
imp 3936 80
+ 3924 17
= 3938 677
imp 3939 80
imp 1524 3940
imp 3941 80
imp 1249 1301
imp 3942 3943
= 381 933
imp 3945 80
all 3946
imp 3947 80
* 677 382
+ 3949 108
= 3950 933
imp 3951 80
imp 3948 3952
imp 3953 80
= 382 5
imp 3955 2912
imp 3956 80
imp 1272 3957
imp 3954 3958
all 3959
* 933 677
+ 3961 17
= 3962 991
imp 3963 80
imp 1283 3964
imp 3965 80
= 677 5
imp 3967 425
imp 3968 80
imp 1298 3969
imp 3966 3970
all 3971
all 3972
spec 1330 108 1347
spec 3973 5 3974
spec 3960 1 3975
spec 3944 17 3976
mp 3937 3977 740
mp 1222 3978 740
mp 3930 740 740
intro 3980
intro 3981
mp 3932 3979 3982
intro 3983
dne 3984
subst 3929 5 17 3985 740
intro 3986
mp 1222 3987 1363
mp 413 740 3988
intro 3989
gen 3990
mp 1215 740 3991
intro 3992
dne 3993
intro 3994
mp 1216 3995 1377
intro 3996
mp 1151 3997 1385
intro 3998
mp 846 1398 740
mp 1219 3999 4000
intro 4001
mp 343 740 740
intro 4003
intro 4004
mp 345 740 4005
intro 4006
dne 4007
mp 343 4002 4008
intro 4009
mp 340 740 740
intro 4011
intro 4012
mp 345 740 4013
intro 4014
dne 4015
mp 340 4010 4016
intro 4017
mp 346 4018 740
mp 3923 740 4019
intro 4020
gen 4021
mp 348 3919 4022
intro 4023
dne 4024
intro 4025
intro 4026
intro 4027
gen 4028
gen 4029
gen 4030
gen 4031
mp 456 3912 4032
intro 4033
= 382 189
imp 4035 80
all 4036
spec 286 123 740
= 281 293
imp 4039 80
all 4040
imp 4041 80
= 281 380
imp 4043 80
all 4044
imp 4045 80
imp 2572 285
imp 4046 4047
spec 3666 164 3667
spec 4048 123 4049
spec 3670 17 3671
mp 1458 4051 1460
mp 4042 4050 4052
intro 1361
intro 4054
mp 412 740 4055
intro 4056
dne 4057
mp 407 4053 4058
mp 647 4038 4059
= 123 17
imp 423 80
imp 4061 4062
imp 4063 80
= 381 6
imp 4065 80
all 4066
imp 4067 80
* 189 123
+ 4069 108
= 4070 677
imp 4071 80
imp 4068 4072
imp 4073 80
* 189 17
+ 4075 5
= 4076 677
imp 4077 80
imp 169 4078
imp 4079 80
= 109 382
imp 4081 80
all 4082
imp 4083 80
= 2136 5
imp 4085 80
all 4086
imp 4087 80
= 8 677
imp 4089 80
all 4090
imp 4091 80
imp 4092 1273
imp 4088 4093
spec 210 123 740
spec 4094 17 4095
= 403 164
imp 4097 80
all 4098
imp 4099 80
* 6 108
+ 4101 17
= 4102 933
+ 55 123
= 4104 933
= 8 123
imp 4106 80
all 4107
imp 4108 80
imp 4105 4109
imp 4103 4110
imp 4100 4111
= 381 293
imp 4113 80
all 4114
imp 4115 80
* 164 5
+ 4117 108
= 4118 991
* 164 1
+ 4120 382
= 4121 991
imp 4122 200
imp 4119 4123
imp 4116 4124
all 4125
= 1234 380
imp 4127 80
all 4128
imp 4129 80
* 293 5
+ 4131 123
= 4132 1306
+ 298 17
= 4134 1306
imp 4135 200
imp 4133 4136
imp 4130 4137
all 4138
all 4139
= 389 1331
= 392 1331
imp 4142 200
imp 4141 4143
imp 387 4144
all 4145
all 4146
all 4147
v n11
= 389 4149
= 392 4149
imp 4151 200
imp 4150 4152
imp 387 4153
all 4154
all 4155
all 4156
all 4157
spec 401 677 740
spec 4158 1 4159
spec 4148 5 4160
spec 4140 108 4161
spec 4126 17 4162
spec 4112 123 4163
mp 169 4164 740
mp 4077 4165 740
mp 4071 4166 740
mp 3507 4096 4167
= 1234 164
imp 4169 80
all 4170
imp 4171 80
* 6 382
+ 4173 123
= 4174 933
+ 55 17
= 4176 933
imp 4177 4092
imp 4175 4178
imp 4172 4179
= 1257 293
imp 4181 80
all 4182
imp 4183 80
+ 4117 382
= 4185 991
+ 4120 108
= 4187 991
imp 4188 200
imp 4186 4189
imp 4184 4190
all 4191
s 933
+ 4193 1
= 4194 380
imp 4195 80
all 4196
imp 4197 80
+ 4131 677
= 4199 1306
imp 4200 4136
imp 4198 4201
all 4202
all 4203
spec 4148 108 4160
spec 4204 5 4205
spec 4192 123 4206
spec 4180 17 4207
mp 4068 4208 740
mp 4071 4209 740
mp 4077 4210 740
mp 4084 4168 4211
mp 4061 740 4212
+ 4069 5
= 4070 4214
= 2474 42
imp 4216 4061
= 2125 13
imp 4218 3955
all 4219
spec 46 108 740
spec 4220 5 4221
spec 4217 4069 4222
= 4174 1
= 933 1
= 4102 4176
refl 123
law 4227
subst 1651 123 17 4212 4228
refl 4076
law 4230
subst 4226 17 123 4229 4231
= 1 4102
subst 4233 4076 677 740 4231
subst 4225 4076 4214 4232 4234
subst 4224 677 4214 4235 740
mp 4215 4223 4236
mp 423 4213 4237
intro 4238
intro 4239
mp 4077 740 740
intro 4241
intro 4242
mp 4079 740 4243
intro 4244
dne 4245
mp 4077 4240 4246
intro 4247
mp 169 740 740
intro 4249
intro 4250
mp 4079 740 4251
intro 4252
dne 4253
mp 169 4248 4254
intro 4255
+ 3116 17
= 4257 933
imp 4258 80
imp 2562 4259
imp 4260 80
subst 4261 382 189 740 740
mp 4080 4256 4262
intro 4263
mp 4071 740 740
intro 4265
intro 4266
mp 4073 740 4267
intro 4268
dne 4269
mp 4071 4264 4270
intro 4271
mp 4068 740 740
intro 4273
intro 4274
mp 4073 740 4275
intro 4276
dne 4277
mp 4068 4272 4278
intro 4279
= 1234 5
imp 4281 80
all 4282
imp 4283 80
+ 3190 123
= 4285 933
imp 4286 80
imp 4284 4287
imp 4288 80
subst 4289 382 189 740 740
mp 4074 4280 4290
mp 4064 740 4291
intro 4292
gen 4293
mp 4037 4060 4294
intro 4295
dne 4296
intro 4297
intro 4298
gen 4299
gen 4300
gen 4301
gen 4302
gen 4303
gen 4304
mp 435 4034 4305
intro 4306
* 383 17
+ 4308 123
s 4309
+ 4310 1
= 4311 4309
imp 4312 80
all 4313
imp 4314 80
spec 177 389 740
* 383 5
+ 4317 108
+ 4318 1
= 4319 4309
imp 4320 80
all 4321
imp 4322 80
= 4311 4318
imp 4324 80
all 4325
imp 4326 80
* 1256 108
+ 4328 382
s 4329
+ 4330 1
* 1256 17
+ 4332 123
= 4331 4333
imp 4334 80
all 4335
imp 4336 80
+ 4333 1
= 4338 5
imp 4339 80
all 4340
imp 4341 80
= 4331 5
imp 4343 80
all 4344
imp 4345 80
imp 4342 4346
imp 4337 4347
* 4193 123
+ 4349 677
s 4350
+ 4351 1
= 4352 17
imp 4353 80
all 4354
imp 4355 80
= 4352 5
imp 4357 80
all 4358
imp 4359 80
imp 104 4360
imp 4356 4361
all 4362
s 389
spec 121 4364 740
spec 4363 392 4365
spec 4348 389 4366
+ 4308 383
+ 4368 1
= 4369 4318
imp 4370 80
all 4371
imp 4372 80
= 4311 4368
imp 4374 80
all 4375
imp 4376 80
+ 4328 1256
= 4331 4378
imp 4379 80
all 4380
imp 4381 80
+ 4378 1
= 4383 5
imp 4384 80
all 4385
imp 4386 80
imp 4387 4346
imp 4382 4388
+ 388 380
spec 4363 4390 4365
spec 4389 392 4391
+ 4308 380
+ 4393 1
= 4394 4368
imp 4395 80
all 4396
imp 4397 80
= 4311 4393
imp 4399 80
all 4400
imp 4401 80
+ 4328 383
= 4331 4403
imp 4404 80
all 4405
imp 4406 80
+ 4403 1
= 4408 5
imp 4409 80
all 4410
imp 4411 80
imp 4412 4346
imp 4407 4413
+ 388 293
spec 4363 4415 4365
spec 4414 4390 4416
= 4364 4415
= 4310 1
imp 4419 4346
spec 106 4364 740
spec 4420 4415 4421
= 1 4393
addS 388 108
law 4424
refl 4415
law 4426
subst 4423 4415 4364 4425 4427
mp 4418 4422 4428
mp 4402 4417 4429
+ 4308 1
= 4431 4308
imp 4432 80
all 4433
imp 4434 80
+ 4328 1
= 4436 4328
imp 4437 80
all 4438
imp 4439 80
+ 4328 5
= 4408 4441
imp 4442 80
all 4443
imp 4444 80
imp 4284 4445
imp 4440 4446
+ 4349 1
= 4448 4349
imp 4449 80
all 4450
imp 4451 80
+ 4349 17
+ 4453 1
+ 4349 5
= 4454 4455
imp 4456 80
all 4457
imp 4458 80
imp 104 4459
imp 4452 4460
all 4461
s 991
* 4463 382
+ 4464 1
= 4465 108
imp 4466 80
all 4467
imp 4468 80
+ 4464 17
+ 4470 1
= 4471 131
imp 4472 80
all 4473
imp 4474 80
imp 104 4475
imp 4469 4476
all 4477
all 4478
spec 140 388 740
spec 4479 388 4480
spec 4462 293 4481
spec 4447 380 4482
spec 88 388 740
mp 4435 4483 4484
mp 387 4485 740
mp 4398 4430 4486
mp 4377 4392 4487
+ 4317 1
= 4489 4318
imp 4490 80
all 4491
imp 4492 80
= 4369 4317
imp 4494 80
all 4495
imp 4496 80
= 4383 4332
imp 4498 80
all 4499
imp 4500 80
+ 4332 1
= 4502 5
imp 4503 80
all 4504
imp 4505 80
imp 4506 4387
imp 4501 4507
+ 4349 4193
+ 4509 1
= 4510 17
imp 4511 80
all 4512
imp 4513 80
= 4510 5
imp 4515 80
all 4516
imp 4517 80
imp 104 4518
imp 4514 4519
all 4520
spec 121 4390 740
spec 4521 391 4522
spec 4508 392 4523
* 383 164
+ 4525 1
= 4526 4317
imp 4527 80
all 4528
imp 4529 80
= 4369 4525
imp 4531 80
all 4532
imp 4533 80
* 1256 293
= 4383 4535
imp 4536 80
all 4537
imp 4538 80
+ 4535 1
= 4540 5
imp 4541 80
all 4542
imp 4543 80
imp 4544 4387
imp 4539 4545
* 380 6
spec 4521 4547 4522
spec 4546 391 4548
= 4390 4547
= 4368 1
imp 4551 4387
spec 106 4390 740
spec 4552 4547 4553
= 1 4525
mulS 380 5
law 4556
refl 4547
law 4558
subst 4555 4547 4390 4557 4559
mp 4550 4554 4560
mp 4534 4549 4561
= 1234 383
imp 4563 80
all 4564
imp 4565 80
= 1257 1256
imp 4567 80
all 4568
imp 4569 80
* 1256 5
= 4540 4571
imp 4572 80
all 4573
imp 4574 80
imp 2562 4575
imp 4570 4576
= 4194 4193
imp 4578 80
all 4579
imp 4580 80
* 4193 17
+ 4582 1
* 4193 5
= 4583 4584
imp 4585 80
all 4586
imp 4587 80
imp 104 4588
imp 4581 4589
all 4590
+ 4463 1
= 4592 108
imp 4593 80
all 4594
imp 4595 80
* 4463 17
+ 4597 1
= 4598 144
imp 4599 80
all 4600
imp 4601 80
imp 104 4602
imp 4596 4603
all 4604
all 4605
spec 153 380 740
spec 4606 380 4607
spec 4591 6 4608
spec 4577 1 4609
spec 88 380 740
mp 4566 4610 4611
mp 182 4612 740
mp 4530 4562 4613
mp 4497 4524 4614
= 392 392
spec 4491 17 740
refl 392
law 4618
mp 4616 4617 4619
intro 4620
mp 4493 4615 4621
mp 4373 4488 4622
mp 4327 4367 4623
= 392 389
= 4318 1
imp 4626 4342
spec 106 392 740
spec 4627 389 4628
= 1 4309
refl 389
law 4631
subst 4630 389 382 740 4632
subst 4626 382 389 4633 740
mp 4625 4629 4634
mp 4323 4624 4635
mp 4315 4316 4636
intro 4637
imp 200 80
spec 378 1 740
spec 377 5 4640
mp 4639 4641 740
mp 182 4638 4642
intro 4643
dne 4644
intro 4645
intro 4646
intro 4647
gen 4648
gen 4649
gen 4650
gen 4651
gen 4652
gen 4653
mp 402 4307 4654
intro 4655
imp 1470 80
spec 206 1 740
spec 205 5 4658
imp 2695 2527
spec 202 5 740
spec 4660 1 4661
mp 196 4662 740
mp 200 4659 4663
spec 3477 1 3478
subst 1470 1 5 740 1479
mp 100 4665 4666
mp 104 740 4667
intro 4668
mp 4657 4664 4669
intro 4670
gen 4671
gen 4672
mp 379 4656 4673
intro 4674
imp 3725 80
imp 422 80
all 4677
imp 4678 80
imp 846 4679
imp 4680 80
imp 842 4681
imp 4682 80
imp 4683 80
all 4684
imp 4685 80
spec 4684 5 740
imp 346 3860
imp 422 3789
all 4689
imp 3581 3803
all 4691
all 4692
spec 357 108 740
spec 4693 17 4694
spec 4690 5 4695
spec 4688 1 4696
mp 320 4697 740
mp 353 4687 4698
intro 4699
mp 4686 740 4700
intro 4701
gen 4702
mp 322 740 4703
intro 4704
dne 4705
mp 4676 740 4706
intro 4707
gen 4708
mp 325 3543 4709
intro 4710
dne 4711
mp 370 740 4712
intro 4713
imp 187 1120
+ 1179 1
= 4716 17
imp 4717 80
imp 376 4718
imp 4719 80
imp 4720 80
all 4721
imp 4722 80
imp 285 4723
imp 4724 80
imp 4715 4725
imp 4726 80
spec 368 0 740
mp 4715 740 1176
mp 4724 4729 3643
intro 4730
mp 4727 4728 4731
intro 4732
mp 370 740 4733
intro 4734
mp 188 4714 4735
intro 4736
dne 4737
gen 4738
gen 4739
mp 372 4675 4740
intro 4741
mp 332 740 3689
spec 347 1 740
mp 320 4744 740
intro 4745
intro 4746
mp 350 4743 4747
intro 4748
intro 4749
gen 4750
gen 4751
gen 4752
gen 4753
mp 358 4742 4754
intro 4755
spec 286 1 740
mp 285 4757 740
imp 3719 80
all 4759
imp 4760 80
imp 3732 80
all 4762
imp 4763 80
subst 463 5 189 740 1943
= 7 164
imp 4766 80
all 4767
imp 4768 80
+ 4120 5
= 4770 123
imp 4771 80
all 4772
imp 4773 80
imp 4774 80
imp 4769 4775
imp 4776 80
imp 4777 80
all 4778
spec 310 1 740
spec 309 17 4780
= 7 380
imp 4782 80
all 4783
imp 4784 80
+ 4131 1
= 4786 382
imp 4787 80
imp 4785 4788
imp 4789 80
imp 4790 80
all 4791
imp 4792 80
imp 4793 80
all 4794
imp 4795 80
= 7 383
imp 4797 80
all 4798
imp 4799 80
+ 388 1
= 4801 677
imp 4802 80
imp 4800 4803
imp 4804 80
imp 4805 80
all 4806
imp 4807 80
imp 4808 80
all 4809
imp 4810 80
spec 4809 1 740
= 165 293
imp 4813 80
all 4814
imp 4815 80
imp 4816 4772
imp 4817 80
spec 4791 5 740
mp 4816 740 740
mp 4771 4820 740
intro 4821
mp 4818 4819 4822
intro 4823
mp 4793 4812 4824
intro 4825
mp 4811 740 4826
intro 4827
gen 4828
mp 4773 740 4829
intro 4830
dne 4831
intro 4832
mp 4774 740 740
intro 4834
intro 4835
mp 4776 740 4836
intro 4837
dne 4838
mp 4774 4833 4839
intro 4840
mp 4769 740 740
intro 4842
intro 4843
mp 4776 740 4844
intro 4845
dne 4846
mp 4769 4841 4847
intro 4848
mp 4777 4849 740
mp 4796 740 4850
intro 4851
gen 4852
mp 4779 4781 4853
intro 4854
dne 4855
subst 4764 189 5 4765 4856
mp 4761 740 4857
intro 4858
gen 4859
mp 192 4758 4860
intro 4861
dne 4862
intro 4863
gen 4864
gen 4865
mp 329 4756 4866
intro 4867
= 299 164
imp 4869 80
all 4870
imp 4871 80
imp 4872 80
imp 297 4873
imp 4874 80
imp 4875 80
all 4876
imp 4877 80
imp 309 4878
all 4879
= 4770 0
imp 4881 80
all 4882
imp 4883 80
imp 4884 80
imp 4769 4885
imp 4886 80
imp 4887 80
all 4888
imp 4889 80
ind 309
+ 55 0
= 4892 0
imp 4893 80
all 4894
imp 4895 80
imp 4896 80
imp 291 4897
imp 4898 80
spec 4888 0 740
spec 291 1 740
mp 291 740 4901
* 189 0
+ 4903 0
= 4904 0
spec 4894 0 740
* 6 0
+ 4907 0
= 4908 1
mul0 189
law 4910
add0 4903
law 4912
subst 4909 4903 0 4911 4913
mp 4905 4906 4914
intro 4915
mp 4896 4902 4916
intro 4917
mp 4899 4900 4918
intro 4919
mp 4890 4891 4920
+ 391 5
= 4922 293
imp 4923 80
all 4924
imp 4925 80
imp 4926 80
imp 4785 4927
imp 4928 80
imp 4929 80
all 4930
imp 4931 80
mp 303 740 740
intro 4933
intro 4934
mp 305 740 4935
intro 4936
dne 4937
* 383 1
+ 4939 5
= 4940 380
imp 4941 80
all 4942
imp 4943 80
imp 4944 80
imp 4800 4945
imp 4946 80
imp 4947 80
all 4948
imp 4949 80
= 6 293
imp 4951 80
s 164
+ 4953 1
= 4954 380
imp 4955 80
all 4956
imp 4957 80
+ 391 164
= 4959 293
imp 4960 80
all 4961
imp 4962 80
imp 4963 80
imp 4958 4964
imp 4965 80
spec 4948 6 740
= 165 380
imp 4968 80
all 4969
imp 4970 80
= 164 1
imp 4972 80
s 293
+ 4974 1
= 4975 5
imp 4976 80
all 4977
imp 4978 80
imp 4973 4979
imp 2562 4980
spec 206 6 740
spec 4981 293 4982
mp 4971 4983 740
mp 4952 4984 740
mp 4958 740 4985
+ 298 6
= 4987 164
spec 4961 1 740
+ 388 164
= 4990 1
s 299
+ 388 17
s 4993
= 4994 189
refl 4992
law 4996
subst 4995 299 17 740 4997
addS 298 5
law 4999
subst 4991 4992 164 4998 5000
mp 4988 4989 5001
intro 5002
mp 4963 4986 5003
intro 5004
mp 4966 4967 5005
intro 5006
mp 4950 740 5007
intro 5008
+ 391 0
= 5010 293
imp 5011 80
all 5012
imp 5013 80
imp 5014 80
imp 4046 5015
imp 5016 80
spec 4948 0 740
spec 291 108 740
mp 4046 740 5019
* 293 189
+ 5021 0
= 5022 164
spec 5012 189 740
+ 4547 0
= 5025 1
+ 298 293
= 4390 1
+ 61 1
+ 61 164
= 5029 5030
= 1 380
= 1 164
refl 6
law 5034
subst 5033 6 293 740 5035
refl 293
law 5037
subst 5032 293 6 5036 5038
+ 55 6
refl 5040
law 5041
subst 5031 6 293 5039 5042
subst 5028 4987 164 5001 5043
mulS 293 1
law 5045
add0 5021
law 5047
subst 5026 5021 5027 5046 5048
subst 5026 5027 164 5044 5049
mp 5023 5024 5050
intro 5051
mp 5014 5020 5052
intro 5053
mp 5017 5018 5054
intro 5055
mp 4950 740 5056
intro 5057
mp 4952 5009 5058
intro 5059
dne 5060
mp 4950 740 5061
intro 5062
gen 5063
mp 302 4938 5064
intro 5065
dne 5066
intro 5067
mp 297 740 740
intro 5069
intro 5070
mp 305 740 5071
intro 5072
dne 5073
mp 297 5068 5074
mp 4932 740 5075
intro 5076
gen 5077
mp 308 740 5078
intro 5079
dne 5080
intro 5081
gen 5082
mp 4880 4921 5083
gen 5084
mp 311 4868 5085
intro 5086
gen 3673
mp 292 5087 5088
intro 5089
spec 194 1 740
mp 188 5091 3641
intro 5092
gen 5093
mp 287 5090 5094
intro 5095
= 592 2599
imp 5097 80
all 5098
imp 5099 80
imp 5100 80
all 5101
imp 5102 80
= 1679 1551
imp 5104 80
all 5105
imp 5106 80
imp 5107 80
all 5108
imp 5109 80
spec 5108 1 740
= 260 258
spec 5098 5 740
+ 123 1239
= 1 5114
refl 258
law 5116
subst 5115 258 260 740 5117
mp 5112 5113 5118
intro 5119
mp 5100 5111 5120
intro 5121
mp 5110 740 5122
intro 5123
gen 5124
mp 263 740 5125
intro 5126
dne 5127
mp 5103 740 5128
intro 5129
gen 5130
mp 266 740 5131
intro 5132
dne 5133
intro 5134
gen 5135
gen 5136
gen 5137
mp 280 5096 5138
intro 5139
= 259 108
imp 5141 80
all 5142
imp 5143 80
+ 108 142
= 259 5145
imp 5146 80
all 5147
imp 5148 80
= 259 142
imp 5150 80
all 5151
imp 5152 80
= 514 2793
imp 5154 80
all 5155
imp 5156 80
= 514 123
imp 5158 80
all 5159
imp 5160 80
imp 5157 5161
imp 2837 5162
= 680 18
imp 5164 80
all 5165
imp 5166 80
= 680 17
imp 5168 80
all 5169
imp 5170 80
imp 5167 5171
imp 2878 5172
all 5173
spec 239 108 740
spec 5174 17 5175
spec 5163 144 5176
= 144 144
spec 5151 5 740
refl 144
law 5180
mp 5178 5179 5181
intro 5182
mp 5153 5177 5183
= 218 241
spec 5147 1 740
= 257 1
= 1 5145
refl 241
law 5189
subst 5188 241 242 740 5190
+ 0 257
= 1 5192
= 5192 1
+ 0 3116
spec 3 3116 740
= 5192 2
* 1 123
= 259 5198
spec 63 108 740
spec 5199 1 5200
refl 242
law 5202
subst 5197 218 3116 5201 5203
subst 5194 5195 3116 5196 5204
subst 5193 242 3116 5205 5203
subst 5187 3116 242 5206 5201
subst 5187 242 241 5191 5207
mp 5185 5186 5208
intro 5209
mp 5149 5184 5210
mp 5144 740 5211
intro 5212
gen 5213
mp 245 740 5214
intro 5215
dne 5216
mp 222 740 5217
intro 5218
gen 5219
mp 248 740 5220
intro 5221
dne 5222
intro 5223
gen 5224
gen 5225
mp 256 5140 5226
intro 5227
= 218 2628
imp 5229 80
all 5230
imp 5231 80
= 259 17
imp 5233 80
all 5234
imp 5235 80
= 259 18
imp 5237 80
all 5238
imp 5239 80
imp 5240 1092
imp 5236 5241
= 514 17
imp 5243 80
all 5244
imp 5245 80
= 514 18
imp 5247 80
all 5248
imp 5249 80
imp 5250 2837
imp 5246 5251
all 5252
spec 234 17 740
spec 5253 1 5254
spec 5242 5 5255
mp 230 5256 740
spec 2580 1 3823
subst 1092 8 13 5258 740
mp 5232 5257 5259
intro 5260
intro 5261
gen 5262
gen 5263
gen 5264
mp 240 5228 5265
intro 5266
= 259 545
imp 5268 80
all 5269
= 514 108
imp 5271 80
all 5272
imp 5273 80
+ 3013 1
= 5275 123
imp 5276 80
all 5277
imp 5278 80
spec 83 123 740
subst 2878 0 17 3685 5280
intro 5281
= 109 0
imp 5283 80
all 5284
imp 5285 80
spec 216 17 740
+ 0 123
= 2736 5288
imp 5289 80
all 5290
imp 5291 80
+ 0 5
= 3223 5293
imp 5294 80
all 5295
imp 5296 80
= 124 0
imp 5298 80
all 5299
imp 5300 80
imp 5297 5301
+ 2806 1
= 5303 18
imp 5304 80
all 5305
imp 5306 80
imp 5307 3403
all 5308
spec 162 17 740
spec 5309 0 5310
spec 5302 108 5311
= 5275 5288
imp 5313 80
all 5314
imp 5315 80
= 2736 3013
imp 5317 80
all 5318
imp 5319 80
+ 382 123
= 2750 5321
imp 5322 80
all 5323
imp 5324 80
+ 5321 1
= 5326 5
imp 5327 80
all 5328
imp 5329 80
imp 5330 2762
imp 5325 5331
+ 0 108
spec 2777 545 2778
spec 5332 5333 5334
= 513 545
= 2735 1
imp 5337 2762
spec 106 513 740
spec 5338 545 5339
= 1 3013
spec 2475 17 2476
refl 545
law 5343
subst 5341 545 513 5342 5344
mp 5336 5340 5345
mp 5320 5335 5346
= 124 5288
imp 5348 80
all 5349
imp 5350 80
= 5326 382
imp 5352 80
all 5353
imp 5354 80
imp 2792 5330
imp 5355 5356
+ 677 382
+ 5358 1
= 5359 17
imp 5360 80
all 5361
imp 5362 80
= 5359 5
imp 5364 80
all 5365
imp 5366 80
imp 104 5367
imp 5363 5368
all 5369
spec 121 545 740
spec 5370 108 5371
spec 5357 5333 5372
mp 5279 5373 740
= 108 5333
imp 1250 2792
spec 106 108 740
spec 5376 5333 5377
= 1 5288
spec 3 108 740
refl 5333
law 5381
subst 5379 5333 108 5380 5382
mp 5375 5378 5383
mp 5351 5374 5384
mp 5316 5347 5385
mp 5292 5312 5386
mp 5286 5287 5387
mp 330 5282 5388
intro 5389
= 1245 123
imp 5391 80
all 5392
imp 5393 80
= 5275 511
imp 5395 80
all 5396
imp 5397 80
= 5326 3174
imp 5399 80
all 5400
imp 5401 80
+ 3174 1
= 5403 5
imp 5404 80
all 5405
imp 5406 80
imp 5407 5330
imp 5402 5408
spec 5370 259 5371
spec 5409 108 5410
= 545 259
= 3013 1
imp 5413 5330
spec 106 545 740
spec 5414 259 5415
= 1 511
refl 259
law 5418
subst 5417 259 545 740 5419
mp 5412 5416 5420
mp 5398 5411 5421
= 3508 123
imp 5423 80
all 5424
imp 5425 80
= 1245 1239
imp 5427 80
all 5428
imp 5429 80
= 5403 1262
imp 5431 80
all 5432
imp 5433 80
+ 1262 1
= 5435 5
imp 5436 80
all 5437
imp 5438 80
imp 5439 5407
imp 5434 5440
+ 2082 1
= 5442 17
imp 5443 80
all 5444
imp 5445 80
= 5442 5
imp 5447 80
all 5448
imp 5449 80
imp 104 5450
imp 5446 5451
all 5452
spec 121 259 740
spec 5453 257 5454
spec 5441 108 5455
= 2136 677
imp 5457 80
all 5458
imp 5459 80
= 5403 678
imp 5461 80
all 5462
imp 5463 80
imp 104 5464
imp 5460 5465
= 2384 933
imp 5467 80
all 5468
imp 5469 80
+ 2090 1
= 5471 992
imp 5472 80
all 5473
imp 5474 80
imp 104 5475
imp 5470 5476
all 5477
= 2439 108
imp 5479 80
all 5480
imp 5481 80
+ 2087 1
= 5483 144
imp 5484 80
all 5485
imp 5486 80
imp 104 5487
imp 5482 5488
all 5489
all 5490
spec 153 123 740
spec 5491 123 5492
spec 5478 1 5493
spec 5466 5 5494
spec 88 123 740
mp 2803 5495 5496
mp 200 5497 4663
mp 5430 5456 5498
= 257 108
= 1239 1
imp 5501 5439
spec 106 257 740
spec 5502 108 5503
mp 5500 5504 740
mp 5426 5499 5505
mp 5394 5422 5506
mp 5279 5390 5507
mp 5274 740 5508
intro 5509
= 680 123
imp 5511 80
all 5512
imp 5513 80
spec 5512 1 740
= 2599 3013
+ 1 678
= 5517 2474
= 678 123
imp 5518 5519
+ 1 2090
= 5521 13
= 2090 5
imp 5522 5523
all 5524
spec 46 514 740
spec 5525 108 5526
spec 5520 123 5527
= 679 1
+ 1239 514
+ 1262 678
= 5531 1
* 382 25
* 677 131
= 5534 1
= 5534 680
refl 5533
law 5537
subst 5536 25 5 740 5538
subst 5535 511 3013 740 5539
= 1 5534
* 677 109
+ 1262 680
= 5542 5543
* 933 8
+ 992 994
= 5545 5546
all 5547
spec 71 382 740
spec 5548 17 5549
spec 5544 1 5550
subst 5541 5533 5530 5551 5538
subst 5532 5533 3013 5540 5552
= 679 5517
= 1 1262
refl 1239
law 5556
subst 5555 1239 123 740 5557
refl 2599
law 5559
subst 5554 123 1239 5558 5560
subst 5529 5530 3013 5553 5561
mp 5516 5528 5562
mp 5271 5515 5563
intro 5564
mp 5514 740 5565
intro 5566
gen 5567
mp 103 740 5568
intro 5569
dne 5570
mp 5274 740 5571
intro 5572
mp 196 5510 5573
intro 5574
dne 5575
mp 5274 740 5576
intro 5577
gen 5578
mp 5270 740 5579
intro 5580
dne 5581
mp 5236 740 5582
intro 5583
gen 5584
mp 221 740 5585
intro 5586
dne 5587
intro 5588
intro 5589
gen 5590
gen 5591
gen 5592
mp 235 5267 5593
intro 5594
spec 210 1 740
spec 209 0 5596
mp 215 5597 740
mp 93 5598 3418
intro 5599
gen 5600
mp 217 5595 5601
intro 5602
spec 2575 1 2576
spec 2634 5 5604
imp 425 2562
imp 117 5606
spec 206 5 740
spec 5607 1 5608
mp 104 5609 740
mp 183 5610 740
mp 182 5605 5611
mp 200 5612 740
mp 2659 2660 5613
intro 5614
dne 5615
intro 5616
intro 5617
gen 5618
gen 5619
mp 211 5603 5620
intro 5621
mp 188 5091 740
= 381 108
imp 5624 80
all 5625
imp 5626 80
spec 5625 1 740
+ 380 5
= 5629 1
= 1 129
refl 131
law 5632
subst 5631 131 17 740 5633
subst 436 17 131 5634 3684
= 5629 124
+ 51 2181
+ 108 189
+ 123 6
= 1 5639
= 5639 1
+ 108 281
+ 51 5
+ 123 5643
= 5644 1
+ 51 109
+ 51 2793
= 5647 281
spec 2475 1 2476
refl 5646
law 5650
subst 5648 109 2181 5649 5651
+ 123 281
+ 51 124
= 5653 5654
+ 382 8
+ 5 2124
= 5656 5657
all 5658
spec 34 108 740
spec 5659 51 5660
spec 5655 1 5661
subst 5645 5646 5637 5652 5662
= 5639 124
= 6 1
+ 1 51
spec 15 1 740
spec 14 51 5667
+ 5 51
= 1 5669
= 5669 1
s 1189
s 3022
= 5673 189
add0 1
law 5675
refl 5672
law 5677
subst 5674 1189 1 5676 5678
addS 1 0
law 5680
subst 5671 5672 189 5679 5681
refl 5666
law 5683
subst 5670 5666 189 5682 5684
subst 5665 5666 281 5668 5685
refl 5638
law 5687
subst 5664 189 281 5686 5688
subst 5641 5642 5637 5663 5689
subst 5640 5638 5637 5690 5688
+ 51 108
+ 5692 1
+ 51 123
+ 5694 5
= 5695 1
+ 5694 1
= 5697 5654
+ 5643 1
+ 51 8
= 5699 5700
all 5701
spec 23 51 740
spec 5702 108 5703
spec 5698 1 5704
subst 5696 5646 5637 5652 5705
= 5629 13
= 380 1
+ 108 51
spec 2475 51 2476
+ 123 51
= 1 5711
= 5711 1
s 1974
s 3057
= 5715 189
refl 5714
law 5717
subst 5716 1974 108 1976 5718
addS 108 0
law 5720
subst 5713 5714 293 5719 5721
refl 5709
law 5723
subst 5712 5709 293 5722 5724
subst 5708 5709 5692 5710 5725
refl 403
law 5727
subst 5707 293 5692 5726 5728
subst 5630 5693 5637 5706 5729
subst 5630 5637 5638 5691 5730
subst 5636 189 5 4765 5731
subst 5630 131 17 5635 5732
mp 2629 5628 5733
intro 5734
mp 5627 740 5735
intro 5736
gen 5737
mp 192 5623 5738
intro 5739
dne 5740
mp 2632 740 5741
intro 5742
= 108 109
subst 5744 0 1 2919 2925
subst 2911 25 5 740 5745
mp 37 740 5746
intro 5747
dne 5748
mp 2632 740 5749
intro 5750
mp 188 5743 5751
intro 5752
dne 5753
mp 2632 740 5754
intro 5755
gen 5756
mp 103 740 5757
intro 5758
dne 5759
intro 5760
intro 5761
gen 5762
gen 5763
mp 207 5622 5764
intro 5765
imp 182 80
= 8 164
imp 5768 80
all 5769
imp 5770 80
imp 5767 5771
all 5772
imp 202 5773
all 5774
imp 93 80
imp 5776 215
all 5777
ind 202
mp 93 740 3418
intro 5780
dne 5781
intro 5782
gen 5783
mp 5778 5779 5784
= 25 293
imp 5786 80
all 5787
imp 5788 80
= 8 380
imp 5790 80
all 5791
imp 5792 80
spec 171 1 740
spec 170 17 5794
imp 2558 80
imp 5796 4109
spec 5797 1 740
imp 2558 4068
spec 171 17 740
spec 5799 1 5800
mp 117 5801 740
subst 2572 189 5 4765 5802
mp 2632 740 5803
intro 5804
mp 2695 5798 5805
mp 2527 5795 5806
subst 5793 189 5 4765 5807
mp 5789 740 5808
intro 5809
gen 5810
mp 192 5623 5811
intro 5812
dne 5813
mp 5771 740 5814
intro 5815
= 8 293
imp 5817 80
all 5818
imp 5819 80
spec 93 6 740
subst 5820 0 1 2919 5821
mp 5771 740 5822
intro 5823
mp 188 5816 5824
intro 5825
dne 5826
intro 5827
gen 5828
intro 5829
gen 5830
mp 5775 5785 5831
mp 203 5766 5832
intro 5833
= 189 0
imp 5835 80
= 6 189
imp 5837 80
all 5838
imp 5839 80
imp 5836 5840
imp 194 5841
all 5842
imp 1120 80
= 0 189
imp 5845 80
all 5846
imp 5847 80
imp 5844 5848
ind 194
mp 1120 740 1175
intro 5851
dne 5852
intro 5853
mp 5849 5850 5854
= 189 189
spec 5838 1 740
refl 189
law 5858
mp 5856 5857 5859
intro 5860
intro 5861
intro 5862
gen 5863
mp 5843 5855 5864
mp 195 5834 5865
intro 5866
mp 182 5605 740
spec 106 1 740
spec 105 5 5869
mp 1470 5870 1944
mp 200 5868 5871
mp 2659 2660 5872
intro 5873
intro 5874
gen 5875
gen 5876
mp 186 5867 5877
intro 5878
nz 1
law 5880
+ 5 189
= 5882 3022
+ 1 6
= 5884 1189
= 6 0
imp 5885 5886
+ 1 164
= 5888 13
= 164 5
imp 5889 5890
all 5891
spec 46 189 740
spec 5892 0 5893
spec 5887 5 5894
+ 17 6
= 5896 1
+ 164 5
= 5898 1
subst 5899 5 3022 3028 740
+ 51 13
= 1 5898
+ 51 17
+ 5903 5
= 5904 1
+ 51 18
= 5906 281
refl 5700
law 5908
subst 5907 8 13 5258 5909
+ 5903 1
+ 51 25
= 5911 5912
spec 5702 5 5703
spec 5913 1 5914
subst 5905 5700 5901 5910 5915
= 5898 13
spec 2580 51 3823
+ 17 51
= 1 5919
= 5919 1
s 1963
= 5922 189
refl 5673
law 5924
subst 5923 3022 5 3025 5925
addS 5 0
law 5927
subst 5921 5673 6 5926 5928
refl 5669
law 5930
subst 5920 5669 6 5929 5931
subst 4972 5669 5643 5918 5932
refl 7
law 5934
subst 5917 6 5643 5933 5935
subst 5899 5699 5901 5916 5936
subst 5902 7 5901 5937 5935
+ 5 281
+ 17 5643
= 5940 1
+ 17 281
= 5942 5912
+ 108 8
+ 5 109
= 5944 5945
all 5946
spec 34 5 740
spec 5947 51 5948
spec 5943 1 5949
subst 5941 5700 5901 5910 5950
= 5896 25
refl 5882
law 5953
subst 5952 189 281 5686 5954
subst 5897 5939 5901 5951 5955
subst 5897 5901 7 5938 5956
subst 5897 7 3022 5900 5957
mp 5883 5895 5958
mp 5835 5881 5959
mp 80 740 5960
intro 5961
gen 5962
mp 175 740 5963
intro 5964
dne 5965
intro 5966
gen 5967
mp 178 5879 5968
intro 5969
spec 4098 1 740
+ 293 5
= 5972 189
subst 463 5 25 2897 1943
= 5972 1
+ 51 42
s 25
s 131
= 1 5978
= 5978 1
+ 42 51
+ 572 51
= 5982 1
+ 1 5903
= 5939 5700
spec 34 1 740
spec 33 51 5986
spec 5985 17 5987
+ 1 5919
+ 5 5709
= 5990 8
spec 2182 51 2183
refl 5989
law 5993
subst 5991 5919 5903 5992 5994
= 2661 5945
spec 23 1 740
spec 22 17 5997
spec 5996 51 5998
subst 5983 5989 5984 5995 5999
subst 5983 5984 5976 5988 6000
s 42
= 1 5982
+ 42 0
s 6004
+ 572 0
s 6006
= 6007 189
add0 42
law 6009
refl 6005
law 6011
subst 6008 6004 42 6010 6012
addS 42 0
law 6014
subst 5983 6005 6002 6013 6015
refl 5981
law 6017
subst 6003 5981 6002 6016 6018
= 5978 189
refl 5977
law 6021
subst 6020 25 42 2184 6022
subst 5980 6002 5981 6019 6023
subst 5980 5981 5976 6001 6024
subst 5979 5977 5976 6025 6022
+ 5692 5
= 6027 1
+ 51 131
= 6029 281
refl 5912
law 6031
subst 6030 25 42 2184 6032
= 5693 5646
spec 5702 17 5703
spec 6034 1 6035
subst 6028 5912 5976 6033 6036
= 5972 13
= 293 1
= 1 5709
= 5709 1
= 5714 189
refl 5922
law 6043
subst 6042 1963 17 1965 6044
addS 17 0
law 6046
subst 6041 5922 164 6045 6047
refl 5919
law 6049
subst 6040 5919 164 6048 6050
subst 6039 5919 5903 5992 6051
refl 165
law 6053
subst 6038 164 5903 6052 6054
subst 5975 5911 5976 6037 6055
subst 5975 5976 5977 6026 6056
subst 5973 25 5 5974 6057
mp 166 5971 6058
intro 6059
mp 4100 740 6060
intro 6061
gen 6062
mp 103 740 6063
intro 6064
dne 6065
intro 6066
gen 6067
gen 6068
mp 172 5970 6069
intro 6070
spec 126 1 740
+ 109 5
= 6073 18
= 3223 109
= 2793 108
imp 6075 6076
= 2805 8
= 2804 5
imp 6078 6079
all 6080
spec 40 109 740
spec 6081 17 6082
spec 6077 5 6083
+ 2793 17
= 6085 1
+ 1 572
+ 129 5
= 1 6088
= 6088 1
+ 510 5
= 6091 1
+ 5 2181
spec 5947 1 5948
spec 32 108 6094
+ 17 2793
= 6096 25
refl 5945
law 6098
subst 6097 109 2181 5649 6099
+ 17 124
= 2670 6101
= 155 5944
all 6103
spec 23 5 740
spec 6104 108 6105
spec 6102 1 6106
subst 6092 5945 6093 6100 6107
subst 6092 6093 6087 6095 6108
= 6088 13
refl 155
law 6111
subst 6110 131 572 2477 6112
subst 6090 2661 6087 6109 6113
subst 6089 155 6087 6114 6112
+ 2181 5
+ 2532 17
= 6117 1
+ 1 131
+ 5 129
= 6120 8
refl 6119
law 6122
subst 6121 131 572 2477 6123
+ 2532 1
= 6125 3206
spec 22 108 5997
spec 6126 5 6127
subst 6118 6119 6087 6124 6128
= 6085 42
refl 6073
law 6131
subst 6130 109 2181 5649 6132
subst 6086 6116 6087 6129 6133
subst 6086 6087 155 6115 6134
subst 6086 155 18 740 6135
mp 6074 6084 6136
mp 110 6072 6137
intro 6138
mp 128 740 6139
intro 6140
gen 6141
mp 158 740 6142
intro 6143
dne 6144
intro 6145
gen 6146
gen 6147
gen 6148
mp 163 6071 6149
intro 6150
* 382 108
+ 6152 1
= 6153 142
imp 6154 80
all 6155
imp 6156 80
* 677 123
+ 6158 1
= 6159 6152
imp 6160 80
all 6161
imp 6162 80
* 5 108
+ 6164 259
+ 6152 6165
= 6166 142
spec 6161 6165 740
* 17 123
+ 6169 61
+ 6158 6170
= 6171 3116
= 1 2818
refl 2806
law 6174
subst 6173 2806 123 740 6175
subst 1651 123 2806 6176 4228
* 2818 5
+ 6169 6178
+ 6158 6179
* 2818 1
= 6180 6181
= 1 2793
refl 109
law 6184
subst 6183 109 17 740 6185
subst 436 17 109 6186 3684
= 6180 1
* 108 382
+ 6164 6189
+ 3190 6190
+ 61 6191
* 2806 109
* 2818 2793
= 1 6194
= 6194 1
* 2539 2181
+ 17 677
* 6198 2532
= 6199 1
+ 61 6164
+ 3190 6189
+ 6201 6202
* 5 17
+ 6204 6169
* 123 677
+ 3196 6206
+ 6205 6207
= 6208 1
+ 6164 6202
+ 61 6210
+ 6169 6207
+ 6204 6212
+ 6204 1
= 6213 6214
+ 6169 3201
+ 6169 1
+ 3196 6217
= 6216 6218
+ 6189 8
+ 6189 1
+ 5 6221
= 6220 6222
all 6223
spec 34 6164 740
spec 6224 3190 6225
spec 6219 6189 6226
refl 6211
law 6228
subst 6215 6210 6191 6227 6229
+ 6205 1
+ 6204 6217
= 6231 6232
* 17 108
+ 6234 5
+ 6235 1
+ 6234 8
= 6236 6237
all 6238
spec 23 61 740
spec 6239 6164 6240
spec 6233 6202 6241
subst 6209 6211 6192 6230 6242
* 5 2181
* 382 2181
+ 6244 6245
* 17 2532
* 677 2532
+ 6247 6248
= 6249 1
+ 6201 6245
+ 6205 6248
= 6252 6231
= 6248 1
+ 514 6152
+ 678 6158
= 6256 1
+ 3190 6152
+ 3196 6158
= 6259 3201
spec 3233 108 3234
refl 6258
law 6262
subst 6260 6152 6189 6261 6263
+ 1 6158
= 6256 6265
refl 6255
law 6267
subst 6266 514 3190 3235 6268
subst 6257 6258 6202 6264 6269
* 677 8
+ 678 680
= 6271 6272
spec 5548 1 5549
spec 6273 108 6274
subst 6254 6255 6202 6270 6275
refl 6251
law 6277
subst 6253 6245 6202 6276 6278
+ 1 6248
= 6249 6280
= 6247 1
+ 56 6164
+ 66 6169
+ 1 6169
= 6284 6285
= 67 3109
spec 63 5 740
spec 6287 1 6288
refl 6283
law 6290
subst 6286 56 61 6289 6291
* 108 8
+ 144 218
= 6293 6294
all 6295
spec 71 5 740
spec 6296 1 6297
spec 69 108 6298
subst 6282 6283 6201 6292 6299
refl 6246
law 6301
subst 6281 6244 6201 6300 6302
subst 6250 6251 6203 6279 6303
* 6198 1
+ 67 680
= 6305 6306
* 131 1
+ 218 56
= 6308 6309
all 6310
spec 77 5 740
spec 6311 382 6312
spec 6307 2181 6313
subst 6200 6246 6203 6304 6314
subst 6200 6203 6192 6243 6315
* 2539 109
* 6198 2793
= 6318 6305
refl 6317
law 6320
subst 6319 109 2181 5649 6321
* 1 2793
= 6194 6323
spec 2254 5 2255
refl 6193
law 6326
subst 6324 2806 2539 6325 6327
subst 6196 6317 6197 6322 6328
subst 6196 6197 6192 6316 6329
subst 6195 6193 6192 6330 6327
+ 3190 6164
+ 61 6332
+ 6189 6333
+ 3196 6169
+ 6204 6335
+ 6206 6336
= 6337 1
+ 6189 6332
+ 61 6339
+ 6206 6335
+ 6204 6341
= 6342 6214
= 6341 1
+ 6189 6164
+ 3190 6345
+ 6206 6169
+ 3196 6347
= 6348 3201
+ 6206 1
+ 1 6206
= 6350 6351
spec 15 6189 740
spec 6352 6164 6353
refl 6346
law 6355
subst 6349 6345 6190 6354 6356
+ 6206 3201
+ 3196 6350
= 6358 6359
* 382 933
+ 6361 8
+ 6361 1
+ 5 6363
= 6362 6364
all 6365
spec 34 6189 740
spec 6366 3190 6367
spec 6360 6164 6368
subst 6344 6346 6191 6357 6369
refl 6340
law 6371
subst 6343 6339 6191 6370 6372
+ 6206 6214
+ 6204 6350
= 6374 6375
spec 6366 61 6367
spec 6376 6332 6377
subst 6338 6340 6192 6373 6378
* 2806 1
+ 6164 6380
+ 6189 6381
+ 6206 6179
= 6383 6350
= 6179 1
+ 61 3190
+ 6164 6386
+ 6204 3196
+ 6169 6388
= 6389 1
+ 6164 3190
+ 61 6391
+ 6169 3196
+ 6204 6393
= 6394 6214
= 6217 6285
spec 15 6164 740
spec 6396 3190 6397
refl 6392
law 6399
subst 6395 6391 6332 6398 6400
+ 6169 6214
= 6402 6232
spec 6224 61 6225
spec 6403 3190 6404
subst 6390 6392 6333 6401 6405
= 6179 6217
= 6178 1
* 2539 1
* 6198 5
= 6410 1
+ 56 514
+ 66 678
= 6413 1
+ 61 514
+ 6204 678
= 6416 6214
refl 6415
law 6418
subst 6417 514 3190 3235 6419
= 6413 5517
refl 6412
law 6422
subst 6421 56 61 6289 6423
subst 6414 6415 6386 6420 6424
spec 6307 1 6313
subst 6411 6412 6386 6425 6426
= 6178 61
refl 6380
law 6429
subst 6428 2806 2539 6325 6430
subst 6408 6409 6386 6427 6431
refl 6381
law 6433
subst 6407 6380 6386 6432 6434
subst 6385 6387 6333 6406 6435
refl 6382
law 6437
subst 6384 6381 6333 6436 6438
+ 1 6179
= 6180 6440
+ 6152 6381
refl 6442
law 6443
subst 6441 6152 6189 6261 6444
subst 6188 6382 6334 6439 6445
subst 6188 6334 6192 6379 6446
subst 6188 6192 6193 6331 6447
subst 6182 109 17 6187 6448
subst 6172 2806 123 6177 6449
mp 6167 6168 6450
intro 6451
mp 6163 740 6452
intro 6453
gen 6454
mp 112 740 6455
intro 6456
dne 6457
mp 6157 740 6458
intro 6459
gen 6460
mp 127 740 6461
intro 6462
dne 6463
intro 6464
intro 6465
gen 6466
gen 6467
gen 6468
gen 6469
mp 154 6151 6470
intro 6471
+ 382 108
+ 6473 1
= 6474 129
imp 6475 80
all 6476
imp 6477 80
+ 677 123
+ 6479 1
= 6480 6473
imp 6481 80
all 6482
imp 6483 80
+ 6473 8
= 6485 129
spec 6482 8 740
+ 6479 18
= 6488 2181
= 6488 2819
= 6488 1
+ 5 3154
+ 1 6492
+ 2806 109
+ 2818 2793
= 1 6495
= 6495 1
+ 2539 2181
+ 6198 2532
= 6499 1
+ 1 3154
+ 5 6501
spec 32 3154 6094
+ 382 2181
+ 5 6504
+ 677 2532
+ 17 6506
= 6507 25
= 6506 1
+ 1 6473
+ 5 6479
= 6511 8
spec 2254 108 2255
refl 6510
law 6514
subst 6512 6473 3154 6513 6515
+ 933 8
+ 5 2384
= 6517 6518
all 6519
spec 34 382 740
spec 6520 1 6521
spec 2138 108 6522
subst 6509 6510 6501 6516 6523
refl 6505
law 6525
subst 6508 6504 6501 6524 6526
+ 6198 1
+ 17 2136
= 6528 6529
spec 6104 382 6105
spec 6530 2181 6531
subst 6500 6505 6502 6527 6532
subst 6500 6502 6493 6503 6533
+ 2539 109
+ 6198 2793
= 6536 6528
refl 6535
law 6538
subst 6537 109 2181 5649 6539
+ 1 2793
= 6495 6541
refl 6494
law 6543
subst 6542 2806 2539 6325 6544
subst 6497 6535 6498 6540 6545
subst 6497 6498 6493 6534 6546
subst 6496 6494 6493 6547 6544
+ 3154 13
+ 3164 2628
= 6550 1
+ 1 2539
+ 108 6552
+ 5 6198
+ 123 6554
= 6555 1
+ 108 2539
+ 1 6557
+ 123 6198
+ 5 6559
= 6560 8
+ 123 25
= 6562 6101
spec 5659 5 5660
spec 6563 382 6564
refl 6558
law 6566
subst 6561 6557 6492 6565 6567
spec 5659 1 5660
spec 3207 2539 6569
subst 6556 6558 6493 6568 6570
+ 382 13
+ 108 6572
+ 677 2628
+ 123 6574
= 6575 124
= 6574 1
+ 1 2806
+ 5 2818
= 6579 8
refl 6578
law 6581
subst 6580 2806 2539 6325 6582
spec 2138 5 6522
subst 6577 6578 6552 6583 6584
refl 6573
law 6586
subst 6576 6572 6552 6585 6587
+ 3164 1
+ 123 2136
= 6589 6590
= 5303 5656
all 6592
spec 23 108 740
spec 6593 382 6594
spec 6591 13 6595
subst 6551 6573 6553 6588 6596
subst 6551 6553 6493 6571 6597
+ 3154 8
+ 3164 18
= 6600 6589
refl 6599
law 6602
subst 6601 8 13 5258 6603
+ 1 18
= 6488 6605
refl 6485
law 6607
subst 6606 6473 3154 6513 6608
subst 6491 6599 6549 6604 6609
subst 6491 6549 6493 6598 6610
subst 6491 6493 6494 6548 6611
subst 6490 109 17 6187 6612
subst 6489 2806 123 6177 6613
mp 6486 6487 6614
intro 6615
mp 6484 740 6616
intro 6617
gen 6618
mp 112 740 6619
intro 6620
dne 6621
mp 6478 740 6622
intro 6623
gen 6624
mp 127 740 6625
intro 6626
dne 6627
intro 6628
intro 6629
gen 6630
gen 6631
gen 6632
gen 6633
mp 141 6472 6634
intro 6635
= 3205 17
spec 3505 8 740
+ 382 18
= 6639 1
= 6639 13
= 1 2804
refl 2793
law 6643
subst 6642 2793 108 740 6644
refl 108
law 6646
subst 790 108 2793 6645 6647
+ 1 2532
+ 2804 5
= 1 6650
= 6650 1
+ 2682 5
= 6653 1
+ 5 2474
spec 32 123 6094
+ 17 2806
= 6657 25
spec 2126 1 2127
refl 3206
law 6660
subst 6658 124 2474 6659 6661
+ 17 2124
= 2683 6663
spec 6104 123 6105
spec 6664 1 6665
subst 6654 3206 6655 6662 6666
subst 6654 6655 6649 6656 6667
= 6650 13
spec 2126 5 2127
refl 3223
law 6671
subst 6669 2793 2532 6670 6672
subst 6652 6125 6649 6668 6673
subst 6651 3223 6649 6674 6672
+ 123 13
+ 382 2628
= 6677 1
+ 5 2804
= 6679 8
refl 6541
law 6681
subst 6680 2793 2532 6670 6682
spec 2139 1 2140
spec 5658 5 6684
subst 6678 6541 6649 6683 6685
= 6639 2124
refl 3205
law 6688
subst 6687 8 13 5258 6689
subst 6640 6676 6649 6686 6690
subst 6640 6649 3223 6675 6691
subst 6641 2793 108 6648 6692
subst 6640 109 17 6187 6693
mp 6637 6638 6694
intro 6695
mp 3507 740 6696
intro 6697
gen 6698
mp 112 740 6699
intro 6700
dne 6701
mp 2725 740 6702
intro 6703
gen 6704
mp 112 740 6705
intro 6706
dne 6707
intro 6708
intro 6709
gen 6710
gen 6711
gen 6712
mp 122 6636 6713
intro 6714
= 3022 1
spec 102 0 740
= 1963 1
subst 6718 5 1 740 3025
mp 6716 6717 6719
intro 6720
intro 6721
gen 6722
gen 6723
mp 107 6715 6724
intro 6725
= 5666 189
spec 96 51 740
= 1 6
subst 6729 189 281 5686 5859
subst 5671 281 189 6730 5668
mp 6727 6728 6731
intro 6732
gen 6733
mp 99 6726 6734
intro 6735
spec 91 1 740
mp 3 6737 3887
intro 6738
gen 6739
mp 94 6736 6740
intro 6741
= 1189 1
spec 86 0 740
mp 6743 6744 5676
intro 6745
gen 6746
mp 89 6742 6747
intro 6748
* 1 0
= 6750 0
spec 81 0 740
mul0 1
law 6753
mp 6751 6752 6754
intro 6755
gen 6756
mp 84 6749 6757
intro 6758
* 545 5
= 6760 1
* 1 18
* 5 545
= 6763 1
+ 3109 61
+ 6164 6204
= 6766 1
+ 67 61
+ 144 6204
= 6769 3381
spec 63 1 740
spec 62 5 6771
refl 6768
law 6773
subst 6770 61 56 6772 6774
+ 1 6204
= 6766 6776
spec 62 17 6771
refl 6765
law 6779
subst 6777 3109 67 6778 6780
subst 6767 6768 74 6775 6781
* 5 109
+ 6164 56
= 6783 6784
spec 71 1 740
spec 70 17 6786
spec 6785 5 6787
subst 6764 6765 74 6782 6788
* 545 1
* 1 545
= 6790 6791
spec 63 18 740
spec 6792 1 6793
subst 6761 6762 74 6789 6794
gen 6795
gen 6796
gen 6797
mp 78 6759 6798
intro 6799
* 17 5882
* 17 189
+ 66 6802
= 6801 6803
imp 69 6804
all 6805
* 5 1189
+ 56 1179
= 6807 6808
ind 69
* 17 3022
= 6811 1
= 66 1
+ 56 0
+ 66 0
= 6815 316
= 1 1183
refl 1179
law 6818
subst 6817 1179 0 1192 6819
refl 6814
law 6821
subst 6816 0 1179 6820 6822
= 1 6815
add0 56
law 6825
subst 6824 6814 56 6826 6822
subst 6813 6814 6808 6823 6827
= 6811 67
refl 6807
law 6830
subst 6829 1189 1 5676 6831
subst 6812 56 6808 6828 6832
mp 6809 6810 6833
* 108 5896
= 6835 1
* 17 9
s 18
* 108 6838
= 6839 1
+ 65 17
* 108 18
+ 6842 108
= 6843 1
+ 68 17
+ 341 144
+ 6846 108
= 6847 1
+ 67 17
+ 66 6849
+ 144 108
+ 341 6851
= 6852 342
* 108 6
= 1 6854
mulS 17 1
law 6856
refl 6802
law 6858
subst 6855 6802 6849 6857 6859
refl 6850
law 6861
subst 6853 6849 6802 6860 6862
+ 6846 1
+ 341 3381
= 6864 6865
+ 3933 1
+ 408 8
= 6867 6868
all 6869
spec 23 66 740
spec 6870 67 6871
spec 6866 17 6872
subst 6848 6850 6803 6863 6873
= 6843 2181
refl 6841
law 6876
subst 6875 65 68 740 6877
subst 6844 6845 6803 6874 6878
mulS 17 8
law 6880
subst 6840 6841 6803 6879 6881
= 6835 218
addS 5 1
law 6884
refl 6801
law 6886
subst 6883 5882 9 6885 6887
subst 6836 6837 6803 6882 6888
intro 6889
gen 6890
mp 6806 6834 6891
gen 6892
gen 6893
mp 72 6800 6894
intro 6895
* 5 189
* 189 5
= 6897 6898
imp 62 6899
all 6900
= 6750 48
ind 62
= 1179 1
= 1 624
refl 48
law 6906
subst 6905 48 0 1967 6907
subst 6904 0 48 6908 6754
mp 6902 6903 6909
* 17 6
= 6911 1
+ 56 5
+ 66 17
= 6914 1
+ 61 5
* 6 17
= 1 6917
spec 59 1 740
spec 58 5 6919
refl 6898
law 6921
subst 6918 6898 6916 6920 6922
= 6914 42
refl 6913
law 6925
subst 6924 56 61 740 6926
subst 6915 6916 6898 6923 6927
mulS 5 1
law 6929
subst 6912 6913 6898 6928 6930
intro 6931
gen 6932
mp 6901 6910 6933
gen 6934
mp 64 6896 6935
intro 6936
* 6 189
+ 6897 189
= 6938 6939
imp 58 6940
all 6941
+ 6750 0
= 4903 6943
ind 58
= 4907 1
= 1 1180
add0 6750
law 6948
refl 6943
law 6950
subst 6947 6943 6750 6949 6951
= 1 1179
refl 6750
law 6954
subst 6953 6750 0 6754 6955
subst 1405 6750 6943 6952 6956
subst 6946 0 6943 6957 4911
mp 6944 6945 6958
* 164 6
= 6960 1
+ 4117 164
= 6962 1
+ 57 6
+ 66 5
+ 6965 164
= 6966 1
+ 57 5
s 6968
+ 6965 17
s 6970
= 6971 1
+ 6913 1
s 6973
+ 6914 5
s 6975
= 6976 1
+ 6913 189
+ 6914 6
= 6979 5884
= 1 6911
refl 6897
law 6982
subst 6981 6897 6913 6930 6983
refl 6978
law 6985
subst 6980 6913 6897 6984 6986
= 1 6979
addS 6913 1
law 6989
subst 6988 6978 6974 6990 6986
subst 6977 6978 6939 6987 6991
= 6971 189
+ 6965 1
+ 316 5
= 6994 6995
+ 3885 1
+ 342 5
= 6997 6998
all 6999
spec 29 56 740
spec 7000 1 7001
spec 6996 5 7002
refl 6969
law 7004
subst 6993 6968 6973 7003 7005
subst 6972 6974 6939 6992 7006
addS 57 5
law 7008
subst 6967 6969 6939 7007 7009
= 6962 5888
subst 7011 55 57 740 5042
subst 6963 6964 6939 7010 7012
mulS 6 1
law 7014
subst 6961 5040 6939 7013 7015
intro 7016
gen 7017
mp 6942 6959 7018
gen 7019
mp 60 6937 7020
intro 7021
= 3473 1
+ 6750 1
+ 1179 5
= 7025 1
= 7025 13
refl 7024
law 7028
subst 7027 6750 0 6754 7029
subst 7026 2 1 3887 7030
mulS 1 0
law 7032
subst 7023 7024 1 7031 7033
gen 7034
mp 54 7022 7035
intro 7036
* 0 189
= 7038 0
imp 49 7039
all 7040
* 0 0
= 7042 0
ind 49
mul0 0
law 7045
mp 7043 7044 7046
* 0 6
= 7048 1
+ 48 0
+ 624 0
= 7051 1
add0 48
law 7053
subst 7052 48 0 740 7054
mulS 0 1
law 7056
subst 7049 7050 0 7055 7057
intro 7058
gen 7059
mp 7041 7047 7060
mp 50 7037 7061
intro 7062
= 109 25
imp 7064 1220
= 124 8
imp 7066 1299
all 7067
spec 40 17 740
spec 7068 5 7069
spec 7065 1 7070
= 572 1
spec 14 5 5667
subst 7072 13 8 7073 740
subst 2904 42 8 7074 2184
mp 36 7071 7075
intro 7076
gen 7077
gen 7078
gen 7079
mp 47 7063 7080
intro 7081
+ 17 189
= 7083 5882
imp 7084 37
imp 38 7085
all 7086
= 3022 1189
imp 7088 100
ind 38
subst 6718 1189 1 5676 740
subst 424 3022 1 7091 3028
intro 7092
mp 7089 7090 7093
= 5977 9
inj 25 8
law 7096
+ 108 6
= 7098 1
subst 7099 5882 9 6885 740
= 1 7098
addS 17 1
law 7102
refl 7083
law 7104
subst 7101 7083 5977 7103 7105
subst 5980 7083 9 7100 7106
mp 7095 7097 7107
mp 36 740 7108
intro 7109
intro 7110
gen 7111
mp 7087 7094 7112
gen 7113
gen 7114
mp 41 7082 7115
intro 7116
+ 108 18
= 7118 1
+ 545 5
= 7120 1
+ 2628 1
+ 17 109
= 562 7123
spec 6104 17 6105
spec 7124 1 7125
= 7120 13
refl 19
law 7128
subst 7127 18 2628 2642 7129
subst 7121 7122 31 7126 7130
= 1 7120
+ 545 1
+ 108 25
= 7133 7134
spec 3225 5 3226
spec 7135 1 7136
subst 7132 19 20 7137 7129
subst 7119 19 31 7131 7138
gen 7139
gen 7140
gen 7141
mp 35 7117 7142
intro 7143
+ 17 13
+ 131 17
= 1 7146
spec 3225 1 3226
spec 6103 5 7148
refl 26
law 7150
subst 7147 26 7145 7149 7151
= 7118 109
refl 20
law 7154
subst 7153 8 13 5258 7155
subst 7119 7145 26 7152 7156
subst 7121 20 26 7157 7137
gen 7158
gen 7159
gen 7160
mp 30 7144 7161
intro 7162
+ 18 189
+ 17 5882
= 7164 7165
imp 21 7166
all 7167
+ 8 0
+ 5 1189
= 7169 7170
ind 21
+ 18 0
= 7173 1
= 18 25
= 1 3022
refl 1189
law 7177
subst 7176 1189 1 5676 7178
subst 7175 1 1189 7179 3030
add0 8
law 7181
subst 7174 8 7170 7180 7182
mp 7171 7172 7183
+ 545 6
= 7185 1
s 19
s 7120
= 7188 1
s 20
s 7118
= 7191 1
+ 17 9
+ 108 6838
= 7194 109
= 1 5896
subst 7196 5882 9 6885 5954
refl 7193
law 7198
subst 7195 9 5882 7197 7199
= 1 7194
addS 17 8
law 7202
subst 7201 7193 7190 7203 7199
subst 7192 7193 7165 7200 7204
= 7188 189
refl 7187
law 7207
subst 7206 19 20 740 7208
subst 7189 7190 7165 7205 7209
addS 18 1
law 7211
subst 7186 7187 7165 7210 7212
intro 7213
gen 7214
mp 7168 7184 7215
gen 7216
gen 7217
mp 24 7163 7218
intro 7219
+ 189 5
= 5882 7221
imp 14 7222
all 7223
= 1189 2
ind 14
= 1 5293
refl 2
law 7228
subst 7227 2 1 3887 7229
subst 6716 1 2 7230 5676
mp 7225 7226 7231
= 6838 1
s 13
+ 6 17
= 1 7235
spec 11 1 740
spec 10 5 7237
refl 7221
law 7239
subst 7236 7221 7234 7238 7240
= 6838 189
refl 9
law 7243
subst 7242 8 13 740 7244
subst 7233 7234 7221 7241 7245
subst 5897 9 7221 7246 6885
intro 7247
gen 7248
mp 7224 7232 7249
gen 7250
mp 16 7220 7251
intro 7252
+ 6 189
s 5882
= 7254 7255
imp 10 7256
all 7257
+ 189 0
= 7259 5672
ind 10
+ 6 0
= 7262 1
subst 5837 1 1189 7179 5859
add0 189
law 7265
subst 7263 189 5672 7264 7266
mp 7260 7261 7267
+ 164 6
= 7269 1
s 7
s 5898
= 7272 1
s 9
s 6838
= 7275 189
refl 7274
law 7277
subst 7276 9 5882 7197 7278
= 7272 189
refl 7271
law 7281
subst 7280 7 9 740 7282
subst 7273 7274 7255 7279 7283
addS 6 1
law 7285
subst 7270 7271 7255 7284 7286
intro 7287
gen 7288
mp 7258 7268 7289
gen 7290
mp 12 7253 7291
intro 7292
+ 0 189
= 7294 189
imp 3 7295
all 7296
= 1186 0
ind 3
mp 7298 7299 1188
+ 0 6
= 7301 1
s 2
s 5293
= 7304 189
refl 7303
law 7306
subst 7305 2 1 740 7307
addS 0 1
law 7309
subst 7302 7303 189 7308 7310
intro 7311
gen 7312
mp 7297 7300 7313
mp 4 7293 7314"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 6 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((n2 = 0) → ((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False)) → ((((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → (((n2 = 0) → (∃ n3 : Nat, ((n1 * n3) = n0))) ∧ ((∃ n3 : Nat, ((n1 * n3) = n0)) → (n2 = 0))))))) :=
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
